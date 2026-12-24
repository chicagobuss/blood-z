// `@intrinsic("name")`: each use becomes a small C function with the parameter names p0, p1, ..
// src/intrinsics.zig, and src/runtime.zig at the end.
#include "stage0.h"

static bool any_of(Str k, const char *const *l) { for (; *l; l++) if (eq(k, *l)) return true; return false; }
#define IS(k, ...) any_of(k, (const char *const[]){ __VA_ARGS__, 0 })

static Str simd(Str f, Inst *x, Str *v, Str r) {
    size_t n = x->params.n;
    Kind *rk = kind_of(x->ret);
    u32 rw = rk->kind == K_simd ? rk->simd.width : 0;
    if (eq(f, "splat")) return fmt("{s} r; for (int i = 0; i < {d}; i++) r[i] = {s}; return r;", r, rw, rk->simd.lane == T_bool ? fmt("{s} ? -1 : 0", v[0]) : v[0]);
    Kind *k0 = kind_of(x->params.v[0].ty);
    u32 w = k0->kind == K_simd ? k0->simd.width : 0;
    bool isb = k0->kind == K_simd && k0->simd.lane == T_bool;
    if (eq(f, "lane")) return fmt("return {s}[bl_at({s}, {d})]{s};", v[0], v[1], w, isb ? " != 0" : "");
    if (eq(f, "from_array")) return fmt("{s} r; for (int i = 0; i < {d}; i++) r[i] = {s}{s}.v[i]; return r;", r, rw, rk->simd.lane == T_bool ? "-(int8_t)" : "", v[0]);
    if (eq(f, "to_array")) return fmt("{s} r; for (int i = 0; i < {d}; i++) r.v[i] = {s}[i]{s}; return r;", r, w, v[0], isb ? " != 0" : "");
    if (starts(f, "load") && n == 2) return fmt("{s} r; bl_range({s}, bl_add_u64({s}, sizeof r / sizeof *{s}.ptr), {s}.len); memcpy(&r, {s}.ptr + {s}, sizeof r); return r;", r, v[1], v[1], v[0], v[0], v[0], v[1]);
    // store(vector, slice, at)
    if (starts(f, "store") && n == 3) return fmt("bl_range({s}, bl_add_u64({s}, sizeof {s} / sizeof *{s}.ptr), {s}.len); memcpy({s}.ptr + {s}, &{s}, sizeof {s}[0] * {d}); return 0;", v[2], v[2], v[0], v[1], v[1], v[1], v[2], v[0], v[0], w);
    if (eq(f, "reduce_add")) return fmt("{s} r = 0; for (int i = 0; i < {d}; i++) r = ({s})(r + {s}[i]); return r;", r, w, r, v[0]);
    if (eq(f, "select")) return fmt("{s} r; for (int i = 0; i < {d}; i++) r[i] = {s}[i] ? {s}[i] : {s}[i]; return r;", r, rw, v[0], v[1], v[2]);
    if (eq(f, "movemask")) return fmt("uint64_t r = 0; for (int i = 0; i < {d}; i++) r |= (uint64_t)({s}[i] {s}) << i; return ({s})r;", w, v[0], isb ? "!= 0" : "< 0", r);
    if (eq(f, "popcount")) return fmt("{s} r; for (int i = 0; i < {d}; i++) r[i] = __builtin_popcountll({s}[i]); return r;", r, rw, v[0]);
    if (eq(f, "fma")) return fmt("{s} r; for (int i = 0; i < {d}; i++) r[i] = fma({s}[i], {s}[i], {s}[i]); return r;", r, rw, v[0], v[1], v[2]);
    if (starts(f, "sat_")) {
        Ty lane = rk->simd.lane;
        bool u = is_unsigned(lane), plus = f.p[4] == 'a';
        Str max = fmt("{s}INT{d}_MAX", u ? "U" : "", bits(lane)), min = u ? S("0") : fmt("INT{d}_MIN", bits(lane));
        Str over = u ? (plus ? max : S("0")) : fmt("({s}[i] < 0 ? {s} : {s})", v[1], plus ? min : max, plus ? max : min);
        return fmt("{s} r; for (int i = 0; i < {d}; i++) {{ {s} q; r[i] = __builtin_{s}_overflow({s}[i], {s}[i], &q) ? {s} : q; }} return r;", r, rw, ct(lane), plus ? "add" : "sub", v[0], v[1], over);
    }
    if (starts(f, "widen_") && n == 1) return fmt("{s} r; for (int i = 0; i < {d}; i++) r[i] = {s}[i]; return r;", r, rw, v[0]);
    if (eq(f, "madd")) return fmt("{s} r; for (int i = 0; i < {d}; i++) r[i] = ({s})({s}[2 * i] * {s}[2 * i]) + ({s})({s}[2 * i + 1] * {s}[2 * i + 1]); return r;", r, rw, ct(rk->simd.lane), v[0], v[1], ct(rk->simd.lane), v[0], v[1]);
    if (eq(f, "alignr")) return fmt("{s} r; if ({s} > 16) bl_trap(\"bounds_check\"); for (int i = 0; i < 16; i++) r[i] = {s} + i < 16 ? {s}[{s} + i] : {s}[{s} + i - 16]; return r;", r, v[2], v[2], v[0], v[2], v[1], v[2]);
    if (eq(f, "sdot")) return fmt("{s} r = {s}; for (int i = 0; i < 16; i++) r[i / 4] = (int32_t)((uint32_t)r[i / 4] + (uint32_t)((int32_t){s}[i] * (int32_t){s}[i])); return r;", r, v[0], v[1], v[2]);
    if (eq(f, "swizzle")) return fmt("{s} r; for (int i = 0; i < {d}; i++) r[i] = {s}[i] & 0x80 ? 0 : {s}[({s}[i] & 15) + (i & ~15)]; return r;", r, rw, v[1], v[0], v[1]);
    return NIL;
}

/// atomics: a cell comes by address, `_at` takes the address as a number
static Str atomic(Str f, bool at, Inst *x, Str *v, Str r) {
    if (eq(f, "fence")) return S("__atomic_thread_fence(5); return 0;");
    if (eq(f, "addr")) return fmt("return (uint64_t)&{s};", v[0]);
    if (eq(f, "into_inner")) return fmt("return *({s} *)&{s};", r, v[0]);
    Str base = at ? S("p0") : fmt("&{s}", v[0]);
    Ty et = IS(f, "store", "compare_exchange") ? x->params.v[1].ty : x->ret;
    KindTag k = kind_of(et)->kind;
    // a small enum or struct: its bits
    Str ec = k == K_bool ? S("uint8_t") : k == K_int ? ct(et) : k == K_float ? (et == T_f64 ? S("uint64_t") : S("uint32_t")) : nominal(et)->variants.n > 0 ? S("uint32_t") : S("uint64_t");
    const char *to = k == K_bool || k == K_int ? "({s}){s}" : "*({s} *)&{s}";
    if (eq(f, "store")) return fmt("__atomic_store_n(({s} *){s}, {s}, 5); return 0;", ec, base, fmt(to, ec, v[1]));
    if (eq(f, "compare_exchange")) return fmt("{s} r; {s} e = {s}; r.f_1 = __atomic_compare_exchange_n(({s} *){s}, &e, {s}, 0, 5, 5); memcpy(&r.f_0, &e, sizeof r.f_0); return r;", r, ec, fmt(to, ec, v[1]), ec, base, fmt(to, ec, v[2]));
    if (eq(f, "load")) return fmt("{s} e = __atomic_load_n(({s} *){s}, 5); return *({s} *)&e;", ec, ec, base, r);
    return fmt("{s} e = __atomic_{s}(({s} *){s}, {s}, 5); return *({s} *)&e;", ec, eq(f, "swap") ? S("exchange_n") : f, ec, base, fmt(to, ec, v[1]), r);
}

static Str buffer(Str f, Inst *x, Str *v, Str r) {
    size_t n = x->params.n;
    Kind *k0 = kind_of(x->params.v[0].ty), *rk = kind_of(x->ret);
    Ty e = k0->kind == K_buf ? k0->elem : rk->kind == K_buf ? rk->elem : T_u8;
    Str ec = ct(e), own = is_plain(e) ? S("") : clone_fn(e);
    if (eq(f, "len")) return fmt("return {s}.len;", v[0]);
    if (eq(f, "push")) return fmt("if ({s}.len == {s}.cap) bl_reserve(p0, {s}.len + 1, sizeof({s})); {s}.ptr[{s}.len++] = {s};{s}", v[0], v[0], v[0], ec, v[0], v[0], v[1], x->ret == T_unit ? " return 0;" : "");
    if (eq(f, "pop")) return fmt("if ({s}.len == 0) bl_trap(\"pop\"); return {s}.ptr[--{s}.len];", v[0], v[0], v[0]);
    if (eq(f, "get")) return own.n == 0 ? fmt("return {s}.ptr[bl_at({s}, {s}.len)];", v[0], v[1], v[0]) : fmt("return {s}(&{s}.ptr[bl_at({s}, {s}.len)]);", own, v[0], v[1], v[0]);
    if (eq(f, "set")) return fmt("{s}.ptr[bl_at({s}, {s}.len)] = {s}; return 0;", v[0], v[1], v[0], v[2]);
    if (eq(f, "swap")) return fmt("{s} t = {s}.ptr[bl_at({s}, {s}.len)]; {s}.ptr[{s}] = {s}.ptr[bl_at({s}, {s}.len)]; {s}.ptr[{s}] = t; return 0;", ec, v[0], v[1], v[0], v[0], v[1], v[0], v[2], v[0], v[0], v[2]);
    if (eq(f, "truncate")) return fmt("bl_truncate(p0, {s}); return 0;", v[1]);
    if (eq(f, "grow_u8")) return fmt("(void){s}; bl_reserve(p0, {s}, sizeof({s})); {s}.len = {s}; return 0;", v[1], v[2], ec, v[0], v[2]);
    if (eq(f, "drop_from")) return S("return 0;");
    if (IS(f, "slice", "slice_mut")) return fmt("bl_range({s}, {s}, {s}.len); return ({s}){{ {s}.ptr + {s}, {s} - {s} }};", v[1], v[2], v[0], r, v[0], v[1], v[2], v[1]);
    if (eq(f, "filled")) return fmt("{s} r = {{ bl_alloc({s} * sizeof({s})), {s}, {s} }}; for (uint64_t i = 0; i < {s}; i++) r.ptr[i] = {s}; return r;", r, v[0], ec, v[0], v[0], v[0], own.n == 0 ? v[1] : fmt("{s}(&{s})", own, v[1]));
    if (eq(f, "copy_bytes") && n == 5) return fmt("if ({s} == 0) return 0; bl_range({s}, bl_add_u64({s}, {s}), {s}.cap); bl_range({s}, bl_add_u64({s}, {s}), {s}.len); memmove({s}.ptr + {s}, {s}.ptr + {s}, {s} * sizeof({s})); if (p0->len < p1 + p4) p0->len = p1 + p4; return 0;", v[4], v[1], v[1], v[4], v[0], v[3], v[3], v[4], v[2], v[0], v[1], v[2], v[3], v[4], ec);
    if (eq(f, "copy_bytes")) return fmt("if ({s} == 0) return 0; bl_range({s}, bl_add_u64({s}, {s}), {s}.cap); bl_range({s}, bl_add_u64({s}, {s}), {s}.len); memmove({s}.ptr + {s}, {s}.ptr + {s}, {s} * sizeof({s})); if (p0->len < p1 + p3) p0->len = p1 + p3; return 0;", v[3], v[1], v[1], v[3], v[0], v[2], v[2], v[3], v[0], v[0], v[1], v[0], v[2], v[3], ec);
    if (eq(f, "into_str_unchecked")) return fmt("return (bl_str){{ {s}.ptr, {s}, {s}.cap }};", v[0], v[1], v[0]);
    return NIL;
}

/// raw memory
static Str raw(Str f, Inst *x, Str *v, Str r) {
    size_t n = x->params.n;
    if (eq(f, "alloc")) return fmt("return (uint64_t)bl_alloc({s});", v[0]);
    if (eq(f, "free")) return S("return 0;");
    if (starts(f, "load_") && n == 2) return fmt("{s} r; memcpy(&r, (void *)({s} + {s}), sizeof r); return r;", r, v[0], v[1]);
    if (starts(f, "store_") && n == 3) return fmt("memcpy((void *)({s} + {s}), &{s}, sizeof({s})); return 0;", v[0], v[1], v[2], ct(x->params.v[2].ty));
    if (IS(f, "memcpy", "memmove")) return fmt("memmove((void *)({s} + {s}), (void *)({s} + {s}), {s}); return 0;", v[0], v[1], v[2], v[3], v[4]);
    if (eq(f, "memcmp")) return fmt("return memcmp((void *){s}, (void *){s}, {s});", v[0], v[1], v[2]);
    if (starts(f, "atomic_load")) return fmt("return __atomic_load_n(({s} *)({s} + {s}), 5);", r, v[0], v[1]);
    if (starts(f, "atomic_store")) return fmt("__atomic_store_n(({s} *)({s} + {s}), {s}, 5); return 0;", ct(x->params.v[2].ty), v[0], v[1], v[2]);
    if (starts(f, "atomic_add")) return fmt("return __atomic_fetch_add(({s} *)({s} + {s}), {s}, 5);", ct(x->params.v[2].ty), v[0], v[1], v[2]);
    if (eq(f, "state_get")) return fmt("extern char **environ; return {s} == 16 ? (uint64_t)environ : bl_state[{s}];", v[0], v[0]);
    if (eq(f, "state_set")) return fmt("bl_state[{s}] = {s}; return 0;", v[0], v[1]);
    if (eq(f, "str_from_parts")) return fmt("return (bl_str){{ (uint8_t *){s}, {s}, {s} }};", v[0], v[1], v[2]);
    if (eq(f, "str_parts")) return fmt("return ({s}){{ (uint64_t){s}.ptr, {s}.len, {s}.cap }};", r, v[0], v[0], v[0]);
    if (eq(f, "buf_from_parts")) return fmt("return ({s}){{ (void *){s}, {s}, {s} }};", r, v[0], v[1], v[2]);
    if (eq(f, "slice_from_parts")) return fmt("return ({s}){{ (void *){s}, {s} }};", r, v[n - 2], v[n - 1]);
    if (eq(f, "slice_ptr")) return fmt("return (uint64_t){s}.ptr;", v[0]);
    if (eq(f, "slice_mut_at")) return fmt("return *({s} *){s};", r, v[0]);
    if (eq(f, "trap")) return fmt("fprintf(stderr, \"trap kind %u\\n\", (unsigned){s}); bl_trap(\"rt_trap\");", v[0]);
    if (IS(f, "root_addr", "tls_addr") && x->env.binds.n > 0) {
        Ty t = x->env.binds.v[0].ty;
        bool tls = f.p[0] == 't';
        return fmt("static {s}{s} cell; {s}return (uint64_t)&cell;", tls ? "_Thread_local " : "", ct(t), !tls && eq(ty_name(t), "std.rt.RtRoot") ? "bl_root = (uint8_t *)&cell; " : "");
    }
    return NIL;
}

static Str emit(Str name, Inst *x) {
    size_t n = x->params.n;
    Str *v = alloc((n + 1) * sizeof(Str));
    for (size_t i = 0; i < n; i++) {
        PInfo *p = &x->params.v[i];
        bool by = p->access == MUT || (p->access == VIEW && by_ptr(p->ty));
        v[i] = by ? fmt("(*p{d})", i) : fmt("p{d}", i);
    }
    Str r = ct(x->ret), done = NIL;
    Kind *rk = kind_of(x->ret);
    Ty p0 = n > 0 ? x->params.v[0].ty : T_unit;
    Str pt0 = ct(p0);

    if (eq(name, "cast")) {
        if (is_float(p0) && is_int(x->ret)) return fmt("return bl_sat_{s}((double){s});", ty_name(x->ret), v[0]);
        return fmt("return ({s}){s};", r, v[0]);
    }
    if (eq(name, "rt_job_parts")) return fmt("{s} r; r.f_0 = (uint64_t){s}.fn; r.f_1 = (uint64_t){s}.env; r.f_2 = r.f_1 ? ((uint64_t *)r.f_1)[-1] : 0; return r;", r, v[0], v[0]);
    if (eq(name, "bitcast")) return fmt("{s} r; memcpy(&r, &{s}, sizeof r); return r;", r, v[0]);
    if (starts(name, "wrapping_")) return fmt("return bl_w{s}_{s}({s}, {s});", from(name, 9), ty_name(p0), v[0], v[1]);
    if (IS(name, "rotate_left", "rotate_right")) {
        if (is_int(p0)) return fmt("return bl_rot{s}_{s}({s}, (uint64_t){s});", cut(name, 7, 8), ty_name(p0), v[0], v[1]);
        u32 w = bits(kind_of(p0)->simd.lane);
        bool l = eq(name, "rotate_left");
        return fmt("uint64_t n = {s} & {d}; return n ? ({s} {s} n) | ({s} {s} ({d} - n)) : {s};", v[1], w - 1, v[0], l ? "<<" : ">>", v[0], l ? ">>" : "<<", w, v[0]);
    }
    if (IS(name, "popcount", "leading_zeros", "trailing_zeros", "swap_bytes", "reverse_bits") && is_int(p0)) {
        u32 w = bits(p0);
        Str u = fmt("(uint{d}_t){s}", w, v[0]);
        if (eq(name, "popcount")) return fmt("return ({s})__builtin_popcountll((uint64_t){s});", r, u);
        if (eq(name, "leading_zeros")) return fmt("uint64_t a = {s}; return ({s})(a ? __builtin_clzll(a) - {d} : {d});", u, r, 64 - w, w);
        if (eq(name, "trailing_zeros")) return fmt("uint64_t a = {s}; return ({s})(a ? __builtin_ctzll(a) : {d});", u, r, w);
        if (eq(name, "swap_bytes")) return w == 8 ? fmt("return {s};", v[0]) : fmt("return ({s})__builtin_bswap{d}({s});", r, w, v[0]);
        return fmt("uint64_t a = {s}, o = 0; for (int i = 0; i < {d}; i++) o |= (a >> i & 1) << ({d} - 1 - i); return ({s})o;", u, w, w, r);
    }
    if (eq(name, "mul_hi")) return fmt("return ({s})(((__int128){s} * (__int128){s}) >> {d});", r, v[0], v[1], bits(p0));
    if (IS(name, "carrying_add", "borrowing_sub")) {
        const char *op = name.p[0] == 'c' ? "add" : "sub";
        return fmt("{s} r; {s} m; bool a = __builtin_{s}_overflow({s}, {s}, &m); bool c = __builtin_{s}_overflow(m, ({s}){s}, &r.f_0); r.f_1 = a | c; return r;", r, pt0, op, v[0], v[1], op, pt0, v[2]);
    }
    if (eq(name, "clmul_u64")) return fmt("uint64_t o = 0; for (int i = 0; i < 64; i++) if ({s} >> i & 1) o ^= {s} << i; return o;", v[1], v[0]);
    if (starts(name, "f32_") || starts(name, "f64_")) {
        Str f = from(name, 4);
        const char *suf = name.p[1] == '3' ? "f" : "";
        if (n == 1) return fmt("return {s}{s}{s}({s});", eq(f, "abs") ? "f" : "", f, suf, v[0]);
        if (n == 2) return fmt("return {s}{s}({s}, {s});", f, suf, v[0], v[1]);
        return fmt("return {s}{s}({s}, {s}, {s});", f, suf, v[0], v[1], v[2]);
    }
    if (eq(name, "black_box")) return fmt("return {s};", v[0]);
    if (starts(name, "buf_") && n > 0 && (done = buffer(from(name, 4), x, v, r)).p) return done;
    if (eq(name, "buf_new")) return fmt("return ({s}){{ 0, 0, 0 }};", r);

    // text and slices
    if (IS(name, "str_len", "slice_len")) return fmt("return {s}.len;", v[0]);
    if (eq(name, "str_byte")) return fmt("return {s}.ptr[bl_at({s}, {s}.len)];", v[0], v[1], v[0]);
    if (eq(name, "str_push")) return fmt("bl_str_push(p0, {s}); return 0;", v[1]);
    if (eq(name, "str_concat")) return fmt("bl_str r = bl_str_clone({s}); bl_str_push(&r, {s}); return r;", v[0], v[1]);
    if (eq(name, "str_from_char")) return fmt("return bl_from_char({s});", v[0]);
    if (eq(name, "str_from_utf8_unchecked")) return fmt("return bl_str_clone((bl_str){{ {s}.ptr, {s}.len, 0 }});", v[0], v[0]);
    if (eq(name, "slice_swap")) return fmt("{s} t = {s}.ptr[bl_at({s}, {s}.len)]; {s}.ptr[{s}] = {s}.ptr[bl_at({s}, {s}.len)]; {s}.ptr[{s}] = t; return 0;", ct(kind_of(p0)->elem), v[0], v[1], v[0], v[0], v[1], v[0], v[2], v[0], v[0], v[2]);
    if (eq(name, "region_slice_new")) return fmt("{s} r = {{ bl_alloc({s} * sizeof({s})), {s} }}; for (uint64_t i = 0; i < {s}; i++) r.ptr[i] = {s}; return r;", r, v[0], ct(rk->elem), v[0], v[0], v[1]);
    if (starts(name, "load_u") && n == 2) return fmt("bl_range({s}, bl_add_u64({s}, sizeof({s})), {s}.len); {s} r; memcpy(&r, (uint8_t *){s}.ptr + {s}, sizeof r); return r;", v[1], v[1], r, v[0], r, v[0], v[1]);
    if (starts(name, "store_u") && n == 3) {
        Str t = ct(x->params.v[2].ty);
        return fmt("bl_range({s}, bl_add_u64({s}, sizeof({s})), {s}.len); memcpy((uint8_t *){s}.ptr + {s}, &{s}, sizeof({s})); return 0;", v[1], v[1], t, v[0], v[0], v[1], v[2], t);
    }
    if (starts(name, "volatile_zero")) return fmt("memset({s}.ptr, 0, {s}.len * sizeof *{s}.ptr); __asm__ volatile(\"\" ::: \"memory\"); return 0;", v[0], v[0], v[0]);

    if (starts(name, "atomic_")) {
        bool at = ends(name, "_at");
        return atomic(cut(name, 7, name.n - (at ? 3 : 0)), at, x, v, r);
    }
    if (eq(name, "cell_load_at")) return fmt(rk->kind == K_view ? "return ({s}){s};" : "return *({s} *){s};", r, v[0]);
    if (eq(name, "cell_store_at")) return fmt("*({s} *){s} = {s}; return 0;", ct(x->params.v[1].ty), v[0], v[1]);
    if (eq(name, "park_u32")) return fmt("bl_futex({s}, FUTEX_WAIT_PRIVATE, {s}); return 0;", v[0], v[1]);
    if (eq(name, "wake_one_u32")) return fmt("bl_futex({s}, FUTEX_WAKE_PRIVATE, 1); return 0;", v[0]);
    if (eq(name, "wake_all_u32")) return fmt("bl_futex({s}, FUTEX_WAKE_PRIVATE, 0x7fffffff); return 0;", v[0]);
    if (starts(name, "rt_") && (done = raw(from(name, 3), x, v, r)).p) return done;
    if (eq(name, "size_of")) return fmt("return sizeof({s});", ct(x->env.binds.v[0].ty));
    if (eq(name, "align_of")) return fmt("return _Alignof({s});", ct(x->env.binds.v[0].ty));
    if (IS(name, "type_id_lo", "type_id_hi", "state_abi_lo", "state_abi_hi")) return fmt("return {d}ULL;", wyhash(ends(name, "hi"), ty_name(x->env.binds.v[0].ty)));

    // the machine
    if (IS(name, "monotonic_ns", "now_ns")) return S("return bl_clock(CLOCK_MONOTONIC);");
    if (eq(name, "wall_ns")) return fmt("uint64_t t = bl_clock(CLOCK_REALTIME); {s} r; memcpy(&r, &t, sizeof t); return r;", r);
    if (eq(name, "current_tid")) return S("return (uint64_t)syscall(SYS_gettid);");
    if (eq(name, "heap_allocs")) return S("return bl_heap_count;");
    if (eq(name, "heap_bytes")) return S("return bl_heap_total;");
    if (IS(name, "steps", "buffer_copies", "site_here", "target_os")) return S("return 0;");
    if (eq(name, "target_linux")) return S("return true;");
    if (IS(name, "target_macos", "target_windows", "target_wasm")) return S("return false;");
    if (eq(name, "target_os_enum")) return fmt("{s} r; r.tag = 0; return r;", r);
    if (eq(name, "test_check")) return fmt("if (!{s}) bl_trap(\"check\"); return 0;", v[1]);
    if (eq(name, "crc32_ieee_update")) return fmt("return ~bl_crc32(~{s}, {s}.ptr, {s}.len);", v[0], v[1], v[1]);
    if (eq(name, "crypto_sha256_blocks")) return fmt("bl_sha256({s}.ptr, {s}.ptr, {s}.len); return 0;", v[0], v[1], v[1]);
    if (starts(name, "try_crypto_")) return S("return false;");
    if (starts(name, "simd_") && (done = simd(from(name, 5), x, v, r)).p) return done;
    return NIL;
}
Str intrinsic(Str name, Inst *x) {
    Str c = emit(name, x);
    if (!c.p) fail(x->item->file, x->item->lo, "intrinsic {s} is not written yet", name);
    return c;
}

// ---- functions of Blood's own runtime that stage 0 replaces ----
// its memory pools, its checks for memory mistakes, and its worker threads

#define ALLOC "uint64_t a = p2 > 16 ? p2 : 16, p = (uint64_t)bl_alloc(p0 * p1 + a); return p ? (p + a - 1) & ~(a - 1) : 0;"
#define CELL "uint64_t a = p1 > 16 ? p1 : 16; return ((uint64_t)bl_alloc(p0 + a) + a - 1) & ~(a - 1);"
#define NOTHING "return 0;"
#define RESERVE "if (p0->cap < p0->len || p0->cap - p0->len < p1) { bl_str n = { bl_alloc_raw((p0->len + p1) * 2), p0->len, (p0->len + p1) * 2 }; if (p0->len) memcpy(n.ptr, p0->ptr, p0->len); *p0 = n; }"
#define COPIED "if (!p1) return (bl_str){ 0, 0, 0 }; bl_str r = { bl_alloc_raw(p1), p1, p1 }; memcpy(r.ptr, (void *)p0, p1); return r;"

static const char *const runtime[][2] = {
    { "str_with_capacity", "return (bl_str){ bl_alloc_raw(p0), 0, p0 };" },
    { "str_copy_bytes", COPIED },
    { "str_small", COPIED },
    { "str_copy_bytes_heap", COPIED },
    { "str_reserve", RESERVE " return 0;" },
    { "str_clear", "if (p0->cap) p0->len = 0; else *p0 = (bl_str){ 0, 0, 0 }; return 0;" },
    { "str_spare_begin", "$R r = { 0, 0 }; if (!p1) return r; " RESERVE " r.f_addr = (uint64_t)p0->ptr + p0->len; r.f_len = p1; return r;" },
    { "str_spare_commit", "if (p2 > p0->cap - p0->len) bl_trap(\"bounds_check\"); p0->len += p2; return 0;" },
    { "buf_alloc_checked_aligned", ALLOC },
    { "buf_alloc_exact_buf_aligned", ALLOC },
    { "buf_alloc_checked", "return (uint64_t)bl_alloc(p0 * p1);" },
    { "buf_alloc_zeroed_buf", "return (uint64_t)bl_alloc(p0 * p1);" },
    { "buf_free_sized", NOTHING },
    { "buf_free_bytes", NOTHING },
    { "cell_alloc_aligned", CELL },
    { "cell_alloc_native", CELL },
    { "cell_free_aligned", NOTHING },
    { "cell_free_native", NOTHING },
    { "rt_host_alloc_aligned", CELL },
    { "rt_host_free", NOTHING },
    { "rt_alloc", "return (uint64_t)bl_alloc(p0 ? p0 : 1);" },
    { "rt_free", NOTHING },
    { "arena_alloc", "uint64_t a = p2 > 16 ? p2 : 16; return ((uint64_t)bl_alloc(p1 + a) + a - 1) & ~(a - 1);" },
    { "buf_heap_charge", NOTHING },
    { "buf_copy_charge", NOTHING },
    { "trim_heap", "return false;" },
    { "rt_sanitize_flags", NOTHING },
    // no worker threads: whoever forks a job the pool refuses runs it itself
    { "pool_fork", "return false;" },
    { "pool_width", "return 1;" },
    { "pool_carrier_limit", "return 1;" },
    { "cpu_count", "return 1;" },
};
const char *runtime_body(Str title) {
    if (starts(title, "std.rt.")) for (size_t i = 0; i < sizeof runtime / sizeof *runtime; i++) if (eq(from(title, 7), runtime[i][0])) return runtime[i][1];
    return 0;
}
