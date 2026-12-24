//! `@intrinsic("name")`: each use becomes a small C function with the parameter names p0, p1, ..
const std = @import("std");
const T = @import("types.zig");
const S = @import("sema.zig");
const body = @import("body.zig");
const Body = body.Body;
const Inst = S.Inst;
const Ty = T.Ty;
const eql = std.mem.eql;
const starts = std.mem.startsWith;

pub fn emit(b: *Body, name: []const u8, x: *Inst) S.Fault![]const u8 {
    const g = b.g;
    const s = b.s;
    const n = x.params.len;
    const v = try g.a.alloc([]const u8, n);
    const pt = try g.a.alloc([]const u8, n);
    for (x.params, v, pt, 0..) |p, *c, *t, i| {
        const by = p.access == .mut or (p.access == .view and s.byPtr(p.ty));
        c.* = if (by) try g.fmt("(*p{d})", .{i}) else try g.fmt("p{d}", .{i});
        t.* = try g.ct(p.ty);
    }
    const r = try g.ct(x.ret);
    const rk = s.types.get(x.ret);
    const p0: Ty = if (n > 0) x.params[0].ty else T.unit;
    const has = struct {
        fn f(k: []const u8, comptime l: anytype) bool {
            inline for (l) |y| if (eql(u8, k, y)) return true;
            return false;
        }
    }.f;

    if (eql(u8, name, "cast")) {
        if (s.types.isFloat(p0) and s.types.isInt(x.ret)) return g.fmt("return bl_sat_{s}((double){s});", .{ @tagName(rk.int), v[0] });
        return g.fmt("return ({s}){s};", .{ r, v[0] });
    }
    if (eql(u8, name, "rt_job_parts")) return g.fmt("{s} r; r.f_0 = (uint64_t){s}.fn; r.f_1 = (uint64_t){s}.env; r.f_2 = r.f_1 ? ((uint64_t *)r.f_1)[-1] : 0; return r;", .{ r, v[0], v[0] });
    if (eql(u8, name, "bitcast")) return g.fmt("{s} r; memcpy(&r, &{s}, sizeof r); return r;", .{ r, v[0] });
    if (starts(u8, name, "wrapping_")) return g.fmt("return bl_w{s}_{s}({s}, {s});", .{ name[9..], s.tyName(p0), v[0], v[1] });
    if (has(name, .{ "rotate_left", "rotate_right" }) and s.types.isInt(p0)) return g.fmt("return bl_rot{s}_{s}({s}, (uint64_t){s});", .{ name[7..8], s.tyName(p0), v[0], v[1] });
    if (has(name, .{ "rotate_left", "rotate_right" })) {
        const w = s.types.bits(s.types.get(p0).simd.lane);
        const l = eql(u8, name, "rotate_left");
        return g.fmt("uint64_t n = {s} & {d}; return n ? ({s} {s} n) | ({s} {s} ({d} - n)) : {s};", .{ v[1], w - 1, v[0], if (l) "<<" else ">>", v[0], if (l) ">>" else "<<", w, v[0] });
    }
    if (has(name, .{ "popcount", "leading_zeros", "trailing_zeros", "swap_bytes", "reverse_bits" }) and s.types.isInt(p0)) {
        const w = s.types.bits(p0);
        const u = try g.fmt("(uint{d}_t){s}", .{ w, v[0] });
        if (eql(u8, name, "popcount")) return g.fmt("return ({s})__builtin_popcountll((uint64_t){s});", .{ r, u });
        if (eql(u8, name, "leading_zeros")) return g.fmt("uint64_t a = {s}; return ({s})(a ? __builtin_clzll(a) - {d} : {d});", .{ u, r, 64 - w, w });
        if (eql(u8, name, "trailing_zeros")) return g.fmt("uint64_t a = {s}; return ({s})(a ? __builtin_ctzll(a) : {d});", .{ u, r, w });
        if (eql(u8, name, "swap_bytes")) return if (w == 8) g.fmt("return {s};", .{v[0]}) else g.fmt("return ({s})__builtin_bswap{d}({s});", .{ r, w, v[0] });
        return g.fmt("uint64_t a = {s}, o = 0; for (int i = 0; i < {d}; i++) o |= (a >> i & 1) << ({d} - 1 - i); return ({s})o;", .{ u, w, w, r });
    }
    if (eql(u8, name, "mul_hi")) {
        const w = s.types.bits(p0);
        return g.fmt("return ({s})(((__int128){s} * (__int128){s}) >> {d});", .{ r, v[0], v[1], w });
    }
    if (has(name, .{ "carrying_add", "borrowing_sub" })) {
        const op = if (name[0] == 'c') "add" else "sub";
        return g.fmt("{s} r; {s} m; bool a = __builtin_{s}_overflow({s}, {s}, &m); bool c = __builtin_{s}_overflow(m, ({s}){s}, &r.f_0); r.f_1 = a | c; return r;", .{ r, pt[0], op, v[0], v[1], op, pt[0], v[2] });
    }
    if (eql(u8, name, "clmul_u64")) return g.fmt("uint64_t o = 0; for (int i = 0; i < 64; i++) if ({s} >> i & 1) o ^= {s} << i; return o;", .{ v[1], v[0] });
    if (starts(u8, name, "f32_") or starts(u8, name, "f64_")) {
        const f = name[4..];
        const suf = if (name[1] == '3') "f" else "";
        if (n == 1) return g.fmt("return {s}{s}{s}({s});", .{ if (eql(u8, f, "abs")) "f" else "", f, suf, v[0] });
        if (n == 2) return g.fmt("return {s}{s}({s}, {s});", .{ f, suf, v[0], v[1] });
        return g.fmt("return {s}{s}({s}, {s}, {s});", .{ f, suf, v[0], v[1], v[2] });
    }
    if (eql(u8, name, "black_box")) return g.fmt("return {s};", .{v[0]});

    // buffers
    if (starts(u8, name, "buf_") and n > 0) {
        const f = name[4..];
        const e: Ty = if (s.types.get(p0) == .buf) s.types.get(p0).buf else if (rk == .buf) rk.buf else T.u8_;
        const ec = try g.ct(e);
        const own = if (try s.isPlain(e)) "" else try g.cloneFn(e);
        if (eql(u8, f, "len")) return g.fmt("return {s}.len;", .{v[0]});
        if (eql(u8, f, "push")) return g.fmt("if ({s}.len == {s}.cap) bl_reserve(p0, {s}.len + 1, sizeof({s})); {s}.ptr[{s}.len++] = {s};{s}", .{ v[0], v[0], v[0], ec, v[0], v[0], v[1], if (x.ret == T.unit) " return 0;" else "" });
        if (eql(u8, f, "pop")) return g.fmt("if ({s}.len == 0) bl_trap(\"pop\"); return {s}.ptr[--{s}.len];", .{ v[0], v[0], v[0] });
        if (eql(u8, f, "get")) return if (own.len == 0) g.fmt("return {s}.ptr[bl_at({s}, {s}.len)];", .{ v[0], v[1], v[0] }) else g.fmt("return {s}(&{s}.ptr[bl_at({s}, {s}.len)]);", .{ own, v[0], v[1], v[0] });
        if (eql(u8, f, "set")) return g.fmt("{s}.ptr[bl_at({s}, {s}.len)] = {s}; return 0;", .{ v[0], v[1], v[0], v[2] });
        if (eql(u8, f, "swap")) return g.fmt("{s} t = {s}.ptr[bl_at({s}, {s}.len)]; {s}.ptr[{s}] = {s}.ptr[bl_at({s}, {s}.len)]; {s}.ptr[{s}] = t; return 0;", .{ ec, v[0], v[1], v[0], v[0], v[1], v[0], v[2], v[0], v[0], v[2] });
        if (eql(u8, f, "truncate")) return g.fmt("bl_truncate(p0, {s}); return 0;", .{v[1]});
        if (eql(u8, f, "grow_u8")) return g.fmt("(void){s}; bl_reserve(p0, {s}, sizeof({s})); {s}.len = {s}; return 0;", .{ v[1], v[2], ec, v[0], v[2] });
        if (eql(u8, f, "drop_from")) return "return 0;";
        if (eql(u8, f, "slice") or eql(u8, f, "slice_mut")) return g.fmt("bl_range({s}, {s}, {s}.len); return ({s}){{ {s}.ptr + {s}, {s} - {s} }};", .{ v[1], v[2], v[0], r, v[0], v[1], v[2], v[1] });
        if (eql(u8, f, "filled")) return g.fmt("{s} r = {{ bl_alloc({s} * sizeof({s})), {s}, {s} }}; for (uint64_t i = 0; i < {s}; i++) r.ptr[i] = {s}; return r;", .{ r, v[0], ec, v[0], v[0], v[0], if (own.len == 0) v[1] else try g.fmt("{s}(&{s})", .{ own, v[1] }) });
        if (eql(u8, f, "copy_bytes") and n == 5) return g.fmt("if ({s} == 0) return 0; bl_range({s}, bl_add_u64({s}, {s}), {s}.cap); bl_range({s}, bl_add_u64({s}, {s}), {s}.len); memmove({s}.ptr + {s}, {s}.ptr + {s}, {s} * sizeof({s})); if (p0->len < p1 + p4) p0->len = p1 + p4; return 0;", .{ v[4], v[1], v[1], v[4], v[0], v[3], v[3], v[4], v[2], v[0], v[1], v[2], v[3], v[4], ec });
        if (eql(u8, f, "copy_bytes")) return g.fmt("if ({s} == 0) return 0; bl_range({s}, bl_add_u64({s}, {s}), {s}.cap); bl_range({s}, bl_add_u64({s}, {s}), {s}.len); memmove({s}.ptr + {s}, {s}.ptr + {s}, {s} * sizeof({s})); if (p0->len < p1 + p3) p0->len = p1 + p3; return 0;", .{ v[3], v[1], v[1], v[3], v[0], v[2], v[2], v[3], v[0], v[0], v[1], v[0], v[2], v[3], ec });
        if (eql(u8, f, "into_str_unchecked")) return g.fmt("return (bl_str){{ {s}.ptr, {s}, {s}.cap }};", .{ v[0], v[1], v[0] });
    }
    if (eql(u8, name, "buf_new")) return g.fmt("return ({s}){{ 0, 0, 0 }};", .{r});

    // text and slices
    if (has(name, .{ "str_len", "slice_len" })) return g.fmt("return {s}.len;", .{v[0]});
    if (eql(u8, name, "str_byte")) return g.fmt("return {s}.ptr[bl_at({s}, {s}.len)];", .{ v[0], v[1], v[0] });
    if (eql(u8, name, "str_push")) return g.fmt("bl_str_push(p0, {s}); return 0;", .{v[1]});
    if (eql(u8, name, "str_concat")) return g.fmt("bl_str r = bl_str_clone({s}); bl_str_push(&r, {s}); return r;", .{ v[0], v[1] });
    if (eql(u8, name, "str_from_char")) return g.fmt("return bl_from_char({s});", .{v[0]});
    if (eql(u8, name, "str_from_utf8_unchecked")) return g.fmt("return bl_str_clone((bl_str){{ {s}.ptr, {s}.len, 0 }});", .{ v[0], v[0] });
    if (eql(u8, name, "slice_swap")) return g.fmt("{s} t = {s}.ptr[bl_at({s}, {s}.len)]; {s}.ptr[{s}] = {s}.ptr[bl_at({s}, {s}.len)]; {s}.ptr[{s}] = t; return 0;", .{ try g.ct(s.types.get(p0).slice), v[0], v[1], v[0], v[0], v[1], v[0], v[2], v[0], v[0], v[2] });
    if (eql(u8, name, "region_slice_new")) {
        const e = rk.slice;
        return g.fmt("{s} r = {{ bl_alloc({s} * sizeof({s})), {s} }}; for (uint64_t i = 0; i < {s}; i++) r.ptr[i] = {s}; return r;", .{ r, v[0], try g.ct(e), v[0], v[0], v[1] });
    }
    if (starts(u8, name, "load_u") and n == 2) return g.fmt("bl_range({s}, bl_add_u64({s}, sizeof({s})), {s}.len); {s} r; memcpy(&r, (uint8_t *){s}.ptr + {s}, sizeof r); return r;", .{ v[1], v[1], r, v[0], r, v[0], v[1] });
    if (starts(u8, name, "store_u") and n == 3) return g.fmt("bl_range({s}, bl_add_u64({s}, sizeof({s})), {s}.len); memcpy((uint8_t *){s}.ptr + {s}, &{s}, sizeof({s})); return 0;", .{ v[1], v[1], pt[2], v[0], v[0], v[1], v[2], pt[2] });
    if (starts(u8, name, "volatile_zero")) return g.fmt("memset({s}.ptr, 0, {s}.len * sizeof *{s}.ptr); __asm__ volatile(\"\" ::: \"memory\"); return 0;", .{ v[0], v[0], v[0] });

    // atomics: a cell comes by address, `_at` takes the address as a number
    if (starts(u8, name, "atomic_")) {
        const at = std.mem.endsWith(u8, name, "_at");
        const f = if (at) name[7 .. name.len - 3] else name[7..];
        if (eql(u8, f, "fence")) return "__atomic_thread_fence(5); return 0;";
        if (eql(u8, f, "addr")) return g.fmt("return (uint64_t)&{s};", .{v[0]});
        if (eql(u8, f, "into_inner")) return g.fmt("return *({s} *)&{s};", .{ r, v[0] });
        const base = if (at) "p0" else try g.fmt("&{s}", .{v[0]});
        const et: Ty = if (eql(u8, f, "store") or eql(u8, f, "compare_exchange")) x.params[1].ty else x.ret;
        const k = s.types.get(et);
        const ec = if (k == .bool) "uint8_t" else if (k == .int) try g.ct(et) else if (k == .float) (if (et == T.f64_) "uint64_t" else "uint32_t") else blk: {
            // a small enum or struct: its bits
            const nm = try s.nominal(et);
            if (nm.variants.len > 0) break :blk "uint32_t";
            break :blk "uint64_t";
        };
        const flat = k == .bool or k == .int;
        const to = struct {
            fn go(gg: *body.Gen, fl: bool, e: []const u8, c: []const u8) S.Fault![]const u8 {
                return if (fl) gg.fmt("({s}){s}", .{ e, c }) else gg.fmt("*({s} *)&{s}", .{ e, c });
            }
        }.go;
        if (eql(u8, f, "store")) return g.fmt("__atomic_store_n(({s} *){s}, {s}, 5); return 0;", .{ ec, base, try to(g, flat, ec, v[1]) });
        if (eql(u8, f, "compare_exchange")) return g.fmt("{s} r; {s} e = {s}; r.f_1 = __atomic_compare_exchange_n(({s} *){s}, &e, {s}, 0, 5, 5); memcpy(&r.f_0, &e, sizeof r.f_0); return r;", .{ r, ec, try to(g, flat, ec, v[1]), ec, base, try to(g, flat, ec, v[2]) });
        const op = if (eql(u8, f, "load")) "load_n" else if (eql(u8, f, "swap")) "exchange_n" else f;
        if (eql(u8, f, "load")) return g.fmt("{s} e = __atomic_load_n(({s} *){s}, 5); return *({s} *)&e;", .{ ec, ec, base, r });
        return g.fmt("{s} e = __atomic_{s}(({s} *){s}, {s}, 5); return *({s} *)&e;", .{ ec, op, ec, base, try to(g, flat, ec, v[1]), r });
    }
    if (eql(u8, name, "cell_load_at")) return if (rk == .view) g.fmt("return ({s}){s};", .{ r, v[0] }) else g.fmt("return *({s} *){s};", .{ r, v[0] });
    if (eql(u8, name, "cell_store_at")) return g.fmt("*({s} *){s} = {s}; return 0;", .{ pt[1], v[0], v[1] });
    if (eql(u8, name, "park_u32")) return g.fmt("bl_futex({s}, FUTEX_WAIT_PRIVATE, {s}); return 0;", .{ v[0], v[1] });
    if (eql(u8, name, "wake_one_u32")) return g.fmt("bl_futex({s}, FUTEX_WAKE_PRIVATE, 1); return 0;", .{v[0]});
    if (eql(u8, name, "wake_all_u32")) return g.fmt("bl_futex({s}, FUTEX_WAKE_PRIVATE, 0x7fffffff); return 0;", .{v[0]});

    // raw memory
    if (starts(u8, name, "rt_")) {
        const f = name[3..];
        if (eql(u8, f, "alloc")) return g.fmt("return (uint64_t)bl_alloc({s});", .{v[0]});
        if (eql(u8, f, "free")) return "return 0;";
        if (starts(u8, f, "load_") and n == 2) return g.fmt("{s} r; memcpy(&r, (void *)({s} + {s}), sizeof r); return r;", .{ r, v[0], v[1] });
        if (starts(u8, f, "store_") and n == 3) return g.fmt("memcpy((void *)({s} + {s}), &{s}, sizeof({s})); return 0;", .{ v[0], v[1], v[2], pt[2] });
        if (has(f, .{ "memcpy", "memmove" })) return g.fmt("memmove((void *)({s} + {s}), (void *)({s} + {s}), {s}); return 0;", .{ v[0], v[1], v[2], v[3], v[4] });
        if (eql(u8, f, "memcmp")) return g.fmt("return memcmp((void *){s}, (void *){s}, {s});", .{ v[0], v[1], v[2] });
        if (starts(u8, f, "atomic_load")) return g.fmt("return __atomic_load_n(({s} *)({s} + {s}), 5);", .{ r, v[0], v[1] });
        if (starts(u8, f, "atomic_store")) return g.fmt("__atomic_store_n(({s} *)({s} + {s}), {s}, 5); return 0;", .{ pt[2], v[0], v[1], v[2] });
        if (starts(u8, f, "atomic_add")) return g.fmt("return __atomic_fetch_add(({s} *)({s} + {s}), {s}, 5);", .{ pt[2], v[0], v[1], v[2] });
        if (eql(u8, f, "state_get")) return g.fmt("extern char **environ; return {s} == 16 ? (uint64_t)environ : bl_state[{s}];", .{ v[0], v[0] });
        if (eql(u8, f, "state_set")) return g.fmt("bl_state[{s}] = {s}; return 0;", .{ v[0], v[1] });
        if (eql(u8, f, "str_from_parts")) return g.fmt("return (bl_str){{ (uint8_t *){s}, {s}, {s} }};", .{ v[0], v[1], v[2] });
        if (eql(u8, f, "str_parts")) return g.fmt("return ({s}){{ (uint64_t){s}.ptr, {s}.len, {s}.cap }};", .{ r, v[0], v[0], v[0] });
        if (eql(u8, f, "buf_from_parts")) return g.fmt("return ({s}){{ (void *){s}, {s}, {s} }};", .{ r, v[0], v[1], v[2] });
        if (eql(u8, f, "slice_from_parts")) return g.fmt("return ({s}){{ (void *){s}, {s} }};", .{ r, v[n - 2], v[n - 1] });
        if (eql(u8, f, "slice_ptr")) return g.fmt("return (uint64_t){s}.ptr;", .{v[0]});
        if (eql(u8, f, "slice_mut_at")) return g.fmt("return *({s} *){s};", .{ r, v[0] });
        if (eql(u8, f, "trap")) return g.fmt("fprintf(stderr, \"trap kind %u\\n\", (unsigned){s}); bl_trap(\"rt_trap\");", .{v[0]});
        if (has(f, .{ "root_addr", "tls_addr" }) and x.env.binds.len > 0) {
            const t = x.env.binds[0].ty.?;
            return g.fmt("static {s}{s} cell; {s}return (uint64_t)&cell;", .{ if (f[0] == 't') "_Thread_local " else "", try g.ct(t), if (f[0] == 'r' and eql(u8, s.tyName(t), "std.rt.RtRoot")) "bl_root = (uint8_t *)&cell; " else "" });
        }
    }
    if (eql(u8, name, "size_of")) return g.fmt("return sizeof({s});", .{try g.ct(x.env.binds[0].ty.?)});
    if (eql(u8, name, "align_of")) return g.fmt("return _Alignof({s});", .{try g.ct(x.env.binds[0].ty.?)});
    if (has(name, .{ "type_id_lo", "type_id_hi", "state_abi_lo", "state_abi_hi" })) {
        const h = std.hash.Wyhash.hash(if (std.mem.endsWith(u8, name, "hi")) 1 else 0, s.tyName(x.env.binds[0].ty.?));
        return g.fmt("return {d}ULL;", .{h});
    }

    // the machine
    if (has(name, .{ "monotonic_ns", "now_ns" })) return "return bl_clock(CLOCK_MONOTONIC);";
    if (eql(u8, name, "wall_ns")) return g.fmt("uint64_t t = bl_clock(CLOCK_REALTIME); {s} r; memcpy(&r, &t, sizeof t); return r;", .{r});
    if (eql(u8, name, "current_tid")) return "return (uint64_t)syscall(SYS_gettid);";
    if (eql(u8, name, "heap_allocs")) return "return bl_heap_count;";
    if (eql(u8, name, "heap_bytes")) return "return bl_heap_total;";
    if (has(name, .{ "steps", "buffer_copies", "site_here", "target_os" })) return "return 0;";
    if (eql(u8, name, "target_linux")) return "return true;";
    if (has(name, .{ "target_macos", "target_windows", "target_wasm" })) return "return false;";
    if (eql(u8, name, "target_os_enum")) return g.fmt("{s} r; r.tag = 0; return r;", .{r});
    if (eql(u8, name, "test_check")) return g.fmt("if (!{s}) bl_trap(\"check\"); return 0;", .{v[1]});
    if (eql(u8, name, "crc32_ieee_update")) return g.fmt("return ~bl_crc32(~{s}, {s}.ptr, {s}.len);", .{ v[0], v[1], v[1] });
    if (eql(u8, name, "crypto_sha256_blocks")) return g.fmt("bl_sha256({s}.ptr, {s}.ptr, {s}.len); return 0;", .{ v[0], v[1], v[1] });
    if (starts(u8, name, "try_crypto_")) return "return false;";

    if (starts(u8, name, "simd_")) if (try simd(b, name[5..], x, v, pt, r)) |c| return c;
    return s.fail(x.item.file, x.item.lo, "intrinsic {s} is not written yet", .{name});
}

fn simd(b: *Body, f: []const u8, x: *Inst, v: []const []const u8, pt: []const []const u8, r: []const u8) S.Fault!?[]const u8 {
    const g = b.g;
    const s = b.s;
    const n = x.params.len;
    const rk = s.types.get(x.ret);
    if (eql(u8, f, "splat")) return try g.fmt("{s} r; for (int i = 0; i < {d}; i++) r[i] = {s}; return r;", .{ r, rk.simd.width, if (rk.simd.lane == T.bool_) try g.fmt("{s} ? -1 : 0", .{v[0]}) else v[0] });
    const k0 = s.types.get(x.params[0].ty);
    const isb = k0 == .simd and k0.simd.lane == T.bool_;
    if (eql(u8, f, "lane")) return try g.fmt("return {s}[bl_at({s}, {d})]{s};", .{ v[0], v[1], k0.simd.width, if (isb) " != 0" else "" });
    if (eql(u8, f, "from_array")) return try g.fmt("{s} r; for (int i = 0; i < {d}; i++) r[i] = {s}{s}.v[i]; return r;", .{ r, rk.simd.width, if (rk.simd.lane == T.bool_) "-(int8_t)" else "", v[0] });
    if (eql(u8, f, "to_array")) return try g.fmt("{s} r; for (int i = 0; i < {d}; i++) r.v[i] = {s}[i]{s}; return r;", .{ r, k0.simd.width, v[0], if (isb) " != 0" else "" });
    if (std.mem.startsWith(u8, f, "load") and n == 2) return try g.fmt("{s} r; bl_range({s}, bl_add_u64({s}, sizeof r / sizeof *{s}.ptr), {s}.len); memcpy(&r, {s}.ptr + {s}, sizeof r); return r;", .{ r, v[1], v[1], v[0], v[0], v[0], v[1] });
    if (std.mem.startsWith(u8, f, "store") and n == 3) {
        // store(vector, slice, at)
        const w = k0.simd.width;
        return try g.fmt("bl_range({s}, bl_add_u64({s}, sizeof {s} / sizeof *{s}.ptr), {s}.len); memcpy({s}.ptr + {s}, &{s}, sizeof {s}[0] * {d}); return 0;", .{ v[2], v[2], v[0], v[1], v[1], v[1], v[2], v[0], v[0], w });
    }
    if (eql(u8, f, "reduce_add")) return try g.fmt("{s} r = 0; for (int i = 0; i < {d}; i++) r = ({s})(r + {s}[i]); return r;", .{ r, k0.simd.width, r, v[0] });
    if (eql(u8, f, "select")) return try g.fmt("{s} r; for (int i = 0; i < {d}; i++) r[i] = {s}[i] ? {s}[i] : {s}[i]; return r;", .{ r, rk.simd.width, v[0], v[1], v[2] });
    if (eql(u8, f, "movemask")) return try g.fmt("uint64_t r = 0; for (int i = 0; i < {d}; i++) r |= (uint64_t)({s}[i] {s}) << i; return ({s})r;", .{ k0.simd.width, v[0], if (isb) "!= 0" else "< 0", r });
    if (eql(u8, f, "popcount")) return try g.fmt("{s} r; for (int i = 0; i < {d}; i++) r[i] = __builtin_popcountll({s}[i]); return r;", .{ r, rk.simd.width, v[0] });
    if (eql(u8, f, "fma")) return try g.fmt("{s} r; for (int i = 0; i < {d}; i++) r[i] = fma({s}[i], {s}[i], {s}[i]); return r;", .{ r, rk.simd.width, v[0], v[1], v[2] });
    if (std.mem.startsWith(u8, f, "sat_")) {
        const lane = s.tyName(rk.simd.lane);
        const u = s.types.isUnsigned(rk.simd.lane);
        const max = try g.fmt("{s}INT{d}_MAX", .{ if (u) "U" else "", s.types.bits(rk.simd.lane) });
        const min = if (u) "0" else try g.fmt("INT{d}_MIN", .{s.types.bits(rk.simd.lane)});
        const add = f[4] == 'a';
        _ = lane;
        const over = if (add) (if (u) max else try g.fmt("({s}[i] < 0 ? {s} : {s})", .{ v[1], min, max })) else if (u) "0" else try g.fmt("({s}[i] < 0 ? {s} : {s})", .{ v[1], max, min });
        return try g.fmt("{s} r; for (int i = 0; i < {d}; i++) {{ {s} q; r[i] = __builtin_{s}_overflow({s}[i], {s}[i], &q) ? {s} : q; }} return r;", .{ r, rk.simd.width, try g.ct(rk.simd.lane), if (add) "add" else "sub", v[0], v[1], over });
    }
    if (std.mem.startsWith(u8, f, "widen_") and n == 1) return try g.fmt("{s} r; for (int i = 0; i < {d}; i++) r[i] = {s}[i]; return r;", .{ r, rk.simd.width, v[0] });
    if (eql(u8, f, "madd")) return try g.fmt("{s} r; for (int i = 0; i < {d}; i++) r[i] = ({s})({s}[2 * i] * {s}[2 * i]) + ({s})({s}[2 * i + 1] * {s}[2 * i + 1]); return r;", .{ r, rk.simd.width, try g.ct(rk.simd.lane), v[0], v[1], try g.ct(rk.simd.lane), v[0], v[1] });
    if (eql(u8, f, "alignr")) return try g.fmt("{s} r; if ({s} > 16) bl_trap(\"bounds_check\"); for (int i = 0; i < 16; i++) r[i] = {s} + i < 16 ? {s}[{s} + i] : {s}[{s} + i - 16]; return r;", .{ r, v[2], v[2], v[0], v[2], v[1], v[2] });
    if (eql(u8, f, "sdot")) return try g.fmt("{s} r = {s}; for (int i = 0; i < 16; i++) r[i / 4] = (int32_t)((uint32_t)r[i / 4] + (uint32_t)((int32_t){s}[i] * (int32_t){s}[i])); return r;", .{ r, v[0], v[1], v[2] });
    if (eql(u8, f, "swizzle")) return try g.fmt("{s} r; for (int i = 0; i < {d}; i++) r[i] = {s}[i] & 0x80 ? 0 : {s}[({s}[i] & 15) + (i & ~15)]; return r;", .{ r, rk.simd.width, v[1], v[0], v[1] });
    _ = pt;
    return null;
}
