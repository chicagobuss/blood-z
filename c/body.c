// Checks function bodies with concrete types and writes them as C, one pass; src/body.zig.
//
// Every C function declares its variables at the top, so a value computed in an inner block can be named
// anywhere after it. Nothing is freed. Numbers from next() and new types end up in the output, so where two
// arguments of a call would both make one, the first gets a variable of its own: C does not say which comes first.
#include "stage0.h"

/// The result of an expression: C text and what it is. No text (`c.p` null) means there is none.
typedef struct {
    Ty ty;
    Str c;
    bool place; // names storage, so `&` works and later writes would show
    bool fell; // came from a call that can fail
    Inst *inst; // a function named as a value
    bool konst; // part of a constant: taking the value means copying it
} Op;
#define V(t, s) ((Op){ .ty = (t), .c = (s) })
#define AT(t, s) ((Op){ .ty = (t), .c = (s), .place = true })
#define NO_VALUE ((Op){ 0 })
#define NOTHING V(T_unit, S("0"))
#define GONE V(T_never, S("0"))

typedef struct { Str name; Ty ty; Str c; Decl *service; } Local; // with `service`: evidence for it instead of a value
typedef LIST(Local) Locals;
typedef struct { Expr *action; bool on_fail; size_t locals; Env env; Locals extra; } Defer;
typedef struct { LIST(Defer) defers; } Scope;
typedef LIST(Scope) Scopes;
/// Collects the value of an `if`, `match`, loop: its type is the first real one stored.
typedef struct { Ty ty; Str v; bool declared, stored; } Res;
typedef struct { u32 brk, cont; size_t scopes; Res *res; Locals state; bool used_brk; } Loop;
typedef LIST(Loop *) Loops;
typedef struct { u32 label; size_t scopes; Tys row; bool open, used, direct; } Handler;
typedef LIST(Handler *) Handlers;
typedef struct { Tys row; bool open; } RowInfo;

typedef struct { Access access; Expr *e; Op op; } Given; // an argument: not evaluated yet, or already
typedef LIST(Given) Givens;
#define GIVEN(...) ((Givens){ (Given[]){ __VA_ARGS__ }, sizeof((Given[]){ __VA_ARGS__ }) / sizeof(Given), 0 })
#define NO_ARGS ((Givens){ 0 })
#define NO_LABELS ((Fields){ 0 })
#define NO_BINDS ((Binds){ 0 })
#define NO_TYS ((Tys){ 0 })

typedef enum {
    V_op,
    V_func, // a function definition, maybe with its owner's type arguments
    V_trait_op, V_service_op, V_variant, V_type,
    V_ty, // a type parameter or built-in type name standing before a dot
} ValKind;
typedef struct { ValKind kind; Op op; Decl *decl; Tys targs; Item *item; Ty ty; size_t index; } Val;
#define VAL_AS(k, t, ...) ((Val){ .kind = (k), .ty = (t), __VA_ARGS__ })
#define VAL(k, ...) VAL_AS(k, NONE, __VA_ARGS__)
#define VAL_OP(o) ((Val){ .kind = V_op, .op = (o) })
#define VAL_TY(t) ((Val){ .kind = V_ty, .ty = (t) })

typedef struct Body Body;
struct Body {
    Env env;
    Str title;
    Ty ret; // or NONE
    bool fallible;
    Inst *inst;
    Buf out, decls;
    Locals locals;
    Scopes scopes;
    Loops loops;
    Handlers handlers;
    bool wrap;
    Body *parent; // closures: the function around this one
    Strs captures; // and what this one uses of it
    Tys row;
    bool open_row;
    Res *ret_res;
    bool mut_pat;
    RowInfo *last_row;
    Map closure_rows; // C text -> RowInfo *
};
#define O(...) add(&b->out, __VA_ARGS__)
#define ERR(at, ...) fail(b->env.from.file, at, __VA_ARGS__)
#define LAST(l) ((l).v[(l).n - 1])
#define TAG(t) (kind_of(t)->kind)

Buf protos, code, hot;
Cuts cuts, hot_cuts;
bool all_std;
__typeof__(faults) faults;
size_t bodies;
static Map exports, insts, layers, consts, const_ty, clones, externs, thunks;
static LIST(Inst *) work;
static LIST(Layer *) layer_defs;

static u32 next(void) { static u32 n; return ++n; }
static Str dup(Str s) { return fmt("{s}", s); }
static Str *kept(Str s) { Str *p = new(Str); *p = s; return p; }
static size_t line_of(Str src, u32 at) { return count(cut(src, 0, at < src.n ? at : src.n), '\n') + 1; }
static Str after_dot(Str p) { return from(p, (size_t)(rfind(p, '.') + 1)); }
static bool has_decl(Decls l, Decl *d) { EACH(Decl *, x, l) if (*x == d) return true; return false; }
static Decl *nominal_decl(Ty t) { Kind *k = kind_of(t); return k->kind == K_nominal ? k->nominal.decl : 0; }

static Op expr(Body *b, Expr *e, Ty want);
static Op coerce(Body *b, Op op, Ty want, u32 at);
static Op as_slice(Body *b, Op op0);
static Str evidence(Body *b, Decl *sv, u32 at);
static Str build_layer(Body *b, Decl *d, PassedArgs args, u32 at);
static Str vtable(Layer *l);
static void emit_foreign(Body *b, Inst *x, Str sym0);
static Str cstr_of(Str x);
static Str slot(Ty t, Str c, size_t i, FieldInfo *f);
static Str fresh(Body *b, Ty t, Str c, size_t i, FieldInfo *f);
static Str cloned(Body *b, Op op);
static Op home(Body *b, Op op);
static void raise_(Body *b, Str code, Tys row, bool open);
static Str pattern(Body *b, Pat *pat, Op v0, bool own);
static Op emit_call(Body *b, Inst *x, Givens args, u32 at);
static Inst *trait_inst(Body *b, Decl *trait, Binds targs, Str name, Ty self, Binds op_binds, u32 at);
static Op trait_call(Body *b, Decl *trait, const char *name, Ty self, Op *ops, size_t n, u32 at);
static Op make_variant(Body *b, Ty t, size_t i, const Op *ops, size_t n, u32 at);
static size_t index_of(Nominal *n, const char *name);
static size_t variant_of(Body *b, Ty t0, Str name, u32 at);
static Val head(Body *b, Expr *e, Ty want);
static Op value_of(Body *b, Val v, Expr *e, Ty want);
static Op closure(Body *b, Closure *x, Sig *sig, u32 at, bool infer_ret);
static Op call_decl(Body *b, Decl *d, Tys targs, Givens args0, Fields labels, Ty want, u32 at);

// ---- C spellings ----

Str ct(Ty t) {
    static const char *const nums[] = { "uint8_t", "uint16_t", "uint32_t", "uint64_t", "int8_t", "int16_t", "int32_t", "int64_t", "_Float16", "float", "double" };
    Kind *k = kind_of(t);
    switch (k->kind) {
        case K_unit: case K_never: return S("bl_unit");
        case K_bool: return S("bool");
        case K_int: case K_float: return cstr(nums[t - T_u8]);
        case K_str: return S("bl_str");
        case K_lit_int: return S("uint64_t");
        case K_lit_float: return S("double");
        case K_closure: return S("bl_clo");
        case K_func: return S("bl_fn");
        case K_row: return S("bl_err");
        case K_view: return fmt("{s} *", ct(k->elem));
        default: return fmt("T{d}", t);
    }
}

static Str sane(Str name) {
    char *o = alloc(name.n);
    for (size_t i = 0; i < name.n; i++) o[i] = is_alnum(name.p[i]) ? name.p[i] : '_';
    return (Str){ o, name.n };
}

// ---- instances ----

static PInfos param_infos(const Env *env, Params ps) {
    PInfos out = { 0 };
    EACH(Param, p, ps) push(&out, { p->name, p->access, ty_of(env, p->ty) });
    return out;
}
static void add_row(Tys *row, Ty x) {
    Kind *k = kind_of(x);
    if (k->kind == K_row) { EACH(Ty, y, k->tuple) add_row(row, *y); return; }
    if (x != T_never && !has_ty(*row, x)) push(row, x);
}
static Tys row_of(const Env *env, Strs fails, u32 at) {
    Tys row = { 0 };
    EACH(Str, name, fails) {
        Type t = { .lo = at, .kind = W_path, .path = { *name, { 0 } } };
        add_row(&row, ty_of(env, &t));
    }
    return row;
}

/// Services and layers of other systems are not in the name table. Naming one in a list is fine;
/// calling one still fails.
static bool elsewhere(Str name) { return has(name, "Kqueue") || has(name, "Win") || has(name, "Mach") || has(name, "Darwin"); }
static bool has_ops(Decl *d) { EACH(Item *, m, d->item->service.members) if ((*m)->kind == I_func) return true; return false; }
static void add_need(const Env *env, Str name, u32 at, Decls *out) {
    Hit hit;
    if (!look(env, name, &hit)) {
        if (elsewhere(name)) return;
        fail(env->from.file, at, "unknown service {s}", name);
    }
    Decl *d = hit.decl;
    if (d->item->kind == I_service) {
        if (!d->item->service.foreign && has_ops(d) && !has_decl(*out, d)) push(out, d);
    } else if (d->item->kind == I_bundle || d->item->kind == I_layer) {
        Env e = decl_env(d);
        Types ts = d->item->kind == I_bundle ? d->item->bundle : d->item->layer.services;
        EACH(Type *, t, ts) if ((*t)->kind == W_path) add_need(&e, (*t)->path.name, at, out);
    } else fail(env->from.file, at, "{s} is not a service", name);
}
static bool by_id(const void *x, const void *y, const void *ctx) {
    (void)ctx;
    return (*(Decl *const *)x)->id < (*(Decl *const *)y)->id;
}
/// services a `needs` list asks evidence for; bundles open up, services without ops vanish
static Decls needs_of(const Env *env, Strs names, u32 at) {
    Decls out = { 0 };
    EACH(Str, n, names) add_need(env, *n, at, &out);
    sort(out.v, out.n, sizeof *out.v, by_id, 0);
    return out;
}

static void fill_inst(Inst *x) {
    Fn *f = x->f;
    x->params = param_infos(&x->env, f->params);
    x->ret = f->ret ? ty_of(&x->env, f->ret) : T_unit;
    x->row = row_of(&x->env, f->fails, x->item->lo);
    x->fallible = f->fails.n > 0 || f->forwards;
    if (!x->layer) x->needs = needs_of(&x->env, f->needs, x->item->lo);
}
Inst *instance(Item *item, Env env, Str title, Layer *layer, Decl *service) {
    LIST(u64) key = { 0 };
    push(&key, P(item));
    push(&key, P(layer));
    push(&key, env.self == NONE ? 0 : env.self);
    EACH(Bind, x, env.binds) push(&key, x->ty);
    Str k = { (char *)key.v, key.n * sizeof *key.v };
    bool found;
    void **got = map_put(&insts, k, &found);
    if (found) return *got;
    Inst *x = new(Inst);
    *got = x;
    *x = (Inst){ .item = item, .f = &item->func, .env = env, .title = title, .ret = T_unit, .layer = layer, .service = service };
    x->cname = fmt("{s}_{d}", sane(title), next());
    Guard g;
    guard(&g);
    if (setjmp(g.at)) { map_remove(&insts, k); throw(); }
    fill_inst(x);
    unguard(&g);
    push(&work, x);
    return x;
}

// ---- signatures in C ----

static bool by_address(Access access, Ty t) { return access == MUT || (access == VIEW && by_ptr(t)); }
static Str param_c(Access access, Ty t) { return by_address(access, t) ? fmt("{s} *", ct(t)) : ct(t); }

static Str header(Inst *x) {
    Buf o = { 0 };
    add(&o, "{s} {s}(", x->fallible ? S("uint32_t") : ct(x->ret), x->cname);
    const char *sep = "";
    if (x->layer) { put(&o, "void *st"); sep = ", "; }
    if (x->fallible) { add(&o, "{s}{s} *ret", sep, ct(x->ret)); sep = ", "; }
    for (size_t i = 0; i < x->needs.n; i++, sep = ", ") add(&o, "{s}bl_ev ev{d}", sep, i);
    for (size_t i = 0; i < x->params.n; i++, sep = ", ") add(&o, "{s}{s} p{d}", sep, param_c(x->params.v[i].access, x->params.v[i].ty), i);
    put(&o, *sep ? ")" : "void)");
    return str(&o);
}

// ---- small tools ----

static Str declare(Body *b, Ty t, const char *hint) {
    Str v = fmt("{s}{d}", hint, next());
    add(&b->decls, "{s} {s};\n", ct(t), v);
    return v;
}
static Op tmp(Body *b, Ty t, Str c) {
    Str v = declare(b, t, "t");
    O("{s} = {s};\n", v, c);
    return V(t, v);
}
/// a copy that later writes cannot change
static Op spill(Body *b, Op op) {
    if (!op.place || is_lit(op.ty)) return op;
    Op r = tmp(b, op.ty, op.c);
    r.fell = op.fell;
    return r;
}
static bool balanced(Str x) {
    int d = 0;
    for (size_t i = 0; i < x.n; i++) {
        d += (x.p[i] == '(') - (x.p[i] == ')');
        if (d < 0) return false;
    }
    return d == 0;
}
/// `(*x)`: what is inside
static bool starred(Str c, Str *in) {
    if (!starts(c, "(*") || !ends(c, ")")) return false;
    *in = cut(c, 2, c.n - 1);
    return true;
}
/// C text for the address of `op`
static Str addr(Body *b, Op op) {
    Str in;
    if (!op.place) return fmt("&{s}", tmp(b, op.ty, op.c).c);
    if (starred(op.c, &in) && balanced(in)) return in;
    return fmt("&{s}", op.c);
}
static Op deref(Op op) {
    while (TAG(op.ty) == K_view) op = (Op){ .ty = kind_of(op.ty)->elem, .c = fmt("(*{s})", op.c), .place = true, .fell = op.fell };
    return op;
}

static void push_scope(Body *b) { push(&b->scopes, (Scope){ 0 }); }
/// run the defers of every scope from the innermost down to `to`
static void unwind(Body *b, size_t to, bool failing) {
    for (size_t i = b->scopes.n; i-- > to;) {
        for (size_t k = b->scopes.v[i].defers.n; k-- > 0;) {
            Defer d = b->scopes.v[i].defers.v[k];
            if (d.on_fail && !failing) continue;
            // the action sees the names and scopes it was written under
            Locals locals = b->locals, ls = { 0 };
            Scopes scopes = b->scopes, sc = { 0 };
            Env env = b->env;
            for (size_t j = 0; j < d.locals; j++) push(&ls, locals.v[j]);
            EACH(Local, x, d.extra) push(&ls, *x);
            for (size_t j = 0; j < i; j++) push(&sc, scopes.v[j]);
            push(&sc, (Scope){ 0 });
            b->locals = ls;
            b->scopes = sc;
            b->env = d.env;
            O("{{ void *keep = bl_fail;\n");
            expr(b, d.action, NONE);
            O("bl_fail = keep; }}\n");
            b->locals = locals;
            b->scopes = scopes;
            b->env = env;
        }
    }
}
static void pop_scope(Body *b, bool live) {
    if (live) unwind(b, b->scopes.n - 1, false);
    b->scopes.n--;
}
static bool has_defers(Body *b, size_t lo) {
    for (size_t i = lo; i < b->scopes.n; i++) if (b->scopes.v[i].defers.n > 0) return true;
    return false;
}

// ---- results of branching expressions ----

static Res new_res(Ty want) { return (Res){ .ty = want == T_never ? NONE : want, .v = fmt("r{d}", next()) }; }
static void store(Body *b, Res *r, Op op, u32 at) {
    if (op.ty == T_never) return;
    if (r->ty == NONE || (is_lit(r->ty) && !is_lit(op.ty))) r->ty = op.ty;
    r->stored = true;
    Op x = is_lit(r->ty) ? op : coerce(b, op, r->ty, at);
    if (r->ty == T_unit) return;
    O("{s} = {s};\n", r->v, x.c);
}
static Op finish(Body *b, Res *r) {
    Ty t = r->ty;
    if (t == NONE) return GONE;
    if (!r->stored) {
        if (r->declared) return GONE;
        r->declared = true;
        add(&b->decls, "{s} {s};\n", ct(t), r->v);
        return GONE;
    }
    if (t == T_unit) return NOTHING;
    if (t == T_lit_int) t = T_u64;
    if (t == T_lit_float) t = T_f64;
    if (!r->declared) add(&b->decls, "{s} {s};\n", ct(t), r->v);
    r->declared = true;
    return V(t, r->v);
}
/// what a later branch should be: `want`, or what an earlier one was
static Ty want_or(Ty want, Ty got) { return want != NONE ? want : got != NONE && !is_lit(got) ? got : NONE; }

// ---- names ----

static void add_local(Body *b, Str name, Ty t, Str c) { push(&b->locals, { name, t, c, 0 }); }
static void add_evidence(Body *b, Decl *sv, Str c) { push(&b->locals, { S(""), 0, c, sv }); }

static bool find_local(Body *b, Str name, Decl *service, Local *out) {
    for (size_t i = b->locals.n; i-- > 0;) {
        Local *l = &b->locals.v[i];
        if (service ? l->service == service : !l->service && eq(l->name, name)) { *out = *l; return true; }
    }
    if (!b->parent || !find_local(b->parent, name, service, out)) return false;
    size_t k = 0;
    while (k < b->captures.n && !eq(b->captures.v[k], out->c)) k++;
    if (k == b->captures.n) push(&b->captures, out->c);
    out->c = fmt("(*({s}*)env[{d}])", out->service ? S("bl_ev") : ct(out->ty), k);
    return true;
}
static bool is_local(Body *b, Str name) { Local l; return find_local(b, name, 0, &l); }

static Str evidence(Body *b, Decl *sv, u32 at) {
    Local l;
    if (find_local(b, S(""), sv, &l)) return l.c;
    // nothing provided it: the service's own default
    Type *t = sv->item->service.default_layer;
    Hit hit, sh;
    if (t && t->kind == W_path) {
        Env env = decl_env(sv);
        if (look(&env, t->path.name, &hit) && hit.decl->item->kind == I_layer) return build_layer(b, hit.decl, (PassedArgs){ 0 }, at);
    }
    Decl *host = decl_named(S("std.sys.Host"));
    if (host && host->item->kind == I_bundle) EACH(Type *, x, host->item->bundle) {
        Env env = decl_env(host);
        if (!look(&env, (*x)->path.name, &hit) || hit.decl->item->kind != I_layer) continue;
        EACH(Type *, st, hit.decl->item->layer.services) {
            Env le = decl_env(hit.decl);
            if (look(&le, (*st)->path.name, &sh) && sh.decl == sv) return build_layer(b, hit.decl, (PassedArgs){ 0 }, at);
        }
    }
    // stage 0's `assert` stops the program by itself
    if (eq(sv->full, "std.test.Asserts")) return S("((bl_ev){ 0, 0 })");
    ERR(at, "nothing provides {s}", sv->full);
}

// ---- function bodies ----

/// a value taken out of a constant is a copy with its own memory
static Op take_out(Body *b, Op op) {
    if (!op.konst || !op.place || TAG(op.ty) == K_view || is_plain(op.ty)) return op;
    return V(op.ty, cloned(b, op));
}
static void give_back(Body *b, Op v) {
    if (b->fallible) O("*ret = {s}; return 0;\n", v.c); else O("return {s};\n", v.c);
}
/// finish the function with `op`
static void leave(Body *b, Op op, u32 at) {
    if (op.ty == T_never) {
        b->scopes.n--;
        O("__builtin_unreachable();\n");
        return;
    }
    Op v = coerce(b, TAG(b->ret) == K_view ? op : take_out(b, op), b->ret, at);
    if (has_defers(b, 0)) {
        v = spill(b, v);
        unwind(b, 0, false);
    }
    b->scopes.n--;
    give_back(b, v);
}

static void emit_fn(Body *b, Inst *x) {
    Fn *f = x->f;
    Attr *how = attr_of(x->item, "overflow");
    if (how) b->wrap = how->args.n > 0 && how->args.v[0].value->kind == E_path && eq(how->args.v[0].value->str, "wrap");
    for (size_t i = 0; i < x->params.n; i++) {
        PInfo *p = &x->params.v[i];
        add_local(b, p->name, p->ty, by_address(p->access, p->ty) ? fmt("(*p{d})", i) : fmt("p{d}", i));
    }
    for (size_t i = 0; i < x->needs.n; i++) add_evidence(b, x->needs.v[i], fmt("ev{d}", i));
    if (x->layer) {
        Layer *l = x->layer;
        O("struct {s} *me = st; (void)me;\n", l->cname);
        for (size_t i = 0; i < l->needs.n; i++) add_evidence(b, l->needs.v[i], fmt("me->ev{d}", i));
        if (x->service && x->item->ns.n > 0 && !has_decl(l->needs, x->service)) {
            // a default op body calls the other ops of the layer it runs in
            add(&b->decls, "bl_ev self_ev;\n");
            O("self_ev.st = st; self_ev.vt = {s};\n", vtable(l));
            add_evidence(b, x->service, S("self_ev"));
        }
        // parameters of the op hide the layer's state
        Locals ls = { 0 };
        EACH(PInfo, p, l->params) push(&ls, { p->name, p->ty, fmt("me->f_{s}", p->name), 0 });
        EACH(PInfo, p, l->lets) push(&ls, { p->name, p->ty, fmt("me->f_{s}", p->name), 0 });
        EACH(Local, y, b->locals) push(&ls, *y);
        b->locals = ls;
    }
    if (f->intrinsic.p) { O("{s}\n", intrinsic(f->intrinsic, x)); return; }
    if (f->symbol.p) { emit_foreign(b, x, f->symbol); return; }
    const char *text = runtime_body(x->title);
    if (text) { O("{s}\n", replace(cstr(text), S("$R"), ct(x->ret))); return; }
    if (!f->body) ERR(x->item->lo, "{s} has no body", x->title);
    push_scope(b);
    Op op = expr(b, f->body, x->ret);
    leave(b, op, f->body->lo);
}

// ---- driving ----

static Buf *into(Str title) {
    bool apart = (all_std && starts(title, "std.")) || starts(title, "std.hash.") || starts(title, "std.simd.");
    return apart ? &hot : &code;
}
/// keep the error that was just caught
static void note(Str title) {
    File *f = &files.v[err_file < files.n ? err_file : files.n - 1];
    push(&faults, { fmt("{s}:{d}: {s}", f->path, line_of(f->src, err_at), err_msg), title });
}

static bool emitted(Body *b, Inst *x) {
    Guard g;
    guard(&g);
    if (setjmp(g.at)) return false;
    emit_fn(b, x);
    unguard(&g);
    return true;
}
static void emit_inst(Inst *x) {
    Str h = header(x);
    add(&protos, "BL_FN {s};\n", h);
    bodies++;
    Body b = { .env = x->env, .title = x->title, .ret = x->ret, .fallible = x->fallible, .inst = x };
    Buf *to = into(x->title);
    if (!emitted(&b, x)) {
        note(x->title);
        add(to, "/* not compiled: {s} */\nBL_FN {s} {{ bl_missing(\"{s}\"); }}\n", x->title, h, x->title);
        return;
    }
    add(to, "/* {s} */\nBL_FN {s} {{\n{s}{s}}}\n", x->title, h, str(&b.decls), str(&b.out));
    push(to == &code ? &cuts : &hot_cuts, to->n);
}
void gen_run(void) { for (size_t i = 0; i < work.n; i++) emit_inst(work.v[i]); }

/// `main`: default layers for what the entry needs, on a stack deep enough for a compiler
void gen_entry(Inst *x) {
    Body b = { .env = x->env, .title = S("entry"), .ret = T_unit };
    push_scope(&b);
    Op r = emit_call(&b, x, NO_ARGS, 0);
    Str exit_ = is_int(r.ty) ? fmt("bl_exit = {s};\n", r.c) : S("");
    pop_scope(&b, r.ty != T_never);
    add(&code, "static int bl_exit;\nstatic void *bl_start(void *_) {{\n(void)_; bl_gc_start(); bl_catch();\n{s}{s}{s}return 0;\n}}\n"
        "int main(int argc, char **argv) {{\nbl_argc = argc; bl_argv = argv; bl_state[9] = (uint64_t)argc; bl_state[10] = (uint64_t)argv;\n"
        "pthread_attr_t at; pthread_t th;\npthread_attr_init(&at); pthread_attr_setstacksize(&at, (size_t)4 << 30);\n"
        "if (pthread_create(&th, &at, bl_start, 0)) bl_trap(\"thread\");\nbl_watch(th);\npthread_join(th, 0);\nfflush(stdout);\nreturn bl_exit;\n}}\n",
        str(&b.decls), str(&b.out), exit_);
}

/// a program that runs every test in a process of its own and counts
void gen_tests(Items items) {
    Buf rows = { 0 };
    size_t n = 0;
    EACH(Item *, x, items) {
        Item *it = *x;
        if (it->kind != I_test || it->test.params.n > 0) continue;
        Item *f = new(Item);
        *f = *it;
        f->kind = I_func;
        f->func = (Fn){ .body = it->test.body, .variadic_from = NONE };
        f->name = fmt("test{d}", n);
        File *src = &files.v[it->file];
        Inst *i = instance(f, ENV(.from = { it->ns, it->ns, it->file }), fmt("{s}.test{d}", it->ns, n), 0, 0);
        add(&rows, "{{ (void (*)(void)){s}, \"{s}:{d}\" }},\n", i->cname, src->path, line_of(src->src, it->lo));
        n++;
    }
    add(&code, "static struct {{ void (*f)(void); const char *name; }} bl_tests[] = {{\n{s}}};\n#include \"../src/tests.h\"\n", str(&rows));
}

Str layer_structs(void) {
    Buf o = { 0 };
    EACH(Layer *, x, layer_defs) {
        Layer *l = *x;
        add(&o, "struct {s} {{", l->cname);
        for (size_t i = 0; i < l->needs.n; i++) add(&o, " bl_ev ev{d};", i);
        EACH(PInfo, p, l->params) add(&o, " {s} f_{s};", ct(p->ty), p->name);
        EACH(PInfo, p, l->lets) add(&o, " {s} f_{s};", ct(p->ty), p->name);
        put(&o, " char _; };\n");
    }
    return str(&o);
}

// ---- constants ----

/// a table of plain numbers can be C data
static Str const_table(Expr *e, Ty t) {
    Kind *k = kind_of(t);
    if (k->kind != K_array || e->kind != E_list || !is_int(k->array.elem)) return NIL;
    Buf out = { 0 };
    put(&out, "{{");
    for (size_t i = 0; i < e->list.n; i++) {
        Expr *x = e->list.v[i];
        if (x->kind != E_int && x->kind != E_char) return NIL;
        if (i > 0) put(&out, ", ");
        add(&out, "({s}){s}{d}ULL", ct(k->array.elem), x->kind == E_int && x->int_.neg ? "-" : "", x->kind == E_char ? (u64)x->char_ : x->int_.value);
    }
    put(&out, "}}");
    return str(&out);
}
static bool const_body(Body *b, Expr *v, Ty t) {
    Guard g;
    guard(&g);
    if (setjmp(g.at)) return false;
    O("v = {s};\n", coerce(b, expr(b, v, t), t, v->lo).c);
    unguard(&g);
    return true;
}
static Op constant(Decl *d) {
    Env env = decl_env(d);
    void **known = map_at(&const_ty, KEY(P(d)));
    Ty t = known ? (Ty)(uintptr_t)*known : ty_of(&env, d->item->const_.ty);
    if (!known) map_set(&const_ty, KEY(P(d)), (void *)(uintptr_t)t);
    if (!map_at(&consts, KEY(P(d)))) {
        Str name = fmt("k_{s}_{d}", sane(d->full), next()), c = ct(t);
        Expr *v = d->item->const_.value;
        if (v->kind == E_int && is_int(t)) {
            add(&protos, "static {s} {s} = ({s}){s}{d}ULL;\n", c, name, c, v->int_.neg ? "-" : "", v->int_.value);
            map_set(&consts, KEY(P(d)), kept(name));
            return AT(t, name);
        }
        add(&protos, "BL_FN {s} *{s}(void);\n", c, name);
        Body b = { .env = env, .title = d->full, .ret = t };
        map_set(&consts, KEY(P(d)), kept(fmt("(*{s}())", name)));
        push_scope(&b);
        Str table = const_table(v, t);
        if (table.p) add(&code, "static {s} {s}_v = {s};\nBL_FN {s} *{s}(void) {{ return &{s}_v; }}\n", c, name, table, c, name, name);
        else if (const_body(&b, v, t))
            add(&code, "/* const {s} */\nBL_FN {s} *{s}(void) {{\nstatic {s} v; static bool ready;\nif (ready) return &v;\n{s}{s}ready = true;\nreturn &v;\n}}\n", d->full, c, name, c, str(&b.decls), str(&b.out));
        else {
            note(d->full);
            add(&code, "BL_FN {s} *{s}(void) {{ bl_missing(\"{s}\"); }}\n", c, name, d->full);
        }
    }
    return (Op){ .ty = t, .c = *(Str *)map_get(&consts, KEY(P(d))), .place = true, .konst = true };
}

// ---- copies ----

Str clone_fn(Ty t) {
    bool found;
    map_put(&clones, KEY(t), &found);
    if (found) return fmt("clone_{d}", t);
    Str c = ct(t);
    add(&protos, "BL_FN {s} clone_{d}({s} *x);\n", c, t, c);
    Buf o = { 0 };
    add(&o, "BL_FN {s} clone_{d}({s} *x) {{\n{s} r = *x;\n", c, t, c, c);
    Kind *k = kind_of(t);
    if (k->kind == K_str) put(&o, "return bl_str_clone(*x);\n");
    if (k->kind == K_buf) {
        Str ec = ct(k->elem);
        add(&o, "r.ptr = bl_alloc(x->len * sizeof({s})); r.cap = x->len;\n", ec);
        if (is_plain(k->elem)) add(&o, "if (x->len) memcpy(r.ptr, x->ptr, x->len * sizeof({s}));\n", ec);
        else add(&o, "for (uint64_t i = 0; i < x->len; i++) r.ptr[i] = {s}(&x->ptr[i]);\n", clone_fn(k->elem));
    }
    if (k->kind == K_nominal) {
        Nominal *n = nominal(t);
        EACH(FieldInfo, f, n->fields) if (!is_plain(f->ty)) add(&o, "r.f_{s} = {s}(&x->f_{s});\n", f->name, clone_fn(f->ty), f->name);
        if (n->variants.n > 0) {
            put(&o, "switch (x->tag) {\n");
            for (size_t i = 0; i < n->variants.n; i++) {
                VariantInfo *v = &n->variants.v[i];
                if (v->fields.n == 0) continue;
                add(&o, "case {d}:\n", i);
                EACH(FieldInfo, f, v->fields) {
                    if (is_plain(f->ty)) continue;
                    if (boxed(t, f->ty)) add(&o, "r.u.v{d}.f_{s} = bl_alloc(sizeof({s})); *r.u.v{d}.f_{s} = {s}(x->u.v{d}.f_{s});\n", i, f->name, ct(f->ty), i, f->name, clone_fn(f->ty), i, f->name);
                    else add(&o, "r.u.v{d}.f_{s} = {s}(&x->u.v{d}.f_{s});\n", i, f->name, clone_fn(f->ty), i, f->name);
                }
                put(&o, "break;\n");
            }
            put(&o, "default: break;\n}\n");
        }
    }
    if (k->kind == K_array && !is_plain(k->array.elem)) add(&o, "for (uint64_t i = 0; i < {d}; i++) r.v[i] = {s}(&x->v[i]);\n", k->array.len, clone_fn(k->array.elem));
    if (k->kind == K_tuple) for (size_t i = 0; i < k->tuple.n; i++) {
        if (!is_plain(k->tuple.v[i])) add(&o, "r.f_{d} = {s}(&x->f_{d});\n", i, clone_fn(k->tuple.v[i]), i);
    }
    put(&o, "return r;\n}\n");
    put(&hot, str(&o));
    return fmt("clone_{d}", t);
}

// ---- type definitions, in dependency order ----

static Nominal *try_nominal(Ty t) {
    Guard g;
    guard(&g);
    if (setjmp(g.at)) return 0;
    Nominal *n = nominal(t);
    unguard(&g);
    return n;
}
static void def_type(Buf *o, Buf *done, Ty t) {
    while (done->n <= t) putch(done, 0);
    if (done->v[t]) return;
    done->v[t] = 1;
    Kind *k = kind_of(t);
    switch (k->kind) {
        case K_slice: add(o, "struct T{d} {{ {s} *ptr; uint64_t len; }}; /* {s} */\n", t, ct(k->elem), ty_name(t)); break;
        case K_buf: add(o, "struct T{d} {{ {s} *ptr; uint64_t len, cap; }}; /* {s} */\n", t, ct(k->elem), ty_name(t)); break;
        case K_array:
            def_type(o, done, k->array.elem);
            add(o, "struct T{d} {{ {s} v[{d}]; }}; /* {s} */\n", t, ct(k->array.elem), k->array.len ? k->array.len : (u64)1, ty_name(t));
            break;
        case K_tuple:
            EACH(Ty, x, k->tuple) def_type(o, done, *x);
            add(o, "struct T{d} {{", t);
            for (size_t i = 0; i < k->tuple.n; i++) add(o, " {s} f_{d};", ct(k->tuple.v[i]), i);
            add(o, " }}; /* {s} */\n", ty_name(t));
            break;
        case K_nominal: {
            Nominal *n = try_nominal(t);
            if (!n) { add(o, "struct T{d} {{ char _; }}; /* {s}: failed */\n", t, ty_name(t)); break; }
            EACH(FieldInfo, f, n->fields) def_type(o, done, f->ty);
            EACH(VariantInfo, v, n->variants) EACH(FieldInfo, f, v->fields) if (!boxed(t, f->ty)) def_type(o, done, f->ty);
            add(o, "struct T{d} {{ /* {s} */\n", t, ty_name(t));
            if (k->nominal.decl->item->kind == I_struct) {
                if (n->fields.n == 0) put(o, "  char _;\n");
                EACH(FieldInfo, f, n->fields) add(o, "  {s} f_{s};\n", ct(f->ty), f->name);
            } else {
                put(o, "  uint32_t tag;\n");
                bool any = false;
                EACH(VariantInfo, v, n->variants) any = any || v->fields.n > 0;
                if (any) put(o, "  union {\n");
                for (size_t i = 0; i < n->variants.n; i++) {
                    VariantInfo *v = &n->variants.v[i];
                    if (v->fields.n == 0) continue;
                    put(o, "    struct {");
                    EACH(FieldInfo, f, v->fields) add(o, " {s} {s}f_{s};", ct(f->ty), boxed(t, f->ty) ? "*" : "", f->name);
                    add(o, " }} v{d}; /* {s} */\n", i, v->name);
                }
                if (any) put(o, "  } u;\n");
            }
            put(o, "};\n");
            break;
        }
        default: break;
    }
}
Str type_defs(void) {
    Buf defs = { 0 }, done = { 0 }, o = { 0 };
    // writing a definition can create more types
    for (Ty i = 0; i < type_count(); i++) def_type(&defs, &done, i);
    for (Ty i = 0; i < type_count(); i++) {
        Kind *k = kind_of(i);
        if (k->kind == K_nominal || k->kind == K_slice || k->kind == K_array || k->kind == K_tuple || k->kind == K_buf) add(&o, "typedef struct T{d} T{d};\n", i, i);
        if (k->kind == K_simd) add(&o, "typedef {s} T{d} __attribute__((ext_vector_type({d}), aligned(1)));\n", k->simd.lane == T_bool ? S("int8_t") : ct(k->simd.lane), i, k->simd.width);
    }
    put(&o, str(&defs));
    return str(&o);
}

// ---- failing ----

/// `code` holds the failure and `bl_fail` its payload: go to whoever handles it
static void raise_(Body *b, Str code_, Tys row, bool open) {
    if (b->handlers.n > 0) {
        Handler *h = LAST(b->handlers);
        EACH(Ty, t, row) add_row(&h->row, *t);
        h->open = h->open || open;
        h->used = true;
        unwind(b, h->scopes, true);
        O("ec{d} = {s}; goto L{d};\n", h->label, code_, h->label);
        return;
    }
    EACH(Ty, t, row) add_row(&b->row, *t);
    b->open_row = b->open_row || open;
    if (!b->fallible) {
        // the real compiler proved this cannot happen, or it is a test
        O("bl_uncaught({s});\n", code_);
        return;
    }
    unwind(b, 0, true);
    O("return {s};\n", code_);
}
/// `f(g()?) ?? x` and `try f(g()?)` handle what `f` fails with; `g` fails to whatever is outside.
static Handlers hide_direct(Body *b) {
    size_t n = b->handlers.n;
    while (n > 0 && b->handlers.v[n - 1]->direct) n--;
    Handlers out = { 0 };
    for (size_t i = n; i < b->handlers.n; i++) push(&out, b->handlers.v[i]);
    b->handlers.n = n;
    return out;
}
static void show_again(Body *b, Handlers hidden) { EACH(Handler *, h, hidden) push(&b->handlers, *h); }
static bool calls(const Expr *e) { return e->kind == E_call || e->kind == E_dotcall; }
static Handler *open_handler(Body *b) {
    Handler *h = new(Handler);
    h->label = next();
    h->scopes = b->scopes.n;
    add(&b->decls, "uint32_t ec{d};\n", h->label);
    push(&b->handlers, h);
    return h;
}

// ---- conditions about the target system ----
// This compiler writes programs for x86-64 Linux only, and code for other systems is not even in the name
// table. These answer 1, 0, or -1 for "that is not what this asks".

static bool calls_path(const Expr *e, const char *p) { return e->kind == E_call && e->call.callee->kind == E_path && eq(e->call.callee->str, p); }
static bool is_target(const Expr *e) { return calls_path(e, "std.os.target"); }
static int names_linux(const Pat *p) {
    if (p->kind == P_variant) return ends(p->variant.path, "Linux");
    if (p->kind == P_wild) return 1;
    if (p->kind != P_alt) return -1;
    EACH(Pat *, q, p->list) {
        int x = names_linux(*q);
        if (x) return x;
    }
    return 0;
}
static int target_is(const Expr *e) {
    switch (e->kind) {
        case E_call:
            if (calls_path(e, "std.os.linux")) return 1;
            return calls_path(e, "std.os.windows") || calls_path(e, "std.os.macos") ? 0 : -1;
        case E_is: return is_target(e->is.value) ? names_linux(e->is.pat) : -1;
        case E_unary: {
            int y = e->unary.op == NOT ? target_is(e->unary.operand) : -1;
            return y < 0 ? -1 : !y;
        }
        case E_binary: {
            const Expr *l = e->binary.lhs, *r = e->binary.rhs;
            BinOp op = e->binary.op;
            if (op == EQ || op == NE) {
                bool same;
                // std.os.target_os() is 0 on Linux
                if (r->kind == E_int && (calls_path(l, "std.os.target_os") || calls_path(l, "target_os"))) same = r->int_.value == 0;
                else if (is_target(l) && r->kind == E_path) same = ends(r->str, ".Linux");
                else return -1;
                return same == (op == EQ);
            }
            if (op != AND && op != OR) return -1;
            int stop = op == OR, x = target_is(l), y = target_is(r);
            if (x == stop || y == stop) return stop;
            return x >= 0 && y >= 0 ? !stop : -1;
        }
        case E_block: return e->block.stmts.n == 0 && e->block.tail ? target_is(e->block.tail) : -1;
        default: return -1;
    }
}

// ---- conversions the language does by itself ----

static Str sig_c(const Sig *sig, bool clo) {
    Buf out = { 0 };
    add(&out, "{s} (*)(", sig->fails ? S("uint32_t") : ct(sig->ret));
    const char *sep = "";
    if (clo) { put(&out, "void **"); sep = ", "; }
    if (sig->fails) { add(&out, "{s}{s} *", sep, ct(sig->ret)); sep = ", "; }
    EACH(SigParam, p, sig->params) { add(&out, "{s}{s}", sep, param_c(p->access, p->ty)); sep = ", "; }
    put(&out, *sep ? ")" : "void)");
    return str(&out);
}

/// a function value called through a closure: the environment holds the function pointer
static Op fn_to_closure(Body *b, Op op, const Sig *sig, Ty want) {
    const Sig *have = &kind_of(op.ty)->sig;
    Inst *x = op.inst;
    bool found;
    void **got = map_put(&thunks, fmt("{d}/{d}/{s}", op.ty, want, x ? x->cname : S("")), &found);
    if (!found) {
        Str name = fmt("thunk_{d}", next());
        *got = kept(name);
        Buf h = { 0 }, args = { 0 };
        bool have_fails = x && x->fallible;
        add(&h, "BL_FN {s} {s}(void **env", sig->fails ? S("uint32_t") : ct(sig->ret), name);
        if (sig->fails) add(&h, ", {s} *ret", ct(sig->ret));
        if (have_fails) put(&args, "ret");
        if (sig->params.n != have->params.n) ERR(0, "function value with other parameters");
        for (size_t i = 0; i < sig->params.n; i++) {
            SigParam *p = &sig->params.v[i], *q = &have->params.v[i];
            Str pc = param_c(p->access, p->ty), qc = param_c(q->access, q->ty);
            add(&h, ", {s} p{d}", pc, i);
            if (args.n > 0) put(&args, ", ");
            bool pp = ends(pc, "*"), qp = ends(qc, "*");
            add(&args, "{s}p{d}", pp == qp ? "" : pp ? "*" : "&", i);
        }
        put(&h, ")");
        add(&protos, "{s};\n", str(&h));
        Str callee = x ? x->cname : fmt("(({s})env)", sig_c(have, false));
        if (sig->fails && !have_fails) add(&code, "{s} {{ (void)env; *ret = {s}({s}); return 0; }}\n", str(&h), callee, str(&args));
        else add(&code, "{s} {{ (void)env; return {s}({s}); }}\n", str(&h), callee, str(&args));
    }
    return V(want, fmt("((bl_clo){{ (bl_fn){s}, (void **){s} }})", *(Str *)*map_at(&thunks, fmt("{d}/{d}/{s}", op.ty, want, x ? x->cname : S(""))), x ? S("0") : op.c));
}

static Op coerce_view(Body *b, Op op, Ty want, u32 at) {
    Ty inner = kind_of(want)->elem;
    Op x = coerce(b, TAG(inner) == K_view ? op : deref(op), inner, at);
    if (x.place) return V(want, addr(b, x));
    // a view of a fresh value: give it a home that outlives this frame
    Op v = tmp(b, inner, x.c);
    return tmp(b, want, fmt("bl_box(&{s}, sizeof({s}))", v.c, ct(inner)));
}

/// the same type apart from views inside
static Op rebuild(Body *b, Op op, Ty want, u32 at) {
    Nominal *old = nominal(op.ty), *to = nominal(want);
    Tys xs = kind_of(op.ty)->nominal.args, ys = kind_of(want)->nominal.args;
    for (size_t i = 0; i < xs.n; i++) {
        Ty x = xs.v[i], y = ys.v[i];
        KindTag kx = TAG(x), ky = TAG(y);
        bool fits = strip(x) == strip(y) || kx == K_row || ky == K_row || is_lit(x) || ky == K_slice || (kx == K_nominal && ky == K_nominal && nominal_decl(x) == nominal_decl(y)) || (kx == K_tuple && ky == K_tuple);
        if (!fits) ERR(at, "{s} where {s} is wanted", ty_name(op.ty), ty_name(want));
    }
    if (!op.place) op = AT(op.ty, tmp(b, op.ty, op.c).c);
    Str r = declare(b, want, "t");
    for (size_t i = 0; i < old->fields.n; i++) {
        FieldInfo *x = &old->fields.v[i];
        Op part = coerce(b, AT(x->ty, fmt("{s}.f_{s}", op.c, x->name)), to->fields.v[i].ty, at);
        O("{s}.f_{s} = {s};\n", r, x->name, part.c);
    }
    if (old->variants.n > 0) {
        O("{s}.tag = {s}.tag;\n", r, op.c);
        for (size_t i = 0; i < old->variants.n; i++) {
            FieldInfos ps = old->variants.v[i].fields, qs = to->variants.v[i].fields;
            if (ps.n == 0) continue;
            O("if ({s}.tag == {d}) {{\n", op.c, i);
            for (size_t k = 0; k < ps.n; k++) {
                Op part = coerce(b, AT(ps.v[k].ty, slot(op.ty, op.c, i, &ps.v[k])), qs.v[k].ty, at);
                Str place = fresh(b, want, r, i, &qs.v[k]);
                O("{s} = {s};\n", place, part.c);
            }
            O("}}\n");
        }
    }
    return V(want, r);
}

static Op coerce(Body *b, Op op, Ty want, u32 at) {
    if (op.ty == want) return op;
    if (op.ty == T_never) return V(want, declare(b, want, "dead"));
    Kind *w = kind_of(want), *have = kind_of(op.ty);
    if (op.ty == T_lit_int) {
        if (is_int(want) || is_float(want)) return V(want, fmt("(({s}){s})", ct(want), op.c));
        if (w->kind == K_view) return coerce_view(b, coerce(b, op, w->elem, at), want, at);
        ERR(at, "a number where {s} is wanted", ty_name(want));
    }
    if (op.ty == T_lit_float && is_float(want)) return V(want, fmt("(({s}){s})", ct(want), op.c));
    if (w->kind == K_view) return coerce_view(b, op, want, at);
    if (have->kind == K_view) return coerce(b, deref(op), want, at);
    switch (w->kind) {
        case K_unit: return NOTHING;
        case K_slice: {
            Op x = as_slice(b, op);
            if (x.c.p && kind_of(x.ty)->elem == w->elem) return x;
            break;
        }
        case K_closure:
            if (have->kind == K_closure) return (Op){ .ty = want, .c = op.c, .place = op.place };
            if (have->kind == K_func) return fn_to_closure(b, op, &w->sig, want);
            break;
        case K_func:
            if (have->kind == K_func) return (Op){ .ty = want, .c = op.c, .place = op.place };
            break;
        case K_row:
            if (have->kind == K_row) return (Op){ .ty = want, .c = op.c, .place = op.place };
            if (has_ty(w->tuple, op.ty)) return tmp(b, want, fmt("(bl_err){{ {d}, bl_box({s}, sizeof({s})) }}", op.ty, addr(b, op), ct(op.ty)));
            break;
        case K_nominal: {
            Op x = w->nominal.decl == well.vec ? as_slice(b, op) : NO_VALUE;
            if (x.c.p && kind_of(x.ty)->elem == w->nominal.args.v[0] && have->kind != K_nominal) {
                Str v = tmp(b, x.ty, x.c).c, ec = ct(w->nominal.args.v[0]), r = declare(b, want, "t");
                O("{s}.f_items.len = {s}.f_items.cap = {s}.len; {s}.f_items.ptr = bl_alloc({s}.len * sizeof({s})); memcpy({s}.f_items.ptr, {s}.ptr, {s}.len * sizeof({s}));\n", r, r, v, r, v, ec, r, v, v, ec);
                return V(want, r);
            }
            if (have->kind == K_nominal && have->nominal.decl == w->nominal.decl) return rebuild(b, op, want, at);
            break;
        }
        case K_tuple: {
            if (have->kind != K_tuple || have->tuple.n != w->tuple.n) break;
            Op v = spill(b, op);
            Str r = declare(b, want, "t");
            for (size_t i = 0; i < w->tuple.n; i++) {
                Op part = coerce(b, AT(have->tuple.v[i], fmt("{s}.f_{d}", v.c, i)), w->tuple.v[i], at);
                O("{s}.f_{d} = {s};\n", r, i, part.c);
            }
            return V(want, r);
        }
        default: break;
    }
    ERR(at, "{s} where {s} is wanted", ty_name(op.ty), ty_name(want));
}

/// anything that lends itself as `[T]`, or NO_VALUE
static Op as_slice(Body *b, Op op) {
    op = deref(op);
    Kind *k = kind_of(op.ty);
    if (k->kind == K_slice) return op;
    Ty e = elem_of(op.ty);
    if (e == NONE) return NO_VALUE;
    Ty st = slice_of(e);
    Str c = ct(st);
    if (!op.place) op = AT(op.ty, tmp(b, op.ty, op.c).c);
    if (k->kind == K_array) return V(st, fmt("(({s}){{ {s}.v, {d} }})", c, op.c, k->array.len));
    if (k->kind == K_str || k->kind == K_buf) return V(st, fmt("(({s}){{ {s}.ptr, {s}.len }})", c, op.c, op.c));
    if (is_bytes(op.ty)) {
        // Bytes is a struct around a Vec or buf with a length of its own
        FieldInfo *f = &nominal(op.ty)->fields.v[0];
        return V(st, as_slice(b, AT(f->ty, fmt("{s}.f_{s}", op.c, f->name))).c);
    }
    return V(st, fmt("(({s}){{ {s}.f_items.ptr, {s}.f_items.len }})", c, op.c, op.c));
}

// ---- expressions ----

static Op lit(Body *b, Op op, Ty want, u32 at) {
    if (want == NONE) return op;
    Ty w = strip(want);
    return is_int(w) || is_float(w) ? coerce(b, op, w, at) : op;
}
/// `x` as a C string
static Str cstr_of(Str x) {
    Buf out = { 0 };
    putch(&out, '"');
    for (size_t i = 0; i < x.n; i++) {
        u8 c = (u8)x.p[i];
        char octal[5];
        if (c == '"' || c == '\\' || c == '?') { putch(&out, '\\'); putch(&out, (char)c); }
        else if (c == '\n') put(&out, "\\n");
        else if (c >= ' ' && c <= '~') putch(&out, (char)c);
        else { snprintf(octal, sizeof octal, "\\%03o", c); put(&out, octal); }
    }
    putch(&out, '"');
    return str(&out);
}
/// a definite type: `want` if there is one, else a literal's default
static Op settle(Body *b, Op op, Ty want, u32 at) {
    if (want != NONE) return coerce(b, op, want, at);
    if (op.ty == T_lit_int) return coerce(b, op, T_u64, at);
    if (op.ty == T_lit_float) return coerce(b, op, T_f64, at);
    return op;
}
/// something with an address
static Op home(Body *b, Op op) {
    if (op.place || op.ty == T_never) return op;
    return (Op){ .ty = op.ty, .c = tmp(b, op.ty, op.c).c, .place = true, .fell = op.fell };
}
static Str number_name(Body *b, Ty t, u32 at) {
    if (is_int(t) || is_float(t)) return ty_name(t);
    if (t == T_lit_int) return S("u64");
    ERR(at, "arithmetic on {s}", ty_name(t));
}
static Str cloned(Body *b, Op op) {
    if (is_plain(op.ty)) return op.c;
    Str f = clone_fn(op.ty);
    return fmt("{s}({s})", f, addr(b, AT(op.ty, op.c)));
}

/// no calls, no writes: evaluating it late or twice is the same
static bool simple(const Expr *e) {
    switch (e->kind) {
        case E_unit: case E_bool: case E_int: case E_float: case E_char: case E_str: case E_cstr: case E_bytes: case E_path: case E_implicit: case E_closure: case E_applied: return true;
        case E_field: return simple(e->field.base);
        case E_unary: return simple(e->unary.operand);
        case E_binary: return simple(e->binary.lhs) && simple(e->binary.rhs);
        case E_index: return simple(e->index.base) && simple(e->index.index);
        case E_move: return simple(e->sub);
        case E_is: return simple(e->is.value);
        default: return false;
    }
}
/// each of `xs`; what it should be is its place in `wants`, or `one`
static Op *expr_list(Body *b, Exprs xs, const Tys *wants, Ty one) {
    Op *ops = alloc(xs.n * sizeof(Op));
    for (size_t i = 0; i < xs.n; i++) {
        ops[i] = expr(b, xs.v[i], wants ? wants->v[i] : one);
        if (ops[i].place) for (size_t k = i + 1; k < xs.n; k++) if (!simple(xs.v[k])) { ops[i] = spill(b, ops[i]); break; }
    }
    return ops;
}

static Str cond(Body *b, Expr *e) {
    Op v = deref(expr(b, e, T_bool));
    if (v.ty == T_never) return S("true");
    if (v.ty != T_bool) ERR(e->lo, "{s} as a condition", ty_name(v.ty));
    return v.c;
}

static bool is_lit_expr(const Expr *e) {
    switch (e->kind) {
        case E_int: return e->int_.suffix.n == 0;
        case E_float: return e->float_.suffix.n == 0;
        case E_char: case E_implicit: case E_list: case E_str: return true;
        case E_unary: return is_lit_expr(e->unary.operand);
        case E_binary: return is_lit_expr(e->binary.lhs) && is_lit_expr(e->binary.rhs);
        case E_call: return e->call.callee->kind == E_implicit;
        case E_construct: return e->construct.head->kind == E_implicit;
        default: return false;
    }
}

static Ty lane_or(Ty t) { Kind *k = kind_of(t); return k->kind == K_simd ? k->simd.lane : t; }
static const char *const op_sign[] = { "*", "/", "%", "+", "-", "<<", ">>", "&", "^", "|", "<", "<=", ">", ">=", "==", "!=" };
static const char *const op_name[] = { "mul", "div", "rem", "add", "sub", "shl", "shr" };

static Op compare_by(Body *b, BinOp op, Op l, Op r, u32 at) {
    if (l.ty == T_str && r.ty == T_str && (op == EQ || op == NE)) return tmp(b, T_bool, fmt("{s}bl_str_eq({s}, {s})", op == NE ? "!" : "", l.c, r.c));
    if (l.ty != r.ty) {
        // two shapes of the same sequence
        if (elem_of(l.ty) != NONE && elem_of(l.ty) == elem_of(r.ty)) {
            l = as_slice(b, l);
            r = as_slice(b, r);
        } else r = coerce(b, r, l.ty, at);
    }
    if (TAG(l.ty) == K_array) {
        l = as_slice(b, l);
        r = as_slice(b, r);
    }
    Op both[2] = { l, r };
    if (op == EQ || op == NE) {
        Op c = trait_call(b, well.eq, "eq", l.ty, both, 2, at);
        return op == NE ? V(T_bool, fmt("!{s}", c.c)) : c;
    }
    Op c = home(b, trait_call(b, well.ord, "cmp", l.ty, both, 2, at));
    // Less, Equal, Greater in that order
    return V(T_bool, fmt("({s}.tag {s} 1)", c.c, op_sign[op]));
}

static Op and_or(Body *b, BinOp op, Expr *lhs, Expr *rhs) {
    Str l = cond(b, lhs);
    const char *no = op == AND ? "" : "!";
    if (simple(rhs)) {
        size_t mark = b->out.n;
        Str r = cond(b, rhs);
        if (b->out.n == mark) return V(T_bool, fmt("({s} {s} {s})", l, op == AND ? "&&" : "||", r));
        // it needed statements after all: put them behind the test
        Str tail = dup(from(str(&b->out), mark));
        b->out.n = mark;
        Str v = declare(b, T_bool, "t");
        O("{s} = {s};\nif ({s}{s}) {{\n{s}{s} = {s};\n}}\n", v, l, no, v, tail, v, r);
        return V(T_bool, v);
    }
    Str v = declare(b, T_bool, "t");
    O("{s} = {s};\nif ({s}{s}) {{\n", v, l, no, v);
    Str r = cond(b, rhs);
    O("{s} = {s};\n}}\n", v, r);
    return V(T_bool, v);
}

static Op binary(Body *b, Expr *e, BinOp op, Expr *lhs, Expr *rhs, Ty want) {
    if (op == AND || op == OR) return and_or(b, op, lhs, rhs);
    bool compare = op >= LT && op <= NE, shift = op == SHL || op == SHR;
    Ty w = NONE;
    if (!compare && want != NONE) {
        Ty x = strip(want);
        if (is_int(x) || is_float(x) || TAG(x) == K_simd) w = x;
    }
    Op l, r;
    if (is_lit_expr(lhs) && !shift) {
        r = deref(expr(b, rhs, w));
        l = deref(expr(b, lhs, is_lit(r.ty) ? w : r.ty));
    } else {
        l = deref(expr(b, lhs, w));
        if (l.place && !simple(rhs) && !by_ptr(l.ty)) l = spill(b, l);
        r = deref(expr(b, rhs, shift ? NONE : is_lit(l.ty) ? w : l.ty));
        if (is_lit(l.ty) && !is_lit(r.ty) && !shift) l = coerce(b, l, lane_or(r.ty), e->lo);
    }
    if (l.ty == T_never || r.ty == T_never) return GONE;
    const char *sign = op_sign[op];
    if (shift) {
        if (is_lit(l.ty)) l = coerce(b, l, w != NONE ? w : T_u64, e->lo);
        if (TAG(l.ty) == K_simd) return tmp(b, l.ty, fmt("{s} {s} {s}", l.c, sign, r.c));
        return tmp(b, l.ty, fmt("bl_{s}{s}_{s}({s}, (uint64_t){s})", b->wrap ? "w" : "", op_name[op], number_name(b, l.ty, e->lo), l.c, r.c));
    }
    if (is_lit(r.ty) && !is_lit(l.ty)) r = coerce(b, r, lane_or(l.ty), e->lo);
    if (is_lit(l.ty) && is_lit(r.ty)) {
        Ty t = w != NONE ? w : l.ty == T_lit_float || r.ty == T_lit_float ? T_f64 : T_u64;
        l = coerce(b, l, t, e->lo);
        r = coerce(b, r, t, e->lo);
    }
    bool num = is_int(l.ty) || is_float(l.ty);
    // a lone number beside a vector stands for a vector full of it
    Kind *lk = kind_of(l.ty), *rk = kind_of(r.ty);
    if (lk->kind == K_simd && r.ty == lk->simd.lane) r = tmp(b, l.ty, fmt("({s})({s})", ct(l.ty), r.c));
    if (rk->kind == K_simd && l.ty == rk->simd.lane) l = tmp(b, r.ty, fmt("({s})({s})", ct(r.ty), l.c));
    bool simd = TAG(l.ty) == K_simd;
    if (compare && simd) {
        Ty mt = intern((Kind){ .kind = K_simd, .simd = { T_bool, kind_of(l.ty)->simd.width } });
        return tmp(b, mt, fmt("__builtin_convertvector({s} {s} {s}, {s})", l.c, sign, r.c, ct(mt)));
    }
    if (compare) {
        bool plain = num || l.ty == T_bool || l.ty == T_unit;
        if (plain && (l.ty == r.ty || (is_unsigned(l.ty) && is_unsigned(r.ty)))) return V(T_bool, fmt("({s} {s} {s})", l.c, sign, r.c));
        return compare_by(b, op, l, r, e->lo);
    }
    if (l.ty != r.ty) ERR(e->lo, "{s} {s} {s}", ty_name(l.ty), sign, ty_name(r.ty));
    if (simd || is_float(l.ty)) {
        if (op == REM && is_float(l.ty)) return tmp(b, l.ty, fmt("__builtin_fmod({s}, {s})", l.c, r.c));
        return tmp(b, l.ty, fmt("{s} {s} {s}", l.c, sign, r.c));
    }
    if (op == BIT_AND || op == BIT_OR || op == BIT_XOR) {
        if (l.ty != T_bool && !is_int(l.ty)) ERR(e->lo, "{s} on {s}", sign, ty_name(l.ty));
        return V(l.ty, fmt("(({s})({s} {s} {s}))", ct(l.ty), l.c, sign, r.c));
    }
    return tmp(b, l.ty, fmt("bl_{s}{s}_{s}({s}, {s})", b->wrap && op != DIV && op != REM ? "w" : "", op_name[op], number_name(b, l.ty, e->lo), l.c, r.c));
}

/// `Trait.op(args)` where the implementing type is known
static Op trait_call(Body *b, Decl *trait, const char *name, Ty self, Op *ops, size_t n, u32 at) {
    Inst *x = trait_inst(b, trait, NO_BINDS, cstr(name), self, NO_BINDS, at);
    Givens args = { 0 };
    for (size_t i = 0; i < n; i++) push(&args, { .op = ops[i] });
    return emit_call(b, x, args, at);
}

static Inst *trait_inst(Body *b, Decl *trait, Binds targs, Str name, Ty self, Binds op_binds, u32 at) {
    ImplHit *hit = find_impl(trait, self, targs);
    if (!hit) ERR(at, "{s} is not implemented for {s}", trait->full, ty_name(self));
    Item *im = hit->impl->item, *item = 0;
    From here = { hit->impl->ns, hit->impl->ns, im->file };
    EACH(Item *, m, im->impl.members) if (eq((*m)->name, name)) item = *m;
    Env env = { .from = here, .self = self, .generics = im->generics };
    if (item) {
        EACH(Bind, x, hit->binds) push(&env.binds, *x);
        for (size_t i = 0; i < item->generics.n; i++) push(&env.binds, { item->generics.v[i].name, i < op_binds.n ? op_binds.v[i].ty : NONE });
    } else {
        // the trait's own default body
        EACH(Item *, m, trait->item->trait) if (eq((*m)->name, name)) item = *m;
        env.from = (From){ trait->ns, trait->bind_ns, trait->item->file };
        Types written = im->impl.trait->kind == W_path ? im->impl.trait->path.args : (Types){ 0 };
        for (size_t i = 0; i < trait->item->generics.n; i++) {
            Ty t = i < targs.n ? targs.v[i].ty : NONE;
            if (i < written.n) {
                Env ie = { .from = here, .self = self, .binds = hit->binds };
                t = ty_of(&ie, written.v[i]);
            }
            push(&env.binds, { trait->item->generics.v[i].name, t });
        }
        EACH(Bind, x, op_binds) push(&env.binds, *x);
    }
    if (!item) ERR(at, "{s} has no op {s}", trait->full, name);
    return instance(item, env, fmt("{s}.{s} for {s}", trait->full, name, ty_name(self)), 0, 0);
}

/// the type of `e`, with everything it would write thrown away
static Ty type_only(Body *b, Expr *e) {
    size_t n1 = b->out.n, n2 = b->locals.n;
    Op op = expr(b, e, NONE);
    b->out.n = n1;
    b->locals.n = n2;
    return is_lit(op.ty) ? NONE : op.ty;
}
static bool empty_list(const Expr *e) {
    if (e->kind == E_block && e->block.stmts.n == 0 && e->block.tail) return empty_list(e->block.tail);
    return e->kind == E_list && e->list.n == 0;
}

static Op assign(Body *b, Expr *e) {
    Expr *place = e->assign.place, *value = e->assign.value;
    if (place->kind == E_path && eq(place->str, "_")) { expr(b, value, NONE); return NOTHING; }
    if (e->assign.op != NO_OP) {
        // the place is worked out once
        Op p = deref(expr(b, place, NONE));
        if (!p.place) ERR(e->lo, "cannot assign to this");
        if (!simple(value)) {
            Str ptr = fmt("w{d}", next());
            add(&b->decls, "{s} *{s};\n", ct(p.ty), ptr);
            O("{s} = {s};\n", ptr, addr(b, p));
            p = AT(p.ty, fmt("(*{s})", ptr));
        }
        size_t mark = b->locals.n;
        add_local(b, S("stage0 place"), p.ty, p.c);
        Expr pe = { .lo = place->lo, .hi = place->hi, .kind = E_path, .str = S("stage0 place") };
        Op r = binary(b, e, e->assign.op, &pe, value, p.ty);
        b->locals.n = mark;
        O("{s} = {s};\n", p.c, coerce(b, r, p.ty, e->lo).c);
        return NOTHING;
    }
    if (simple(place)) {
        Op p = expr(b, place, NONE);
        if (!p.place) ERR(e->lo, "cannot assign to this");
        Op v0 = expr(b, value, p.ty);
        if (v0.ty == T_never) return v0;
        // a view parameter or local given a plain value writes through it
        Op target = TAG(p.ty) == K_view && TAG(v0.ty) != K_view && !v0.place ? deref(p) : p;
        O("{s} = {s};\n", target.c, coerce(b, v0, target.ty, value->lo).c);
        return NOTHING;
    }
    Op v = expr(b, value, type_only(b, place));
    if (v.ty == T_never) return v;
    v = spill(b, v);
    Op p = expr(b, place, NONE);
    if (!p.place) ERR(e->lo, "cannot assign to this");
    O("{s} = {s};\n", p.c, coerce(b, v, p.ty, value->lo).c);
    return NOTHING;
}

/// One branch of an `if` or `match`. If it cannot be compiled the rest of the function still can:
/// the branch stops the program, by name, when it is reached.
static Op branch(Body *b, Expr *e, Ty want) {
    // everything an expression changes for a while and puts back at its end
    struct { size_t out; Locals locals; Loops loops; Handlers handlers; Scopes scopes; Env env; Body *parent; } was = { b->out.n, b->locals, b->loops, { 0 }, { 0 }, b->env, b->parent };
    EACH(Handler *, h, b->handlers) push(&was.handlers, *h);
    EACH(Scope, s, b->scopes) push(&was.scopes, *s);
    Guard g;
    guard(&g);
    if (!setjmp(g.at)) {
        Op r = expr(b, e, want);
        unguard(&g);
        return r;
    }
    note(b->title);
    b->out.n = was.out;
    b->locals = was.locals;
    b->loops = was.loops;
    b->handlers = was.handlers;
    b->scopes = was.scopes;
    b->env = was.env;
    b->parent = was.parent;
    b->mut_pat = false;
    O("bl_missing({s});\n", cstr_of(fmt("{s}: {s}", b->title, err_msg)));
    return GONE;
}

/// keep the address of a place in a pointer variable
static Str pin(Body *b, Op op) {
    Ty t = view_of(op.ty);
    return tmp(b, t, addr(b, op)).c;
}

typedef struct { Str c; size_t first; } Test;
/// C text that is true when `pat` fits; names it binds become locals, filled in on the way
static Test test_pat(Body *b, Pat *pat, Op v, bool own) {
    size_t first = b->locals.n;
    return (Test){ pattern(b, pat, v, own), first };
}

static Op block(Body *b, Block x, Ty want) {
    size_t mark = b->locals.n;
    push_scope(b);
    bool dead = false;
    for (Stmt *st = x.stmts.v; st != x.stmts.v + x.stmts.n && !dead; st++) {
        switch (st->kind) {
            case S_expr: dead = expr(b, st->expr, NONE).ty == T_never; break;
            case S_let: {
                Ty t = st->let.ty ? ty_of(&b->env, st->let.ty) : NONE;
                Op v = expr(b, st->let.value, t);
                if (v.ty == T_never) { dead = true; break; }
                if (eq(st->let.name, "_")) break;
                if (v.place && t == NONE && is_cell(v.ty)) {
                    Ty vt = view_of(v.ty);
                    add_local(b, st->let.name, vt, pin(b, v));
                    break;
                }
                v = settle(b, take_out(b, v), t, st->let.value->lo);
                Str c = declare(b, v.ty, "x");
                O("{s} = {s};\n", c, v.c);
                add_local(b, st->let.name, v.ty, c);
                break;
            }
            case S_let_pat: {
                Ty t = st->let_pat.ty ? ty_of(&b->env, st->let_pat.ty) : NONE;
                Op v = expr(b, st->let_pat.value, t);
                if (v.ty == T_never) { dead = true; break; }
                v = home(b, deref(settle(b, v, t, st->let_pat.value->lo)));
                Test c = test_pat(b, st->let_pat.pat, v, true);
                if (st->let_pat.otherwise) {
                    // the else branch does not see the bindings
                    Locals bound = { 0 };
                    for (size_t i = c.first; i < b->locals.n; i++) push(&bound, b->locals.v[i]);
                    b->locals.n = c.first;
                    O("if (!{s}) {{\n", c.c);
                    if (expr(b, st->let_pat.otherwise, NONE).ty != T_never) O("bl_trap(\"let else fell through\");\n");
                    O("}}\n");
                    EACH(Local, l, bound) push(&b->locals, *l);
                } else if (!eq(c.c, "true")) O("(void)({s});\n", c.c);
                break;
            }
            case S_defer: push(&LAST(b->scopes).defers, { .action = st->defer.action, .on_fail = st->defer.on_fail, .locals = b->locals.n, .env = b->env }); break;
        }
    }
    Op r = NOTHING;
    if (dead) r = GONE;
    else if (x.tail) {
        r = expr(b, x.tail, want);
        dead = r.ty == T_never;
        if (!dead && has_defers(b, b->scopes.n - 1)) r = spill(b, r);
    }
    pop_scope(b, !dead);
    b->locals.n = mark;
    return r;
}

static void return_with(Body *b, Op v, u32 at) {
    if (b->ret_res) {
        // a closure whose result type is still open
        store(b, b->ret_res, v, at);
        unwind(b, 0, false);
        O("goto Lret;\n");
        return;
    }
    v = coerce(b, TAG(b->ret) == K_view ? v : take_out(b, v), b->ret, at);
    if (has_defers(b, 0)) {
        v = spill(b, v);
        unwind(b, 0, false);
    }
    give_back(b, v);
}

static void fail_with(Body *b, Op v) {
    v = deref(v);
    if (TAG(v.ty) == K_row) {
        Op q = home(b, v);
        O("bl_fail = {s}.ptr;\n", q.c);
        Op c = tmp(b, T_u32, fmt("{s}.code", q.c));
        raise_(b, c.c, kind_of(v.ty)->tuple, false);
        return;
    }
    O("bl_fail = bl_box({s}, sizeof({s}));\n", addr(b, v), ct(v.ty));
    raise_(b, fmt("{d}", v.ty), TYS(v.ty), false);
}

// ---- patterns ----

static Str bind_name(Body *b, Str name, Op v, bool own) {
    // alternatives of one pattern bind the same names again
    if (!own && v.place && is_cell(v.ty)) {
        Ty t = view_of(v.ty);
        Str p = declare(b, t, "b");
        add_local(b, name, t, p);
        return fmt("({s} = {s}, true)", p, addr(b, v));
    }
    Str c = declare(b, v.ty, "b");
    add_local(b, name, v.ty, c);
    return fmt("({s} = {s}, true)", c, v.c);
}
static void both(Buf *out, Str c) {
    if (eq(c, "true")) return;
    if (out->n > 0) put(out, " && ");
    put(out, c);
}
static Str equals(Body *b, Op v, Op w, u32 at) {
    if (v.ty == T_str) return fmt("bl_str_eq({s}, {s})", v.c, w.c);
    KindTag k = TAG(v.ty);
    if (k == K_int || k == K_bool || k == K_float || k == K_unit) return fmt("({s} == {s})", v.c, w.c);
    // calls cannot sit inside a test, but equality has no side effects: name the function directly
    Inst *x = trait_inst(b, well.eq, NO_BINDS, S("eq"), v.ty, NO_BINDS, at);
    bool by = by_ptr(v.ty);
    Str l = by ? addr(b, v) : v.c;
    Str r = by ? addr(b, home(b, w)) : w.c;
    return fmt("{s}({s}, {s})", x->cname, l, r);
}
/// `name` when it is a constant and nothing more
static Decl *names_const(Body *b, Str name, bool whole) {
    Hit hit;
    return look(&b->env, name, &hit) && hit.decl->item->kind == I_const && (!whole || hit.rest.n == 0) ? hit.decl : 0;
}
/// whether `path` names type `d` itself
static bool names_type(Body *b, Str path, Decl *d) {
    Hit hit;
    return look(&b->env, path, &hit) && hit.decl == d && hit.rest.n == 0;
}

static Ty failure_of(Body *b, Pat *pat, Tys row) {
    Str written = pat->kind == P_name ? pat->name : pat->variant.path;
    bool implicit = pat->kind == P_variant && pat->variant.implicit;
    Hit hit;
    if (!implicit && look(&b->env, written, &hit) && (hit.decl->item->kind == I_struct || hit.decl->item->kind == I_enum)) {
        EACH(Ty, t, row) if (nominal_decl(*t) == hit.decl) return *t;
        return nominal_ty(hit.decl, NO_TYS, b->env.from.file, pat->lo);
    }
    EACH(Ty, t, row) {
        Decl *d = nominal_decl(*t);
        if (d && d->item->kind == I_enum) EACH(VariantInfo, v, nominal(*t)->variants) if (eq(v->name, written)) return *t;
    }
    ERR(pat->lo, "no failure {s} here", written);
}

static Str pattern(Body *b, Pat *pat, Op v0, bool own) {
    switch (pat->kind) {
        case P_wild: return S("true");
        case P_name: {
            Str name = pat->name;
            Op v = deref(v0);
            bool upper = is_upper(name.p[0]);
            Decl *d = nominal_decl(v.ty), *k;
            if (d && d->item->kind == I_enum && upper) {
                Nominal *n = nominal(v.ty);
                for (size_t i = 0; i < n->variants.n; i++) if (eq(n->variants.v[i].name, name)) return fmt("({s}.tag == {d})", v.c, i);
            }
            if (upper && (k = names_const(b, name, true))) return equals(b, v, constant(k), pat->lo);
            if (b->mut_pat && v0.place) {
                Str p = declare(b, view_of(v0.ty), "b");
                add_local(b, name, v0.ty, fmt("(*{s})", p));
                return fmt("({s} = {s}, true)", p, addr(b, v0));
            }
            return bind_name(b, name, v0, own);
        }
        case P_lit: {
            Expr *e = pat->lit;
            Op v = deref(v0);
            if (e->kind == E_call && e->call.args.n == 2) { // a range
                Op lo = coerce(b, expr(b, e->call.args.v[0].value, v.ty), v.ty, e->lo);
                Op hi = coerce(b, expr(b, e->call.args.v[1].value, v.ty), v.ty, e->lo);
                bool incl = e->call.callee->kind == E_path && ends(e->call.callee->str, "inclusive");
                return fmt("({s} >= {s} && {s} {s} {s})", v.c, lo.c, v.c, incl ? "<=" : "<", hi.c);
            }
            return equals(b, v, coerce(b, expr(b, e, v.ty), v.ty, e->lo), pat->lo);
        }
        case P_tuple: {
            Op v = deref(v0);
            Kind *k = kind_of(v.ty);
            if (k->kind != K_tuple || k->tuple.n != pat->list.n) ERR(pat->lo, "tuple pattern on {s}", ty_name(v.ty));
            Buf out = { 0 };
            for (size_t i = 0; i < pat->list.n; i++) both(&out, pattern(b, pat->list.v[i], AT(k->tuple.v[i], fmt("{s}.f_{d}", v.c, i)), own));
            return out.n == 0 ? S("true") : fmt("({s})", str(&out));
        }
        case P_alt: {
            Buf out = { 0 };
            size_t first = b->locals.n, end = first;
            for (size_t i = 0; i < pat->list.n; i++) {
                Str c = pattern(b, pat->list.v[i], v0, own);
                if (i == 0) {
                    end = b->locals.n;
                    put(&out, c);
                    continue;
                }
                // copy what this alternative bound into the first one's names
                Buf fix = { 0 };
                for (size_t x = end; x < b->locals.n; x++) for (size_t y = first; y < end; y++) {
                    Local *l = &b->locals.v[x], *m = &b->locals.v[y];
                    if (!eq(l->name, m->name)) continue;
                    if (starts(l->c, "(*")) add(&fix, "{s} = {s}, ", cut(m->c, 2, m->c.n - 1), cut(l->c, 2, l->c.n - 1));
                    else add(&fix, "{s} = {s}, ", m->c, l->c);
                }
                b->locals.n = end;
                if (fix.n > 0) add(&out, " || ({s} && ({s}true))", c, str(&fix)); else add(&out, " || {s}", c);
            }
            return fmt("({s})", str(&out));
        }
        case P_variant: {
            Str path = pat->variant.path;
            bool implicit = pat->variant.implicit;
            Op v = deref(v0);
            Kind *k = kind_of(v.ty);
            Decl *c;
            if (k->kind == K_row) {
                Ty t = failure_of(b, pat, k->tuple);
                Op f = AT(t, fmt("(*({s} *){s}.ptr)", ct(t), v.c));
                Decl *d = nominal_decl(t);
                bool whole = d->item->kind == I_enum && !implicit && names_type(b, path, d);
                Str rest = whole ? S("true") : pattern(b, pat, f, own);
                return fmt("({s}.code == {d} && {s})", v.c, t, rest);
            }
            if (k->kind != K_nominal) {
                if (!implicit && (c = names_const(b, path, false))) return equals(b, v, constant(c), pat->lo);
                ERR(pat->lo, "pattern {s} on {s}", path, ty_name(v.ty));
            }
            Nominal *n = nominal(v.ty);
            Buf out = { 0 };
            FieldInfos fields = n->fields;
            i64 vi = -1;
            if (k->nominal.decl->item->kind == I_enum) {
                Str leaf = after_dot(path);
                size_t i = 0;
                while (i < n->variants.n && !eq(n->variants.v[i].name, leaf)) i++;
                if (i == n->variants.n) {
                    if (!implicit && (c = names_const(b, path, false))) return equals(b, v, constant(c), pat->lo);
                    ERR(pat->lo, "{s} has no variant {s}", ty_name(v.ty), leaf);
                }
                add(&out, "{s}.tag == {d}", v.c, i);
                fields = n->variants.v[i].fields;
                vi = (i64)i;
            } else if (!implicit && pat->variant.fields.n == 0 && (c = names_const(b, path, false))) return equals(b, v, constant(c), pat->lo);
            for (size_t i = 0; i < pat->variant.fields.n; i++) {
                PatField *f = &pat->variant.fields.v[i];
                size_t at = i;
                if (!pat->variant.positional) for (at = 0; at < fields.n && !eq(fields.v[at].name, f->name);) at++;
                else if (at >= fields.n) ERR(pat->lo, "too many fields");
                if (at >= fields.n) ERR(pat->lo, "no field {s} in {s}", f->name, path);
                FieldInfo *fi = &fields.v[at];
                both(&out, pattern(b, f->pat, AT(fi->ty, vi >= 0 ? slot(v.ty, v.c, (size_t)vi, fi) : fmt("{s}.f_{s}", v.c, fi->name)), own));
            }
            return out.n == 0 ? S("true") : fmt("({s})", str(&out));
        }
        default: ERR(pat->lo, "quoted patterns are not supported yet");
    }
}

// ---- match, try ----

static bool stable(Str c) { for (size_t i = 0; i < c.n; i++) if (!is_alnum(c.p[i]) && c.p[i] != '_') return false; return true; }

static void one_arm(Body *b, Arm arm, Op v, bool own, Res *r, Ty want, u32 end) {
    size_t mark = b->locals.n;
    Test c = test_pat(b, arm.pat, v, own);
    O("if ({s}) {{\n", c.c);
    if (arm.guard) O("if ({s}) {{\n", cond(b, arm.guard));
    Op y = branch(b, arm.body, want_or(want, r->ty));
    store(b, r, y, arm.body->lo);
    if (y.ty != T_never) O("goto L{d};\n", end);
    if (arm.guard) O("}}\n");
    O("}}\n");
    b->locals.n = mark;
}

static bool all_names(const Pat *p) {
    if (p->kind != P_variant) return p->kind == P_wild || p->kind == P_name;
    EACH(PatField, f, p->variant.fields) if (f->pat->kind != P_name && f->pat->kind != P_wild) return false;
    return true;
}
/// `A { .. } | B { .. } => x` over two failure types is two arms
static Arms split_arms(Body *b, Arms arms, Tys row) {
    Arms split = { 0 };
    EACH(Arm, arm, arms) {
        if (arm->pat->kind != P_alt || arm->pat->list.v[0]->kind != P_variant) { push(&split, *arm); continue; }
        Tys types = { 0 };
        EACH(Pat *, q, arm->pat->list) {
            Ty t = failure_of(b, *q, row);
            if (has_ty(types, t)) continue;
            push(&types, t);
            Pats alike = { 0 };
            EACH(Pat *, q2, arm->pat->list) if (failure_of(b, *q2, row) == t) push(&alike, *q2);
            Pat *one = new(Pat);
            *one = alike.n == 1 ? *alike.v[0] : (Pat){ .lo = arm->pat->lo, .kind = P_alt, .list = alike };
            push(&split, { one, arm->guard, arm->body });
        }
    }
    return split;
}

/// arms over a failure whose type is decided by `code_`
static void err_arms(Body *b, Str code_, Str ptr, Tys row0, bool open, Arms arms0, bool pass_on, Res *r, Ty want, u32 end) {
    Tys left = row0; // later arms and a final name see only what is left
    Map seen = { 0 };
    Arms arms = split_arms(b, arms0, row0);
    EACH(Arm, arm, arms) {
        Tys row = left;
        Pats alts = arm->pat->kind == P_alt ? arm->pat->list : (Pats){ &arm->pat, 1, 1 };
        Pat *first = alts.v[0];
        size_t mark = b->locals.n;
        if (first->kind == P_variant || (first->kind == P_name && is_upper(first->name.p[0]))) {
            Ty t = failure_of(b, first, row);
            O("if ({s} == {d}) {{\n", code_, t);
            Op place = AT(t, fmt("(*({s} *){s})", ct(t), ptr));
            // naming the whole type takes any value of it
            Decl *d = nominal_decl(t);
            bool is_enum = d->item->kind == I_enum;
            bool whole = is_enum && first->kind == P_variant && !first->variant.implicit && first->variant.fields.n == 0 && names_type(b, first->variant.path, d);
            Pat wild = { .lo = arm->pat->lo, .kind = P_wild };
            one_arm(b, whole ? (Arm){ &wild, arm->guard, arm->body } : *arm, place, false, r, want, end);
            O("}}\n");
            bool all = false;
            if (!arm->guard && !whole && is_enum) {
                VariantInfos vs = nominal(t)->variants;
                EACH(Pat *, q, alts) {
                    if (!all_names(*q) || (*q)->kind == P_wild) continue;
                    Str leaf = after_dot((*q)->kind == P_name ? (*q)->name : (*q)->variant.path);
                    for (size_t i = 0; i < vs.n; i++) if (eq(vs.v[i].name, leaf)) map_set(&seen, KEY(t, i), 0);
                }
                all = true;
                for (size_t i = 0; i < vs.n; i++) all = all && map_at(&seen, KEY(t, i));
            }
            if (!arm->guard && (whole || all || (d->item->kind == I_struct && alts.n == 1 && all_names(first)))) {
                left = NO_TYS;
                EACH(Ty, x, row) if (*x != t) push(&left, *x);
            }
        } else {
            O("{{\n");
            if (arm->pat->kind == P_name) {
                Ty rt = row.n == 1 && !open ? row.v[0] : intern((Kind){ .kind = K_row, .tuple = row });
                Op x = tmp(b, rt, row.n == 1 && !open ? fmt("*({s} *){s}", ct(rt), ptr) : fmt("(bl_err){{ {s}, {s} }}", code_, ptr));
                add_local(b, arm->pat->name, rt, x.c);
            } else if (arm->pat->kind != P_wild) ERR(arm->pat->lo, "this pattern on a failure");
            if (arm->guard) O("if ({s}) {{\n", cond(b, arm->guard));
            Op y;
            if (arm->body->kind == E_propagate && arm->body->sub->kind == E_unit) { // `_ => ?` passes it on
                O("bl_fail = {s};\n", ptr);
                raise_(b, code_, row, open);
                y = GONE;
            } else y = branch(b, arm->body, want != NONE ? want : r->ty);
            store(b, r, y, arm->body->lo);
            if (y.ty != T_never) O("goto L{d};\n", end);
            if (arm->guard) O("}}\n");
            O("}}\n");
        }
        b->locals.n = mark;
    }
    if (pass_on) {
        O("bl_fail = {s};\n", ptr);
        raise_(b, code_, left, open);
    } else O("bl_trap(\"unhandled failure\");\n");
}

static Op match(Body *b, Expr *e, Ty want) {
    Expr *scrut = e->match.scrut;
    Op v0 = expr(b, scrut, NONE);
    if (v0.ty == T_never) return v0;
    Op v = home(b, is_lit(v0.ty) ? settle(b, v0, NONE, e->lo) : v0);
    Res r = new_res(want);
    u32 end = next();
    Op d = deref(v);
    if (TAG(d.ty) == K_row) {
        Op c = tmp(b, T_u32, fmt("{s}.code", d.c));
        err_arms(b, c.c, fmt("{s}.ptr", d.c), kind_of(d.ty)->tuple, false, e->match.arms, false, &r, want, end);
        O("L{d}:;\n", end);
        return finish(b, &r);
    }
    if (d.place && !stable(d.c)) d = AT(d.ty, fmt("(*{s})", pin(b, d)));
    EACH(Arm, arm, e->match.arms) {
        if (is_target(scrut) && names_linux(arm->pat) == 0) continue;
        one_arm(b, *arm, d, scrut->kind == E_move, &r, want, end);
    }
    O("bl_trap(\"no match arm\");\nL{d}:;\n", end);
    return finish(b, &r);
}

static Op try_arms(Body *b, Expr *e, Ty want) {
    Res r = new_res(want);
    Handler *h = open_handler(b);
    Op v = expr(b, e->try_.body, want);
    b->handlers.n--;
    store(b, &r, v, e->try_.body->lo);
    if (!h->used) return finish(b, &r);
    u32 end = next();
    if (v.ty != T_never) O("goto L{d};\n", end);
    O("L{d}:;\n", h->label);
    Str p = fmt("fp{d}", h->label);
    add(&b->decls, "void *{s};\n", p);
    O("{s} = bl_fail;\n", p);
    err_arms(b, fmt("ec{d}", h->label), p, h->row, h->open, e->try_.arms, e->try_.pass_on, &r, want, end);
    O("L{d}:;\n", end);
    return finish(b, &r);
}

static Op try_result(Body *b, Expr *e, Ty want) {
    Expr *x = e->sub;
    Handler *h = open_handler(b);
    h->direct = x->kind != E_block;
    Ty w = want != NONE ? strip(want) : NONE;
    Decl *wd = w != NONE ? nominal_decl(w) : 0;
    Op v = expr(b, x, wd && (wd == well.option || wd == well.result) && calls(x) ? kind_of(w)->nominal.args.v[0] : NONE);
    b->handlers.n--;
    if (wd && wd == well.option && v.ty != w) {
        // `try f()` where an Option is wanted
        Str r = declare(b, w, "t");
        u32 end = next();
        if (v.ty != T_never) {
            Op some = make_variant(b, w, index_of(nominal(w), "Some"), &v, 1, e->lo);
            O("{s} = {s};\ngoto L{d};\n", r, some.c, end);
        }
        if (h->used) {
            O("L{d}:;\n", h->label);
            O("{s} = {s};\n", r, make_variant(b, w, index_of(nominal(w), "None"), 0, 0, e->lo).c);
        }
        O("L{d}:;\n", end);
        return V(w, r);
    }
    if (v.ty == T_lit_int) v = coerce(b, v, T_u64, e->lo);
    Decl *rd = want != NONE ? nominal_decl(want) : 0;
    Tys wa = rd ? kind_of(want)->nominal.args : NO_TYS;
    bool result = rd && rd == well.result;
    Ty et = result ? wa.v[1] : h->row.n == 1 ? h->row.v[0] : intern((Kind){ .kind = K_row, .tuple = h->row });
    Ty vt = v.ty == T_never ? (wa.n == 2 ? wa.v[0] : T_unit) : result ? wa.v[0] : v.ty;
    Ty rt = intern((Kind){ .kind = K_nominal, .nominal = { well.result, TYS(vt, et) } });
    Nominal *n = nominal(rt);
    size_t ok = index_of(n, "Ok"), bad = index_of(n, "Err");
    Str r = declare(b, rt, "t");
    u32 end = next();
    if (v.ty != T_never) {
        Op vv = coerce(b, v, vt, e->lo);
        O("{s}.tag = {d}; {s} = {s};\n", r, ok, fresh(b, rt, r, ok, &n->variants.v[ok].fields.v[0]), vv.c);
    }
    if (h->used) {
        O("goto L{d};\nL{d}:;\n{s}.tag = {d};\n", end, h->label, r, bad);
        Str f = n->variants.v[bad].fields.v[0].name;
        if (TAG(et) == K_row) O("{s}.u.v{d}.f_{s} = (bl_err){{ ec{d}, bl_fail }};\n", r, bad, f, h->label);
        else O("{s}.u.v{d}.f_{s} = *({s} *)bl_fail;\n", r, bad, f, ct(et));
        O("L{d}:;\n", end);
    }
    return V(rt, r);
}

static Op propagate(Body *b, Expr *e, Ty want) {
    Handlers hidden = hide_direct(b);
    Op v = expr(b, e->sub, calls(e->sub) ? want : NONE);
    show_again(b, hidden);
    if (v.fell || v.ty == T_never) return (Op){ .ty = v.ty, .c = v.c, .place = v.place };
    Op d = deref(v);
    Decl *nd = nominal_decl(d.ty);
    if (!nd || nd->item->kind != I_enum) return v;
    Op q = home(b, d);
    Nominal *n = nominal(d.ty);
    bool option = nd == well.option;
    if (!option && nd != well.result) return v;
    size_t good = index_of(n, option ? "Some" : "Ok"), bad = 1 - good;
    FieldInfo *g = &n->variants.v[good].fields.v[0];
    O("if ({s}.tag != {d}) {{\n", q.c, good);
    if (!option && (b->handlers.n > 0 || b->ret == NONE || nominal_decl(b->ret) != well.result)) {
        // a Result inside a function that fails: its error becomes the failure
        FieldInfo *f = &n->variants.v[bad].fields.v[0];
        fail_with(b, AT(f->ty, slot(d.ty, q.c, bad, f)));
    } else {
        if (b->ret == NONE) ERR(e->lo, "? in a closure without a known result");
        Op early;
        if (option) early = make_variant(b, b->ret, index_of(nominal(b->ret), "None"), 0, 0, e->lo);
        else {
            FieldInfo *f = &n->variants.v[bad].fields.v[0];
            Op err = AT(f->ty, slot(d.ty, q.c, bad, f));
            early = make_variant(b, b->ret, bad, &err, 1, e->lo);
        }
        return_with(b, early, e->lo);
    }
    O("}}\n");
    return AT(g->ty, slot(q.ty, q.c, good, g));
}

static Op or_default(Body *b, Expr *e, Ty want) {
    Expr *operand = e->default_.operand, *fallback = e->default_.fallback;
    Handler *h = open_handler(b);
    h->direct = operand->kind != E_block;
    Op v = expr(b, operand, calls(operand) ? want : NONE);
    b->handlers.n--;
    Res r = new_res(want);
    u32 end = next();
    next();
    Decl *d = nominal_decl(strip(v.ty));
    if (v.ty == T_never) {
    } else if (d && (d == well.option || d == well.result) && !v.fell) {
        Op q = home(b, deref(v));
        Nominal *n = nominal(q.ty);
        size_t good = index_of(n, d == well.option ? "Some" : "Ok");
        O("if ({s}.tag == {d}) {{\n", q.c, good);
        // the fallback may be an Option too: then the whole value stays one
        if (want != NONE && strip(want) == q.ty) store(b, &r, q, e->lo);
        else {
            FieldInfo *f = &n->variants.v[good].fields.v[0];
            store(b, &r, AT(f->ty, slot(q.ty, q.c, good, f)), e->lo);
        }
        O("goto L{d}; }}\n", end);
    } else {
        store(b, &r, v, e->lo);
        O("goto L{d};\n", end);
    }
    if (h->used) O("L{d}:;\n", h->label);
    Op z = expr(b, fallback, want_or(want, r.ty));
    store(b, &r, z, fallback->lo);
    O("L{d}:;\n", end);
    return finish(b, &r);
}

// ---- loops ----

static Loop new_loop(Body *b, Res *res) {
    Loop l = { .scopes = b->scopes.n, .res = res };
    l.brk = next();
    l.cont = next();
    return l;
}
static void test_into(Body *b, Pat *pat, Op v, bool own) {
    Test c = test_pat(b, pat, v, own);
    if (!eq(c.c, "true")) O("(void)({s});\n", c.c);
}

/// opens a C loop with the pattern bound; the caller closes it
static void enter_loop(Body *b, Pat *pat, Ty ann, Access access, Expr *start, Expr *end, u32 at) {
    Expr *le = end ? start : 0, *he = end;
    bool incl = false;
    if (start->kind == E_call && start->call.callee->kind == E_path && start->call.args.n == 2) {
        bool to = eq(start->call.callee->str, "std.iter.range"), through = eq(start->call.callee->str, "std.iter.range_inclusive");
        if (to || through) {
            le = start->call.args.v[0].value;
            he = start->call.args.v[1].value;
            incl = through;
        }
    }
    if (le) {
        if (calls_path(he, "std.iter.inclusive_bound")) {
            incl = true;
            he = he->call.args.v[0].value;
        }
        Op lo = deref(expr(b, le, ann));
        if (!simple(he)) lo = spill(b, lo);
        Op hi = deref(expr(b, he, ann != NONE ? ann : is_lit(lo.ty) ? NONE : lo.ty));
        Ty t = ann != NONE ? ann : !is_lit(lo.ty) ? lo.ty : !is_lit(hi.ty) ? hi.ty : T_u64;
        Ty wide = is_unsigned(lo.ty) && is_unsigned(hi.ty) && ann == NONE ? (bits(lo.ty) > bits(hi.ty) ? lo.ty : hi.ty) : t;
        if (!(is_unsigned(lo.ty) && is_unsigned(wide))) lo = coerce(b, lo, wide, at);
        if (!(is_unsigned(hi.ty) && is_unsigned(wide))) hi = coerce(b, hi, wide, at);
        Str i = fmt("i{d}", next());
        O("for ({s} {s} = {s}, {s}_end = {s}, {s}_on = {s} {s} {s}_end; {s}_on; ", ct(wide), i, lo.c, i, hi.c, i, i, incl ? "<=" : "<", i, i);
        if (incl) O("{s}_on = {s} != {s}_end, {s}++) {{\n", i, i, i, i); else O("{s}++, {s}_on = {s} < {s}_end) {{\n", i, i, i, i);
        if (pat->kind == P_wild) return;
        test_into(b, pat, AT(wide, tmp(b, wide, i).c), true);
        return;
    }
    Op src = deref(expr(b, start, NONE));
    KindTag k = TAG(src.ty);
    if (k == K_slice || k == K_array || vec_elem(src.ty) != NONE || is_bytes(src.ty)) {
        Op x = as_slice(b, src);
        Ty el = kind_of(x.ty)->elem;
        Op v = tmp(b, x.ty, x.c);
        Str i = fmt("i{d}", next());
        O("for (uint64_t {s} = 0; {s} < {s}.len; {s}++) {{\n", i, i, v.c, i);
        Op item = AT(el, fmt("{s}.ptr[{s}]", v.c, i));
        if (pat->kind == P_wild) return;
        if (access != MOVE && (access == MUT || !is_copy(el)) && pat->kind == P_name) {
            add_local(b, pat->name, el, fmt("(*{s})", pin(b, item)));
            return;
        }
        b->mut_pat = access == MUT;
        test_into(b, pat, item, access == MOVE);
        b->mut_pat = false;
        return;
    }
    // anything with `next`
    Op it = home(b, src);
    if (!find_impl(well.iter, it.ty, NO_BINDS)) ERR(at, "cannot loop over {s}", ty_name(src.ty));
    Op state = access == MUT ? it : AT(it.ty, tmp(b, it.ty, it.c).c);
    Inst *f = trait_inst(b, well.iter, NO_BINDS, S("next"), it.ty, NO_BINDS, at);
    O("for (;;) {{\n");
    Op q = home(b, emit_call(b, f, GIVEN({ .access = MUT, .op = state }), at));
    Nominal *n = nominal(q.ty);
    size_t some = index_of(n, "Some");
    O("if ({s}.tag != {d}) break;\n", q.c, some);
    FieldInfo *f0 = &n->variants.v[some].fields.v[0];
    if (pat->kind != P_wild) test_into(b, pat, AT(f0->ty, slot(q.ty, q.c, some, f0)), true);
}

static Op for_loop(Body *b, Expr *e, Ty want) {
    size_t mark = b->locals.n;
    Expr *otherwise = e->for_.otherwise;
    Res r = new_res(otherwise ? want : NONE);
    Loop l = new_loop(b, &r);
    Ty ann = e->for_.ty ? ty_of(&b->env, e->for_.ty) : NONE;
    enter_loop(b, e->for_.pat, ann, e->for_.access, e->for_.start, e->for_.end, e->lo);
    push(&b->loops, &l);
    expr(b, e->for_.body, NONE);
    b->loops.n--;
    O("L{d}:;\n}}\n", l.cont);
    b->locals.n = mark;
    if (otherwise) store(b, &r, expr(b, otherwise, want_or(want, r.ty)), otherwise->lo);
    if (l.used_brk) O("L{d}:;\n", l.brk);
    return !otherwise || r.ty == NONE ? NOTHING : finish(b, &r);
}

static Op loop(Body *b, Expr *e, Ty want) {
    size_t mark = b->locals.n;
    Locals state = { 0 };
    EACH(Init, i, e->loop.init) {
        Ty t = i->ty ? ty_of(&b->env, i->ty) : NONE;
        Op v = settle(b, expr(b, i->value, t), t, i->value->lo);
        Str c = declare(b, v.ty, "x");
        O("{s} = {s};\n", c, v.c);
        push(&state, { i->name, v.ty, c, 0 });
    }
    EACH(Local, x, state) push(&b->locals, *x);
    Res r = new_res(want);
    Loop l = new_loop(b, &r);
    l.state = state;
    push(&b->loops, &l);
    O("for (;;) {{\n");
    if (state.n > 0) {
        // a loop with state goes round again only by `continue(..)`; otherwise the body's value is the loop's
        Op v = expr(b, e->loop.body, want);
        if (v.ty != T_never) {
            l.used_brk = true;
            store(b, &r, v, e->loop.body->lo);
            O("goto L{d};\n", l.brk);
        }
    } else expr(b, e->loop.body, NONE);
    O("L{d}:;\n}}\n", l.cont);
    b->loops.n--;
    b->locals.n = mark;
    if (!l.used_brk) return GONE;
    O("L{d}:;\n", l.brk);
    return r.ty == NONE ? NOTHING : finish(b, &r);
}

static Op while_loop(Body *b, Expr *e) {
    size_t mark = b->locals.n;
    Loop l = new_loop(b, 0);
    push(&b->loops, &l);
    O("for (;;) {{\n");
    O("if (!({s})) break;\n", cond(b, e->while_.cond));
    expr(b, e->while_.body, NONE);
    O("L{d}:;\n}}\n", l.cont);
    b->loops.n--;
    b->locals.n = mark;
    if (l.used_brk) O("L{d}:;\n", l.brk);
    return NOTHING;
}

static Op go_on(Body *b, Expr *e) {
    if (b->loops.n == 0) ERR(e->lo, "continue outside a loop");
    Loop *l = LAST(b->loops);
    Strs vals = { 0 };
    for (size_t i = 0; i < e->list.n; i++) {
        Ty t = l->state.v[i].ty;
        Expr *x = e->list.v[i];
        push(&vals, tmp(b, t, coerce(b, expr(b, x, t), t, x->lo).c).c);
    }
    unwind(b, l->scopes, false);
    for (size_t i = 0; i < vals.n; i++) O("{s} = {s};\n", l->state.v[i].c, vals.v[i]);
    O("goto L{d};\n", l->cont);
    return GONE;
}

static Op break_out(Body *b, Expr *e) {
    if (b->loops.n == 0) ERR(e->lo, "break outside a loop");
    Loop *l = LAST(b->loops);
    Res *r = l->res;
    l->used_brk = true;
    if (e->sub) {
        Op op = expr(b, e->sub, r ? r->ty : NONE);
        if (r) store(b, r, op, e->sub->lo);
        if (op.ty == T_never) return GONE;
    } else if (r && (r->ty == NONE || r->ty == T_unit)) store(b, r, NOTHING, e->lo);
    unwind(b, l->scopes, false);
    O("goto L{d};\n", l->brk);
    return GONE;
}

static Op comprehension(Body *b, Expr *e, Ty want) {
    size_t mark = b->locals.n;
    Ty el = want != NONE ? elem_of(strip(want)) : NONE;
    Str r = fmt("t{d}", next());
    size_t at = b->out.n;
    Ty ann = e->comprehension.ty ? ty_of(&b->env, e->comprehension.ty) : NONE;
    enter_loop(b, e->comprehension.pat, ann, VIEW, e->comprehension.source, e->comprehension.end, e->lo);
    if (e->comprehension.filter) O("if ({s}) {{\n", cond(b, e->comprehension.filter));
    Op v = settle(b, expr(b, e->comprehension.item, el), el, e->lo);
    Ty vt = vec_of(v.ty);
    Op q = home(b, v);
    O("bl_push(&{s}, {s}, sizeof({s}));\n", r, addr(b, q), ct(v.ty));
    if (e->comprehension.filter) O("}}\n");
    O("}}\n");
    b->locals.n = mark;
    add(&b->decls, "{s} {s};\n", ct(vt), r);
    Str tail = dup(from(str(&b->out), at));
    b->out.n = at;
    O("memset(&{s}, 0, sizeof {s});\n{s}", r, r, tail);
    return V(vt, r);
}

// ---- building values ----

static size_t index_of(Nominal *n, const char *name) {
    for (size_t i = 0; i < n->variants.n; i++) if (eq(n->variants.v[i].name, name)) return i;
    return 0;
}
static size_t variant_of(Body *b, Ty t0, Str name, u32 at) {
    Ty t = strip(t0);
    Decl *d = nominal_decl(t);
    if (d && d->item->kind == I_enum) for (size_t i = 0; i < d->item->enum_.n; i++) if (eq(d->item->enum_.v[i].name, name)) return i;
    ERR(at, "{s} has no variant {s}", ty_name(t), name);
}

/// Field `f` of variant `i` of the enum at `c`. A field that would hold its own enum again is behind a pointer.
static Str slot(Ty t, Str c, size_t i, FieldInfo *f) { return fmt(boxed(strip(t), f->ty) ? "(*{s}.u.v{d}.f_{s})" : "{s}.u.v{d}.f_{s}", c, i, f->name); }
/// The same place in a value being built: makes room first.
static Str fresh(Body *b, Ty t, Str c, size_t i, FieldInfo *f) {
    if (boxed(t, f->ty)) O("{s}.u.v{d}.f_{s} = bl_alloc(sizeof({s}));\n", c, i, f->name, ct(f->ty));
    return slot(t, c, i, f);
}

/// `e` as it means where a definition was written, not here
static Op in_env(Body *b, Env env, Expr *e, Ty t) {
    Env was = b->env;
    Locals locals = b->locals;
    Body *parent = b->parent;
    b->env = env;
    b->locals = (Locals){ 0 };
    b->parent = 0;
    Op r = coerce(b, expr(b, e, t), t, e->lo);
    b->env = was;
    b->locals = locals;
    b->parent = parent;
    return r;
}

static Op make_variant(Body *b, Ty t, size_t i, const Op *ops, size_t n, u32 at) {
    Nominal *nom = nominal(t);
    VariantInfo *v = &nom->variants.v[i];
    Str r = declare(b, t, "t");
    Strs vals = { 0 };
    for (size_t k = 0; k < n; k++) push(&vals, coerce(b, ops[k], v->fields.v[k].ty, at).c);
    O("{s}.tag = {d};\n", r, i);
    for (size_t k = 0; k < n; k++) O("{s} = {s};\n", fresh(b, t, r, i, &v->fields.v[k]), vals.v[k]);
    for (size_t k = n; k < v->fields.n; k++) {
        FieldInfo *f = &v->fields.v[k];
        if (!f->def) ERR(at, "{s} needs {s}", v->name, f->name);
        Op op = in_env(b, nom->env, f->def, f->ty);
        O("{s} = {s};\n", fresh(b, t, r, i, f), op.c);
    }
    return V(t, r);
}

static Binds open_binds(Generics g) {
    Binds l = { 0 };
    EACH(Generic, x, g) push(&l, { x->name, NONE });
    return l;
}
static Tys closed(Body *b, Binds binds, Decl *d, u32 at) {
    Tys out = { 0 };
    EACH(Bind, x, binds) {
        if (x->ty == NONE) ERR(at, "cannot tell the type arguments of {s}", d->full);
        push(&out, x->ty);
    }
    return out;
}

/// `Option.Some(x)`: work out the enum's type arguments, then build it
static Op call_variant(Body *b, Decl *d, Ty t, size_t i, PassedArgs args, Ty want, u32 at) {
    Variant *v = &d->item->enum_.v[i];
    if (t == NONE && want != NONE && nominal_decl(strip(want)) == d) t = strip(want);
    if (t == NONE && d->item->generics.n == 0) t = nominal_ty(d, NO_TYS, b->env.from.file, at);
    if (args.n > v->fields.n) ERR(at, "too many values for {s}", v->name);
    if (t != NONE) {
        Nominal *n = nominal(t);
        Exprs xs = { 0 };
        Tys ws = { 0 };
        for (size_t k = 0; k < args.n; k++) {
            push(&xs, args.v[k].value);
            push(&ws, n->variants.v[i].fields.v[k].ty);
        }
        return make_variant(b, t, i, expr_list(b, xs, &ws, NONE), args.n, at);
    }
    Binds binds = open_binds(d->item->generics);
    Env env = decl_env(d);
    Op *ops = alloc(args.n * sizeof(Op));
    for (size_t k = 0; k < args.n; k++) {
        ops[k] = settle(b, expr(b, args.v[k].value, NONE), NONE, args.v[k].value->lo);
        if (ops[k].ty == T_never) return GONE;
        if (!unify(&env, binds, v->fields.v[k].ty, ops[k].ty)) ERR(at, "value {d} of {s}", k, v->name);
    }
    return make_variant(b, nominal_ty(d, closed(b, binds, d, at), b->env.from.file, at), i, ops, args.n, at);
}

/// `t` as a type, or NONE when some name in it is not known yet
static Ty try_ty(const Env *env, const Type *t) {
    u32 file = err_file, at = err_at;
    Str msg = err_msg;
    Guard g;
    guard(&g);
    if (!setjmp(g.at)) {
        Ty r = ty_of(env, t);
        unguard(&g);
        return r;
    }
    err_file = file;
    err_at = at;
    err_msg = msg;
    return NONE;
}

static Op construct(Body *b, Expr *e, Ty want) {
    Expr *h = e->construct.head;
    Fields fields = e->construct.fields;
    Ty t = NONE;
    Decl *decl = 0;
    i64 variant = -1;
    if (h->kind == E_implicit) {
        if (want == NONE) ERR(e->lo, ".{{..}} with no type");
        t = strip(want);
        decl = nominal_decl(t);
        if (!decl) ERR(e->lo, ".{s}{{..}} as {s}", h->str, ty_name(t));
        if (h->str.n > 0) variant = (i64)variant_of(b, t, h->str, e->lo);
    } else {
        Val v = head(b, h, want);
        if (v.kind != V_type && v.kind != V_variant && v.kind != V_ty) ERR(e->lo, "this cannot be built with braces");
        t = v.ty;
        decl = v.kind == V_ty ? nominal_decl(t) : v.decl;
        if (!decl) ERR(e->lo, "cannot build {s}", ty_name(t));
        if (v.kind == V_variant) variant = (i64)v.index;
    }
    if (t == NONE && want != NONE && nominal_decl(strip(want)) == decl) t = strip(want);
    if (t == NONE && decl->item->generics.n == 0) t = nominal_ty(decl, NO_TYS, b->env.from.file, e->lo);
    if (variant < 0 && decl->item->kind != I_struct) ERR(e->lo, "{s} is not a struct", decl->full);
    StructFields written = variant >= 0 ? decl->item->enum_.v[variant].fields : decl->item->struct_;
    Op *ops = alloc(fields.n * sizeof(Op));
    Env env = decl_env(decl);
    Binds binds = open_binds(decl->item->generics);
    for (size_t i = 0; i < fields.n; i++) {
        Field *f = &fields.v[i];
        size_t at = 0;
        while (at < written.n && !eq(written.v[at].name, f->name)) at++;
        if (at == written.n) ERR(f->lo, "{s} has no field {s}", decl->full, f->name);
        Ty ft;
        if (t != NONE) {
            Nominal *n = nominal(t);
            ft = (variant >= 0 ? n->variants.v[variant].fields : n->fields).v[at].ty;
        } else {
            Env e2 = env;
            e2.binds = binds;
            ft = try_ty(&e2, written.v[at].ty);
        }
        ops[i] = settle(b, expr(b, f->value, ft), ft, f->value->lo);
        if (ops[i].ty == T_never) return GONE;
        if (t == NONE) unify(&env, binds, written.v[at].ty, ops[i].ty);
        if (ops[i].place) for (size_t k = i + 1; k < fields.n; k++) if (!simple(fields.v[k].value)) { ops[i] = spill(b, ops[i]); break; }
    }
    Op old = e->construct.update ? home(b, deref(expr(b, e->construct.update, t))) : NO_VALUE;
    if (t == NONE) t = old.c.p ? old.ty : nominal_ty(decl, closed(b, binds, decl, e->lo), b->env.from.file, e->lo);
    Nominal *n = nominal(t);
    Str r = declare(b, t, "t");
    if (old.c.p) O("{s} = {s};\n", r, old.c);
    if (variant >= 0) O("{s}.tag = {d};\n", r, variant);
    FieldInfos infos = variant >= 0 ? n->variants.v[variant].fields : n->fields;
    EACH(FieldInfo, f, infos) {
        size_t k = 0;
        while (k < fields.n && !eq(fields.v[k].name, f->name)) k++;
        Str c;
        if (k < fields.n) c = coerce(b, ops[k], f->ty, e->lo).c;
        else {
            if (old.c.p) continue;
            if (!f->def) ERR(e->lo, "{s} needs {s}", decl->full, f->name);
            c = in_env(b, n->env, f->def, f->ty).c;
        }
        O("{s} = {s};\n", variant >= 0 ? fresh(b, t, r, (size_t)variant, f) : fmt("{s}.f_{s}", r, f->name), c);
    }
    return V(t, r);
}

/// a type must flow into this expression before it means anything
static bool needs_type(const Expr *e) {
    switch (e->kind) {
        case E_closure: case E_implicit: case E_list: case E_char: return true;
        case E_int: return e->int_.suffix.n == 0;
        case E_float: return e->float_.suffix.n == 0;
        case E_call: {
            const Expr *c = e->call.callee;
            if (c->kind == E_implicit) return true;
            if (c->kind != E_path || e->call.targs.n > 0) return false;
            return (e->call.args.n == 0 && ends(c->str, ".new")) || ends(c->str, ".with_capacity");
        }
        case E_construct: return e->construct.head->kind == E_implicit;
        case E_block: return e->block.tail && needs_type(e->block.tail);
        case E_if: return needs_type(e->if_.then);
        case E_match: return e->match.arms.n > 0 && needs_type(e->match.arms.v[0].body);
        case E_unary: return needs_type(e->unary.operand);
        case E_binary: return needs_type(e->binary.lhs) && needs_type(e->binary.rhs);
        case E_tuple: EACH(Expr *, x, e->list) if (needs_type(*x)) return true; return false;
        case E_path: return ends(e->str, ".None");
        case E_move: return needs_type(e->sub);
        default: return false;
    }
}

static Op list(Body *b, Expr *e, Ty want) {
    Exprs xs = e->list;
    Ty w = want != NONE ? strip(want) : NONE;
    Kind *k = w != NONE ? kind_of(w) : 0;
    if (xs.n == 0) {
        if (!k) ERR(e->lo, "[] with no type");
        if (k->kind == K_slice) return V(w, fmt("(({s}){{ 0, 0 }})", ct(w)));
        if (k->kind == K_nominal && vec_elem(w) == NONE) {
            // Map, Set
            Decl *d = decl_named(fmt("{s}.new", k->nominal.decl->full));
            if (!d) ERR(e->lo, "[] as {s}", ty_name(w));
            return call_decl(b, d, k->nominal.args, NO_ARGS, NO_LABELS, w, e->lo);
        }
        Str r = declare(b, w, "t");
        O("memset(&{s}, 0, sizeof {s});\n", r, r);
        return V(w, r);
    }
    if (k && k->kind == K_nominal && k->nominal.args.n == 1 && vec_elem(w) == NONE) {
        Decl *ins = decl_named(fmt("{s}.insert", k->nominal.decl->full));
        if (ins) {
            // a Set
            Decl *make = decl_named(fmt("{s}.new", k->nominal.decl->full));
            if (!make) ERR(e->lo, "[..] as {s}", ty_name(w));
            Op set = home(b, call_decl(b, make, k->nominal.args, NO_ARGS, NO_LABELS, w, e->lo));
            EACH(Expr *, x, xs) call_decl(b, ins, k->nominal.args, GIVEN({ .access = MUT, .op = set }, { .access = MOVE, .e = *x }), NO_LABELS, NONE, (*x)->lo);
            return set;
        }
    }
    Ty el = w != NONE ? elem_of(w) : NONE;
    if (el == NONE && xs.n > 1) {
        bool vague_ = false;
        EACH(Expr *, x, xs) vague_ = vague_ || needs_type(*x);
        // `[Option<T>.None, .Some(..)]`: the elements that say their type speak for the rest
        if (vague_) EACH(Expr *, y, xs) if (el == NONE && (!needs_type(*y) || (*y)->kind == E_path)) el = type_only(b, *y);
    }
    Op *ops = expr_list(b, xs, 0, el);
    for (size_t i = 0; i < xs.n && el == NONE; i++) if (!is_lit(ops[i].ty) && ops[i].ty != T_never) el = ops[i].ty;
    for (size_t i = 0; i < xs.n; i++) {
        ops[i] = settle(b, ops[i], el, xs.v[i]->lo);
        if (el == NONE) el = ops[i].ty;
    }
    if (k && k->kind == K_array) {
        Str r = declare(b, w, "t");
        for (size_t i = 0; i < xs.n; i++) O("{s}.v[{d}] = {s};\n", r, i, ops[i].c);
        return AT(w, r);
    }
    bool slice = k && k->kind == K_slice;
    Ty t = slice || (k && k->kind == K_nominal && vec_elem(w) != NONE) ? w : vec_of(el);
    Str r = declare(b, t, "t");
    const char *dot = slice ? "" : ".f_items";
    O("{s}{s}.ptr = bl_alloc({d} * sizeof({s})); {s}{s}.len = {d};\n", r, dot, xs.n, ct(el), r, dot, xs.n);
    if (!slice) O("{s}{s}.cap = {d};\n", r, dot, xs.n);
    for (size_t i = 0; i < xs.n; i++) O("{s}{s}.ptr[{d}] = {s};\n", r, dot, i, ops[i].c);
    return V(t, r);
}

static Op repeat(Body *b, Expr *e, Ty want) {
    Ty w = want != NONE ? strip(want) : NONE, el = w != NONE ? elem_of(w) : NONE;
    u64 len = e->repeat.len;
    Expr *value = e->repeat.value;
    Op v = settle(b, expr(b, value, el), el, e->lo);
    if (w != NONE && vec_elem(w) != NONE) {
        Str r = declare(b, w, "t");
        Op vv = tmp(b, v.ty, v.c);
        O("{s}.f_items.len = {s}.f_items.cap = {d}; {s}.f_items.ptr = bl_alloc({d} * sizeof({s}));\nfor (uint64_t i = 0; i < {d}; i++) {s}.f_items.ptr[i] = {s};\n", r, r, len, r, len, ct(v.ty), len, r, cloned(b, vv));
        return V(w, r);
    }
    Ty t = intern((Kind){ .kind = K_array, .array = { v.ty, len } });
    Str r = declare(b, t, "t");
    if (value->kind == E_int && value->int_.value == 0) O("memset(&{s}, 0, sizeof {s});\n", r, r);
    else {
        Op vv = tmp(b, v.ty, v.c);
        O("for (uint64_t i = 0; i < {d}; i++) {s}.v[i] = {s};\n", len, r, cloned(b, vv));
    }
    return AT(t, r);
}

static Op format(Body *b, Parts parts) {
    Str r = declare(b, T_str, "s");
    O("{s} = (bl_str){{ 0, 0, 0 }};\n", r);
    EACH(Part, p, parts) {
        if (!p->hole) { O("bl_str_push(&{s}, (bl_str){{ (uint8_t *){s}, {d}, 0 }});\n", r, cstr_of(p->text), p->text.n); continue; }
        Op v = settle(b, deref(expr(b, p->hole, NONE)), NONE, p->hole->lo);
        if (v.ty == T_never) return v;
        if (v.ty == T_str) O("bl_str_push(&{s}, {s});\n", r, v.c);
        else trait_call(b, well.show, "show", v.ty, (Op[2]){ v, AT(T_str, r) }, 2, p->hole->lo);
    }
    return V(T_str, r);
}

// ---- what a written name or path is ----

static Val member(Body *b, Val v, Str name, u32 at);

static Val members(Body *b, Val v, Str rest, u32 at) {
    while (rest.n > 0) {
        i64 dot = find(rest, '.');
        v = member(b, v, dot < 0 ? rest : cut(rest, 0, (size_t)dot), at);
        rest = dot < 0 ? S("") : from(rest, (size_t)dot + 1);
    }
    return v;
}
static Val decl_val(Decl *d, Tys owner) {
    if (d->item->kind == I_func) return VAL(V_func, .decl = d, .targs = owner.n > 0 && owner.n == d->item->generics.n ? owner : NO_TYS);
    if (d->item->kind == I_const) return VAL_OP(constant(d));
    return VAL(V_type, .decl = d);
}

static Val path_val(Body *b, Str p, u32 at, Ty want) {
    i64 dot = find(p, '.');
    Str first = dot < 0 ? p : cut(p, 0, (size_t)dot), rest = dot < 0 ? S("") : from(p, (size_t)dot + 1);
    Local l;
    if (find_local(b, first, 0, &l)) return members(b, VAL_OP(AT(l.ty, l.c)), rest, at);
    Bind *x = env_find(&b->env, first);
    if (x && x->ty != NONE) return members(b, VAL_TY(x->ty), rest, at);
    if (eq(first, "Self") && b->env.self != NONE) return members(b, VAL_TY(b->env.self), rest, at);
    Hit hit;
    if (look(&b->env, p, &hit)) return members(b, decl_val(hit.decl, NO_TYS), hit.rest, at);
    Ty t = prim(first);
    if (t != NONE) return members(b, VAL_TY(t), rest, at);
    if (want != NONE && dot < 0 && is_upper(p.p[0])) {
        Ty w = strip(want);
        Decl *d = nominal_decl(w);
        if (d && d->item->kind == I_enum) for (size_t i = 0; i < d->item->enum_.n; i++) {
            if (eq(d->item->enum_.v[i].name, p)) return VAL_AS(V_variant, w, .decl = d, .index = i);
        }
    }
    ERR(at, "unknown name {s}", p);
}
static bool is_name(const Expr *e) { return e->kind == E_path || e->kind == E_applied || e->kind == E_field; }

static Tys written_tys(Body *b, Types l) {
    Tys out = { 0 };
    EACH(Type *, t, l) push(&out, ty_of(&b->env, *t));
    return out;
}
static Val head(Body *b, Expr *e, Ty want) {
    if (e->kind == E_path) return path_val(b, e->str, e->lo, want);
    if (e->kind == E_applied) {
        Val v = head(b, e->applied.base, NONE);
        Tys targs = written_tys(b, e->applied.targs);
        if (v.kind == V_func) return VAL(V_func, .decl = v.decl, .targs = targs);
        if (v.kind != V_type) ERR(e->lo, "type arguments here");
        ItemKind k = v.decl->item->kind;
        Val r = VAL(V_type, .decl = v.decl);
        if (k == I_struct || k == I_enum || k == I_alias) r.ty = nominal_ty(v.decl, targs, b->env.from.file, e->lo);
        return r;
    }
    if (e->kind == E_field) {
        Expr *base = e->field.base;
        return member(b, is_name(base) ? head(b, base, NONE) : VAL_OP(expr(b, base, NONE)), e->field.name, e->lo);
    }
    return VAL_OP(expr(b, e, want));
}

static Str builtin_ns(Ty t) {
    Kind *k = kind_of(t);
    switch (k->kind) {
        case K_int: case K_float: return fmt("std.{s}", ty_name(t));
        case K_bool: return S("std.bool");
        case K_str: return S("std.text");
        case K_slice: case K_array: return S("std.slice");
        case K_buf: return S("std.buf");
        case K_simd: return fmt("std.simd.{s}x{d}", ty_name(k->simd.lane), k->simd.width);
        default: return NIL;
    }
}

/// the op `name` of a trait that bounds the type parameter `t` fills
static bool bound_op(Body *b, Ty t, Str name, Val *out) {
    EACH(Generic, g, b->env.generics) {
        Bind *x = env_find(&b->env, g->name);
        if (!x || x->ty != t) continue;
        EACH(Type *, y, g->bounds) {
            Type *bd = *y;
            if (bd->kind != W_path) continue;
            Str n = bd->path.name;
            while (starts(n, "?")) n = from(n, 1);
            Hit hit;
            if (!look(&b->env, n, &hit) || hit.decl->item->kind != I_trait) continue;
            EACH(Item *, op, hit.decl->item->trait) if (eq((*op)->name, name)) {
                *out = VAL_AS(V_trait_op, t, .decl = hit.decl, .targs = written_tys(b, bd->path.args), .item = *op);
                return true;
            }
        }
    }
    return false;
}

static Op field(Body *b, Op op, Str name) {
    op = deref(op);
    Kind *k = kind_of(op.ty);
    switch (k->kind) {
        case K_nominal:
            if (k->nominal.decl->item->kind != I_struct) return NO_VALUE;
            EACH(FieldInfo, f, nominal(op.ty)->fields) if (eq(f->name, name)) {
                Op h = home(b, op);
                return (Op){ .ty = f->ty, .c = fmt("{s}.f_{s}", h.c, f->name), .place = true, .konst = h.konst };
            }
            if (eq(name, "len")) {
                Op x = as_slice(b, op);
                if (x.c.p) return V(T_u64, fmt("{s}.len", x.c));
            }
            return NO_VALUE;
        case K_tuple: {
            u64 i;
            if (!parse_u64(name, 10, &i) || i >= k->tuple.n) return NO_VALUE;
            Op h = home(b, op);
            return (Op){ .ty = k->tuple.v[i], .c = fmt("{s}.f_{d}", h.c, i), .place = true, .konst = h.konst };
        }
        case K_str: case K_slice: case K_buf: return eq(name, "len") ? AT(T_u64, fmt("{s}.len", home(b, op).c)) : NO_VALUE;
        case K_array: return eq(name, "len") ? V(T_u64, fmt("((uint64_t){d})", k->array.len)) : NO_VALUE;
        default: return NO_VALUE;
    }
}

static Val member(Body *b, Val v, Str name, u32 at) {
    if (v.kind == V_op) {
        Op r = field(b, v.op, name);
        if (!r.c.p) ERR(at, "{s} has no field {s}", ty_name(v.op.ty), name);
        return VAL_OP(r);
    }
    u32 file = b->env.from.file;
    Decls *ts = map_get(&trait_ops, name);
    if (v.kind == V_type) {
        Decl *d = v.decl;
        Item *it = d->item;
        if (it->kind == I_enum) for (size_t i = 0; i < it->enum_.n; i++) if (eq(it->enum_.v[i].name, name)) return VAL_AS(V_variant, v.ty, .decl = d, .index = i);
        if (it->kind == I_trait) EACH(Item *, y, it->trait) if (eq((*y)->name, name)) return VAL(V_trait_op, .decl = d, .item = *y);
        if (it->kind == I_service) for (size_t i = 0; i < it->service.members.n; i++) {
            Item *y = it->service.members.v[i];
            if (y->kind == I_func && eq(y->name, name)) return VAL(V_service_op, .decl = d, .item = y, .index = i);
        }
        if (v.ty != NONE) return member(b, VAL_TY(v.ty), name, at);
        Decl *x = name_in(file, fmt("{s}.{s}", d->full, name));
        if (x) return decl_val(x, NO_TYS);
        if ((it->kind == I_struct || it->kind == I_enum) && it->generics.n == 0 && ts) EACH(Decl *, tr, *ts) {
            Ty t = nominal_ty(d, NO_TYS, file, at);
            if (find_impl(*tr, t, NO_BINDS)) return member(b, VAL_TY(t), name, at);
        }
        ERR(at, "{s} has no {s}", d->full, name);
    }
    if (v.kind == V_ty) {
        Ty t = v.ty;
        Kind *k = kind_of(t);
        Decl *d = nominal_decl(t);
        if (d && d->item->kind == I_enum) for (size_t i = 0; i < d->item->enum_.n; i++) if (eq(d->item->enum_.v[i].name, name)) return VAL_AS(V_variant, t, .decl = d, .index = i);
        // a bound of the parameter this type fills comes first
        Val r;
        if (bound_op(b, t, name, &r)) return r;
        Str ns = d ? d->full : builtin_ns(t);
        Decl *x = ns.p ? name_in(file, fmt("{s}.{s}", ns, name)) : 0;
        if (x) return decl_val(x, d ? k->nominal.args : NO_TYS);
        if (ts) EACH(Decl *, tr, *ts) if (find_impl(*tr, t, NO_BINDS)) {
            EACH(Item *, y, (*tr)->item->trait) if (eq((*y)->name, name)) return VAL_AS(V_trait_op, t, .decl = *tr, .item = *y);
        }
        ERR(at, "{s} has no {s}", ty_name(t), name);
    }
    return member(b, VAL_OP(value_of(b, v, 0, NONE)), name, at);
}

static Op inst_value(Inst *x) {
    Sig sig = { .ret = x->ret };
    EACH(PInfo, p, x->params) push(&sig.params, { p->access, p->ty });
    return (Op){ .ty = intern((Kind){ .kind = K_func, .sig = sig }), .c = fmt("((bl_fn){s})", x->cname), .inst = x };
}
/// the signature `want` asks for, or null
static Sig *wanted_sig(Ty want) {
    if (want == NONE) return 0;
    Kind *k = kind_of(strip(want));
    return k->kind == K_closure || k->kind == K_func ? &k->sig : 0;
}

static Op value_of(Body *b, Val v, Expr *e, Ty want) {
    u32 at = e ? e->lo : 0;
    Sig *sig = wanted_sig(want);
    switch (v.kind) {
        case V_op: return v.op;
        case V_variant: {
            Variant *x = &v.decl->item->enum_.v[v.index];
            EACH(StructField, f, x->fields) if (!f->def) ERR(at, "variant {s} as a function", x->name);
            return call_variant(b, v.decl, v.ty, v.index, (PassedArgs){ 0 }, want, at);
        }
        case V_func: {
            // a function as a value: its type arguments come from what is wanted
            Fn *f = &v.decl->item->func;
            Env env = decl_env(v.decl);
            Binds binds = open_binds(v.decl->item->generics);
            for (size_t i = 0; i < binds.n && i < v.targs.n; i++) binds.v[i].ty = v.targs.v[i];
            if (sig) {
                for (size_t i = 0; i < f->params.n && i < sig->params.n; i++) unify(&env, binds, f->params.v[i].ty, sig->params.v[i].ty);
                if (f->ret) unify(&env, binds, f->ret, sig->ret);
            }
            env.binds = binds;
            return inst_value(instance(v.decl->item, env, v.decl->full, 0, 0));
        }
        case V_trait_op: {
            Ty self = v.ty;
            Params ps = v.item->func.params;
            if (self == NONE && sig) for (size_t i = 0; i < ps.n; i++) if (ps.v[i].ty->kind == W_path && eq(ps.v[i].ty->path.name, "Self")) self = sig->params.v[i].ty;
            if (self == NONE) ERR(at, "whose {s}?", v.item->name);
            return inst_value(trait_inst(b, v.decl, NO_BINDS, v.item->name, self, NO_BINDS, at));
        }
        case V_type: ERR(at, "{s} is not a value", v.decl->full);
        case V_ty: ERR(at, "{s} is not a value", ty_name(v.ty));
        case V_service_op: ERR(at, "{s}.{s} as a value", v.decl->full, v.item->name);
    }
    die("value_of");
}

// ---- calls ----

static Givens given(PassedArgs args) {
    Givens out = { 0 };
    EACH(PassedArg, x, args) push(&out, { .access = x->access, .e = x->value });
    return out;
}
static bool rest_simple(Givens args, size_t lo) {
    for (size_t i = lo; i < args.n; i++) if (args.v[i].e && !simple(args.v[i].e)) return false;
    return true;
}
static bool is_given(Givens args, size_t i) { return i < args.n && (args.v[i].e || args.v[i].op.c.p); }

static Str pass_arg(Body *b, Given x, Access access, Ty t, bool rest_is_simple, u32 at) {
    u32 pos = x.e ? x.e->lo : at;
    Op op = x.op;
    if (!op.c.p) {
        Kind *k = kind_of(strip(t));
        op = x.e->kind == E_closure ? closure(b, x.e->closure, k->kind == K_closure ? &k->sig : 0, pos, false) : expr(b, x.e, t);
    }
    if (op.ty == T_never) {
        Str v = declare(b, t, "dead");
        return by_address(access, t) ? fmt("&{s}", v) : v;
    }
    if (access == MUT) {
        if (TAG(op.ty) == K_view && TAG(t) != K_view) op = deref(op);
        return addr(b, op.ty == t ? op : home(b, coerce(b, op, t, pos)));
    }
    op = coerce(b, op, t, pos);
    if (by_address(access, t)) return addr(b, op);
    return rest_is_simple ? op.c : spill(b, op).c;
}

/// arguments are in: write the call and send a failure on its way
static Op finish_call(Body *b, Buf *text, bool some, Strs cs, Ty ret, bool fallible, Tys row, bool open) {
    const char *sep = some ? ", " : "";
    if (fallible) {
        Str r = declare(b, ret, "t");
        add(text, "{s}&{s}", sep, r);
        EACH(Str, c, cs) add(text, ", {s}", *c);
        Str c = fmt("e{d}", next());
        add(&b->decls, "uint32_t {s};\n", c);
        O("{s} = {s});\nif ({s}) {{\n", c, str(text), c);
        raise_(b, c, row, open);
        O("}}\n");
        if (ret == T_never) { O("__builtin_unreachable();\n"); return GONE; }
        return (Op){ .ty = ret, .c = r, .fell = true };
    }
    EACH(Str, c, cs) { add(text, "{s}{s}", sep, *c); sep = ", "; }
    if (ret == T_unit || ret == T_never) {
        O("{s});\n", str(text));
        if (ret == T_unit) return NOTHING;
        O("__builtin_unreachable();\n");
        return GONE;
    }
    return tmp(b, ret, fmt("{s})", str(text)));
}

static Op call_value(Body *b, Op op, Givens args, u32 at) {
    op = deref(op);
    Kind *k = kind_of(op.ty);
    bool clo = k->kind == K_closure;
    if (!clo && k->kind != K_func) ERR(at, "{s} cannot be called", ty_name(op.ty));
    Sig *sig = &k->sig;
    if (sig->params.n != args.n) ERR(at, "{d} arguments for {d}", args.n, sig->params.n);
    Strs cs = { 0 };
    for (size_t i = 0; i < args.n; i++) push(&cs, pass_arg(b, args.v[i], sig->params.v[i].access, sig->params.v[i].ty, rest_simple(args, i + 1), at));
    Buf text = { 0 };
    add(&text, "(({s}){s}{s})(", sig_c(sig, clo), op.c, clo ? ".fn" : "");
    if (clo) add(&text, "{s}.env", op.c);
    return finish_call(b, &text, clo, cs, sig->ret, sig->fails, NO_TYS, true);
}

/// Call an instance: evaluate what is left, fill defaults, hand over evidence.
static Op emit_call(Body *b, Inst *x, Givens args, u32 at) {
    Strs cs;
    size_t m = x->needs.n;
    sized(&cs, m + x->params.n);
    Tys row = { 0 };
    EACH(Ty, t, x->row) push(&row, *t);
    bool open = false;
    for (size_t i = 0; i < x->params.n; i++) {
        PInfo *p = &x->params.v[i];
        if (!is_given(args, i)) {
            if (!x->f->params.v[i].def) ERR(at, "{s} needs {s}", x->title, p->name);
            Op op = in_env(b, x->env, x->f->params.v[i].def, p->ty);
            cs.v[m + i] = pass_arg(b, (Given){ .op = op }, p->access, p->ty, true, at);
            continue;
        }
        RowInfo *was = b->last_row;
        b->last_row = args.v[i].op.c.p ? map_get(&b->closure_rows, args.v[i].op.c) : 0;
        cs.v[m + i] = pass_arg(b, args.v[i], p->access, p->ty, rest_simple(args, i + 1), at);
        if (TAG(p->ty) == K_closure && x->f->forwards) {
            if (b->last_row) {
                EACH(Ty, t, b->last_row->row) add_row(&row, *t);
                open = open || b->last_row->open;
            } else open = true;
        }
        b->last_row = was;
    }
    for (size_t i = 0; i < m; i++) cs.v[i] = evidence(b, x->needs.v[i], at);
    Buf text = { 0 };
    add(&text, "{s}(", x->cname);
    return finish_call(b, &text, false, cs, x->ret, x->fallible, row, open);
}

static bool mentions(const Type *t, const char *name);
static bool any_mentions(TArgs ps, const Type *ret, const char *name) {
    EACH(TArg, q, ps) if (mentions(q->ty, name)) return true;
    return ret && mentions(ret, name);
}
static bool mentions(const Type *t, const char *name) {
    switch (t->kind) {
        case W_path: if (eq(t->path.name, name)) return true; EACH(Type *, x, t->path.args) if (mentions(*x, name)) return true; return false;
        case W_slice: case W_view: case W_buf: case W_dyn: return mentions(t->elem, name);
        case W_array: return mentions(t->array.elem, name);
        case W_tuple: EACH(Type *, x, t->tuple) if (mentions(*x, name)) return true; return false;
        case W_closure: case W_func: return any_mentions(t->sig.params, t->sig.ret, name);
        case W_simd: return eq(t->simd.lane, name);
        default: return false;
    }
}
/// A call whose own type arguments show only in its result, such as `Ordinal.of(0)`.
static bool vague(Body *b, const Expr *e) {
    if (e->kind == E_propagate || e->kind == E_move) return vague(b, e->sub);
    bool is_call = e->kind == E_call;
    if (is_call ? e->call.targs.n > 0 || e->call.callee->kind != E_path : e->kind != E_path) return false;
    Str p = is_call ? e->call.callee->str : e->str;
    i64 dot = find(p, '.');
    if (dot < 0 && !is_call) return false;
    Str first = dot < 0 ? p : cut(p, 0, (size_t)dot);
    Hit hit;
    if (is_local(b, first) || (is_call && env_find(&b->env, first)) || !look(&b->env, p, &hit)) return false;
    Item *it = hit.decl->item;
    // `Memo.Fresh`, a variant without fields of a generic enum
    if (!is_call) return it->kind == I_enum && it->generics.n > 0 && hit.rest.n > 0;
    if (it->kind == I_func && hit.rest.n == 0) EACH(Generic, g, it->generics) {
        char *name = alloc(g->name.n + 1);
        memcpy(name, g->name.p, g->name.n);
        bool seen = false;
        EACH(Param, q, it->func.params) seen = seen || mentions(q->ty, name);
        EACH(Str, n, it->func.fails) seen = seen || eq(*n, g->name);
        if (!seen) return true;
    }
    if (it->kind == I_trait) EACH(Item *, op, it->trait) if (eq((*op)->name, hit.rest)) {
        EACH(Param, q, (*op)->func.params) if (mentions(q->ty, "Self")) return false;
        return true;
    }
    return false;
}

static bool any_open(Binds l) { EACH(Bind, x, l) if (x->ty == NONE) return true; return false; }

/// Find the type arguments of a call. Arguments that carry their own type go first, then the wanted
/// result, then literals and closures. Anything evaluated on the way is kept in `args`.
static void infer(Body *b, const Env *env, Binds binds, Params params, const Type *ret, Givens args, Ty want, u32 at) {
    if (!any_open(binds)) return;
    Env e2 = *env;
    e2.binds = binds;
    for (size_t i = 0; i < args.n; i++) {
        Param *p = &params.v[i];
        Given *x = &args.v[i];
        if (!x->op.c.p) {
            if (needs_type(x->e) || vague(b, x->e)) continue;
            x->op = expr(b, x->e, try_ty(&e2, p->ty));
            if (x->op.place && !rest_simple(args, i + 1) && !by_ptr(x->op.ty) && x->access != MUT && p->access != MUT) x->op = spill(b, x->op);
        }
        if (!unify(env, binds, p->ty, x->op.ty) && x->op.ty != T_never) ERR(at, "argument {d}: {s} does not fit", i + 1, ty_name(x->op.ty));
    }
    if (any_open(binds) && want != NONE && ret) {
        size_t size = binds.n * sizeof(Bind);
        Bind *was = alloc(size);
        memcpy(was, binds.v, size);
        if (!unify(env, binds, ret, want)) {
            memcpy(binds.v, was, size);
            // under `?` or `??` the wanted value may be inside an Option
            if (!unify(env, binds, ret, option_of(want))) memcpy(binds.v, was, size);
        }
    }
    if (!any_open(binds)) return;
    for (int round = 0; round < 2; round++) for (size_t i = 0; i < args.n; i++) {
        Param *p = &params.v[i];
        Given *x = &args.v[i];
        if (x->op.c.p || (x->e->kind == E_closure) != (round == 1)) continue;
        if (!any_open(binds)) return;
        Expr *e = x->e;
        if (e->kind == E_closure && p->ty->kind == W_closure) {
            // parameter types must be known by now; the result may come from the body
            Sig sig = { .fails = p->ty->sig.fails };
            for (size_t k = 0; k < p->ty->sig.params.n; k++) {
                TArg *q = &p->ty->sig.params.v[k];
                Type *ann = k < e->closure->params.n ? e->closure->params.v[k].ty : 0;
                Ty t = try_ty(&e2, q->ty);
                if (t == NONE) {
                    if (!ann) ERR(e->lo, "cannot tell a closure's parameter type");
                    t = ty_of(&b->env, ann);
                    unify(env, binds, q->ty, t);
                }
                push(&sig.params, { q->access, t });
            }
            Type *r = p->ty->sig.ret;
            Ty rt = r ? try_ty(&e2, r) : T_unit;
            sig.ret = rt == NONE ? T_never : rt;
            x->op = closure(b, e->closure, &sig, e->lo, rt == NONE);
            if (r) unify(env, binds, r, kind_of(x->op.ty)->sig.ret);
            continue;
        }
        Op op = x->op = expr(b, e, try_ty(&e2, p->ty));
        Ty t = op.ty == T_lit_int ? T_u64 : op.ty == T_lit_float ? T_f64 : op.ty;
        if (!unify(env, binds, p->ty, t)) ERR(e->lo, "{s} does not fit", ty_name(op.ty));
    }
}

/// arguments by position, then by label; a default that sits between given ones leaves a hole
static Givens in_order(Body *b, Params params, Givens args, Fields labels, u32 at) {
    if (args.n > params.n) ERR(at, "{d} arguments for {d} parameters", args.n, params.n);
    Givens out = { 0 };
    size_t whole = 0;
    for (size_t i = 0; i < params.n; i++) {
        Given x = { 0 };
        if (i < args.n) x = args.v[i];
        else EACH(Field, l, labels) if (!x.e && eq(l->name, params.v[i].name)) {
            bool move = l->value->kind == E_move;
            x = (Given){ .access = move ? MOVE : VIEW, .e = move ? l->value->sub : l->value };
        }
        push(&out, x);
        if (whole == i && (x.e || x.op.c.p)) whole++;
    }
    if (whole >= args.n + labels.n) out.n = whole;
    return out;
}

static void infer_holes(Body *b, const Env *env, Binds binds, Fn *f, Givens args, Ty want, u32 at) {
    size_t n = 0;
    while (is_given(args, n)) n++;
    args.n = n;
    infer(b, env, binds, f->params, f->ret, args, want, at);
    EACH(Bind, x, binds) {
        if (x->ty == T_lit_int) x->ty = T_u64;
        if (x->ty == T_lit_float) x->ty = T_f64;
    }
    // `fails E` names a parameter only the closure decides
    EACH(Bind, x, binds) if (x->ty == NONE) EACH(Str, name, f->fails) if (eq(*name, x->name)) x->ty = intern((Kind){ .kind = K_row });
}

static Op call_decl(Body *b, Decl *d, Tys targs, Givens args0, Fields labels, Ty want, u32 at) {
    if (d->item->kind != I_func) ERR(at, "{s} is not a function", d->full);
    Fn *f = &d->item->func;
    Givens args = in_order(b, f->params, args0, labels, at);
    Binds binds = open_binds(d->item->generics);
    for (size_t i = 0; i < binds.n && i < targs.n; i++) binds.v[i].ty = targs.v[i];
    Env env = decl_env(d);
    infer_holes(b, &env, binds, f, args, want, at);
    EACH(Bind, x, binds) if (x->ty == NONE) ERR(at, "cannot tell {s} in {s}", x->name, d->full);
    env.binds = binds;
    return emit_call(b, instance(d->item, env, d->full, 0, 0), args, at);
}

static bool fits(const Env *env, Binds binds, const Type *pat, Ty t) {
    Guard g;
    guard(&g);
    if (setjmp(g.at)) return false;
    bool r = unify(env, binds, pat, t);
    unguard(&g);
    return r;
}
static bool one_impl(Decl *trait, Ty t) {
    Impls *l = map_get(&impls, KEY(P(trait)));
    size_t n = 0;
    if (l) EACH(Impl *, x, *l) {
        Impl *im = *x;
        Env env = ENV(.from = { im->ns, im->ns, im->item->file });
        n += fits(&env, open_binds(im->item->generics), im->item->impl.target, t);
    }
    return n <= 1;
}

static Op call_trait(Body *b, Decl *trait, Tys trait_targs, Item *op, Ty self, Tys targs, Givens args0, Fields labels, Ty want, u32 at) {
    // `Pack.unpack<T>(..)`: the first type argument is Self
    if (self == NONE && targs.n == op->generics.n + 1) {
        self = targs.v[0];
        targs = (Tys){ targs.v + 1, targs.n - 1, 0 };
    }
    Fn *f = &op->func;
    Givens args = in_order(b, f->params, args0, labels, at);
    Generics tg = trait->item->generics;
    Binds binds = { 0 };
    push(&binds, { S("Self"), self });
    for (size_t i = 0; i < tg.n; i++) push(&binds, { tg.v[i].name, i < trait_targs.n ? trait_targs.v[i] : NONE });
    for (size_t i = 0; i < op->generics.n; i++) push(&binds, { op->generics.v[i].name, i < targs.n ? targs.v[i] : NONE });
    Env env = decl_env(trait);
    env.generics = (Generics){ 0 };
    // evaluate receivers first so an impl can say what the trait's own parameters are
    if (self == NONE) for (size_t i = 0; i < args.n; i++) {
        Type *pt = f->params.v[i].ty;
        Given *x = &args.v[i];
        if (pt->kind != W_path || !eq(pt->path.name, "Self") || x->op.c.p || needs_type(x->e) || vague(b, x->e)) continue;
        x->op = expr(b, x->e, NONE);
        Ty t = x->op.ty;
        if (t != T_never) binds.v[0].ty = TAG(t) == K_view && !find_impl(trait, t, NO_BINDS) ? strip(t) : is_lit(t) ? NONE : t;
        break;
    }
    Ty st = binds.v[0].ty;
    ImplHit *hit = tg.n > 0 && st != NONE ? find_impl(trait, st, NO_BINDS) : 0;
    if (hit && one_impl(trait, st)) {
        Types written = hit->impl->item->impl.trait->path.args;
        Env ie = { .from = { hit->impl->ns, hit->impl->ns, hit->impl->item->file }, .self = st, .binds = hit->binds };
        for (size_t i = 0; i < written.n && i < tg.n; i++) if (binds.v[1 + i].ty == NONE) binds.v[1 + i].ty = try_ty(&ie, written.v[i]);
    }
    infer(b, &env, binds, f->params, f->ret, args, want, at);
    st = binds.v[0].ty;
    if (st == NONE) ERR(at, "cannot tell whose {s}.{s}", trait->full, op->name);
    if (st == T_lit_int) st = T_u64;
    if (st == T_lit_float) st = T_f64;
    Binds tb = { binds.v + 1, tg.n, 0 }, ob = { binds.v + 1 + tg.n, op->generics.n, 0 };
    return emit_call(b, trait_inst(b, trait, tb, op->name, st, ob, at), args, at);
}

/// `recv.name(args)` on a value
static Op method(Body *b, Op recv, Str name, Tys targs, PassedArgs args, Fields labels, Ty want, u32 at) {
    u32 file = b->env.from.file;
    Ty t = strip(recv.ty);
    Kind *k = kind_of(t);
    Givens all = { 0 };
    push(&all, { .op = recv });
    EACH(PassedArg, x, args) push(&all, { .access = x->access, .e = x->value });
    if (args.n == 0 && eq(name, "clone")) {
        if (TAG(recv.ty) == K_view && want != NONE && TAG(want) == K_view) return recv;
        Op h = home(b, deref(recv));
        return tmp(b, t, is_plain(t) ? h.c : cloned(b, h));
    }
    if (args.n == 0 && eq(name, "to_owned")) {
        Op d = deref(recv);
        if (k->kind == K_slice || k->kind == K_array) {
            Op x = home(b, as_slice(b, d));
            Ty el = kind_of(x.ty)->elem, vt = vec_of(el), bt = intern((Kind){ .kind = K_buf, .elem = el });
            Str r = declare(b, vt, "t");
            O("{{ {s} from = {{ {s}.ptr, {s}.len, {s}.len }}; {s}.f_items = {s}(&from); }}\n", ct(bt), x.c, x.c, x.c, r, clone_fn(bt));
            return V(vt, r);
        }
        return tmp(b, t, cloned(b, home(b, d)));
    }
    Val v;
    if (bound_op(b, t, name, &v)) return call_trait(b, v.decl, v.targs, v.item, t, targs, all, labels, want, at);
    Decl *d = k->kind == K_nominal ? name_in(file, fmt("{s}.{s}", k->nominal.decl->full, name)) : 0;
    if (d && d->item->kind == I_func) return call_decl(b, d, targs, all, labels, want, at);
    // a field that holds a function
    Op f = field(b, recv, name);
    if (f.c.p && wanted_sig(f.ty)) return call_value(b, f, (Givens){ all.v + 1, all.n - 1, 0 }, at);
    if (args.n == 0 && eq(name, "len")) {
        f = field(b, recv, S("len"));
        if (f.c.p) return (Op){ .ty = f.ty, .c = f.c, .place = f.place };
    }
    const char *spaces[3] = { 0 };
    Str own = NIL;
    Ty el = elem_of(t);
    if (el != NONE) {
        if (t == T_str) spaces[0] = "std.text";
        if (k->kind == K_buf) spaces[0] = "std.buf";
        if (el == T_u8) spaces[1] = "std.bytes";
        spaces[2] = "std.slice";
    } else own = builtin_ns(t);
    for (int i = 0; i < 3; i++) {
        Str ns = i == 0 && own.p ? own : spaces[i] ? cstr(spaces[i]) : NIL;
        d = ns.p ? name_in(file, fmt("{s}.{s}", ns, name)) : 0;
        if (d && d->item->kind == I_func && d->item->func.params.n > 0) return call_decl(b, d, targs, all, labels, want, at);
    }
    Decls *ts = map_get(&trait_ops, name);
    if (ts) EACH(Decl *, tr, *ts) if (find_impl(*tr, t, NO_BINDS)) {
        EACH(Item *, y, (*tr)->item->trait) if (eq((*y)->name, name)) return call_trait(b, *tr, NO_TYS, *y, t, targs, all, labels, want, at);
    }
    ERR(at, "{s} has no method {s}", ty_name(t), name);
}

static Op call_service(Body *b, Decl *sv, Item *op, size_t index, Givens args0, Fields labels, u32 at) {
    Fn *f = &op->func;
    Env env = decl_env(sv);
    Givens args = in_order(b, f->params, args0, labels, at);
    if (sv->item->service.foreign || f->intrinsic.p) {
        if (op->generics.n > 0) {
            Binds binds = open_binds(op->generics);
            infer(b, &env, binds, f->params, f->ret, args, NONE, at);
            env.binds = binds;
        }
        return emit_call(b, instance(op, env, fmt("{s}.{s}", sv->full, op->name), 0, 0), args, at);
    }
    PInfos ps = param_infos(&env, f->params);
    Ty ret = f->ret ? ty_of(&env, f->ret) : T_unit;
    Tys row = row_of(&env, f->fails, op->lo);
    Strs cs = { 0 };
    for (size_t i = 0; i < ps.n; i++) {
        PInfo *p = &ps.v[i];
        if (is_given(args, i)) { push(&cs, pass_arg(b, args.v[i], p->access, p->ty, rest_simple(args, i + 1), at)); continue; }
        if (!f->params.v[i].def) ERR(at, "{s}.{s} needs {s}", sv->full, op->name, p->name);
        push(&cs, pass_arg(b, (Given){ .op = in_env(b, env, f->params.v[i].def, p->ty) }, p->access, p->ty, true, at));
    }
    Str ev = evidence(b, sv, at);
    bool fallible = f->fails.n > 0 || f->forwards;
    Buf text = { 0 };
    add(&text, "(({s} (*)(void *", fallible ? S("uint32_t") : ct(ret));
    if (fallible) add(&text, ", {s} *", ct(ret));
    EACH(PInfo, p, ps) add(&text, ", {s}", param_c(p->access, p->ty));
    add(&text, ")){s}.vt[{d}])({s}.st", ev, index, ev);
    return finish_call(b, &text, true, cs, ret, fallible, row, f->forwards);
}

static Op call_val(Body *b, Val v, Tys targs, PassedArgs args, Fields labels, Ty want, u32 at) {
    switch (v.kind) {
        case V_func: return call_decl(b, v.decl, targs.n > 0 ? targs : v.targs, given(args), labels, want, at);
        case V_variant: return call_variant(b, v.decl, v.ty, v.index, args, want, at);
        case V_trait_op: return call_trait(b, v.decl, v.targs, v.item, v.ty, targs, given(args), labels, want, at);
        case V_service_op: return call_service(b, v.decl, v.item, v.index, given(args), labels, at);
        case V_op: return call_value(b, v.op, given(args), at);
        case V_type:
            if (v.decl->item->kind == I_alias) {
                Ty t = nominal_ty(v.decl, NO_TYS, b->env.from.file, at);
                return coerce(b, expr(b, args.v[0].value, t), t, at);
            }
            ERR(at, "{s} cannot be called", v.decl->full);
        case V_ty: ERR(at, "{s} cannot be called", ty_name(v.ty));
    }
    die("call_val");
}

/// `a.b.c(..)`, where `c` may be a method of a value
static bool path_method(Body *b, Expr *e, Str p, Tys targs, Ty want, Op *out) {
    i64 dot = rfind(p, '.');
    if (dot < 0) return false;
    size_t d = (size_t)dot;
    Expr *callee = e->call.callee;
    Str owner = cut(p, 0, d), name = from(p, d + 1);
    Hit hit;
    bool hits = look(&b->env, p, &hit);
    // `Enum.Variant.method(..)`
    i64 i = hits ? find(hit.rest, '.') : -1;
    if (i >= 0 && hit.decl->item->kind == I_enum && hit.rest.n - (size_t)i == p.n - d) EACH(Variant, v, hit.decl->item->enum_) if (eq(v->name, cut(hit.rest, 0, (size_t)i))) {
        Op recv = value_of(b, path_val(b, owner, callee->lo, NONE), callee, NONE);
        *out = method(b, recv, name, targs, e->call.args, e->call.labels, want, e->lo);
        return true;
    }
    bool local = is_local(b, cut(p, 0, (size_t)find(p, '.')));
    if (!local && (!hits || hit.decl->item->kind != I_const || hit.rest.n == 0)) return false;
    Val recv = path_val(b, owner, callee->lo, NONE);
    if (recv.kind != V_op) ERR(e->lo, "method on something that is not a value");
    *out = method(b, recv.op, name, targs, e->call.args, e->call.labels, want, e->lo);
    return true;
}

static Op call(Body *b, Expr *e, Ty want) {
    Expr *callee = e->call.callee;
    PassedArgs args = e->call.args;
    if (callee->kind == E_implicit) {
        if (want == NONE) ERR(e->lo, ".{s}(..) with no type", callee->str);
        Ty w = strip(want);
        size_t i = variant_of(b, w, callee->str, e->lo);
        return call_variant(b, nominal_decl(w), w, i, args, want, e->lo);
    }
    Tys targs = written_tys(b, e->call.targs);
    if (callee->kind == E_path) {
        Str p = callee->str;
        if (eq(p, "stage0_tag")) return AT(T_u32, fmt("{s}.tag", home(b, deref(expr(b, args.v[0].value, NONE))).c));
        if (eq(p, "stage0_mix")) {
            Op x = expr(b, args.v[0].value, T_u64), y = expr(b, args.v[1].value, T_u64);
            return tmp(b, T_u64, fmt("bl_mix({s}, {s})", x.c, y.c));
        }
        if (eq(p, "self") && b->inst && !is_local(b, S("self"))) return emit_call(b, b->inst, given(args), e->lo);
        Op r;
        if (path_method(b, e, p, targs, want, &r)) return r;
    }
    if (callee->kind == E_field) {
        Expr *x = callee->field.base;
        Val base = is_name(x) ? head(b, x, NONE) : VAL_OP(expr(b, x, NONE));
        if (base.kind == V_op) return method(b, base.op, callee->field.name, targs, args, e->call.labels, want, e->lo);
        return call_val(b, member(b, base, callee->field.name, e->lo), targs, args, e->call.labels, want, e->lo);
    }
    return call_val(b, head(b, callee, NONE), targs, args, e->call.labels, want, e->lo);
}

static Op dotcall(Body *b, Expr *e, Ty want) {
    Tys targs = written_tys(b, e->dotcall.targs);
    Expr *recv = e->dotcall.recv;
    Op r;
    if (is_name(recv)) {
        Val v = head(b, recv, NONE);
        if (v.kind != V_op && v.kind != V_variant) return call_val(b, member(b, v, e->dotcall.name, e->lo), targs, e->dotcall.args, e->dotcall.labels, want, e->lo);
        r = value_of(b, v, recv, NONE);
    } else {
        r = expr(b, recv, NONE);
        if (r.ty == T_never) return r;
        r = settle(b, r, NONE, e->lo);
    }
    return method(b, r, e->dotcall.name, targs, e->dotcall.args, e->dotcall.labels, want, e->lo);
}

// ---- closures ----

/// `infer_ret`: the result type comes from the body
static Op closure(Body *b, Closure *x, Sig *sig, u32 at, bool infer_ret) {
    Body in = { .env = b->env, .title = b->title, .ret = NONE, .fallible = sig && sig->fails, .inst = b->inst, .parent = b, .wrap = b->wrap }, *c = &in;
    if (sig && sig->params.n != x->params.n) ERR(at, "closure with {d} parameters for {d}", x->params.n, sig->params.n);
    Sig full = { 0 };
    for (size_t i = 0; i < x->params.n; i++) {
        ClosureParam *p = &x->params.v[i];
        if (!p->ty && !sig) ERR(at, "cannot tell a closure's parameter type");
        SigParam q = { p->access, p->ty ? ty_of(&b->env, p->ty) : NONE };
        if (sig) q = sig->params.v[i];
        push(&full.params, q);
        if (!eq(p->name, "_")) add_local(c, p->name, q.ty, by_address(q.access, q.ty) ? fmt("(*p{d})", i) : fmt("p{d}", i));
    }
    Ty known = x->ret ? ty_of(&b->env, x->ret) : !infer_ret && sig ? sig->ret : NONE;
    c->ret = known;
    Res res = { .ty = known, .v = S("rv") };
    c->ret_res = &res;
    push_scope(c);
    Op v = expr(c, x->body, known);
    store(c, &res, v, x->body->lo);
    pop_scope(c, v.ty != T_never);
    full.ret = res.ty == T_lit_int ? T_u64 : res.ty == T_lit_float ? T_f64 : res.ty != NONE ? res.ty : T_never;
    full.fails = c->fallible;
    Str name = fmt("fn_{d}", next()), rc = ct(full.ret);
    Buf h = { 0 };
    add(&h, "BL_FN {s} {s}(void **env", c->fallible ? S("uint32_t") : rc, name);
    if (c->fallible) add(&h, ", {s} *ret", rc);
    for (size_t i = 0; i < full.params.n; i++) add(&h, ", {s} p{d}", param_c(full.params.v[i].access, full.params.v[i].ty), i);
    put(&h, ")");
    add(&protos, "{s};\n", str(&h));
    add(into(b->title), "/* closure in {s} */\n{s} {{\n{s} rv;\n{s}{s}Lret:;\n{s}}}\n", b->title, str(&h), rc, str(&c->decls), str(&c->out), c->fallible ? "*ret = rv; return 0;\n" : "return rv;\n");
    Str env = S("0");
    size_t n = c->captures.n;
    if (n > 0) {
        // the word before a closure's environment holds its size, which Blood's task pool reads
        Str e = fmt("env{d}", next());
        env = fmt("({s} + 1)", e);
        add(&b->decls, "void *{s}[{d}];\n", e, n + 1);
        O("{s}[0] = (void *){d};\n", e, n * 8);
        for (size_t i = 0; i < n; i++) O("{s}[{d}] = (void *)&{s};\n", e, i + 1, c->captures.v[i]);
    }
    Ty t = intern((Kind){ .kind = K_closure, .sig = full });
    Op r = tmp(b, t, fmt("(bl_clo){{ (bl_fn){s}, {s} }}", name, env));
    RowInfo *info = new(RowInfo);
    *info = (RowInfo){ c->row, c->open_row };
    map_set(&b->closure_rows, r.c, info);
    b->last_row = info;
    return r;
}

// ---- services ----

static Layer *layer_of(Body *b, Decl *d, u32 at) {
    Layer *l = map_get(&layers, KEY(P(d)));
    if (l) return l;
    Env env = decl_env(d);
    Types services = d->item->layer.services;
    Hit hit;
    if (services.n != 1 || services.v[0]->kind != W_path) ERR(at, "layer {s} serves several services", d->full);
    if (!look(&env, services.v[0]->path.name, &hit)) ERR(at, "unknown service");
    l = new(Layer);
    l->decl = d;
    l->service = hit.decl;
    l->env = env;
    l->cname = fmt("L_{s}_{d}", sane(d->full), next());
    l->needs = needs_of(&env, d->item->layer.needs, d->item->lo);
    l->params = param_infos(&env, d->item->layer.params);
    map_set(&layers, KEY(P(d)), l);
    return l;
}

/// `..` in a layer: hand the op to the layer outside
static Inst *forward_op(Layer *l, Item *op) {
    PassedArgs args = { 0 };
    EACH(Param, p, op->func.params) {
        Expr *v = new(Expr);
        *v = (Expr){ .lo = op->lo, .hi = op->lo, .kind = E_path, .str = p->name };
        push(&args, { p->access, v });
    }
    Expr *callee = new(Expr), *c = new(Expr);
    *callee = (Expr){ .lo = op->lo, .hi = op->lo, .kind = E_path, .str = fmt("{s}.{s}", l->service->full, op->name) };
    *c = (Expr){ .lo = op->lo, .hi = op->lo, .kind = E_call, .call = { .callee = callee, .args = args } };
    Item *it = new(Item);
    *it = *op;
    it->func.body = c;
    return instance(it, decl_env(l->service), fmt("{s}.{s} (forwarded)", l->decl->full, op->name), l, l->service);
}

static Str vtable(Layer *l) {
    if (l->vt.p) return l->vt;
    Str name = l->vt = fmt("vt_{s}", l->cname);
    add(&protos, "BL_EXT bl_fn {s}[];\n", name);
    Buf out = { 0 };
    add(&out, "BL_FN bl_fn {s}[] = {{", name);
    bool forward = l->decl->item->layer.forward;
    EACH(Item *, y, l->service->item->service.members) {
        Item *op = *y, *own = 0;
        if (op->kind != I_func) { put(&out, "0, "); continue; }
        EACH(Item *, m, l->decl->item->layer.members) if (!own && (*m)->kind == I_func && eq((*m)->name, op->name)) own = *m;
        Inst *x;
        if (own) x = instance(own, l->env, fmt("{s}.{s}", l->decl->full, own->name), l, l->service);
        else if (forward) x = forward_op(l, op);
        else if (op->func.body) x = instance(op, decl_env(l->service), fmt("{s}.{s} (default)", l->decl->full, op->name), l, l->service);
        else fail(l->decl->item->file, l->decl->item->lo, "layer {s} lacks {s}", l->decl->full, op->name);
        // a layer may fail less than its service says: the caller still expects a code
        if ((op->func.fails.n == 0 && !op->func.forwards) || x->fallible) { add(&out, "(bl_fn){s}, ", x->cname); continue; }
        Buf ps = { 0 }, as = { 0 };
        for (size_t i = 0; i < x->params.n; i++) {
            add(&ps, ", {s} p{d}", param_c(x->params.v[i].access, x->params.v[i].ty), i);
            add(&as, ", p{d}", i);
        }
        Str h = fmt("BL_FN uint32_t {s}_ok(void *st, {s} *ret{s})", x->cname, ct(x->ret), str(&ps));
        add(&protos, "{s};\n", h);
        add(&code, "{s} {{ *ret = {s}(st{s}); return 0; }}\n", h, x->cname, str(&as));
        add(&out, "(bl_fn){s}_ok, ", x->cname);
    }
    put(&out, "0};\n");
    put(&code, str(&out));
    push(&layer_defs, l); // the state's shape
    return name;
}

/// make the layer's state in this frame; answers its evidence
static Str build_layer(Body *b, Decl *d, PassedArgs args, u32 at) {
    Layer *l = layer_of(b, d, at);
    Str st = fmt("st{d}", next());
    add(&b->decls, "struct {s} {s};\n", l->cname, st);
    for (size_t i = 0; i < l->needs.n; i++) O("{s}.ev{d} = {s};\n", st, i, evidence(b, l->needs.v[i], at));
    Locals mine = { 0 };
    for (size_t i = 0; i < l->params.n; i++) {
        PInfo *p = &l->params.v[i];
        Expr *def = d->item->layer.params.v[i].def;
        if (i >= args.n && !def) ERR(at, "layer {s} needs {s}", d->full, p->name);
        Op v = i < args.n ? coerce(b, expr(b, args.v[i].value, p->ty), p->ty, at) : in_env(b, l->env, def, p->ty);
        O("{s}.f_{s} = {s};\n", st, p->name, v.c);
        push(&mine, { p->name, p->ty, fmt("{s}.f_{s}", st, p->name), 0 });
    }
    // lets and cleanups run here, seeing only the layer's own names
    size_t n = 0;
    EACH(Item *, y, d->item->layer.members) {
        Item *m = *y;
        if (m->kind == I_cleanup) {
            Locals extra = { 0 };
            EACH(Local, x, mine) push(&extra, *x);
            push(&LAST(b->scopes).defers, { m->cleanup.action, m->cleanup.on_fail, b->locals.n, l->env, extra });
        }
        if (m->kind != I_layer_let) continue;
        Locals outer = b->locals, ls = { 0 };
        Body *parent = b->parent;
        Env env = b->env;
        EACH(Local, q, outer) if (q->service) push(&ls, *q);
        EACH(Local, q, mine) push(&ls, *q);
        b->locals = ls;
        b->env = l->env;
        b->parent = 0;
        Ty t = ty_of(&l->env, m->const_.ty);
        Op v = coerce(b, expr(b, m->const_.value, t), t, m->lo);
        O("{s}.f_{s} = {s};\n", st, m->name, v.c);
        if (l->lets.n <= n) push(&l->lets, { m->name, MOVE, t });
        n++;
        push(&mine, { m->name, t, fmt("{s}.f_{s}", st, m->name), 0 });
        b->locals = outer;
        b->env = env;
        b->parent = parent;
    }
    Str ev = fmt("ev_{d}", next());
    add(&b->decls, "bl_ev {s};\n", ev);
    O("{s}.st = &{s}; {s}.vt = {s};\n", ev, st, ev, vtable(l));
    return ev;
}

typedef struct { Decl *decl; PassedArgs args; bool done; } Wanted;
typedef LIST(Wanted) Wanteds;

static void wanted(Body *b, Expr *e, const Env *env, Wanteds *out) {
    Hit hit, sh;
    if (e->kind == E_assign) { wanted(b, e->assign.value, env, out); return; }
    if (e->kind == E_call) {
        if (e->call.callee->kind != E_path) ERR(e->lo, "layer");
        if (!look(env, e->call.callee->str, &hit)) ERR(e->lo, "unknown layer {s}", e->call.callee->str);
        push(out, { hit.decl, e->call.args, false });
        return;
    }
    if (e->kind != E_path) ERR(e->lo, "layer");
    if (!look(env, e->str, &hit)) {
        if (elsewhere(e->str)) return;
        ERR(e->lo, "unknown layer {s}", e->str);
    }
    Decl *d = hit.decl;
    Env de = decl_env(d);
    switch (d->item->kind) {
        case I_layer:
            EACH(Type *, t, d->item->layer.services) {
                if (look(&de, (*t)->path.name, &sh) && sh.decl->item->kind == I_service && (sh.decl->item->service.foreign || !has_ops(sh.decl))) return;
            }
            push(out, { .decl = d });
            return;
        case I_bundle:
            EACH(Type *, t, d->item->bundle) {
                Expr pe = { .lo = e->lo, .hi = e->hi, .kind = E_path, .str = (*t)->path.name };
                wanted(b, &pe, &de, out);
            }
            return;
        case I_service:
            if (d->item->service.foreign || !has_ops(d)) return;
            ERR(e->lo, "service {s} provided without a layer", d->full);
        default: ERR(e->lo, "{s} is not a layer", e->str);
    }
}

static bool blocked(Body *b, Wanteds all, Wanted *w, Layer *l, u32 at) {
    EACH(Wanted, v, all) {
        if (v->done || v->decl == w->decl) continue;
        Layer *vl = layer_of(b, v->decl, at);
        // a wrapper waits for the base it wraps
        if (vl->service == l->service ? has_decl(l->needs, l->service) && !has_decl(vl->needs, vl->service) : has_decl(l->needs, vl->service)) return true;
    }
    return false;
}
static Op provide(Body *b, Expr *e, Ty want) {
    size_t mark = b->locals.n;
    push_scope(b);
    Wanteds all = { 0 };
    EACH(PassedArg, x, e->provide.items) wanted(b, x->value, &b->env, &all);
    // bases before the layers that ask for them
    for (size_t left = all.n; left > 0; left--) {
        bool moved = false;
        EACH(Wanted, w, all) {
            if (w->done) continue;
            Layer *l = layer_of(b, w->decl, e->lo);
            if (blocked(b, all, w, l, e->lo)) continue;
            Str ev = build_layer(b, w->decl, w->args, e->lo);
            add_evidence(b, l->service, ev);
            w->done = moved = true;
            break;
        }
        if (!moved) ERR(e->lo, "these layers need each other");
    }
    Op r = expr(b, e->provide.body, want);
    if (r.ty != T_never && has_defers(b, b->scopes.n - 1)) r = spill(b, r);
    pop_scope(b, r.ty != T_never);
    b->locals.n = mark;
    return r;
}

// ---- the rest of the expressions ----

static Op unary(Body *b, Expr *e, Ty want) {
    if (e->unary.op == NOT) {
        Op v = deref(expr(b, e->unary.operand, T_bool));
        Kind *k = kind_of(v.ty);
        // a lane of a mask is 0 or -1
        if (k->kind == K_simd && k->simd.lane == T_bool) return tmp(b, v.ty, fmt("~{s}", v.c));
        if (v.ty != T_bool) ERR(e->lo, "! on {s}", ty_name(v.ty));
        return V(T_bool, fmt("!{s}", v.c));
    }
    Op v = deref(expr(b, e->unary.operand, want));
    if (e->unary.op == BIT_NOT) {
        Ty t = v.ty == T_lit_int ? T_u64 : v.ty;
        return tmp(b, t, fmt("({s})~{s}", ct(t), v.c));
    }
    if (is_lit(v.ty)) return V(v.ty, fmt("-({s})", v.c));
    if (is_float(v.ty) || TAG(v.ty) == K_simd) return tmp(b, v.ty, fmt("-{s}", v.c));
    return tmp(b, v.ty, fmt("{s}_{s}(0, {s})", b->wrap ? "bl_wsub" : "bl_sub", number_name(b, v.ty, e->lo), v.c));
}

static Op if_else(Body *b, Expr *e, Ty want) {
    Expr *then = e->if_.then, *otherwise = e->if_.otherwise;
    int known = target_is(e->if_.cond);
    if (known == 1) return expr(b, then, otherwise ? want : NONE);
    if (known == 0) return otherwise ? expr(b, otherwise, want) : NOTHING;
    if (want == NONE && otherwise && empty_list(then)) {
        Ty t = type_only(b, otherwise);
        if (t != NONE && t != T_never) return expr(b, e, t);
    }
    size_t mark = b->locals.n;
    Str c = cond(b, e->if_.cond);
    Res r = new_res(want);
    O("if ({s}) {{\n", c);
    Op y = branch(b, then, want);
    if (otherwise) store(b, &r, y, then->lo);
    b->locals.n = mark;
    if (!otherwise) { O("}}\n"); return NOTHING; }
    O("}} else {{\n");
    store(b, &r, branch(b, otherwise, want_or(want, r.ty)), otherwise->lo);
    O("}}\n");
    return finish(b, &r);
}

static Op fail_expr(Body *b, Expr *e) {
    Handlers hidden = hide_direct(b);
    Expr *x = e->sub;
    bool implicit = x->kind == E_implicit || (x->kind == E_call && x->call.callee->kind == E_implicit) || (x->kind == E_construct && x->construct.head->kind == E_implicit);
    Op v = expr(b, x, implicit && b->inst && b->inst->row.n == 1 ? b->inst->row.v[0] : NONE);
    if (v.ty != T_never) fail_with(b, v);
    show_again(b, hidden);
    return v.ty == T_never ? v : GONE;
}

static Op at_index(Body *b, Expr *e) {
    Op base = expr(b, e->index.base, NONE);
    Op i = expr(b, e->index.index, NONE);
    i = deref(i.ty == T_lit_int ? coerce(b, i, T_u64, e->lo) : i);
    Op d = home(b, deref(base));
    Kind *k = kind_of(d.ty);
    if (k->kind == K_array) return (Op){ .ty = k->array.elem, .c = fmt("{s}.v[bl_at({s}, {d})]", d.c, i.c, k->array.len), .place = true, .konst = d.konst };
    if (k->kind == K_slice || k->kind == K_buf) return AT(k->elem, fmt("{s}.ptr[bl_at({s}, {s}.len)]", d.c, i.c, d.c));
    if (k->kind == K_simd) return V(k->simd.lane, fmt("{s}[bl_at({s}, {d})]", d.c, i.c, k->simd.width));
    if (vec_elem(d.ty) == NONE) ERR(e->lo, "cannot index {s}", ty_name(d.ty));
    return (Op){ .ty = vec_elem(d.ty), .c = fmt("{s}.f_items.ptr[bl_at({s}, {s}.f_items.len)]", d.c, i.c, d.c), .place = true, .konst = d.konst };
}

static Op slice(Body *b, Expr *e) {
    Op src = home(b, deref(expr(b, e->slice.base, NONE)));
    Expr *from_ = e->slice.lo, *to = e->slice.hi;
    if (src.ty != T_str) {
        Op x = as_slice(b, src);
        if (!x.c.p) ERR(e->lo, "cannot slice {s}", ty_name(src.ty));
        src = home(b, x);
    }
    Op lo = from_ ? settle(b, expr(b, from_, NONE), T_u64, from_->lo) : V(T_u64, S("0"));
    if (lo.place && to && !simple(to)) lo = spill(b, lo);
    Op hi = to ? settle(b, expr(b, to, NONE), T_u64, to->lo) : V(T_u64, fmt("{s}.len", src.c));
    if (src.ty == T_str) return tmp(b, T_str, fmt("bl_str_cut({s}, {s}, {s})", src.c, lo.c, hi.c));
    Str r = declare(b, src.ty, "t");
    O("bl_range({s}, {s}, {s}.len); {s} = ({s}){{ {s}.ptr + {s}, {s} - {s} }};\n", lo.c, hi.c, src.c, r, ct(src.ty), src.c, lo.c, hi.c, lo.c);
    return V(src.ty, r);
}

static Op tuple(Body *b, Expr *e, Ty want) {
    Exprs xs = e->list;
    Kind *w = want != NONE ? kind_of(strip(want)) : 0;
    Tys *wants = w && w->kind == K_tuple && w->tuple.n == xs.n ? &w->tuple : 0;
    Op *ops = expr_list(b, xs, wants, NONE);
    Tys ts = { 0 };
    for (size_t i = 0; i < xs.n; i++) {
        ops[i] = settle(b, ops[i], wants ? wants->v[i] : NONE, xs.v[i]->lo);
        if (ops[i].ty == T_never) return GONE;
        push(&ts, ops[i].ty);
    }
    Ty t = tuple_of(ts);
    Str r = declare(b, t, "t");
    for (size_t i = 0; i < xs.n; i++) O("{s}.f_{d} = {s};\n", r, i, ops[i].c);
    return V(t, r);
}

static Ty suffix_ty(Body *b, Str suffix, u32 at) {
    Ty t = prim(suffix);
    if (t == NONE) ERR(at, "suffix {s}", suffix);
    return t;
}

static Op expr(Body *b, Expr *e, Ty want) {
    switch (e->kind) {
        case E_unit: return NOTHING;
        case E_bool: return V(T_bool, e->bool_ ? S("true") : S("false"));
        case E_int: {
            const char *neg = e->int_.neg ? "-" : "";
            if (e->int_.suffix.n == 0) return lit(b, V(T_lit_int, fmt("{s}{d}ULL", neg, e->int_.value)), want, e->lo);
            Ty t = suffix_ty(b, e->int_.suffix, e->lo);
            return V(t, fmt(is_float(t) ? "(({s}){s}{d}.0)" : "(({s}){s}{d}ULL)", ct(t), neg, e->int_.value));
        }
        case E_char: return lit(b, V(T_lit_int, fmt("{d}ULL", e->char_)), want, e->lo);
        case E_float: {
            Str text = replace(e->float_.text, S("_"), S(""));
            if (e->float_.suffix.n == 0) return lit(b, V(T_lit_float, text), want, e->lo);
            Ty t = suffix_ty(b, e->float_.suffix, e->lo);
            return V(t, fmt("(({s}){s})", ct(t), text));
        }
        case E_str: case E_bytes: {
            if (want != NONE && is_bytes_slice(want)) return V(want, fmt("(({s}){{ (uint8_t *){s}, {d} }})", ct(want), cstr_of(e->str), e->str.n));
            if (e->kind == E_str) return V(T_str, fmt("((bl_str){{ (uint8_t *){s}, {d}, 0 }})", cstr_of(e->str), e->str.n));
            Ty t = intern((Kind){ .kind = K_array, .array = { T_u8, e->str.n } });
            return AT(t, fmt("(*({s} *){s})", ct(t), cstr_of(e->str)));
        }
        case E_cstr: {
            Decl *d = decl_named(S("std.ffi.CStr"));
            if (!d) ERR(e->lo, "no CStr");
            Ty t = nominal_ty(d, NO_TYS, 0, e->lo);
            FieldInfo *f = &nominal(t)->fields.v[0];
            Str r = declare(b, t, "t");
            if (!is_int(f->ty)) ERR(e->lo, "CStr is not an address");
            O("{s}.f_{s} = (uint64_t){s};\n", r, f->name, cstr_of(e->str));
            return V(t, r);
        }
        case E_path: case E_field: case E_applied: return value_of(b, head(b, e, want), e, want);
        case E_implicit: {
            if (want == NONE) ERR(e->lo, ".{s} with no type to belong to", e->str);
            size_t i = variant_of(b, want, e->str, e->lo);
            return make_variant(b, strip(want), i, 0, 0, e->lo);
        }
        case E_call: return call(b, e, want);
        case E_dotcall: return dotcall(b, e, want);
        case E_closure: return closure(b, e->closure, 0, e->lo, false);
        case E_construct: return construct(b, e, want);
        case E_unary: return unary(b, e, want);
        case E_binary: return binary(b, e, e->binary.op, e->binary.lhs, e->binary.rhs, want);
        case E_is: return V(T_bool, test_pat(b, e->is.pat, home(b, expr(b, e->is.value, NONE)), e->is.value->kind == E_move).c);
        case E_assign: return assign(b, e);
        case E_block: return block(b, e->block, want);
        case E_if: return if_else(b, e, want);
        case E_match: return match(b, e, want);
        case E_try: return try_arms(b, e, want);
        case E_try_result: return try_result(b, e, want);
        case E_propagate: return propagate(b, e, want);
        case E_default: return or_default(b, e, want);
        case E_for: return for_loop(b, e, want);
        case E_loop: return loop(b, e, want);
        case E_while: return while_loop(b, e);
        case E_continue: return go_on(b, e);
        case E_break: return break_out(b, e);
        case E_return: {
            Op v = e->sub ? expr(b, e->sub, b->ret) : NOTHING;
            if (v.ty == T_never) return v;
            return_with(b, v, e->lo);
            return GONE;
        }
        case E_fail: return fail_expr(b, e);
        case E_assert: {
            Str c = cond(b, e->sub);
            File *f = &files.v[b->env.from.file];
            O("bl_assert({s}, {s}, {d});\n", c, cstr_of(f->path), line_of(f->src, e->lo));
            return NOTHING;
        }
        case E_provide: return provide(b, e, want);
        case E_index: return at_index(b, e);
        case E_slice: return slice(b, e);
        case E_tuple: return tuple(b, e, want);
        case E_list: return list(b, e, want);
        case E_repeat: return repeat(b, e, want);
        case E_comprehension: return comprehension(b, e, want);
        case E_move: {
            Op v = expr(b, e->sub, want);
            v.konst = false;
            return v;
        }
        case E_format: return format(b, e->format);
        case E_hole: ERR(e->lo, "a hole in the program");
        case E_scope: return expr(b, e->scope.body, want);
        case E_fork: {
            // the job runs here and now: Blood allows it, and one thread is all stage 0 uses
            Op v = spill(b, expr(b, e->sub, NONE));
            Decl *d = decl_named(S("std.tasks.stage0_forked"));
            if (!d) ERR(e->lo, "std.tasks is missing");
            return call_decl(b, d, TYS(v.ty), GIVEN({ .op = v }), NO_LABELS, want, e->lo);
        }
        case E_all: case E_race: case E_with_timeout:
            ERR(e->lo, "tasks are not supported yet: {s}", e->kind == E_all ? "all" : e->kind == E_race ? "race" : "with_timeout");
        case E_tagged: ERR(e->lo, "tagged text is not supported yet");
        default: ERR(e->lo, "quotes are not supported yet");
    }
}

// ---- C functions of the platform ----

/// A Blood function C may call: `@c_fn("name")`. Its parameters are plain numbers.
static Str exported(Body *b, Decl *d, Str sym) {
    Str *got = map_get(&exports, sym);
    if (got) return *got;
    Str w = fmt("c_{s}", sym);
    map_set(&exports, sym, kept(w));
    (void)b;
    Inst *x = instance(d->item, decl_env(d), d->full, 0, 0);
    if (x->needs.n > 0 || x->fallible) ERR(d->item->lo, "{s} cannot be called from C", d->full);
    bool none = x->ret == T_unit || x->ret == T_never;
    Buf ps = { 0 }, as = { 0 };
    for (size_t i = 0; i < x->params.n; i++) {
        add(&ps, "{s}{s} p{d}", i > 0 ? ", " : "", param_c(x->params.v[i].access, x->params.v[i].ty), i);
        add(&as, "{s}p{d}", i > 0 ? ", " : "", i);
    }
    Str h = fmt("{s} {s}({s})", none ? S("void") : ct(x->ret), w, ps.n == 0 ? S("void") : str(&ps));
    add(&protos, "BL_EXT {s};\n", h);
    add(&code, "BL_FN {s} {{ {s}{s}({s}); }}\n", h, none ? "" : "return ", x->cname, str(&as));
    return w;
}

/// a struct holding a single scalar, all the way down
static Op thin(Ty t, Str c) {
    Kind *k = kind_of(t);
    if (k->kind == K_int || k->kind == K_bool || k->kind == K_float) return V(t, c);
    if (k->kind != K_nominal) return NO_VALUE;
    Nominal *x = nominal(t);
    if (k->nominal.decl->item->kind == I_enum) {
        // one case holding one number
        if (x->variants.n != 1 || x->variants.v[0].fields.n != 1) return NO_VALUE;
        FieldInfo *f = &x->variants.v[0].fields.v[0];
        return thin(f->ty, fmt("{s}.u.v0.f_{s}", c, f->name));
    }
    if (k->nominal.decl->item->kind != I_struct || x->fields.n != 1) return NO_VALUE;
    return thin(x->fields.v[0].ty, fmt("{s}.f_{s}", c, x->fields.v[0].name));
}
typedef struct { Ty ty; size_t at; Str name; } Nullable;
/// `Option` of a pointer: C's null is `None`
static bool nullable(Ty t, Nullable *out) {
    if (nominal_decl(t) != well.option) return false;
    Ty in = kind_of(t)->nominal.args.v[0];
    if (!thin(in, S("")).c.p) return false;
    Nominal *n = nominal(t);
    size_t at = index_of(n, "Some");
    *out = (Nullable){ in, at, n->variants.v[at].fields.v[0].name };
    return true;
}

/// how parameter `i` crosses to C: its type is added to `sig` when `named`, its value to `args`
static void foreign_param(PInfo *p, size_t i, bool named, Buf *sig, Buf *args) {
    Str v = by_address(p->access, p->ty) ? fmt("(*p{d})", i) : fmt("p{d}", i), t = ct(p->ty), arg = fmt("p{d}", i);
    Kind *k = kind_of(p->ty);
    if (k->kind == K_str) {
        t = S("const char *");
        arg = fmt("bl_cstr({s})", v);
    } else if (k->kind == K_slice) {
        t = S("void *, uint64_t");
        arg = fmt("{s}.ptr, {s}.len", v, v);
    } else if (k->kind == K_nominal) {
        Nullable y;
        Op q;
        t = S("void *");
        if (p->access != MUT && k->nominal.decl == well.vec && k->nominal.args.v[0] == T_str) arg = fmt("bl_cstrs({s}.f_items.ptr, {s}.f_items.len)", v, v);
        else if (p->access == MUT || is_cell(p->ty)) {}
        // a handle around one number passes as the number; anything larger by address
        else if (nullable(p->ty, &y)) {
            q = thin(y.ty, fmt("{s}.u.v{d}.f_{s}", v, y.at, y.name));
            t = ct(q.ty);
            arg = fmt("({s}.tag == {d} ? {s} : 0)", v, y.at, q.c);
        } else if ((q = thin(p->ty, v)).c.p) {
            t = ct(q.ty);
            arg = q.c;
        } else if (k->nominal.decl == well.option) {
            // the address of what is inside, or null: never that of the Option itself
            Nominal *n = nominal(p->ty);
            size_t at = index_of(n, "Some");
            arg = fmt("({s}.tag == {d} ? (void *)&{s}.u.v{d}.f_{s} : 0)", v, at, v, at, n->variants.v[at].fields.v[0].name);
        }
    } else t = param_c(p->access, p->ty);
    if (named) add(sig, "{s}{s}", sig->n > 0 ? ", " : "", t);
    add(args, "{s}{s}", args->n > 0 ? ", " : "", arg);
}

static void emit_foreign(Body *b, Inst *x, Str sym0) {
    Str sym = from(sym0, (size_t)(find(sym0, ':') + 1));
    if (starts(sym0, "objc")) ERR(x->item->lo, "Objective-C");
    u32 variadic = x->f->variadic_from;
    Buf sig = { 0 }, args = { 0 };
    for (size_t i = 0; i < x->params.n; i++) {
        if (i == variadic) put(&sig, sig.n > 0 ? ", ..." : "...");
        foreign_param(&x->params.v[i], i, i < variadic, &sig, &args);
    }
    bool nothing = x->ret == T_unit || x->ret == T_never;
    Str ret = ct(x->ret);
    Nullable z = { 0 };
    bool some = nullable(x->ret, &z);
    Op thin_ = some ? thin(z.ty, fmt("r.u.v{d}.f_{s}", z.at, z.name)) : TAG(x->ret) == K_nominal ? thin(x->ret, S("r")) : NO_VALUE;
    if (eq(sym, "blood_arg")) {
        // the program's arguments, as Option<str>
        Nominal *n = nominal(x->ret);
        size_t si = index_of(n, "Some");
        O("{s} r; memset(&r, 0, sizeof r); r.tag = {d}; if (p0 + 1 < (uint64_t)bl_argc) {{ r.tag = {d}; r.u.v{d}.f_{s} = (bl_str){{ (uint8_t *)bl_argv[p0 + 1], strlen(bl_argv[p0 + 1]), 0 }}; }} return r;\n", ret, index_of(n, "None"), si, si, n->variants.v[si].fields.v[0].name);
        return;
    }
    if (starts(sym0, "@c_symbol:")) {
        Decl *d = map_get(&c_fns, sym);
        if (!thin_.c.p) ERR(x->item->lo, "address of {s}", sym);
        if (!d) ERR(x->item->lo, "no function is exported as {s}", sym);
        O("{s} r; memset(&r, 0, sizeof r); {s} = (uint64_t)&{s}; return r;\n", ret, thin_.c, exported(b, d, sym));
        return;
    }
    Str rc = nothing ? S("void") : thin_.c.p ? ct(thin_.ty) : ret, call_ = str(&args), f;
    if (eq(sym, "@indirect")) {
        // the first parameter is the address to call
        i64 c1 = find(str(&sig), ','), c2 = find(call_, ',');
        f = fmt("(({s} (*)({s}))p0)", rc, c1 < 0 ? S("void") : from(str(&sig), (size_t)c1 + 2));
        call_ = c2 < 0 ? S("") : from(call_, (size_t)c2 + 2);
    } else {
        Str key = fmt("{s} {s}({s})", rc, sym, str(&sig));
        Str *got = map_get(&externs, key);
        if (!got) {
            map_set(&externs, key, got = kept(fmt("x_{d}", next())));
            add(&protos, "extern {s} {s}({s}) __asm__(\"{s}\");\n", rc, *got, sig.n == 0 ? S("void") : str(&sig), eq(sym, "mmap") ? S("bl_mmap") : eq(sym, "munmap") ? S("bl_munmap") : sym);
        }
        f = *got;
    }
    if (nothing) {
        if (x->fallible) ERR(x->item->lo, "a C function that fails and returns nothing");
        O("{s}({s}); return 0;\n", f, call_);
        return;
    }
    O("{s} v = {s}({s});\n", rc, f, call_);
    if (some) O("{s} r; memset(&r, 0, sizeof r); r.tag = v ? {d} : {d}; if (v) {s} = v;\n", ret, z.at, 1 - z.at, thin_.c);
    else if (thin_.c.p) O("{s} r; memset(&r, 0, sizeof r); {s} = v;\n", ret, thin_.c);
    const char *back = thin_.c.p ? "r" : "v";
    if (!x->fallible) { O("return {s};\n", back); return; }
    // the C way of failing: -1 and errno
    Ty et = x->row.v[0];
    O("if ({s}) {{ {s} e; memset(&e, 0, sizeof e); e.f_{s} = errno; bl_fail = bl_box(&e, sizeof e); return {d}; }}\n*ret = {s}; return 0;\n",
        is_unsigned(thin_.c.p ? thin_.ty : x->ret) ? "v == 0 || v == (uint64_t)-1" : "v < 0", ct(et), nominal(et)->fields.v[0].name, et, back);
}
