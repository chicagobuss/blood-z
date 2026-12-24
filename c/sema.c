// Interned types, names, signatures and implementations: everything about definitions that does not need a
// function body. src/types.zig, src/names.zig and src/sema.zig; name lookup follows compiler/resolve/names.blood
// (`lookup`) and compiler/syntax/surface.blood (`declared_binding`).
#include "stage0.h"

Files files;
u32 err_file, err_at;
Str err_msg = S("");
Map impls, trait_ops, c_fns;
__typeof__(well) well;
Decls dup_decls;

_Noreturn void fail_(u32 file, u32 at, Str msg) { err_file = file; err_at = at; err_msg = msg; throw(); }

// ---- types ----

static LIST(Kind) kinds;
static const char *const prim_name[] = { "unit", "never", "bool", "str", "lit_int", "lit_float", "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f16", "f32", "f64" };

static void first_types(void) {
    static const KindTag tag[] = { K_unit, K_never, K_bool, K_str, K_lit_int, K_lit_float };
    for (Ty t = T_unit; t <= T_f64; t++) push(&kinds, { .kind = t < 6 ? tag[t] : t < T_f16 ? K_int : K_float });
}
Kind *kind_of(Ty t) { return &kinds.v[t]; }
size_t type_count(void) { return kinds.n; }

static void num(Buf *b, u64 v) { put(b, ((Str){ (char *)&v, 8 })); }
static void *copy(const void *v, size_t n) { void *r = alloc(n); if (n) memcpy(r, v, n); return r; }
#define OWN(l) ((l).v = copy((l).v, (l).n * sizeof *(l).v), (l).cap = (l).n)

Ty intern(Kind k) {
    static Map map;
    Buf w = { 0 };
    putch(&w, (char)k.kind);
    switch (k.kind) {
        case K_nominal: num(&w, P(k.nominal.decl)); EACH(Ty, y, k.nominal.args) num(&w, *y); break;
        case K_slice: case K_view: case K_buf: num(&w, k.elem); break;
        case K_array: num(&w, k.array.elem); num(&w, k.array.len); break;
        case K_tuple: case K_row: EACH(Ty, y, k.tuple) num(&w, *y); break;
        case K_closure: case K_func:
            num(&w, k.sig.params.n);
            EACH(SigParam, p, k.sig.params) num(&w, (u64)p->ty * 4 + p->access);
            num(&w, k.sig.ret); num(&w, k.sig.fails);
            break;
        case K_simd: num(&w, k.simd.lane); num(&w, k.simd.width); break;
        default: die("intern"); // the rest are made by first_types
    }
    bool found;
    void **got = map_put(&map, str(&w), &found);
    if (found) return (Ty)P(*got);
    Ty id = (Ty)kinds.n;
    *got = (void *)(uintptr_t)id;
    if (k.kind == K_nominal) OWN(k.nominal.args);
    if (k.kind == K_tuple || k.kind == K_row) OWN(k.tuple);
    if (k.kind == K_closure || k.kind == K_func) OWN(k.sig.params);
    push(&kinds, k);
    return id;
}
Ty slice_of(Ty e) { return intern((Kind){ .kind = K_slice, .elem = e }); }
Ty view_of(Ty e) { return intern((Kind){ .kind = K_view, .elem = e }); }
Ty tuple_of(Tys xs) { return intern((Kind){ .kind = K_tuple, .tuple = xs }); }

u32 bits(Ty t) {
    switch (t) {
        case T_u8: case T_i8: return 8;
        case T_u16: case T_i16: case T_f16: return 16;
        case T_u32: case T_i32: case T_f32: return 32;
        default: return 64;
    }
}
Ty strip(Ty t) { while (kind_of(t)->kind == K_view) t = kind_of(t)->elem; return t; }
bool has_ty(Tys l, Ty t) { EACH(Ty, x, l) if (*x == t) return true; return false; }

static void write_ty(Buf *o, Ty t);
static void write_tys(Buf *o, const char *l, Tys xs, const char *r) {
    put(o, l);
    for (size_t i = 0; i < xs.n; i++) { if (i > 0) put(o, ", "); write_ty(o, xs.v[i]); }
    put(o, r);
}
static void write_ty(Buf *o, Ty t) {
    Kind *k = kind_of(t);
    switch (k->kind) {
        case K_unit: put(o, "()"); break;
        case K_nominal: put(o, k->nominal.decl->full); if (k->nominal.args.n > 0) write_tys(o, "<", k->nominal.args, ">"); break;
        case K_slice: write_tys(o, "[", TYS(k->elem), "]"); break;
        case K_view: write_tys(o, "view ", TYS(k->elem), ""); break;
        case K_buf: write_tys(o, "buf<", TYS(k->elem), ">"); break;
        case K_array: write_tys(o, "[", TYS(k->array.elem), "; "); add(o, "{d}]", k->array.len); break;
        case K_tuple: write_tys(o, "(", k->tuple, ")"); break;
        case K_row: write_tys(o, "fails{", k->tuple, "}"); break;
        case K_closure: case K_func:
            put(o, k->kind == K_func ? "fn(" : "(");
            for (size_t i = 0; i < k->sig.params.n; i++) {
                SigParam *p = &k->sig.params.v[i];
                if (i > 0) put(o, ", ");
                if (p->access != VIEW) add(o, "{s} ", access_name[p->access]);
                write_ty(o, p->ty);
            }
            put(o, ") -> ");
            write_ty(o, k->sig.ret);
            if (k->sig.fails) put(o, " fails E");
            break;
        case K_simd: write_tys(o, "simd<", TYS(k->simd.lane), ", "); add(o, "{d}>", k->simd.width); break;
        default: put(o, prim_name[t]);
    }
}
Str ty_name(Ty t) { Buf o = { 0 }; write_ty(&o, t); return str(&o); }

// ---- names ----

static Map names, prelude;
Decl *decl_named(Str full) { return map_get(&names, full); }
size_t name_count(void) { return names.live; }

static Str join(Str x, Str y) { return x.n ? fmt("{s}.{s}", x, y) : y; }

static Decl *add_name(Item *item) {
    static u32 ids;
    Decl *d = new(Decl);
    *d = (Decl){ item, item->ns, item->ns, item->name, S(""), ids++ };
    i64 dot = rfind(item->name, '.');
    if (dot >= 0) {
        Str owner = cut(item->name, 0, (size_t)dot);
        d->leaf = from(item->name, (size_t)dot + 1);
        d->bind_ns = item->ns.n > 0 && is_upper(owner.p[0]) ? join(item->ns, owner) : owner;
    }
    d->full = join(d->bind_ns, d->leaf);
    bool found;
    void **got = map_put(&names, d->full, &found);
    if (found) push(&dup_decls, d); else *got = d;
    if (attr_of(item, "prelude")) map_set(&prelude, d->leaf, d);
    return d;
}

/// `fn st_Foo.get` beside `struct st_Foo`: a lowercase owner declared in the same namespace.
/// Run once every file is in.
static void settle_locals(Decls all) {
    EACH(Decl *, x, all) {
        Decl *d = *x;
        i64 dot = rfind(d->item->name, '.');
        if (dot < 0) continue;
        Str owner = cut(d->item->name, 0, (size_t)dot);
        if (d->ns.n == 0 || is_upper(owner.p[0]) || find(owner, '.') >= 0) continue;
        Str full_owner = join(d->ns, owner);
        Decl *od = decl_named(full_owner);
        if (!od || (od->item->kind != I_struct && od->item->kind != I_enum)) continue;
        if (decl_named(d->full) == d) map_remove(&names, d->full);
        d->bind_ns = full_owner;
        d->full = join(full_owner, d->leaf);
        map_set(&names, d->full, d);
    }
}

Decl *name_in(u32 file, Str full) {
    Decl *d = decl_named(full);
    if (d && dup_decls.n > 0 && d->item->file != file) EACH(Decl *, x, dup_decls) if ((*x)->item->file == file && eq((*x)->full, full)) return *x;
    return d;
}

static Decl *joined(u32 file, Str x, Str y) {
    char b[1024];
    if (x.n + y.n + 1 > sizeof b) fail(file, 0, "name too long: {s}", y);
    if (x.n) memcpy(b, x.p, x.n);
    b[x.n] = '.';
    memcpy(b + x.n + 1, y.p, y.n);
    return name_in(file, (Str){ b, x.n + 1 + y.n });
}

static Decl *exact(const From *f, Str head, bool absolute) {
    Decl *d;
    if (!absolute) {
        if ((d = joined(f->file, f->ns, head))) return d;
        if (find(head, '.') < 0 && f->bind_ns.n > 0 && (d = joined(f->file, f->bind_ns, head))) return d;
    }
    if ((d = name_in(f->file, head)) || absolute) return d;
    i64 dot = find(head, '.');
    if (dot < 0) return map_get(&prelude, head);
    Decl *p = map_get(&prelude, cut(head, 0, (size_t)dot));
    return p ? joined(f->file, p->full, from(head, (size_t)dot + 1)) : 0;
}

/// The longest head of `path` that names a definition, and what is left of it.
bool look(const Env *env, Str path, Hit *hit) {
    bool absolute = starts(path, "std.");
    for (i64 end = (i64)path.n; end >= 0; end = rfind(cut(path, 0, (size_t)end), '.')) {
        Decl *d = exact(&env->from, cut(path, 0, (size_t)end), absolute);
        if (d) { *hit = (Hit){ d, (size_t)end < path.n ? from(path, (size_t)end + 1) : S("") }; return true; }
    }
    return false;
}

Bind *env_find(const Env *e, Str name) { EACH(Bind, b, e->binds) if (eq(b->name, name)) return b; return 0; }

// ---- loading ----

static Decls decls;
static Map derives; // Item * -> Decls *

/// the list `m` keeps for `key`, made when missing
#define LIST_AT(T, m, key) ({ bool f_; void **v_ = map_put(m, key, &f_); if (!f_) *v_ = new(T); (T *)*v_; })

static void add_derive(Item *item, Str path) {
    Env env = ENV(.from = { item->ns, item->ns, item->file });
    Hit hit;
    if (!look(&env, path, &hit) || hit.decl->item->kind != I_trait) return;
    push(LIST_AT(Decls, &derives, KEY(P(item))), hit.decl);
}

static void add_impl(Item *it) {
    Type *trait = it->impl.trait, *target = it->impl.target;
    Env env = ENV(.from = { it->ns, it->ns, it->file });
    if (trait->kind != W_path) return;
    Hit hit, t;
    if (!look(&env, trait->path.name, &hit)) fail(it->file, it->lo, "impl of unknown trait {s}", trait->path.name);
    // `@derive impl Trait for Type;`
    if (attr_of(it, "derive")) {
        if (target->kind == W_path && look(&env, target->path.name, &t)) add_derive(t.decl->item, hit.decl->full);
        return;
    }
    Impl *x = new(Impl);
    *x = (Impl){ it, hit.decl, it->ns, false };
    push(LIST_AT(Impls, &impls, KEY(P(hit.decl))), x);
}

void load(Items items) {
    first_types();
    EACH(Item *, x, items) {
        ItemKind k = (*x)->kind;
        if (k != I_impl && k != I_test && k != I_layer_let && k != I_cleanup) push(&decls, add_name(*x));
    }
    settle_locals(decls);
    static const struct { const char *name; Decl **to; } known[] = {
        { "std.Eq", &well.eq }, { "std.Ord", &well.ord }, { "std.Show", &well.show }, { "std.Hash", &well.hash }, { "std.Default", &well.def },
        { "std.Copy", &well.copy }, { "std.Option", &well.option }, { "std.Result", &well.result }, { "std.Vec", &well.vec }, { "std.Iter", &well.iter },
        { "std.Ordering", &well.ordering },
    };
    for (size_t i = 0; i < sizeof known / sizeof *known; i++) {
        if (!(*known[i].to = decl_named(cstr(known[i].name)))) { say("standard library has no {s}\n", known[i].name); throw(); }
    }
    EACH(Decl *, x, decls) {
        Item *it = (*x)->item;
        if (it->kind == I_trait) EACH(Item *, op, it->trait) push(LIST_AT(Decls, &trait_ops, (*op)->name), *x);
        EACH(Attr, at, it->attrs) if (eq(at->path, "c_fn")) EACH(AttrArg, a, at->args) if (a->key.n == 0 && a->value->kind == E_str) map_set(&c_fns, a->value->str, *x);
        EACH(Attr, at, it->attrs) if (eq(at->path, "derive")) EACH(AttrArg, a, at->args) if (a->value->kind == E_path) add_derive(it, a->value->str);
    }
    EACH(Item *, x, items) if ((*x)->kind == I_impl) add_impl(*x);
    size_t n = decls.n;
    for (size_t i = 0; i < n; i++) {
        Decl *d = decls.v[i];
        Decls *l = map_get(&derives, KEY(P(d->item)));
        if (!l) continue;
        if (d->item->kind == I_struct) EACH(Decl *, t, *l) {
            Items made = derive_for_struct(d, *t);
            EACH(Item *, it, made) push(&decls, add_name(*it));
        }
        if (d->item->kind == I_func) EACH(Decl *, t, *l) {
            Item *it = derive_for_function(d, *t);
            if (it) push(&decls, add_name(it));
        }
    }
}

// ---- written types ----

Env decl_env(Decl *d) { return ENV(.from = { d->ns, d->bind_ns, d->item->file }, .generics = d->item->generics); }

Ty prim(Str name) {
    if (name.n < 2 || name.n > 5) return NONE;
    if (eq(name, "never")) return T_never;
    if (eq(name, "bool")) return T_bool;
    if (eq(name, "str")) return T_str;
    for (Ty t = T_u8; t <= T_f64; t++) if (eq(name, prim_name[t])) return t;
    return NONE;
}

static Sig sig_ty(const Env *env, const Type *t) {
    Sig s = { .fails = t->sig.fails };
    EACH(TArg, p, t->sig.params) push(&s.params, { p->access, ty_of(env, p->ty) });
    s.ret = t->sig.ret ? ty_of(env, t->sig.ret) : T_unit;
    return s;
}
static Tys tys_of(const Env *env, Types l) {
    Tys out = { 0 };
    EACH(Type *, x, l) push(&out, ty_of(env, *x));
    return out;
}

Ty ty_of(const Env *env, const Type *t) {
    u32 file = env->from.file;
    switch (t->kind) {
        case W_unit: return T_unit;
        case W_path: {
            Str name = t->path.name;
            Bind *b = env_find(env, name);
            if (b) { if (b->ty == NONE) fail(file, t->lo, "type parameter {s} is not known here", name); return b->ty; }
            if (eq(name, "Self")) { if (env->self == NONE) fail(file, t->lo, "no Self here"); return env->self; }
            Ty x = prim(name);
            if (x != NONE) return x;
            Hit hit;
            if (!look(env, name, &hit) || hit.rest.n > 0) fail(file, t->lo, "unknown type {s}", name);
            return nominal_ty(hit.decl, tys_of(env, t->path.args), file, t->lo);
        }
        case W_slice: return slice_of(ty_of(env, t->elem));
        case W_array: return intern((Kind){ .kind = K_array, .array = { ty_of(env, t->array.elem), t->array.len } });
        case W_tuple: return tuple_of(tys_of(env, t->tuple));
        case W_closure: return intern((Kind){ .kind = K_closure, .sig = sig_ty(env, t) });
        case W_func: return intern((Kind){ .kind = K_func, .sig = sig_ty(env, t) });
        case W_view: return view_of(ty_of(env, t->elem));
        case W_buf: return intern((Kind){ .kind = K_buf, .elem = ty_of(env, t->elem) });
        case W_simd: {
            Bind *b = env_find(env, t->simd.lane);
            Ty lane = b ? b->ty : prim(t->simd.lane);
            if (lane == NONE) { if (b) fail(file, t->lo, "simd lane"); fail(file, t->lo, "simd lane {s}", t->simd.lane); }
            return intern((Kind){ .kind = K_simd, .simd = { lane, t->simd.width } });
        }
        case W_dyn: fail(file, t->lo, "dyn is not supported");
        default: fail(file, t->lo, "a spliced type outside a quote");
    }
}

Ty nominal_ty(Decl *d, Tys args, u32 file, u32 at) {
    if (d->item->kind == I_alias) { Env env = decl_env(d); return ty_of(&env, d->item->alias.ty); }
    if (d->item->kind != I_struct && d->item->kind != I_enum) fail(file, at, "{s} is not a type", d->full);
    Generics g = d->item->generics;
    if (args.n > g.n) fail(file, at, "too many type arguments for {s}", d->full);
    if (args.n < g.n) {
        Tys full = { 0 };
        Env env = decl_env(d);
        for (size_t i = 0; i < g.n; i++) {
            if (i >= args.n && !g.v[i].def) fail(file, at, "{s} needs type arguments", d->full);
            push(&full, i < args.n ? args.v[i] : ty_of(&env, g.v[i].def));
            push(&env.binds, { g.v[i].name, full.v[i] });
        }
        args = full;
    }
    return intern((Kind){ .kind = K_nominal, .nominal = { d, args } });
}

Ty vec_of(Ty e) { return intern((Kind){ .kind = K_nominal, .nominal = { well.vec, TYS(e) } }); }
Ty option_of(Ty e) { return intern((Kind){ .kind = K_nominal, .nominal = { well.option, TYS(e) } }); }
Ty vec_elem(Ty t) { Kind *k = kind_of(t); return k->kind == K_nominal && k->nominal.decl == well.vec ? k->nominal.args.v[0] : NONE; }
bool is_bytes_slice(Ty t) { Kind *k = kind_of(t); return k->kind == K_slice && k->elem == T_u8; }
bool is_bytes(Ty t) { Kind *k = kind_of(t); return k->kind == K_nominal && eq(k->nominal.decl->full, "std.bytes.Bytes"); }

static FieldInfos field_infos(const Env *env, StructFields fs) {
    FieldInfos out = { 0 };
    for (size_t i = 0; i < fs.n; i++) push(&out, { fs.v[i].name.n > 0 ? fs.v[i].name : fmt("{d}", i), ty_of(env, fs.v[i].ty), fs.v[i].def });
    return out;
}
static Binds bind_all(Generics g, Tys args) {
    Binds out = { 0 };
    for (size_t i = 0; i < args.n; i++) push(&out, { g.v[i].name, args.v[i] });
    return out;
}

Nominal *nominal(Ty t) {
    static Map noms;
    Nominal *n = map_get(&noms, KEY(t));
    if (n) return n;
    Kind k = *kind_of(t);
    Item *it = k.nominal.decl->item;
    n = new(Nominal);
    n->env = decl_env(k.nominal.decl);
    n->env.binds = bind_all(it->generics, k.nominal.args);
    n->env.self = t;
    map_set(&noms, KEY(t), n);
    if (it->kind == I_struct) n->fields = field_infos(&n->env, it->struct_);
    else {
        sized(&n->variants, it->enum_.n);
        for (size_t i = 0; i < it->enum_.n; i++) n->variants.v[i] = (VariantInfo){ it->enum_.v[i].name, field_infos(&n->env, it->enum_.v[i].fields) };
    }
    return n;
}

// ---- facts about types ----

bool is_copy(Ty t) {
    Kind *k = kind_of(t);
    switch (k->kind) {
        case K_str: case K_buf: case K_row: return false;
        case K_nominal:
            if (!attr_of(k->nominal.decl->item, "derive") || !derives_trait(k->nominal.decl->item, well.copy)) return false;
            EACH(Ty, x, k->nominal.args) if (!is_copy(*x)) return false;
            return true;
        case K_array: return is_copy(k->array.elem);
        case K_tuple: EACH(Ty, x, k->tuple) if (!is_copy(*x)) return false; return true;
        default: return true;
    }
}
bool derives_trait(Item *item, Decl *trait) {
    Decls *l = map_get(&derives, KEY(P(item)));
    if (l) EACH(Decl *, d, *l) if (*d == trait) return true;
    return false;
}

#define YES ((void *)1)
/// whether `test` holds for any field of `n`
#define ANY_FIELD(n, f, test) ({ bool any_ = false; \
    EACH(FieldInfo, f, (n)->fields) if (!any_ && (test)) any_ = true; \
    EACH(VariantInfo, v_, (n)->variants) EACH(FieldInfo, f, v_->fields) if (!any_ && (test)) any_ = true; any_; })

static bool cell_slow(Ty t) {
    Kind k = *kind_of(t);
    switch (k.kind) {
        case K_nominal: {
            if (attr_of(k.nominal.decl->item, "interior_mut")) return true;
            Nominal *n = nominal(t);
            return ANY_FIELD(n, f, f->ty != t && is_cell(f->ty));
        }
        case K_array: return is_cell(k.array.elem);
        case K_tuple: EACH(Ty, x, k.tuple) if (is_cell(*x)) return true; return false;
        default: return false;
    }
}
bool is_cell(Ty t) {
    static Map memo;
    void **got = map_at(&memo, KEY(t));
    if (got) return *got;
    map_set(&memo, KEY(t), 0);
    bool r = cell_slow(t);
    map_set(&memo, KEY(t), r ? YES : 0);
    return r;
}

static bool holds(Ty x, Ty t, Map *seen) {
    if (x == t) return true;
    Kind k = *kind_of(x);
    if (k.kind != K_nominal && k.kind != K_tuple && k.kind != K_array) return false;
    bool found;
    map_put(seen, KEY(x), &found);
    if (found) return false;
    if (k.kind == K_array) return holds(k.array.elem, t, seen);
    if (k.kind == K_tuple) { EACH(Ty, y, k.tuple) if (holds(*y, t, seen)) return true; return false; }
    Nominal *n = nominal(x);
    return ANY_FIELD(n, f, holds(f->ty, t, seen));
}
bool boxed(Ty t, Ty f) {
    static Map memo;
    KindTag k = kind_of(f)->kind;
    if (k != K_nominal && k != K_tuple && k != K_array) return false;
    void **got = map_at(&memo, KEY(t, f));
    if (got) return *got;
    Map seen = { 0 };
    bool r = holds(f, t, &seen);
    map_set(&memo, KEY(t, f), r ? YES : 0);
    return r;
}

static bool plain_slow(Ty t) {
    Kind k = *kind_of(t);
    switch (k.kind) {
        case K_str: case K_buf: return false;
        case K_nominal: {
            Nominal *n = nominal(t);
            EACH(FieldInfo, f, n->fields) if (!is_plain(f->ty)) return false;
            EACH(VariantInfo, v, n->variants) EACH(FieldInfo, f, v->fields) if (!is_plain(f->ty) || boxed(t, f->ty)) return false;
            return true;
        }
        case K_array: return is_plain(k.array.elem);
        case K_tuple: EACH(Ty, x, k.tuple) if (!is_plain(*x)) return false; return true;
        default: return true;
    }
}
bool is_plain(Ty t) {
    static Map memo;
    void **got = map_at(&memo, KEY(t));
    if (got) return *got;
    map_set(&memo, KEY(t), YES);
    bool r = plain_slow(t);
    map_set(&memo, KEY(t), r ? YES : 0);
    return r;
}
bool by_ptr(Ty t) {
    KindTag k = kind_of(t)->kind;
    return k == K_str || k == K_nominal || k == K_array || k == K_tuple || k == K_buf;
}

// ---- matching a written type against a real one ----

bool unify(const Env *env, Binds binds, const Type *pat, Ty t) {
    if (pat->kind == W_path && pat->path.args.n == 0) EACH(Bind, b, binds) if (eq(b->name, pat->path.name)) {
        if (b->ty != NONE) {
            if (b->ty == t || is_lit(t)) return true;
            if (is_lit(b->ty)) { b->ty = t; return true; }
            return strip(b->ty) == strip(t);
        }
        if (t != T_never) b->ty = t;
        return true;
    }
    if (pat->kind != W_view) t = strip(t);
    Kind k = *kind_of(t);
    switch (pat->kind) {
        case W_path: {
            Str name = pat->path.name;
            if (eq(name, "Self") && env->self != NONE) return env->self == t;
            Bind *b = env_find(env, name);
            if (b && b->ty != NONE) return b->ty == t;
            Ty x = prim(name);
            if (x != NONE) return x == t || (is_lit(t) && x != T_str && x != T_bool);
            Hit hit;
            if (!look(env, name, &hit)) return false;
            if (hit.decl->item->kind == I_alias) return unify(env, binds, hit.decl->item->alias.ty, t);
            if (k.kind != K_nominal || k.nominal.decl != hit.decl) return false;
            for (size_t i = 0; i < pat->path.args.n; i++) if (!unify(env, binds, pat->path.args.v[i], k.nominal.args.v[i])) return false;
            return true;
        }
        case W_unit: return t == T_unit;
        case W_view: return unify(env, binds, pat->elem, k.kind == K_view ? k.elem : t);
        case W_slice: { Ty e = elem_of(t); return e != NONE && unify(env, binds, pat->elem, e); }
        case W_array: return k.kind == K_array && k.array.len == pat->array.len && unify(env, binds, pat->array.elem, k.array.elem);
        case W_buf: return k.kind == K_buf && unify(env, binds, pat->elem, k.elem);
        case W_tuple:
            if (k.kind != K_tuple || k.tuple.n != pat->tuple.n) return false;
            for (size_t i = 0; i < k.tuple.n; i++) if (!unify(env, binds, pat->tuple.v[i], k.tuple.v[i])) return false;
            return true;
        case W_closure: case W_func:
            if (k.kind != K_func && !(k.kind == K_closure && pat->kind == W_closure)) return false;
            if (k.sig.params.n != pat->sig.params.n) return false;
            for (size_t i = 0; i < k.sig.params.n; i++) if (!unify(env, binds, pat->sig.params.v[i].ty, k.sig.params.v[i].ty)) return false;
            return !pat->sig.ret || unify(env, binds, pat->sig.ret, k.sig.ret);
        case W_simd: {
            if (k.kind != K_simd || k.simd.width != pat->simd.width) return false;
            Type l = { .lo = pat->lo, .kind = W_path, .path = { pat->simd.lane, { 0 } } };
            return unify(env, binds, &l, k.simd.lane);
        }
        default: return false;
    }
}

Ty elem_of(Ty t) {
    Kind *k = kind_of(t);
    switch (k->kind) {
        case K_slice: case K_buf: return k->elem;
        case K_array: return k->array.elem;
        case K_str: return T_u8;
        case K_nominal: { Ty e = vec_elem(t); return e != NONE ? e : is_bytes(t) ? T_u8 : NONE; }
        default: return NONE;
    }
}

// ---- implementations ----

static Impl *derived_impl(Decl *d, Decl *trait);

/// `unify` lets a Vec stand in for a slice, which is right for arguments and wrong for `impl .. for [T]`.
static bool head_fits(const Type *pat, KindTag k) {
    if (pat->kind == W_slice) return k == K_slice;
    if (pat->kind == W_path) return k != K_str || !eq(pat->path.name, "u8");
    return pat->kind != W_view || k == K_view;
}

static bool impl_fits(const Impl *im, Ty self, Binds targs, Binds *binds) {
    Item *it = im->item;
    Type *trait = it->impl.trait;
    EACH(Generic, g, it->generics) push(binds, { g->name, NONE });
    Env env = ENV(.from = { im->ns, im->ns, it->file });
    if (!head_fits(it->impl.target, kind_of(self)->kind) || !unify(&env, *binds, it->impl.target, self)) return false;
    if (targs.n > 0 && trait->kind == W_path && trait->path.args.n == targs.n) {
        for (size_t i = 0; i < targs.n; i++) {
            Ty t = targs.v[i].ty;
            if (t != NONE && !is_lit(t) && !unify(&env, *binds, trait->path.args.v[i], t)) return false;
        }
    }
    for (size_t i = 0; i < binds->n; i++) {
        if (binds->v[i].ty != NONE) EACH(Type *, bound, it->generics.v[i].bounds) if (!satisfies(&env, *bound, binds->v[i].ty)) return false;
    }
    return true;
}

static ImplHit *impl_slow(Decl *trait, Ty self, Binds targs) {
    Kind k = *kind_of(self);
    if (k.kind == K_nominal && derives_trait(k.nominal.decl->item, trait)) {
        Impl *im = derived_impl(k.nominal.decl, trait);
        if (im) {
            ImplHit *hit = new(ImplHit);
            *hit = (ImplHit){ im, bind_all(k.nominal.decl->item->generics, k.nominal.args) };
            return hit;
        }
    }
    Impls *l = map_get(&impls, KEY(P(trait)));
    if (l) EACH(Impl *, im, *l) {
        ImplHit hit = { *im, { 0 } };
        if (impl_fits(*im, self, targs, &hit.binds)) return copy(&hit, sizeof hit);
    }
    return 0;
}
ImplHit *find_impl(Decl *trait, Ty self, Binds targs) {
    static Map memo;
    u64 h = 7;
    EACH(Bind, b, targs) h = h * 1000003 + b->ty;
    void **got = map_at(&memo, KEY(P(trait), self, h));
    if (got) return *got;
    ImplHit *r = impl_slow(trait, self, targs);
    map_set(&memo, KEY(P(trait), self, h), r);
    return r;
}

bool satisfies(const Env *env, const Type *bound, Ty t) {
    static const char *const markers[] = { "std.Clone", "std.Discard", "std.Storable", "std.Portable", "std.Shareable", "std.Name", "std.Variants", "std.Enum", "std.EnumTag", "std.FromName" };
    if (bound->kind != W_path || starts(bound->path.name, "?")) return true;
    Hit hit;
    if (!look(env, bound->path.name, &hit) || hit.decl->item->kind != I_trait) return true;
    if (hit.decl == well.copy) return is_copy(t);
    for (size_t i = 0; i < sizeof markers / sizeof *markers; i++) if (eq(hit.decl->full, markers[i])) return true;
    return find_impl(hit.decl, t, (Binds){ 0 });
}

// ---- the common derives, written as Blood and parsed ----

static Str common_text(Decl *d, Decl *trait);

static Impl *derived_impl(Decl *d, Decl *trait) {
    static Map done;
    void **got = map_at(&done, KEY(P(d->item), P(trait)));
    if (got) return *got;
    map_set(&done, KEY(P(d->item), P(trait)), 0);
    Str text = common_text(d, trait);
    if (!text.p) return 0;
    Items items = { 0 };
    Parsed r = parse_file(text, d->item->file, &items);
    if (r == BAD_TOKEN) fail(d->item->file, d->item->lo, "derived text for {s}", d->full);
    if (r != PARSED) fail(d->item->file, d->item->lo, "derived {s} for {s} does not parse: {s}\n{s}", trait->full, d->full, parse_err, text);
    Impl *im = new(Impl);
    *im = (Impl){ items.v[0], trait, d->ns, true };
    im->item->ns = d->ns;
    map_set(&done, KEY(P(d->item), P(trait)), im);
    return im;
}

void pat_text(Buf *o, const Variant *v, const char *pre) {
    add(o, "Self.{s}", v->name);
    if (v->fields.n == 0) return;
    put(o, v->positional ? "(" : " { ");
    for (size_t i = 0; i < v->fields.n; i++) {
        if (i > 0) put(o, ", ");
        if (!v->positional) add(o, "{s}: ", v->fields.v[i].name);
        add(o, "{s}{d}", pre, i);
    }
    put(o, v->positional ? ")" : " }");
}

static void both(Buf *o, const Variant *v, const char *then) {
    pat_text(o, v, "a");
    put(o, " => match b {\n");
    pat_text(o, v, "b");
    put(o, then);
}

static Str common_text(Decl *d, Decl *trait) {
    if (trait != well.eq && trait != well.ord && trait != well.show && trait != well.hash && trait != well.def) return derive_text(d, trait);
    Buf b = { 0 }, *o = &b;
    Generics g = d->item->generics;
    bool st = d->item->kind == I_struct;
    StructFields fields = { 0 };
    Variants variants = { 0 };
    if (st) fields = d->item->struct_; else variants = d->item->enum_;
    put(o, "impl");
    for (size_t i = 0; i < g.n; i++) add(o, "{s}{s}", i == 0 ? "<" : ", ", g.v[i].name);
    if (g.n > 0) put(o, ">");
    add(o, " {s} for {s}", trait->full, d->full);
    for (size_t i = 0; i < g.n; i++) add(o, "{s}{s}", i == 0 ? "<" : ", ", g.v[i].name);
    if (g.n > 0) put(o, ">");
    put(o, " {\n");
    if (trait == well.eq) {
        put(o, "fn eq(a: Self, b: Self) -> bool {\n");
        if (st) {
            EACH(StructField, f, fields) add(o, "if !std.Eq.eq(a.{s}, b.{s}) {{ return false }}\n", f->name, f->name);
            put(o, "true }\n");
        } else {
            put(o, "if stage0_tag(a) != stage0_tag(b) { return false }\nmatch a {\n");
            EACH(Variant, v, variants) if (v->fields.n > 0) {
                both(o, v, " => ");
                for (size_t i = 0; i < v->fields.n; i++) add(o, "{s}std.Eq.eq(a{d}, b{d})", i > 0 ? " && " : "", i, i);
                put(o, "\n_ => false\n}\n");
            }
            put(o, "_ => true\n} }\n");
        }
    } else if (trait == well.ord) {
        put(o, "fn cmp(a: Self, b: Self) -> std.Ordering {\n");
        if (st) {
            EACH(StructField, f, fields) add(o, "match std.Ord.cmp(a.{s}, b.{s}) {{ std.Ordering.Equal => (), other => return other }}\n", f->name, f->name);
            put(o, "std.Ordering.Equal }\n");
        } else {
            put(o, "if stage0_tag(a) != stage0_tag(b) { return std.Ord.cmp(stage0_tag(a), stage0_tag(b)) }\nmatch a {\n");
            EACH(Variant, v, variants) if (v->fields.n > 0) {
                both(o, v, " => {\n");
                for (size_t i = 0; i < v->fields.n; i++) add(o, "match std.Ord.cmp(a{d}, b{d}) {{ std.Ordering.Equal => (), other => return other }}\n", i, i);
                put(o, "std.Ordering.Equal }\n_ => std.Ordering.Equal\n}\n");
            }
            put(o, "_ => std.Ordering.Equal\n} }\n");
        }
        put(o, "fn unordered(a: Self) -> bool { false }\n");
    } else if (trait == well.hash) {
        put(o, "fn hash(a: Self) -> u64 {\n");
        if (st) {
            put(o, "let h: u64 = 14695981039346656037\n");
            EACH(StructField, f, fields) add(o, "h = stage0_mix(h, std.Hash.hash(a.{s}))\n", f->name);
        } else {
            put(o, "let h: u64 = stage0_mix(14695981039346656037, stage0_tag(a).to_u64())\nmatch a {\n");
            EACH(Variant, v, variants) if (v->fields.n > 0) {
                pat_text(o, v, "a");
                put(o, " => {\n");
                for (size_t i = 0; i < v->fields.n; i++) add(o, "h = stage0_mix(h, std.Hash.hash(a{d}))\n", i);
                put(o, "}\n");
            }
            put(o, "_ => ()\n}\n");
        }
        put(o, "h }\n");
    } else if (trait == well.show) {
        put(o, "fn show(a: Self, mut s: str) {\n");
        if (st) {
            add(o, "s.push(\"{s} {{ \")\n", d->leaf);
            for (size_t i = 0; i < fields.n; i++) add(o, "s.push(\"{s}{s}: \")\nstd.Show.show(a.{s}, mut s)\n", i > 0 ? ", " : "", fields.v[i].name, fields.v[i].name);
            put(o, "s.push(\" }\") }\n");
        } else {
            put(o, "match a {\n");
            EACH(Variant, v, variants) {
                pat_text(o, v, "a");
                if (v->fields.n == 0) { add(o, " => s.push(\"{s}.{s}\")\n", d->leaf, v->name); continue; }
                add(o, " => {{\ns.push(\"{s}.{s}{s}\")\n", d->leaf, v->name, v->positional ? "(" : " { ");
                for (size_t i = 0; i < v->fields.n; i++) {
                    if (!v->positional) add(o, "s.push(\"{s}{s}: \")\n", i > 0 ? ", " : "", v->fields.v[i].name);
                    else if (i > 0) put(o, "s.push(\", \")\n");
                    add(o, "std.Show.show(a{d}, mut s)\n", i);
                }
                add(o, "s.push(\"{s}\")\n}}\n", v->positional ? ")" : " }");
            }
            put(o, "} }\n");
        }
    } else {
        put(o, "fn default() -> Self {\n");
        if (st) {
            put(o, "Self { ");
            EACH(StructField, f, fields) if (!f->def) add(o, "{s}: std.Default.default(), ", f->name);
            put(o, "} }\n");
        } else {
            size_t pick = 0;
            for (size_t i = 0; i < variants.n; i++) EACH(Attr, at, variants.v[i].attrs) if (eq(at->path, "default")) pick = i;
            add(o, "Self.{s} }}\n", variants.v[pick].name);
        }
    }
    put(o, "}\n");
    return str(o);
}
