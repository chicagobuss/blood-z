// Blood's own derives, written by hand, as src/derive.zig has them. In Blood a derive is a Blood function that
// builds code while compiling; running those here would need a Blood interpreter. Each one the compiler uses is
// instead written out below as the Blood text it would produce, then parsed like any other source.
// The rules come from the derivers themselves; each function names its source.
#include "stage0.h"

static Str last(Str p) { return from(p, (size_t)(rfind(p, '.') + 1)); }
/// `@Trait(key: value)`
static Expr *attr_arg(Attrs attrs, const char *trait, const char *key) {
    EACH(Attr, at, attrs) if (eq(last(at->path), trait)) EACH(AttrArg, x, at->args) if (eq(x->key, key)) return x->value;
    return 0;
}
static Str attr_str(Attrs attrs, const char *trait, const char *key) {
    Expr *v = attr_arg(attrs, trait, key);
    return v && v->kind == E_str ? v->str : S("");
}

/// `ByteSlice` as `byte_slice` (std.text.camel_case)
static Str snake(Str name) {
    Buf o = { 0 };
    for (size_t i = 0; i < name.n; i++) {
        char c = name.p[i];
        if (is_upper(c)) {
            if (i > 0) putch(&o, '_');
            c = (char)(c + 32);
        }
        putch(&o, c);
    }
    return str(&o);
}
static Str quoted(Str x) {
    Buf o = { 0 };
    putch(&o, '"');
    for (size_t i = 0; i < x.n; i++) {
        char c = x.p[i];
        if (c == '"' || c == '\\') putch(&o, '\\');
        if (c == '$') putch(&o, '$');
        putch(&o, c);
    }
    putch(&o, '"');
    return str(&o);
}

typedef enum { ONE, OPT, VEC } Shape;
typedef struct { Shape shape; Ty elem; } Flat;
static Flat flat(Ty t) {
    Kind *k = kind_of(t);
    if (k->kind == K_nominal && k->nominal.args.n == 1) {
        if (k->nominal.decl == well.option) return (Flat){ OPT, k->nominal.args.v[0] };
        if (k->nominal.decl == well.vec) return (Flat){ VEC, k->nominal.args.v[0] };
    }
    return (Flat){ ONE, t };
}
static Str name_of(Ty t) {
    Kind *k = kind_of(t);
    return k->kind == K_nominal ? k->nominal.decl->full : S("");
}

/// One struct, or one variant of an enum, seen the same way.
typedef struct { Variant *v; StructFields fields; FieldInfos tys; } Rec;
typedef LIST(Rec) Recs;

typedef struct { Buf o; Decl *d, *trait; Recs recs; bool is_enum; } Maker;
#define W(...) add(&m->o, __VA_ARGS__)

/// The value of field `i` inside the arm or function body that `begin` opened.
static Str val(Maker *m, Rec *r, size_t i) {
    if (m->is_enum) return fmt("a{d}", i);
    return fmt("x.{s}", r->fields.v[i].name);
}
static void open(Maker *m, Rec *r) {
    if (!r->v) return;
    pat_text(&m->o, r->v, "a");
    W(" => {{\n");
}
static void close(Maker *m, Rec *r) { if (r->v) W("}}\n"); }
static void begin(Maker *m) {
    W("{{\n");
    if (m->is_enum) W("match x {{\n");
}
static void end(Maker *m) {
    if (m->is_enum) W("}}\n");
    W("}}\n");
}
/// `Self { a: <0>, b: <1> }` or `Self.V(<0>, <1>)`; `part` writes one value
static void build(Maker *m, Rec *r, void (*part)(Maker *, const void *, Rec *, size_t), const void *ctx) {
    bool pos = r->v && r->v->positional;
    if (r->v) W("Self.{s}", r->v->name); else W("Self");
    if (r->fields.n == 0 && r->v) return;
    W("{s}", pos ? "(" : " { ");
    for (size_t i = 0; i < r->fields.n; i++) {
        if (i > 0) W(", ");
        if (!pos) W("{s}: ", r->fields.v[i].name);
        part(m, ctx, r, i);
    }
    W("{s}", pos ? ")" : " }");
}

// ---- blood.eval.Reflect: compiler/eval/reflect_derive.blood ----
// a value as the bytecode machine sees it, and back

static void reify(Maker *m, Str x) {
    if (m->is_enum) W("match {s} {{\n", x);
    for (size_t i = 0; i < m->recs.n; i++) {
        Rec *r = &m->recs.v[i];
        open(m, r);
        for (size_t j = 0; j < r->fields.n; j++) {
            if (m->is_enum) W("let p{d} = blood.eval.Reflect.reify(a{d}, mut heap)?\n", j, j);
            else W("let p{d} = blood.eval.Reflect.reify({s}.{s}, mut heap)?\n", j, x, r->fields.v[j].name);
        }
        if (m->is_enum) W("blood.eval.rf_pack_enum({d}u64, [", i); else W("blood.eval.rf_pack_record([");
        for (size_t j = 0; j < r->fields.n; j++) W("{s}p{d}", j > 0 ? ", " : "", j);
        W("], mut heap)\n");
        close(m, r);
    }
    if (m->is_enum) W("}}\n");
}
static void read_part(Maker *m, const void *ctx, Rec *r, size_t i) {
    (void)ctx, (void)r;
    W("blood.eval.Reflect.materialize(rf.items[{d}], heap)?", i);
}
static void materialize(Maker *m) {
    if (m->is_enum) W("match blood.eval.rf_tag(v, heap)? {{\n");
    for (size_t i = 0; i < m->recs.n; i++) {
        Rec *r = &m->recs.v[i];
        if (m->is_enum) W("{d} => {{\n", i);
        W("{s} blood.eval.rf_fields(v, heap, {d}u64, {s})?\n", r->fields.n > 0 ? "let rf =" : "let _ =", r->fields.n, m->is_enum ? "true" : "false");
        build(m, r, read_part, 0);
        W("\n");
        if (m->is_enum) W("}}\n");
    }
    if (m->is_enum) W("_ => fail blood.eval.Gap {{ what: \"reflection: unknown {s} variant\" }}\n}}\n", m->d->full);
}

// ---- bind.Pack: std/bind/pack_derive.blood ----
// Struct fields in order without tags; a variant is its index, then its fields. The real derive also
// charges each record's size against a budget, which only decides how soon a hostile input is refused:
// here every record costs 1.

static const char *pack_bytes(Rec *r, size_t i) {
    if (r->tys.n == 0) return 0;
    Kind *k = kind_of(r->tys.v[i].ty);
    if (k->kind == K_buf && k->elem == T_u8) return "buf";
    Flat f = flat(r->tys.v[i].ty);
    return f.shape == VEC && f.elem == T_u8 ? "vec" : 0;
}
static void unpack_part(Maker *m, const void *ctx, Rec *r, size_t i) {
    (void)ctx;
    const char *k = pack_bytes(r, i);
    if (k) W("bind.unpack_u8_{s}(bytes, mut r)?", k); else W("bind.Pack.unpack(bytes, mut r)?");
}
static void pack(Maker *m) {
    W("fn pack(x: Self, mut out: buf<u8>) ");
    begin(m);
    for (size_t tag = 0; tag < m->recs.n; tag++) {
        Rec *r = &m->recs.v[tag];
        open(m, r);
        if (m->is_enum) W("bind.Pack.pack({d}u64, mut out)\n", tag);
        for (size_t i = 0; i < r->fields.n; i++) {
            const char *k = pack_bytes(r, i);
            if (k) W("bind.pack_u8_{s}({s}, mut out)\n", k, val(m, r, i));
            else W("bind.Pack.pack({s}, mut out)\n", val(m, r, i));
        }
        close(m, r);
    }
    end(m);
    W("fn unpack(bytes: [u8], mut r: bind.Reader) -> Self fails {{ std.Malformed }} {{\nbind.enter_record(mut r, 1)?\ndefer bind.leave(mut r)\n");
    if (!m->is_enum) build(m, &m->recs.v[0], unpack_part, 0);
    else {
        W("let start: u64 = r.at\nlet tag: u64 = bind.Pack.unpack(bytes, mut r)?\nmatch tag {{\n");
        for (size_t tag = 0; tag < m->recs.n; tag++) {
            W("{d} => ", tag);
            build(m, &m->recs.v[tag], unpack_part, 0);
            W("\n");
        }
        W("_ => fail std.Malformed {{ at: start }}\n}}\n");
    }
    W("}}\n");
}

// ---- compiler.BirIds: compiler/derive/bir_ids.blood ----

typedef enum { VIA, CARRIER, CALL, EXT, DEF, READ, SLOT, PASSIVE } Role;
typedef struct {
    Role kind;
    Shape shape;
    const char *what; // `Type`, `Callee`.. for ext; `place`, `buf_read`, `atom` for carrier
    int writing; // 0, 1, or -1: the flag field `flag` says
    size_t flag;
    i64 order;
} Plan;

static Plan plan(Maker *m, Rec *r, size_t i) {
    StructField *f = &r->fields.v[i];
    Flat fl = flat(r->tys.v[i].ty);
    Plan p = { .kind = VIA, .shape = fl.shape, .what = "", .writing = -1 };
    Expr *x = attr_arg(f->attrs, "BirIds", "order");
    if (x && x->kind == E_int) p.order = (i64)x->int_.value;
    Str role = attr_str(f->attrs, "BirIds", "role");
    Str access = attr_str(f->attrs, "BirIds", "access");
    Str write_if = attr_str(f->attrs, "BirIds", "write_if");
    if (write_if.n > 0) {
        for (size_t k = 0; k < r->fields.n; k++) if (eq(r->fields.v[k].name, write_if)) p.flag = k;
    } else p.writing = eq(access, "write");
    if (is_int(fl.elem)) {
        static const char *const roles[][2] = { { "type", "Type" }, { "layout", "Layout" }, { "callee", "Callee" }, { "quote", "Quote" }, { "const", "Const" } };
        for (int k = 0; k < 5; k++) if (eq(role, roles[k][0])) {
            p.kind = EXT;
            p.what = roles[k][1];
            return p;
        }
        if (eq(role, "reg")) p.kind = eq(access, "def") ? DEF : READ;
        else if (eq(role, "slot")) p.kind = SLOT;
        else if (eq(role, "block") || eq(role, "plain")) p.kind = PASSIVE;
        else fail(m->d->item->file, m->d->item->lo, "field {s} has no BirIds role", f->name);
        return p;
    }
    Str n = name_of(fl.elem);
    static const char *const carriers[][2] = { { "compiler.BirPlace", "place" }, { "compiler.BirBufRead", "buf_read" }, { "compiler.AtomTarget", "atom" } };
    for (int k = 0; k < 3; k++) if (eq(n, carriers[k][0])) {
        p.kind = CARRIER;
        p.what = carriers[k][1];
    }
    if (eq(n, "compiler.BirCallArg")) p.kind = CALL;
    return p;
}
static bool has_def(StructFields fs) {
    EACH(StructField, x, fs) if (eq(attr_str(x->attrs, "BirIds", "access"), "def")) return true;
    return false;
}
/// Whether some register this value defines is inside it.
static bool has_defs(Maker *m, Ty t0) {
    Ty t = flat(t0).elem;
    if (kind_of(t)->kind != K_nominal) return false;
    Decl *d = kind_of(t)->nominal.decl;
    Item *it = d->item;
    // written by hand outside Blood's own list: may define two
    if (!attr_of(it, "derive") && !starts(d->full, "std.") && !eq(it->name, "BirCallArg") && find_impl(m->trait, t, (Binds){ 0 })) return true;
    Nominal *n = nominal(t);
    if (it->kind == I_struct) {
        if (has_def(it->struct_)) return true;
        EACH(FieldInfo, x, n->fields) if (x->ty != t && has_defs(m, x->ty)) return true;
    } else if (it->kind == I_enum) {
        for (size_t i = 0; i < it->enum_.n; i++) {
            if (has_def(it->enum_.v[i].fields)) return true;
            EACH(FieldInfo, x, n->variants.v[i].fields) if (x->ty != t && has_defs(m, x->ty)) return true;
        }
    }
    return false;
}
static void map_part(Maker *m, const void *ctx, Rec *r, size_t i) {
    Str v = val(m, r, i);
    const Plan *p = (const Plan *)ctx + i;
    const char *table;
    switch (p->kind) {
        case EXT: table = strcmp(p->what, "Type") == 0 ? "types" : "defs"; break;
        case DEF: case READ: table = "regs"; break;
        case SLOT: table = "slots"; break;
        case PASSIVE: W("{s}{s}", v, p->shape == VEC ? ".clone()" : ""); return;
        default: W("compiler.BirIds.map_ids({s}, maps)", v); return;
    }
    W("compiler.{s}(maps.{s}, {s})", p->shape == ONE ? "mapped_id" : p->shape == OPT ? "mapped_optional_id" : "mapped_ids", table, v);
}
static bool plan_less(const void *x, const void *y, const void *ctx) {
    const Plan *q = ctx;
    size_t a = *(const size_t *)x, b = *(const size_t *)y;
    return q[a].order != q[b].order ? q[a].order < q[b].order : a < b;
}
static const char *by_shape(Shape x, const char *one, const char *opt, const char *vec) { return x == ONE ? one : x == OPT ? opt : vec; }

static void bir_ids(Maker *m) {
    Plan **all = alloc(m->recs.n * sizeof *all);
    size_t **sorted = alloc(m->recs.n * sizeof *sorted);
    for (size_t k = 0; k < m->recs.n; k++) {
        Rec *r = &m->recs.v[k];
        size_t n = r->fields.n;
        all[k] = alloc(n * sizeof(Plan));
        sorted[k] = alloc(n * sizeof(size_t));
        for (size_t i = 0; i < n; i++) {
            all[k][i] = plan(m, r, i);
            sorted[k][i] = i;
        }
        sort(sorted[k], n, sizeof(size_t), plan_less, all[k]);
    }
    enum { V_ext, V_reads, V_writes, V_locals };
    static const char *const visits[][2] = {
        { "push_operands", "Vec<compiler.OpOperand>" }, { "push_reads", "Vec<u32>" }, { "push_writes", "Vec<u32>" }, { "push_locals", "compiler.LocalOperands" },
    };
    for (int vis = 0; vis < 4; vis++) {
        W("fn {s}(x: Self, mut out: {s}) ", visits[vis][0], visits[vis][1]);
        begin(m);
        for (size_t k = 0; k < m->recs.n; k++) {
            Rec *r = &m->recs.v[k];
            open(m, r);
            for (size_t j = 0; j < r->fields.n; j++) {
                size_t i = sorted[k][j];
                Plan *p = &all[k][i];
                Str v = val(m, r, i);
                Str wr = p->writing >= 0 ? (p->writing ? S("true") : S("false")) : val(m, r, p->flag);
                if (p->kind == VIA || p->kind == CALL || (p->kind == CARRIER && vis == V_ext)) {
                    W("compiler.BirIds.{s}({s}, mut out)\n", visits[vis][0], v);
                    continue;
                }
                const char *ids = by_shape(p->shape, "id", "opt", "ids");
                const char *opt_vec = by_shape(p->shape, "", "_opt", "_vec");
                const char *opt_s = by_shape(p->shape, "", "_opt", "s");
                if (vis == V_ext) {
                    if (p->kind == EXT) W("compiler.push_ext_{s}(mut out, compiler.BirExtRole.{s}, {s})\n", ids, p->what, v);
                } else if (vis == V_reads) {
                    if (p->kind == READ) W("compiler.push_reg_{s}(mut out, {s})\n", ids, v);
                    if (p->kind == CARRIER) W("compiler.push_{s}_reads{s}(mut out, {s})\n", p->what, opt_vec, v);
                } else if (vis == V_writes) {
                    if (p->kind == SLOT) W("compiler.push_reg_{s}_if(mut out, {s}, {s})\n", ids, wr, v);
                    if (p->kind == CARRIER) W("compiler.push_{s}_writes{s}(mut out, {s}, {s})\n", p->what, opt_vec, v, wr);
                } else {
                    if (p->kind == DEF) W("compiler.push_local_def{s}(mut out, {s})\n", opt_s, v);
                    if (p->kind == READ) W("compiler.push_local_read{s}(mut out, {s})\n", opt_s, v);
                    if (p->kind == SLOT) W("compiler.push_local_slot{s}(mut out, {s}, {s})\n", opt_s, v, wr);
                    if (p->kind == CARRIER) W("compiler.push_{s}_locals{s}(mut out, {s}, {s})\n", p->what, opt_vec, v, wr);
                }
            }
            close(m, r);
        }
        end(m);
    }
    W("fn local_defs(x: Self) -> (Option<u32>, Option<u32>) ");
    begin(m);
    for (size_t k = 0; k < m->recs.n; k++) {
        Rec *r = &m->recs.v[k];
        open(m, r);
        enum { D_one, D_opt, D_via };
        struct { int kind; Str v; } ds[3];
        size_t n = 0;
        for (size_t j = 0; j < r->fields.n; j++) {
            size_t i = sorted[k][j];
            Plan *p = &all[k][i];
            int kind = -1;
            if (p->kind == DEF) kind = p->shape == ONE ? D_one : D_opt;
            if (p->kind == VIA && has_defs(m, r->tys.v[i].ty)) kind = D_via;
            if (kind < 0) continue;
            if (n == 2) fail(m->d->item->file, m->d->item->lo, "more than two registers defined");
            ds[n].kind = kind;
            ds[n++].v = val(m, r, i);
        }
        if (n == 0) W("compiler.no_local_defs()\n");
        if (n == 1) W("compiler.{s}({s})\n", ds[0].kind == D_one ? "one_local_def" : ds[0].kind == D_opt ? "one_opt_local_def" : "BirIds.local_defs", ds[0].v);
        if (n == 2) {
            for (int q = 0; q < 2; q++) if (ds[q].kind == D_via) ds[q].v = fmt("(match compiler.BirIds.local_defs({s}) {{ (d, _) => d }})", ds[q].v);
            bool x = ds[0].kind == D_one, y = ds[1].kind == D_one;
            W("compiler.{s}({s}, {s})\n", x && y ? "two_local_defs" : x ? "local_def_and_opt" : y ? "opt_and_local_def" : "pack_opt_local_defs", ds[0].v, ds[1].v);
        }
        close(m, r);
    }
    end(m);
    W("fn map_ids(x: Self, maps: compiler.BirIdMap) -> Self ");
    begin(m);
    for (size_t k = 0; k < m->recs.n; k++) {
        open(m, &m->recs.v[k]);
        build(m, &m->recs.v[k], map_part, all[k]);
        W("\n");
        close(m, &m->recs.v[k]);
    }
    end(m);
    W("fn map_ids_mut(mut x: Self, maps: compiler.BirIdMap) {{ x = compiler.BirIds.map_ids(x, maps) }}\n");
}

// ---- blood.cfg.MapIds: compiler/derive/map_ids.blood ----

static void map_ids_part(Maker *m, const void *ctx, Rec *r, size_t i) {
    (void)ctx;
    Expr *v = attr_arg(r->fields.v[i].attrs, "MapIds", "scope");
    bool scope = v && v->kind == E_bool && v->bool_;
    W("blood.cfg.{s}({s}, m)?", scope ? "rename_scope" : "MapIds.map_ids", val(m, r, i));
}
static void map_ids(Maker *m) {
    W("fn map_ids(x: Self, m: blood.cfg.Renames) -> Self fails {{ blood.Unsupported }} ");
    begin(m);
    EACH(Rec, r, m->recs) {
        open(m, r);
        build(m, r, map_ids_part, 0);
        W("\n");
        close(m, r);
    }
    end(m);
}

// ---- blood.Name, std.Name: compiler/derive/name.blood, std/meta/name.blood ----

static Str text_of(Variant *v) {
    Str t = attr_str(v->attrs, "Name", "text");
    return t.n > 0 ? t : snake(v->name);
}
static void name_fn(Maker *m) {
    W("fn name(x: Self) -> str ");
    begin(m);
    EACH(Rec, r, m->recs) {
        bool nested = r->fields.n == 1 && m->d->item->generics.n == 0 && find_impl(m->trait, r->tys.v[0].ty, (Binds){ 0 });
        open(m, r);
        if (nested) W("std.text.concat({s}, {s}.name(a0))\n", quoted(fmt("{s}: ", text_of(r->v))), m->trait->full);
        else W("{s}\n", quoted(text_of(r->v)));
        close(m, r);
    }
    end(m);
}
static void per_variant(Maker *m, const char *sig, bool spell) {
    W("{s} ", sig);
    begin(m);
    EACH(Rec, r, m->recs) {
        open(m, r);
        W("{s}\n", quoted(spell ? attr_str(r->v->attrs, "Tokens", "spell") : r->v->name));
        close(m, r);
    }
    end(m);
}
static void list_all(Maker *m) {
    W("[");
    for (size_t i = 0; i < m->recs.n; i++) W("{s}{s}.{s}", i > 0 ? ", " : "", m->d->full, m->recs.v[i].v->name);
    W("]");
}

static Recs recs_of(Decl *d, Nominal *n) {
    Recs l = { 0 };
    if (d->item->kind == I_struct) push(&l, { .fields = d->item->struct_, .tys = n ? n->fields : (FieldInfos){ 0 } });
    else for (size_t i = 0; i < d->item->enum_.n; i++) {
        Variant *v = &d->item->enum_.v[i];
        push(&l, { .v = v, .fields = v->fields, .tys = n ? n->variants.v[i].fields : (FieldInfos){ 0 } });
    }
    return l;
}

/// The impl Blood's deriver for `trait` would write for `d`, or NIL when it is not one of these.
Str derive_text(Decl *d, Decl *trait) {
    bool is_enum = d->item->kind == I_enum;
    if (!is_enum && d->item->kind != I_struct) return NIL;
    Maker maker = { .d = d, .trait = trait, .is_enum = is_enum }, *m = &maker;
    Str is = trait->full;
    Generics g = d->item->generics;
    bool is_pack = eq(is, "bind.Pack");
    W("impl");
    for (size_t i = 0; i < g.n; i++) W("{s}{s}{s}{s}", i == 0 ? "<" : ", ", g.v[i].name, is_pack ? ": bind.Pack" : "", i + 1 == g.n ? ">" : "");
    W(" {s} for {s}", is, d->full);
    for (size_t i = 0; i < g.n; i++) W("{s}{s}{s}", i == 0 ? "<" : ", ", g.v[i].name, i + 1 == g.n ? ">" : "");
    W(" {{\n");

    // field types are known only when nothing is generic
    Nominal *nom = g.n == 0 ? nominal(nominal_ty(d, (Tys){ 0 }, d->item->file, d->item->lo)) : 0;
    m->recs = recs_of(d, nom);
    size_t n = m->recs.n;

    if (is_pack) pack(m);
    else if (eq(is, "blood.eval.Reflect")) {
        W("fn reify(x: Self, mut heap: blood.eval.Heap) -> blood.eval.Val fails {{ blood.eval.Gap }} {{\n");
        reify(m, S("x"));
        W("}}\nfn materialize(v: blood.eval.Val, heap: blood.eval.Heap) -> Self fails {{ blood.eval.Gap }} {{\n");
        materialize(m);
        W("}}\n");
    } else if (eq(is, "compiler.BirIds")) {
        if (!nom) return NIL;
        bir_ids(m);
    } else if (eq(is, "blood.cfg.MapIds")) map_ids(m);
    else if (eq(is, "std.arena.Ordinal") && !is_enum) {
        Str f = m->recs.v[0].fields.v[0].name;
        W("fn of(value: u64) -> Self {{ Self {{ {s}: value.to_{s}() }} }}\nfn index(id: Self) -> u64 {{ id.{s}.to_u64() }}\n", f, nom ? ty_name(nom->fields.v[0].ty) : S("u32"), f);
    } else if (!is_enum) return NIL;
    else if (eq(is, "blood.Name") || eq(is, "std.Name")) name_fn(m);
    else if (eq(is, "blood.VariantName")) per_variant(m, "fn variant_name(x: Self) -> str", false);
    else if (eq(is, "blood.Tokens")) per_variant(m, "fn spelling(x: Self) -> str", true);
    else if (eq(is, "blood.codec.WireOrdinal")) W("fn wire_ordinal(x: Self) -> u64 {{ stage0_tag(x).to_u64() }}\n");
    else if (eq(is, "std.EnumTag")) W("fn tag(x: Self) -> u64 {{ stage0_tag(x).to_u64() }}\n");
    else if (eq(is, "blood.codec.WireValues")) {
        W("fn wire_values() -> Vec<Self> {{ ");
        list_all(m);
        W(" }}\n");
    } else if (eq(is, "std.BitFlags")) {
        u64 all = n >= 64 ? UINT64_MAX : ((u64)1 << n) - 1;
        W("fn to_mask(flag: Self) -> u64 {{ 1u64 << stage0_tag(flag).to_u64() }}\nfn all_mask() -> u64 {{ {d}u64 }}\n", all);
    } else if (eq(is, "std.Variants")) {
        W("fn count() -> u64 {{ {d}u64 }}\nfn at(i: u64) -> std.Option<Self> {{ ", n);
        W("match i {{\n");
        for (size_t i = 0; i < n; i++) W("{d} => std.Option.Some(Self.{s})\n", i, m->recs.v[i].v->name);
        W("_ => std.Option.None\n}} ");
        W("}}\nfn values() -> std.Vec<Self> {{ ");
        list_all(m);
        W(" }}\n");
    } else if (eq(is, "std.arena.Ordinal")) {
        W("fn of(i: u64) -> Self {{ match i {{\n");
        for (size_t i = 0; i + 1 < n; i++) W("{d} => Self.{s}\n", i, m->recs.v[i].v->name);
        if (n > 0) W("_ => Self.{s}\n", m->recs.v[n - 1].v->name);
        W("}} }}\nfn index(id: Self) -> u64 {{ stage0_tag(id).to_u64() }}\n");
    } else if (eq(is, "std.FromName")) {
        W("fn from_name(text: str) -> std.Option<Self> {{ match text {{\n");
        EACH(Rec, r, m->recs) W("{s} => std.Option.Some(Self.{s})\n", quoted(text_of(r->v)), r->v->name);
        W("_ => std.Option.None\n}} }}\n");
    } else return NIL;
    W("}}\n");
    return str(&m->o);
}

/// `@derive(std.SoA) struct T` defines `struct T.SoA`, one `Vec` per field, and the few operations
/// the compiler asks of it: std/soa.blood. The rest (views, iteration, removal) is not written here.
Items derive_for_struct(Decl *d, Decl *trait) {
    Items items = { 0 };
    if (!eq(trait->full, "std.SoA") || d->item->kind != I_struct || d->item->generics.n > 0) return items;
    StructFields fields = d->item->struct_;
    Str name = d->item->name;
    Buf o = { 0 };
    add(&o, "priv struct {s}.SoA {{\n", name);
    EACH(StructField, f, fields) add(&o, "{s}: std.Vec<u8>\n", f->name);
    add(&o, "}}\nfn {s}.SoA.with_capacity(cap: u64) -> {s}.SoA {{ {s}.SoA {{ ", name, name, name);
    EACH(StructField, f, fields) add(&o, "{s}: std.Vec.with_capacity(cap), ", f->name);
    add(&o, "}} }}\nfn {s}.SoA.push(mut s: {s}.SoA, move x: {s}) {{\n", name, name, name);
    EACH(StructField, f, fields) add(&o, "s.{s}.push(x.{s})\n", f->name, f->name);
    add(&o, "}}\nfn {s}.SoA.len(s: {s}.SoA) -> u64 {{ s.{s}.len() }}\n", name, name, fields.v[0].name);
    Parsed how = parse_file(str(&o), d->item->file, &items);
    if (how == BAD_TOKEN) fail(d->item->file, d->item->lo, "derived SoA for {s}", d->full);
    if (how == BAD_SYNTAX) fail(d->item->file, d->item->lo, "derived SoA for {s} does not parse: {s}\n{s}", d->full, parse_err, str(&o));
    EACH(Item *, it, items) (*it)->ns = d->item->ns;
    for (size_t i = 0; i < fields.n; i++) {
        Type *t = items.v[0]->struct_.v[i].ty;
        t->kind = W_path;
        t->path.name = S("std.Vec");
        t->path.args = (Types){ 0 };
        push(&t->path.args, fields.v[i].ty);
    }
    return items;
}

static Item *finish(Decl *d, Decl *trait, Str body, Params params) {
    Items items = { 0 };
    Parsed how = parse_file(body, d->item->file, &items);
    if (how == BAD_TOKEN) fail(d->item->file, d->item->lo, "derived function for {s}", d->full);
    if (how == BAD_SYNTAX) fail(d->item->file, d->item->lo, "derived function for {s} does not parse: {s}\n{s}", d->full, parse_err, body);
    Item *it = new(Item);
    *it = *d->item;
    it->attrs = (Attrs){ 0 };
    Str base = cut(d->item->name, 0, d->item->name.n - d->leaf.n);
    it->name = fmt("{s}{s}_for_{s}", base, last(trait->full), d->leaf);
    it->func.params = params;
    it->func.body = items.v[0]->func.body;
    return it;
}

static Recs records(Decl *d) { return recs_of(d, nominal(nominal_ty(d, (Tys){ 0 }, d->item->file, d->item->lo))); }

/// `fn f(x: T, mut heap: Heap) -> Val` packs a `T`; `fn f(v: Val, heap: Heap) -> T` reads one
static Str reflect_fn(Decl *d, Decl *trait) {
    Fn *f = &d->item->func;
    bool packs = f->params.v[1].access == MUT;
    Type *t = packs ? f->params.v[0].ty : f->ret;
    Env env = decl_env(d);
    Hit hit;
    if (!look(&env, t->path.name, &hit)) die("derive: no such type");
    Decl *target = hit.decl;
    Maker maker = { .d = target, .trait = trait, .is_enum = target->item->kind == I_enum, .recs = records(target) }, *m = &maker;
    W("fn f() {{\n");
    if (packs) reify(m, f->params.v[0].name); else materialize(m);
    W("}}\n");
    // outside an impl there is no `Self`
    return replace(str(&m->o), S("Self"), target->full);
}

// The layout of the types a deriver receives and returns, as a table: compiler/eval/meta_adapt.blood.
typedef struct { Decl *d; Strs types, structs, enums; Map seen; } Catalog;

static u32 cat_put(Catalog *c, Ty t, Str what) {
    u32 id = (u32)c->types.n;
    push(&c->types, fmt("blood.eval.MaTy.{s}", what));
    map_set(&c->seen, KEY(t), (void *)(uintptr_t)(id + 1));
    return id;
}
static u32 lower(Catalog *c, Ty t) {
    void *got = map_get(&c->seen, KEY(t));
    if (got) return (u32)(uintptr_t)got - 1;
    Flat f = flat(t);
    if (f.shape != ONE) {
        u32 e = lower(c, f.elem);
        return cat_put(c, t, f.shape == VEC ? fmt("Vec {{ elem: {d}u32 }}", e) : fmt("Option {{ elem: {d}u32 }}", e));
    }
    Kind *k = kind_of(t);
    switch (k->kind) {
        case K_unit: return cat_put(c, t, S("Unit"));
        case K_bool: return cat_put(c, t, S("Bool"));
        case K_str: return cat_put(c, t, S("Str"));
        case K_int: case K_float: {
            Str n = ty_name(t);
            char *up = alloc(n.n);
            for (size_t i = 0; i < n.n; i++) up[i] = (char)(is_lower(n.p[i]) ? n.p[i] - 32 : n.p[i]);
            return cat_put(c, t, fmt("Scalar {{ kind: compiler.scalar_tag(blood.codec.scalar_row(std.meta.Scalar.{s}).bir).to_u8() }}", ((Str){ up, n.n })));
        }
        case K_nominal: break;
        default: fail(c->d->item->file, c->d->item->lo, "MetaCatalog of {s}", ty_name(t));
    }
    Decl *d = k->nominal.decl;
    Recs recs = records(d);
    bool en = d->item->kind == I_enum;
    Strs *all = en ? &c->enums : &c->structs;
    size_t at = all->n;
    push(all, S(""));
    u32 id = cat_put(c, t, en ? fmt("Enum {{ id: {d}u32 }}", at) : fmt("Struct {{ id: {d}u32 }}", at));
    Buf o = { 0 };
    add(&o, "blood.eval.{s} {{ name: \"{s}\", ", en ? "MaEnum" : "MaStruct", d->full);
    if (en) put(&o, "variants: [");
    EACH(Rec, r, recs) {
        if (r->v) add(&o, "blood.eval.MaVariant {{ name: \"{s}\", ", r->v->name);
        put(&o, "fields: [");
        for (size_t i = 0; i < r->fields.n; i++) {
            StructField *x = &r->fields.v[i];
            Ty y = r->tys.v[i].ty;
            u32 ft = lower(c, y);
            add(&o, "blood.eval.MaField {{ name: \"{s}\", ty: {d}u32, def: blood.eval.MaDefault.", x->name, ft);
            Shape shape = flat(y).shape;
            Expr *e = x->def;
            if (e && e->kind == E_int) add(&o, "Bits {{ value: {d}u64 }}", e->int_.neg ? 0 - e->int_.value : e->int_.value);
            else if (e && e->kind == E_bool) add(&o, "Bool {{ value: {s} }}", e->bool_ ? "true" : "false");
            else if (e && e->kind == E_str) add(&o, "Str {{ value: {s} }}", quoted(e->str));
            else put(&o, e && shape == VEC ? "EmptyVec" : e && shape == OPT ? "OptionNone" : "Required");
            put(&o, " }, ");
        }
        put(&o, r->v ? "] }, " : "]");
    }
    put(&o, en ? "] }" : " }");
    all->v[at] = str(&o);
    return id;
}
static Str catalog(Decl *d) {
    Catalog c = { .d = d };
    u32 ids[3] = { 0 };
    Env env = decl_env(d);
    for (int i = 0; i < 3; i++) ids[i] = lower(&c, ty_of(&env, d->item->func.params.v[i].ty));
    Buf o = { 0 };
    put(&o, "fn f() {\nblood.eval.MaCatalog { ");
    struct { const char *name; Strs *l; } parts[] = { { "types", &c.types }, { "structs", &c.structs }, { "enums", &c.enums } };
    for (int i = 0; i < 3; i++) {
        add(&o, "{s}: [", parts[i].name);
        EACH(Str, t, *parts[i].l) add(&o, "{s},\n", *t);
        put(&o, "], ");
    }
    add(&o, "schema_ty: {d}u32, plan_ty: {d}u32, refused_ty: {d}u32 }}\n}}\n", ids[0], ids[1], ids[2]);
    return str(&o);
}

// The keyword tables: compiler/syntax/parse/token/derive.blood. `Tok` variants with a field name the
// families; each family is an enum whose variants carry their spelling.
typedef struct { Str text, make; } Word;
static bool longer(const void *x, const void *y, const void *ctx) {
    (void)ctx;
    return ((const Word *)x)->text.n > ((const Word *)y)->text.n;
}
static bool is_word(u8 c) { return is_alnum(c) || c == '_' || c >= 128; }
static void tokens(Buf *o, Decl *tok, Params p) {
    LIST(Word) all = { 0 };
    Env env = decl_env(tok);
    EACH(Variant, k, tok->item->enum_) {
        if (k->fields.n == 0) continue;
        Hit hit;
        if (!look(&env, k->fields.v[0].ty->path.name, &hit)) die("derive: no such token family");
        Decl *fam = hit.decl;
        EACH(Variant, v, fam->item->enum_) {
            Str t = attr_str(v->attrs, "Tokens", "spell");
            if (t.n == 0) fail(fam->item->file, fam->item->lo, "{s}.{s} has no spelling", fam->full, v->name);
            push(&all, { t, fmt("{s}.{s} {{ {s}: {s}.{s} }}", tok->full, k->name, k->fields.v[0].name, fam->full, v->name) });
        }
    }
    sort(all.v, all.n, sizeof(Word), longer, 0); // longest first
    if (p.n == 4) {
        Str bytes = p.v[1].name, at = p.v[2].name, len = p.v[3].name;
        add(o, "if {s} > {s}.len || {s}.len - {s} < {s} {{ return {s}.Word }}\nmatch {s} {{\n", at, bytes, bytes, at, len, tok->full, len);
        for (size_t i = 0; i < all.n;) {
            size_t n = all.v[i].text.n;
            add(o, "{d} => {{\n", n);
            for (; i < all.n && all.v[i].text.n == n; i++) {
                Word *e = &all.v[i];
                if (!is_word((u8)e->text.p[0])) continue;
                put(o, "if ");
                for (size_t k = 0; k < n; k++) add(o, "{s}{s}[{s} + {d}u64] == {d}u8", k > 0 ? " && " : "", bytes, at, k, (u8)e->text.p[k]);
                add(o, " {{ return {s} }}\n", e->make);
            }
            put(o, "}\n");
        }
        add(o, "_ => ()\n}}\n{s}.Word\n", tok->full);
        return;
    }
    Str first = p.v[1].name, src = p.v[2].name, at = p.v[3].name, stop = p.v[4].name;
    add(o, "if {s} >= {s} || {s} > {s}.len {{ return Option.None }}\nmatch {s} {{\n", at, stop, stop, src, first);
    for (int c = 0; c < 256; c++) {
        bool any = false;
        EACH(Word, e, all) if ((u8)e->text.p[0] == c) {
            if (!any) add(o, "{d} => {{\n", c);
            any = true;
            size_t n = e->text.n;
            add(o, "if {s} - {s} >= {d}u64", stop, at, n);
            for (size_t k = 1; k < n; k++) add(o, " && {s}[{s} + {d}u64] == {d}u8", src, at, k, (u8)e->text.p[k]);
            if (is_word((u8)c)) add(o, " && ({s} - {s} == {d}u64 || blood.lex_word_byte({s}[{s} + {d}u64]) == false)", stop, at, n, src, at, n);
            add(o, " {{ return Option.Some {{ value: blood.FixedToken {{ width: {d}u64, kind: {s} }} }} }}\n", n, e->make);
        }
        if (any) put(o, "}\n");
    }
    put(o, "_ => ()\n}\nOption.None\n");
}

/// `@derive(Trait) fn f(..)` defines `Trait_for_f` beside `f`.
Item *derive_for_function(Decl *d, Decl *trait) {
    Params p = d->item->func.params;
    if (p.n == 0) return 0;
    Env env = decl_env(d);
    if (eq(trait->full, "blood.eval.Reflect")) return finish(d, trait, reflect_fn(d, trait), p);
    if (eq(trait->full, "blood.eval.MetaCatalog")) return finish(d, trait, catalog(d), p);
    Hit hit;
    if (p.v[0].ty->kind != W_path || !look(&env, p.v[0].ty->path.name, &hit)) return 0;
    Decl *target = hit.decl;
    if (target->item->kind != I_enum) return 0;
    Params params = p;
    Buf o = { 0 };
    put(&o, "fn f() {\n");
    if (eq(trait->full, "blood.codec.WireOrdinal")) add(&o, "stage0_tag({s}).to_u64()\n", p.v[0].name);
    else if (eq(trait->full, "blood.codec.WireValues")) {
        params = (Params){ 0 };
        put(&o, "[");
        for (size_t i = 0; i < target->item->enum_.n; i++) add(&o, "{s}{s}.{s}", i > 0 ? ", " : "", target->full, target->item->enum_.v[i].name);
        put(&o, "]\n");
    } else if (eq(trait->full, "blood.Tokens")) tokens(&o, target, p);
    else return 0;
    put(&o, "}\n");
    return finish(d, trait, str(&o), params);
}
