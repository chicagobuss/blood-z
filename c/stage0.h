// What the parts of the compiler share: src/types.zig, src/names.zig, src/sema.zig and the outside of src/body.zig.
#pragma once
#include "ast.h"

typedef struct Decl Decl;
typedef LIST(Decl *) Decls;

// ---- interned types: a `Ty` is an index, and equal types have equal indexes ----

typedef u32 Ty; // NONE where Zig has `null`
typedef LIST(Ty) Tys;
#define TYS(...) ((Tys){ (Ty[]){ __VA_ARGS__ }, sizeof((Ty[]){ __VA_ARGS__ }) / sizeof(Ty), 0 })
enum { T_unit, T_never, T_bool, T_str, T_lit_int, T_lit_float, T_u8, T_u16, T_u32, T_u64, T_i8, T_i16, T_i32, T_i64, T_f16, T_f32, T_f64 };

typedef struct { Access access; Ty ty; } SigParam;
typedef LIST(SigParam) SigParams;
typedef struct { SigParams params; Ty ret; bool fails; } Sig;

typedef enum {
    K_unit, K_never, K_bool, K_int, K_float, K_str,
    K_lit_int, K_lit_float, // a literal nobody has given a type yet
    K_nominal, // struct, enum
    K_slice, K_array, K_tuple, K_closure, K_func, K_view, K_buf, K_simd,
    K_row, // several possible failures: which one, and a pointer to it
} KindTag;
typedef struct {
    KindTag kind;
    union {
        struct { Decl *decl; Tys args; } nominal;
        Ty elem; // slice, view, buf
        struct { Ty elem; u64 len; } array;
        Tys tuple; // tuple, row
        Sig sig; // closure, func
        struct { Ty lane; u32 width; } simd;
    };
} Kind;

Kind *kind_of(Ty t);
size_t type_count(void);
Ty intern(Kind k);
Ty slice_of(Ty e);
Ty view_of(Ty e);
Ty tuple_of(Tys xs);
static inline bool is_int(Ty t) { return t >= T_u8 && t <= T_i64; }
static inline bool is_unsigned(Ty t) { return t >= T_u8 && t <= T_u64; }
static inline bool is_float(Ty t) { return t >= T_f16 && t <= T_f64; }
static inline bool is_lit(Ty t) { return t == T_lit_int || t == T_lit_float; }
u32 bits(Ty t);
Ty strip(Ty t); // through any number of views
Str ty_name(Ty t);
bool has_ty(Tys l, Ty t);

// ---- definitions by name ----

struct Decl { Item *item; Str ns, bind_ns, leaf, full; u32 id; };
typedef struct { Item *item; Decl *trait; Str ns; bool derived; } Impl;
typedef LIST(Impl *) Impls;
typedef struct { Str ns, bind_ns; u32 file; } From;
typedef struct { Decl *decl; Str rest; } Hit;
Decl *decl_named(Str full);
Decl *name_in(u32 file, Str full); // as `file` sees it
size_t name_count(void);
extern Decls dup_decls; // private names two packages both declare: found through the file that asks

// ---- what definitions mean, without function bodies ----

typedef struct { Str name; Ty ty; } Bind;
typedef LIST(Bind) Binds;
/// What names mean around a piece of code.
typedef struct { From from; Binds binds; Ty self; Generics generics; } Env;
#define ENV(...) ((Env){ .self = NONE, __VA_ARGS__ })
Bind *env_find(const Env *e, Str name);

typedef struct { Str name; Access access; Ty ty; } PInfo;
typedef LIST(PInfo) PInfos;
typedef struct Layer Layer;
/// One C function: a definition with its type arguments filled in.
typedef struct {
    Item *item;
    Fn *f;
    Env env;
    Str cname, title;
    PInfos params;
    Ty ret;
    Tys row;
    bool fallible;
    Decls needs;
    Layer *layer;
    Decl *service;
} Inst;
struct Layer { Decl *decl, *service; Env env; Str cname; Decls needs; PInfos params, lets; Str vt; };

typedef struct { Str name; Ty ty; Expr *def; } FieldInfo;
typedef LIST(FieldInfo) FieldInfos;
typedef struct { Str name; FieldInfos fields; } VariantInfo;
typedef LIST(VariantInfo) VariantInfos;
typedef struct { FieldInfos fields; VariantInfos variants; Env env; } Nominal;
typedef struct { Impl *impl; Binds binds; } ImplHit;
typedef struct { Str path, src; } File;
typedef LIST(File) Files;

extern Files files;
extern u32 err_file, err_at;
extern Str err_msg;
extern Map impls; // Decl * of a trait -> Impls *
extern Map trait_ops; // name -> Decls * of traits
extern Map c_fns; // `@c_fn("name")` -> Decl *
extern struct { Decl *eq, *ord, *show, *hash, *def, *copy, *option, *result, *vec, *iter, *ordering; } well;

_Noreturn void fail_(u32 file, u32 at, Str msg);
#define fail(file, at, ...) fail_(file, at, fmt(__VA_ARGS__))
void load(Items items);
Env decl_env(Decl *d);
Ty prim(Str name); // or NONE
Ty ty_of(const Env *env, const Type *t);
Ty nominal_ty(Decl *d, Tys args, u32 file, u32 at);
bool look(const Env *env, Str path, Hit *hit);
Ty vec_of(Ty e);
Ty option_of(Ty e);
Ty vec_elem(Ty t); // the element type when `t` is `Vec<E>`, or NONE
bool is_bytes_slice(Ty t);
bool is_bytes(Ty t);
Nominal *nominal(Ty t);
bool is_copy(Ty t);
bool derives_trait(Item *item, Decl *trait);
bool is_cell(Ty t); // something inside changes through a shared reference, so its address matters
bool boxed(Ty t, Ty f); // field type `f` of a variant of enum `t` holds `t` again by value, so C needs a pointer there
bool is_plain(Ty t); // bitwise copies share nothing that can be written through
bool by_ptr(Ty t);
bool unify(const Env *env, Binds binds, const Type *pat, Ty t);
Ty elem_of(Ty t); // what `[T]` would see, or NONE
ImplHit *find_impl(Decl *trait, Ty self, Binds targs);
bool satisfies(const Env *env, const Type *bound, Ty t);
void pat_text(Buf *o, const Variant *v, const char *pre);

// ---- derive.c ----

Str derive_text(Decl *d, Decl *trait); // or NIL
Items derive_for_struct(Decl *d, Decl *trait);
Item *derive_for_function(Decl *d, Decl *trait); // or null

// ---- body.c: checks function bodies with concrete types and writes them as C ----

typedef struct { Str msg, title; } Fault;
typedef LIST(size_t) Cuts;
extern Buf protos, code;
extern Buf hot; // functions kept apart so the C compiler can work harder on them: hashing, or all of `std`
extern Cuts cuts, hot_cuts; // places between functions where the C may be split into files
extern bool all_std;
extern LIST(Fault) faults;
extern size_t bodies;
Str ct(Ty t); // its C spelling
Str clone_fn(Ty t); // the C function that copies one
Inst *instance(Item *item, Env env, Str title, Layer *layer, Decl *service);
void gen_entry(Inst *x);
void gen_tests(Items items);
void gen_run(void);
Str type_defs(void);
Str layer_structs(void);

// ---- intrinsics.c ----

Str intrinsic(Str name, Inst *x); // the C body of `@intrinsic("name")`
const char *runtime_body(Str title); // the C body stage 0 gives a function of Blood's own runtime, or null
