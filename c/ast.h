// Syntax tree for Blood v0.0.19, as src/ast.zig has it. In a tagged struct, `kind` says which member counts.
#pragma once
#include "base.h"

typedef struct Expr Expr;
typedef struct Type Type;
typedef struct Pat Pat;
typedef struct Item Item;
typedef LIST(Expr *) Exprs;
typedef LIST(Type *) Types;
typedef LIST(Pat *) Pats;
typedef LIST(Item *) Items;

typedef enum { VIEW, MUT, MOVE } Access;
extern const char *const access_name[];

typedef struct { Access access; Type *ty; } TArg;
typedef LIST(TArg) TArgs;
typedef enum { W_unit, W_path, W_slice, W_array, W_tuple, W_closure, W_func, W_view, W_buf, W_simd, W_dyn, W_splice } TypeKind;
/// a type as written
struct Type {
    u32 lo;
    TypeKind kind;
    union {
        struct { Str name; Types args; } path;
        Type *elem; // slice, view, buf, dyn
        struct { Type *elem; u64 len; } array;
        Types tuple;
        struct { TArgs params; Type *ret; bool fails; } sig; // closure, func
        struct { Str lane; u32 width; } simd;
        Expr *splice;
    };
};

typedef enum { MUL, DIV, REM, ADD, SUB, SHL, SHR, BIT_AND, BIT_XOR, BIT_OR, LT, LE, GT, GE, EQ, NE, AND, OR, NO_OP = -1 } BinOp;
typedef enum { NEG, NOT, BIT_NOT } UnOp;

typedef struct { Access access; Expr *value; } PassedArg;
typedef LIST(PassedArg) PassedArgs;
typedef struct { Str name; Expr *value; u32 lo; } Field;
typedef LIST(Field) Fields;
typedef struct { Str name; Access access; Type *ty; } ClosureParam;
typedef LIST(ClosureParam) ClosureParams;
typedef struct { ClosureParams params; Type *ret; Expr *body; } Closure;
typedef struct { Pat *pat; Expr *guard, *body; } Arm;
typedef LIST(Arm) Arms;
typedef struct { Str name; Type *ty; Expr *value; } Init;
typedef LIST(Init) Inits;
/// text, or a hole when `hole` is set
typedef struct { Str text; Expr *hole; } Part;
typedef LIST(Part) Parts;

typedef enum { S_expr, S_let, S_let_pat, S_defer } StmtKind;
typedef struct {
    u32 lo;
    StmtKind kind;
    union {
        Expr *expr;
        struct { Str name; Type *ty; Expr *value; } let;
        struct { Pat *pat; Type *ty; Expr *value, *otherwise; } let_pat;
        struct { bool on_fail; Expr *action; } defer;
    };
} Stmt;
typedef LIST(Stmt) Stmts;
typedef struct { Stmts stmts; Expr *tail; } Block;

typedef enum {
    E_unit, E_bool, E_int, E_float, E_char, E_str, E_cstr, E_bytes, E_path, E_implicit, E_field, E_applied, E_call, E_dotcall, E_closure,
    E_construct, E_unary, E_binary, E_is, E_assign, E_block, E_if, E_match, E_try, E_try_result, E_propagate, E_default, E_for, E_loop, E_while,
    E_continue, E_break, E_return, E_fail, E_assert, E_provide, E_scope, E_all, E_race, E_fork, E_with_timeout, E_index, E_slice, E_tuple, E_list,
    E_repeat, E_comprehension, E_move, E_format, E_tagged, E_hole, E_quote, E_splice, E_splice_list, E_splice_field, E_quote_record, E_quote_match,
} ExprKind;
struct Expr {
    u32 lo, hi;
    ExprKind kind;
    union {
        bool bool_;
        struct { u64 value; bool neg; Str suffix; } int_;
        struct { Str text, suffix; } float_;
        u32 char_;
        Str str; // str, cstr, bytes, path; implicit: `.Some`, or `` for `.{ .. }`
        Expr *sub; // try_result, propagate, break, return, fail, assert, fork, move, quote, splice, splice_list; break and return may have none
        Exprs list; // continue, all, tuple, list
        struct { Expr *base; Str name; } field;
        struct { Expr *base; Types targs; } applied;
        struct { Expr *callee; Types targs; PassedArgs args; Fields labels; } call;
        struct { Expr *recv; Str name; Types targs; PassedArgs args; Fields labels; } dotcall;
        Closure *closure;
        struct { Expr *head; Fields fields; Expr *update; } construct;
        struct { UnOp op; Expr *operand; } unary;
        struct { BinOp op; Expr *lhs, *rhs; } binary;
        struct { Expr *value; Pat *pat; } is;
        struct { Expr *place; BinOp op; Expr *value; } assign;
        Block block;
        struct { Expr *cond, *then, *otherwise; } if_;
        struct { Expr *scrut; Arms arms; } match;
        struct { Expr *body; Arms arms; bool pass_on; } try_;
        struct { Expr *operand, *fallback; } default_;
        struct { Pat *pat; Type *ty; Access access; Expr *start, *end, *body, *otherwise; } for_;
        struct { Inits init; Expr *body; } loop;
        struct { Expr *cond, *body; } while_;
        struct { PassedArgs items; Expr *body; } provide;
        struct { Expr *body; } scope;
        struct { Exprs arms; bool ok_only; } race;
        struct { Expr *duration, *body; } with_timeout;
        struct { Expr *base, *index; } index;
        struct { Expr *base, *lo, *hi; } slice;
        struct { Expr *value; u64 len; } repeat;
        struct { Expr *item; Pat *pat; Type *ty; Expr *source, *end, *filter; } comprehension;
        Parts format;
        struct { Expr *tag; Parts parts; } tagged;
        struct { Str name; Type *ty; } hole;
    };
};

typedef struct { Str name; Pat *pat; } PatField;
typedef LIST(PatField) PatFields;
typedef enum { P_wild, P_lit, P_name, P_variant, P_tuple, P_alt, P_splice, P_quote_variant } PatKind;
struct Pat {
    u32 lo;
    PatKind kind;
    union {
        Expr *lit; // splice too
        Str name; // a bare name: a binding, or a const or unit variant when one is in scope
        struct { Str path; bool implicit; PatFields fields; bool positional, rest; } variant;
        Pats list; // tuple, alt
    };
};

typedef struct { Str key; Expr *value; } AttrArg;
typedef LIST(AttrArg) AttrArgs;
typedef struct { Str path; AttrArgs args; } Attr;
typedef LIST(Attr) Attrs;

typedef struct { Str name; Types bounds; Type *def; } Generic;
typedef LIST(Generic) Generics;
typedef struct { Str name; Access access; Type *ty; Expr *def; Attrs attrs; } Param;
typedef LIST(Param) Params;
typedef struct { Str name; Type *ty; Expr *def; Attrs attrs; } StructField;
typedef LIST(StructField) StructFields;
typedef struct { Str name; StructFields fields; bool positional; Attrs attrs; } Variant;
typedef LIST(Variant) Variants;
typedef struct { bool ensures; Expr *cond; } Contract;
typedef LIST(Contract) Contracts;

#define NONE 0xffffffffu

typedef struct {
    Params params;
    Type *ret;
    Strs needs, fails;
    bool forwards; // `fails E`: whatever its closure argument fails with
    Contracts contracts;
    Expr *body;
    Str intrinsic, symbol;
    u32 variadic_from; // or NONE
} Fn;

typedef enum { I_func, I_struct, I_enum, I_const, I_trait, I_service, I_layer, I_bundle, I_impl, I_alias, I_test, I_layer_let, I_cleanup } ItemKind;
struct Item {
    Str ns;
    Str name; // as written, dots and all (`Line.total`, `std.bytes.load_u32_le`)
    u32 file, lo;
    bool private, linear;
    Attrs attrs;
    Generics generics;
    ItemKind kind;
    union {
        Fn func;
        StructFields struct_;
        Variants enum_;
        struct { Type *ty; Expr *value; } const_; // layer_let too
        Items trait;
        struct { Items members; bool foreign; Type *default_layer; } service;
        struct { Params params; Types services; Strs needs, fails; Items members; bool forward; } layer;
        Types bundle;
        struct { Type *trait, *target; Items members; } impl;
        struct { Type *ty; Expr *rule; } alias;
        struct { Params params; Expr *body; } test;
        struct { bool on_fail; Expr *action; } cleanup;
    };
};
/// its attribute `path`, or null
Attr *attr_of(const Item *it, const char *path);

// ---- parse.c ----

typedef enum { PARSED, BAD_TOKEN, BAD_SYNTAX } Parsed;
extern u32 parse_err_at;
extern Str parse_err;
/// adds what `src` defines to `out`; when it fails, parse_err says why
Parsed parse_file(Str src, u32 file, Items *out);
