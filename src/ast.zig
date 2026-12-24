//! Syntax tree for Blood v0.0.19. Nodes live in an arena and are never freed.
const std = @import("std");

pub const Access = enum { view, mut, move };

pub const TArg = struct { access: Access, ty: *Type };
pub const Type = struct {
    lo: u32,
    kind: union(enum) {
        unit,
        path: struct { name: []const u8, args: []*Type },
        slice: *Type,
        array: struct { elem: *Type, len: u64 },
        tuple: []*Type,
        closure: struct { params: []TArg, ret: ?*Type, fails: bool },
        func: struct { params: []TArg, ret: ?*Type },
        view: *Type,
        buf: *Type,
        simd: struct { lane: []const u8, width: u32 },
        dyn: *Type,
        splice: *Expr,
    },
};

pub const BinOp = enum { mul, div, rem, add, sub, shl, shr, bit_and, bit_xor, bit_or, lt, le, gt, ge, eq, ne, and_, or_ };
pub const UnOp = enum { neg, not, bit_not };

pub const Arg = struct { access: Access = .view, value: *Expr };
pub const Field = struct { name: []const u8, value: *Expr, lo: u32 };
pub const ClosureParam = struct { name: []const u8, access: Access, ty: ?*Type };
pub const Closure = struct { params: []ClosureParam, ret: ?*Type, body: *Expr };
pub const Arm = struct { pat: *Pat, guard: ?*Expr, body: *Expr };
pub const Init = struct { name: []const u8, ty: ?*Type, value: *Expr };
pub const Part = union(enum) { text: []const u8, hole: *Expr };
pub const QuoteArm = union(enum) { arm: Arm, splice: *Expr };

pub const Stmt = struct {
    lo: u32,
    kind: union(enum) {
        expr: *Expr,
        let: struct { name: []const u8, ty: ?*Type, value: *Expr },
        let_pat: struct { pat: *Pat, ty: ?*Type, value: *Expr, otherwise: ?*Expr },
        defer_: struct { on_fail: bool, action: *Expr },
    },
};

pub const Block = struct { stmts: []Stmt, tail: ?*Expr };

pub const Expr = struct {
    lo: u32,
    hi: u32,
    kind: Kind,

    pub const Kind = union(enum) {
        unit,
        bool: bool,
        int: struct { value: u64, neg: bool, suffix: []const u8 },
        float: struct { text: []const u8, suffix: []const u8 },
        char: u32,
        str: []const u8,
        cstr: []const u8,
        bytes: []const u8,
        path: []const u8,
        /// `.Some`, or `` for `.{ .. }`
        implicit: []const u8,
        field: struct { base: *Expr, name: []const u8 },
        applied: struct { base: *Expr, targs: []*Type },
        call: struct { callee: *Expr, targs: []*Type, args: []Arg, labels: []Field },
        dotcall: struct { recv: *Expr, name: []const u8, targs: []*Type, args: []Arg, labels: []Field },
        closure: *Closure,
        construct: struct { head: *Expr, fields: []Field, update: ?*Expr },
        unary: struct { op: UnOp, operand: *Expr },
        binary: struct { op: BinOp, lhs: *Expr, rhs: *Expr },
        is: struct { value: *Expr, pat: *Pat },
        assign: struct { place: *Expr, op: ?BinOp, value: *Expr },
        block: Block,
        if_: struct { cond: *Expr, then: *Expr, otherwise: ?*Expr },
        match: struct { scrut: *Expr, arms: []Arm },
        try_: struct { body: *Expr, arms: []Arm, pass_on: bool },
        try_result: *Expr,
        propagate: *Expr,
        default: struct { operand: *Expr, fallback: *Expr },
        for_: struct { pat: *Pat, ty: ?*Type, access: Access, start: *Expr, end: ?*Expr, body: *Expr, otherwise: ?*Expr },
        loop: struct { init: []Init, body: *Expr },
        while_: struct { cond: *Expr, body: *Expr },
        continue_: []*Expr,
        break_: ?*Expr,
        return_: ?*Expr,
        fail: *Expr,
        assert: *Expr,
        provide: struct { items: []Arg, body: *Expr },
        scope: struct { max: ?u64, body: *Expr },
        all: []*Expr,
        race: struct { arms: []*Expr, ok_only: bool },
        fork: *Expr,
        with_timeout: struct { duration: *Expr, body: *Expr },
        index: struct { base: *Expr, index: *Expr },
        slice: struct { base: *Expr, lo: ?*Expr, hi: ?*Expr },
        tuple: []*Expr,
        list: []*Expr,
        repeat: struct { value: *Expr, len: u64 },
        comprehension: struct { item: *Expr, pat: *Pat, ty: ?*Type, source: *Expr, end: ?*Expr, filter: ?*Expr },
        move: *Expr,
        format: []Part,
        tagged: struct { tag: *Expr, parts: []Part },
        hole: struct { name: []const u8, ty: ?*Type },
        quote: *Expr,
        splice: *Expr,
        splice_list: *Expr,
        splice_field: struct { base: *Expr, name: *Expr },
        quote_record: struct { head: *Expr, fields: *Expr },
        quote_match: struct { scrut: *Expr, arms: []QuoteArm },
    };
};

pub const PatField = struct { name: []const u8, pat: *Pat };
pub const Pat = struct {
    lo: u32,
    kind: union(enum) {
        wild,
        lit: *Expr,
        /// a bare name: a binding, or a const or unit variant when one is in scope
        name: []const u8,
        variant: struct { path: []const u8, implicit: bool, fields: []PatField, positional: bool, rest: bool },
        tuple: []*Pat,
        alt: []*Pat,
        splice: *Expr,
        quote_variant: struct { owner: *Expr, variant: ?*Expr, fields: []PatField, rest: bool },
    },
};

pub const AttrArg = struct { key: []const u8, value: *Expr };
pub const Attr = struct { path: []const u8, args: []AttrArg };

pub const Generic = struct { name: []const u8, bounds: []*Type, default: ?*Type };
pub const Param = struct { name: []const u8, access: Access, ty: *Type, default: ?*Expr, attrs: []Attr };
pub const StructField = struct { name: []const u8, ty: *Type, default: ?*Expr, attrs: []Attr };
pub const Variant = struct { name: []const u8, fields: []StructField, positional: bool, attrs: []Attr };
pub const Contract = struct { ensures: bool, cond: *Expr };

pub const Fn = struct {
    params: []Param,
    ret: ?*Type,
    needs: [][]const u8,
    fails: [][]const u8,
    /// `fails E`: whatever its closure argument fails with
    forwards: bool,
    contracts: []Contract,
    body: ?*Expr,
    intrinsic: ?[]const u8,
    symbol: ?[]const u8,
    variadic_from: ?u32,
};

pub const Item = struct {
    ns: []const u8,
    /// as written, dots and all (`Line.total`, `std.bytes.load_u32_le`)
    name: []const u8,
    file: u32,
    lo: u32,
    private: bool,
    linear: bool = false,
    attrs: []Attr,
    generics: []Generic,
    kind: Kind,

    pub const Kind = union(enum) {
        func: Fn,
        struct_: []StructField,
        enum_: []Variant,
        const_: struct { ty: *Type, value: *Expr },
        trait: []*Item,
        service: struct { members: []*Item, foreign: bool, default_layer: ?*Type },
        layer: struct { params: []Param, services: []*Type, needs: [][]const u8, fails: [][]const u8, members: []*Item, forward: bool },
        bundle: []*Type,
        impl: struct { trait: *Type, target: *Type, members: []*Item },
        alias: struct { ty: *Type, rule: ?*Expr },
        test_: struct { params: []Param, body: *Expr },
        layer_let: struct { ty: *Type, value: *Expr },
        cleanup: struct { on_fail: bool, action: *Expr },
    };

    pub fn attr(it: *const Item, path: []const u8) ?*const Attr {
        for (it.attrs) |*a| if (std.mem.eql(u8, a.path, path)) return a;
        return null;
    }
};
