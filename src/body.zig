//! Checks function bodies with concrete types and writes them as C, one pass.
//!
//! Every C function declares its variables at the top, so a value computed in an inner block can be named
//! anywhere after it. Nothing is freed. See LOG.md for the calling rules.
const std = @import("std");
const ast = @import("ast.zig");
const T = @import("types.zig");
const N = @import("names.zig");
const S = @import("sema.zig");
const intr = @import("intrinsics.zig");
const runtime = @import("runtime.zig");
const Ty = T.Ty;
const Decl = N.Decl;
const Sema = S.Sema;
const Env = S.Env;
const Bind = S.Bind;
const Inst = S.Inst;
const Layer = S.Layer;
const Fault = S.Fault;
const eql = std.mem.eql;
const Buf = std.ArrayList(u8);

/// The result of an expression: C text and what it is.
pub const Op = struct {
    ty: Ty,
    c: []const u8,
    /// names storage, so `&` works and later writes would show
    place: bool = false,
    /// came from a call that can fail
    fell: bool = false,
    /// a function named as a value
    inst: ?*Inst = null,
    /// part of a constant: taking the value means copying it
    konst: bool = false,
};

const Local = struct {
    name: []const u8,
    ty: Ty,
    c: []const u8,
    /// evidence for this service instead of a value
    service: ?*Decl = null,
};

const Defer = struct { action: *ast.Expr, on_fail: bool, locals: usize, env: Env, extra: []const Local = &.{} };
const Nullable = struct { ty: Ty, at: usize, name: []const u8 };
const Scope = struct { defers: std.ArrayList(Defer) = .empty };

const Loop = struct { brk: u32, cont: u32, scopes: usize, res: ?*Res, state: []const Local, used_brk: bool = false };

const Handler = struct { label: u32, scopes: usize, row: std.ArrayList(Ty) = .empty, open: bool = false, used: bool = false, direct: bool = false };

/// Collects the value of an `if`, `match`, loop: its type is the first real one stored.
const Res = struct { ty: ?Ty, v: []const u8, declared: bool = false, stored: bool = false };

pub const Gen = struct {
    a: std.mem.Allocator,
    s: *Sema,
    exports: std.StringHashMapUnmanaged([]const u8) = .empty,
    /// places between functions where the C may be split into files
    cuts: std.ArrayList(usize) = .empty,
    /// functions kept apart so the C compiler can work harder on them: hashing, or all of `std`
    hot: Buf = .empty,
    all_std: bool = false,
    hot_cuts: std.ArrayList(usize) = .empty,
    insts: std.StringHashMapUnmanaged(*Inst) = .empty,
    layers: std.AutoHashMapUnmanaged(*Decl, *Layer) = .empty,
    work: std.ArrayList(*Inst) = .empty,
    head: usize = 0,
    protos: Buf = .empty,
    code: Buf = .empty,
    consts: std.AutoHashMapUnmanaged(*Decl, []const u8) = .empty,
    const_ty: std.AutoHashMapUnmanaged(*Decl, Ty) = .empty,
    clones: std.AutoHashMapUnmanaged(Ty, void) = .empty,
    layer_defs: std.ArrayList(*Layer) = .empty,
    externs: std.StringHashMapUnmanaged([]const u8) = .empty,
    thunks: std.StringHashMapUnmanaged([]const u8) = .empty,
    n: u32 = 0,
    faults: std.ArrayList(struct { msg: []const u8, title: []const u8 }) = .empty,
    bodies: usize = 0,

    pub fn next(g: *Gen) u32 {
        g.n += 1;
        return g.n;
    }
    pub fn fmt(g: *Gen, comptime f: []const u8, args: anytype) Fault![]const u8 {
        return std.fmt.allocPrint(g.a, f, args);
    }

    // ---- C spellings ----

    pub fn ct(g: *Gen, t: Ty) Fault![]const u8 {
        return switch (g.s.types.get(t)) {
            .unit, .never => "bl_unit",
            .bool => "bool",
            .int => |i| switch (i) {
                .u8 => "uint8_t",
                .u16 => "uint16_t",
                .u32 => "uint32_t",
                .u64 => "uint64_t",
                .i8 => "int8_t",
                .i16 => "int16_t",
                .i32 => "int32_t",
                .i64 => "int64_t",
            },
            .float => |f| switch (f) {
                .f16 => "_Float16",
                .f32 => "float",
                .f64 => "double",
            },
            .str => "bl_str",
            .lit_int => "uint64_t",
            .lit_float => "double",
            .closure => "bl_clo",
            .func => "bl_fn",
            .row => "bl_err",
            .view => |x| try g.fmt("{s} *", .{try g.ct(x)}),
            .nominal, .slice, .array, .tuple, .buf, .simd => try g.fmt("T{d}", .{t}),
        };
    }

    fn sane(g: *Gen, name: []const u8) Fault![]const u8 {
        const o = try g.a.dupe(u8, name);
        for (o) |*c| if (!std.ascii.isAlphanumeric(c.*)) {
            c.* = '_';
        };
        return o;
    }

    // ---- instances ----

    pub const Want = struct { item: *ast.Item, env: Env, title: []const u8, layer: ?*Layer = null, service: ?*Decl = null };

    pub fn instance(g: *Gen, w: Want) Fault!*Inst {
        var key: Buf = .empty;
        try key.print(g.a, "{x}/{x}/{d}", .{ @intFromPtr(w.item), if (w.layer) |l| @intFromPtr(l) else 0, w.env.self orelse 0 });
        for (w.env.binds) |b| try key.print(g.a, ",{d}", .{b.ty orelse 0xffffffff});
        const got = try g.insts.getOrPut(g.a, key.items);
        if (got.found_existing) return got.value_ptr.*;
        const f = &w.item.kind.func;
        const x = try g.a.create(Inst);
        got.value_ptr.* = x;
        x.* = .{ .item = w.item, .f = f, .env = w.env, .cname = try g.fmt("{s}_{d}", .{ try g.sane(w.title), g.next() }), .title = w.title, .params = &.{}, .ret = T.unit, .row = &.{}, .fallible = false, .needs = &.{}, .layer = w.layer, .service = w.service };
        errdefer _ = g.insts.remove(key.items);
        x.params = try g.paramInfos(&x.env, f.params);
        x.ret = if (f.ret) |r| try g.s.ty(&x.env, r) else T.unit;
        x.row = try g.rowOf(&x.env, f.fails, w.item.lo);
        x.fallible = f.fails.len > 0 or f.forwards;
        x.needs = if (w.layer == null) try g.needsOf(&x.env, f.needs, w.item.lo) else &.{};
        try g.work.append(g.a, x);
        return x;
    }

    pub fn paramInfos(g: *Gen, env: *const Env, ps: []ast.Param) Fault![]S.PInfo {
        const out = try g.a.alloc(S.PInfo, ps.len);
        for (ps, out) |p, *o| o.* = .{ .name = p.name, .access = p.access, .ty = try g.s.ty(env, p.ty) };
        return out;
    }

    fn rowOf(g: *Gen, env: *const Env, fails: [][]const u8, at: u32) Fault![]const Ty {
        var row: std.ArrayList(Ty) = .empty;
        for (fails) |name| {
            const t: ast.Type = .{ .lo = at, .kind = .{ .path = .{ .name = name, .args = &.{} } } };
            const x = try g.s.ty(env, &t);
            try addRow(g.a, &row, g.s, x);
        }
        return row.items;
    }
    fn addRow(a: std.mem.Allocator, row: *std.ArrayList(Ty), s: *Sema, x: Ty) !void {
        if (s.types.get(x) == .row) {
            for (s.types.get(x).row) |y| try addRow(a, row, s, y);
            return;
        }
        if (x == T.never) return;
        if (std.mem.indexOfScalar(Ty, row.items, x) == null) try row.append(a, x);
    }

    /// services a `needs` list asks evidence for; bundles open up, services without ops vanish
    pub fn needsOf(g: *Gen, env: *const Env, names: [][]const u8, at: u32) Fault![]const *Decl {
        var out: std.ArrayList(*Decl) = .empty;
        for (names) |n| try g.addNeed(env, n, at, &out);
        std.mem.sort(*Decl, out.items, {}, struct {
            fn lt(_: void, x: *Decl, y: *Decl) bool {
                return x.id < y.id;
            }
        }.lt);
        return out.items;
    }
    /// Services and layers of other systems are not in the name table. Naming one in a list is fine;
    /// calling one still fails.
    fn elsewhere(name: []const u8) bool {
        for ([_][]const u8{ "Kqueue", "Win", "Mach", "Darwin" }) |w| if (std.mem.indexOf(u8, name, w) != null) return true;
        return false;
    }
    fn addNeed(g: *Gen, env: *const Env, name: []const u8, at: u32, out: *std.ArrayList(*Decl)) Fault!void {
        const hit = try g.s.look(env, name) orelse {
            if (elsewhere(name)) return;
            return g.s.fail(env.from.file, at, "unknown service {s}", .{name});
        };
        switch (hit.decl.item.kind) {
            .service => |sv| {
                if (sv.foreign or !hasOps(hit.decl)) return;
                if (std.mem.indexOfScalar(*Decl, out.items, hit.decl) == null) try out.append(g.a, hit.decl);
            },
            .bundle => |ts| {
                const be = g.s.declEnv(hit.decl);
                for (ts) |t| if (t.kind == .path) try g.addNeed(&be, t.kind.path.name, at, out);
            },
            .layer => |l| {
                const le = g.s.declEnv(hit.decl);
                for (l.services) |t| if (t.kind == .path) try g.addNeed(&le, t.kind.path.name, at, out);
            },
            else => return g.s.fail(env.from.file, at, "{s} is not a service", .{name}),
        }
    }
    fn hasOps(d: *Decl) bool {
        for (d.item.kind.service.members) |m| if (m.kind == .func) return true;
        return false;
    }

    // ---- signatures in C ----

    pub fn paramC(g: *Gen, p: S.PInfo) Fault![]const u8 {
        const c = try g.ct(p.ty);
        return if (p.access == .mut or (p.access == .view and g.s.byPtr(p.ty))) try g.fmt("{s} *", .{c}) else c;
    }

    fn header(g: *Gen, x: *Inst) Fault![]const u8 {
        var o: Buf = .empty;
        try o.print(g.a, "{s} {s}(", .{ if (x.fallible) "uint32_t" else try g.ct(x.ret), x.cname });
        var first = true;
        if (x.layer != null) {
            try o.appendSlice(g.a, "void *st");
            first = false;
        }
        if (x.fallible) {
            try o.print(g.a, "{s}{s} *ret", .{ if (first) "" else ", ", try g.ct(x.ret) });
            first = false;
        }
        for (x.needs, 0..) |_, i| {
            try o.print(g.a, "{s}bl_ev ev{d}", .{ if (first) "" else ", ", i });
            first = false;
        }
        for (x.params, 0..) |p, i| {
            try o.print(g.a, "{s}{s} p{d}", .{ if (first) "" else ", ", try g.paramC(p), i });
            first = false;
        }
        if (first) try o.appendSlice(g.a, "void");
        try o.appendSlice(g.a, ")");
        return o.items;
    }

    // ---- driving ----

    pub fn run(g: *Gen) Fault!void {
        while (g.head < g.work.items.len) {
            const x = g.work.items[g.head];
            g.head += 1;
            try g.emitInst(x);
        }
    }

    /// `main`: default layers for what the entry needs, on a stack deep enough for a compiler
    pub fn entry(g: *Gen, x: *Inst) Fault!void {
        var b: Body = .{ .g = g, .s = g.s, .env = x.env, .title = "entry", .ret = T.unit, .fallible = false, .inst = null };
        try b.pushScope();
        const r = try b.emitCall(x, &.{}, &.{}, 0);
        const code = if (g.s.types.isInt(r.ty)) try g.fmt("bl_exit = {s};\n", .{r.c}) else "";
        try b.popScope(r.ty != T.never);
        try g.code.print(g.a, "static int bl_exit;\nstatic void *bl_start(void *_) {{\n(void)_; bl_gc_start(); bl_catch();\n{s}{s}{s}return 0;\n}}\nint main(int argc, char **argv) {{\nbl_argc = argc; bl_argv = argv; bl_state[9] = (uint64_t)argc; bl_state[10] = (uint64_t)argv;\npthread_attr_t at; pthread_t th;\npthread_attr_init(&at); pthread_attr_setstacksize(&at, (size_t)4 << 30);\nif (pthread_create(&th, &at, bl_start, 0)) bl_trap(\"thread\");\nbl_watch(th);\npthread_join(th, 0);\nfflush(stdout);\nreturn bl_exit;\n}}\n", .{ b.decls.items, b.out.items, code });
    }

    /// a program that runs every test in a process of its own and counts
    pub fn tests(g: *Gen, items: []const *ast.Item) Fault!void {
        var rows: Buf = .empty;
        var n: usize = 0;
        for (items) |it| {
            if (it.kind != .test_ or it.kind.test_.params.len > 0) continue;
            const f = try g.a.create(ast.Item);
            f.* = it.*;
            f.kind = .{ .func = .{ .params = &.{}, .ret = null, .needs = &.{}, .fails = &.{}, .forwards = false, .contracts = &.{}, .body = it.kind.test_.body, .intrinsic = null, .symbol = null, .variadic_from = null } };
            f.name = try g.fmt("test{d}", .{n});
            const src = g.s.files[it.file];
            const x = try g.instance(.{ .item = f, .env = .{ .from = .{ .ns = it.ns, .bind_ns = it.ns, .file = it.file } }, .title = try g.fmt("{s}.test{d}", .{ it.ns, n }) });
            try rows.print(g.a, "{{ (void (*)(void)){s}, \"{s}:{d}\" }},\n", .{ x.cname, src.path, std.mem.count(u8, src.src[0..it.lo], "\n") + 1 });
            n += 1;
        }
        try g.code.print(g.a, "static struct {{ void (*f)(void); const char *name; }} bl_tests[] = {{\n{s}}};\n#include \"../src/tests.h\"\n", .{rows.items});
    }

    pub fn layerStructs(g: *Gen) Fault![]const u8 {
        var o: Buf = .empty;
        for (g.layer_defs.items) |l| {
            try o.print(g.a, "struct {s} {{", .{l.cname});
            for (l.needs, 0..) |_, i| try o.print(g.a, " bl_ev ev{d};", .{i});
            for (l.params) |p| try o.print(g.a, " {s} f_{s};", .{ try g.ct(p.ty), p.name });
            for (l.lets.items) |p| try o.print(g.a, " {s} f_{s};", .{ try g.ct(p.ty), p.name });
            try o.appendSlice(g.a, " char _; };\n");
        }
        return o.items;
    }

    fn note(g: *Gen, title: []const u8) Fault!void {
        const s = g.s;
        const f = s.files[@min(s.err_file, s.files.len - 1)];
        const at = @min(s.err_at, f.src.len);
        const msg = try g.fmt("{s}:{d}: {s}", .{ f.path, std.mem.count(u8, f.src[0..at], "\n") + 1, s.err_msg });
        try g.faults.append(g.a, .{ .msg = msg, .title = title });
    }

    fn into(g: *Gen, title: []const u8) *Buf {
        const all = g.all_std and std.mem.startsWith(u8, title, "std.");
        return if (all or std.mem.startsWith(u8, title, "std.hash.") or std.mem.startsWith(u8, title, "std.simd.")) &g.hot else &g.code;
    }

    fn emitInst(g: *Gen, x: *Inst) Fault!void {
        const h = try g.header(x);
        try g.protos.print(g.a, "BL_FN {s};\n", .{h});
        g.bodies += 1;
        var b: Body = .{ .g = g, .s = g.s, .env = x.env, .title = x.title, .ret = x.ret, .fallible = x.fallible, .inst = x };
        b.emitFn(x) catch |e| {
            if (e == error.OutOfMemory) return e;
            try g.note(x.title);
            try g.into(x.title).print(g.a, "/* not compiled: {s} */\nBL_FN {s} {{ bl_missing(\"{s}\"); }}\n", .{ x.title, h, x.title });
            return;
        };
        const to = g.into(x.title);
        try to.print(g.a, "/* {s} */\nBL_FN {s} {{\n{s}{s}}}\n", .{ x.title, h, b.decls.items, b.out.items });
        if (to == &g.code) try g.cuts.append(g.a, to.items.len) else try g.hot_cuts.append(g.a, to.items.len);
    }

    pub fn constant(g: *Gen, d: *Decl) Fault!Op {
        const env = g.s.declEnv(d);
        const t = if (g.const_ty.get(d)) |t| t else blk: {
            const t = try g.s.ty(&env, d.item.kind.const_.ty);
            try g.const_ty.put(g.a, d, t);
            break :blk t;
        };
        const got = try g.consts.getOrPut(g.a, d);
        if (!got.found_existing) {
            const name = try g.fmt("k_{s}_{d}", .{ try g.sane(d.full), g.next() });
            got.value_ptr.* = name;
            const v = d.item.kind.const_.value;
            if (v.kind == .int and g.s.types.isInt(t)) {
                try g.protos.print(g.a, "static {s} {s} = ({s}){s}{d}ULL;\n", .{ try g.ct(t), name, try g.ct(t), if (v.kind.int.neg) "-" else "", v.kind.int.value });
                try g.consts.put(g.a, d, name);
                return .{ .ty = t, .c = name, .place = true };
            }
            try g.protos.print(g.a, "BL_FN {s} *{s}(void);\n", .{ try g.ct(t), name });
            var b: Body = .{ .g = g, .s = g.s, .env = env, .title = d.full, .ret = t, .fallible = false, .inst = null };
            const call = try g.fmt("(*{s}())", .{name});
            try g.consts.put(g.a, d, call);
            const save = .{ g.s.err_file, g.s.err_at, g.s.err_msg };
            _ = save;
            b.pushScope() catch |e| return e;
            if (b.constTable(v, t) catch |e| {
                if (e == error.OutOfMemory) return e;
                try g.note(d.full);
                try g.code.print(g.a, "BL_FN {s} *{s}(void) {{ bl_missing(\"{s}\"); }}\n", .{ try g.ct(t), name, d.full });
                return .{ .ty = t, .c = call, .place = true, .konst = true };
            }) |table| {
                try g.code.print(g.a, "static {s} {s}_v = {s};\nBL_FN {s} *{s}(void) {{ return &{s}_v; }}\n", .{ try g.ct(t), name, table, try g.ct(t), name, name });
                return .{ .ty = t, .c = call, .place = true, .konst = true };
            }
            const ok = blk: {
                const op = b.expr(v, t) catch |e| {
                    if (e == error.OutOfMemory) return e;
                    break :blk false;
                };
                const cc = b.coerce(op, t, v.lo) catch |e| {
                    if (e == error.OutOfMemory) return e;
                    break :blk false;
                };
                try b.o("v = {s};\n", .{cc.c});
                break :blk true;
            };
            if (!ok) {
                try g.note(d.full);
                try g.code.print(g.a, "BL_FN {s} *{s}(void) {{ bl_missing(\"{s}\"); }}\n", .{ try g.ct(t), name, d.full });
            } else try g.code.print(g.a, "/* const {s} */\nBL_FN {s} *{s}(void) {{\nstatic {s} v; static bool ready;\nif (ready) return &v;\n{s}{s}ready = true;\nreturn &v;\n}}\n", .{ d.full, try g.ct(t), name, try g.ct(t), b.decls.items, b.out.items });
        }
        const c = g.consts.get(d).?;
        return .{ .ty = t, .c = c, .place = true, .konst = true };
    }

    pub fn cloneFn(g: *Gen, t: Ty) Fault![]const u8 {
        const got = try g.clones.getOrPut(g.a, t);
        if (!got.found_existing) {
            try g.protos.print(g.a, "BL_FN {s} clone_{d}({s} *x);\n", .{ try g.ct(t), t, try g.ct(t) });
            var o: Buf = .empty;
            const c = try g.ct(t);
            try o.print(g.a, "BL_FN {s} clone_{d}({s} *x) {{\n{s} r = *x;\n", .{ c, t, c, c });
            switch (g.s.types.get(t)) {
                .str => try o.appendSlice(g.a, "return bl_str_clone(*x);\n"),
                .buf => |e| {
                    const ec = try g.ct(e);
                    try o.print(g.a, "r.ptr = bl_alloc(x->len * sizeof({s})); r.cap = x->len;\n", .{ec});
                    if (try g.s.isPlain(e)) {
                        try o.print(g.a, "if (x->len) memcpy(r.ptr, x->ptr, x->len * sizeof({s}));\n", .{ec});
                    } else try o.print(g.a, "for (uint64_t i = 0; i < x->len; i++) r.ptr[i] = {s}(&x->ptr[i]);\n", .{try g.cloneFn(e)});
                },
                .nominal => {
                    const n = try g.s.nominal(t);
                    for (n.fields) |f| if (!try g.s.isPlain(f.ty)) try o.print(g.a, "r.f_{s} = {s}(&x->f_{s});\n", .{ f.name, try g.cloneFn(f.ty), f.name });
                    if (n.variants.len > 0) {
                        try o.appendSlice(g.a, "switch (x->tag) {\n");
                        for (n.variants, 0..) |v, i| {
                            if (v.fields.len == 0) continue;
                            try o.print(g.a, "case {d}:\n", .{i});
                            for (v.fields) |f| if (!try g.s.isPlain(f.ty)) {
                                if (try g.s.boxed(t, f.ty)) {
                                    try o.print(g.a, "r.u.v{d}.f_{s} = bl_alloc(sizeof({s})); *r.u.v{d}.f_{s} = {s}(x->u.v{d}.f_{s});\n", .{ i, f.name, try g.ct(f.ty), i, f.name, try g.cloneFn(f.ty), i, f.name });
                                } else try o.print(g.a, "r.u.v{d}.f_{s} = {s}(&x->u.v{d}.f_{s});\n", .{ i, f.name, try g.cloneFn(f.ty), i, f.name });
                            };
                            try o.appendSlice(g.a, "break;\n");
                        }
                        try o.appendSlice(g.a, "default: break;\n}\n");
                    }
                },
                .array => |x| if (!try g.s.isPlain(x.elem)) try o.print(g.a, "for (uint64_t i = 0; i < {d}; i++) r.v[i] = {s}(&x->v[i]);\n", .{ x.len, try g.cloneFn(x.elem) }),
                .tuple => |xs| for (xs, 0..) |x, i| if (!try g.s.isPlain(x)) try o.print(g.a, "r.f_{d} = {s}(&x->f_{d});\n", .{ i, try g.cloneFn(x), i }),
                else => {},
            }
            try o.appendSlice(g.a, "return r;\n}\n");
            try g.hot.appendSlice(g.a, o.items);
        }
        return g.fmt("clone_{d}", .{t});
    }

    // ---- type definitions, in dependency order ----

    pub fn typeDefs(g: *Gen) Fault![]const u8 {
        var i: Ty = 0;
        const done = try g.a.alloc(u8, 4 * g.s.types.kinds.items.len + 4096);
        @memset(done, 0);
        // writing a definition can create more types
        var defs: Buf = .empty;
        while (i < g.s.types.kinds.items.len) : (i += 1) try g.defType(&defs, done, i);
        var o: Buf = .empty;
        i = 0;
        while (i < g.s.types.kinds.items.len) : (i += 1) switch (g.s.types.get(i)) {
            .nominal, .slice, .array, .tuple, .buf => try o.print(g.a, "typedef struct T{d} T{d};\n", .{ i, i }),
            .simd => |x| try o.print(g.a, "typedef {s} T{d} __attribute__((ext_vector_type({d}), aligned(1)));\n", .{ if (x.lane == T.bool_) "int8_t" else try g.ct(x.lane), i, x.width }),
            else => {},
        };
        try o.appendSlice(g.a, defs.items);
        return o.items;
    }

    fn defType(g: *Gen, o: *Buf, done: []u8, t: Ty) Fault!void {
        if (done[t] != 0) return;
        done[t] = 1;
        const s = g.s;
        switch (s.types.get(t)) {
            .slice => |e| try o.print(g.a, "struct T{d} {{ {s} *ptr; uint64_t len; }}; /* {s} */\n", .{ t, try g.ct(e), s.tyName(t) }),
            .buf => |e| try o.print(g.a, "struct T{d} {{ {s} *ptr; uint64_t len, cap; }}; /* {s} */\n", .{ t, try g.ct(e), s.tyName(t) }),
            .array => |x| {
                try g.defType(o, done, x.elem);
                try o.print(g.a, "struct T{d} {{ {s} v[{d}]; }}; /* {s} */\n", .{ t, try g.ct(x.elem), @max(x.len, 1), s.tyName(t) });
            },
            .tuple => |xs| {
                for (xs) |x| try g.defType(o, done, x);
                try o.print(g.a, "struct T{d} {{", .{t});
                for (xs, 0..) |x, k| try o.print(g.a, " {s} f_{d};", .{ try g.ct(x), k });
                try o.print(g.a, " }}; /* {s} */\n", .{s.tyName(t)});
            },
            .nominal => |nk| {
                const n = s.nominal(t) catch |e| {
                    if (e == error.OutOfMemory) return e;
                    try o.print(g.a, "struct T{d} {{ char _; }}; /* {s}: failed */\n", .{ t, s.tyName(t) });
                    return;
                };
                for (n.fields) |f| try g.defType(o, done, f.ty);
                for (n.variants) |v| for (v.fields) |f| if (!try s.boxed(t, f.ty)) try g.defType(o, done, f.ty);
                try o.print(g.a, "struct T{d} {{ /* {s} */\n", .{ t, s.tyName(t) });
                if (nk.decl.item.kind == .struct_) {
                    if (n.fields.len == 0) try o.appendSlice(g.a, "  char _;\n");
                    for (n.fields) |f| try o.print(g.a, "  {s} f_{s};\n", .{ try g.ct(f.ty), f.name });
                } else {
                    try o.appendSlice(g.a, "  uint32_t tag;\n");
                    var any = false;
                    for (n.variants) |v| any = any or v.fields.len > 0;
                    if (any) {
                        try o.appendSlice(g.a, "  union {\n");
                        for (n.variants, 0..) |v, k| {
                            if (v.fields.len == 0) continue;
                            try o.appendSlice(g.a, "    struct {");
                            for (v.fields) |f| try o.print(g.a, " {s} {s}f_{s};", .{ try g.ct(f.ty), if (try s.boxed(t, f.ty)) "*" else "", f.name });
                            try o.print(g.a, " }} v{d}; /* {s} */\n", .{ k, v.name });
                        }
                        try o.appendSlice(g.a, "  } u;\n");
                    }
                }
                try o.appendSlice(g.a, "};\n");
            },
            else => {},
        }
    }
};

const Arg = struct { access: ast.Access = .view, e: ?*ast.Expr = null, op: ?Op = null };

const Val = union(enum) {
    op: Op,
    /// a function definition, maybe with its owner's type arguments
    func: struct { decl: *Decl, targs: []const Ty },
    trait_op: struct { trait: *Decl, targs: []const Ty, op: *ast.Item, self: ?Ty },
    service_op: struct { service: *Decl, op: *ast.Item, index: usize },
    variant: struct { decl: *Decl, ty: ?Ty, index: usize },
    type: struct { decl: *Decl, ty: ?Ty },
    /// a type parameter or built-in type name standing before a dot
    ty: Ty,
};

pub const Body = struct {
    g: *Gen,
    s: *Sema,
    env: Env,
    title: []const u8,
    ret: ?Ty,
    fallible: bool,
    inst: ?*Inst,
    out: Buf = .empty,
    decls: Buf = .empty,
    locals: std.ArrayList(Local) = .empty,
    scopes: std.ArrayList(Scope) = .empty,
    loops: std.ArrayList(*Loop) = .empty,
    handlers: std.ArrayList(*Handler) = .empty,
    wrap: bool = false,
    /// closures: the function around this one, and what this one uses of it
    parent: ?*Body = null,
    captures: std.ArrayList(struct { local: usize, body: *Body, outer: []const u8 }) = .empty,
    row: std.ArrayList(Ty) = .empty,
    open_row: bool = false,
    ret_res: ?*Res = null,
    mut_pat: bool = false,
    last_row: ?RowInfo = null,
    closure_rows: std.StringHashMapUnmanaged(RowInfo) = .empty,

    // ---- small tools ----

    pub fn o(b: *Body, comptime f: []const u8, args: anytype) Fault!void {
        try b.out.print(b.g.a, f, args);
    }
    fn err(b: *Body, at: u32, comptime f: []const u8, args: anytype) Fault {
        return b.s.fail(b.env.from.file, at, f, args);
    }
    fn fmt(b: *Body, comptime f: []const u8, args: anytype) Fault![]const u8 {
        return b.g.fmt(f, args);
    }
    pub fn declare(b: *Body, t: Ty, hint: []const u8) Fault![]const u8 {
        const v = try b.fmt("{s}{d}", .{ hint, b.g.next() });
        try b.decls.print(b.g.a, "{s} {s};\n", .{ try b.g.ct(t), v });
        return v;
    }
    fn tmp(b: *Body, t: Ty, c: []const u8) Fault!Op {
        const v = try b.declare(t, "t");
        try b.o("{s} = {s};\n", .{ v, c });
        return .{ .ty = t, .c = v };
    }
    /// a copy that later writes cannot change
    fn spill(b: *Body, op: Op) Fault!Op {
        if (!op.place or b.s.types.isLit(op.ty)) return op;
        var r = try b.tmp(op.ty, op.c);
        r.fell = op.fell;
        return r;
    }
    /// C text for the address of `op`
    fn addr(b: *Body, op: Op) Fault![]const u8 {
        if (op.place) {
            if (std.mem.startsWith(u8, op.c, "(*") and std.mem.endsWith(u8, op.c, ")") and balanced(op.c[2 .. op.c.len - 1])) return op.c[2 .. op.c.len - 1];
            return b.fmt("&{s}", .{op.c});
        }
        const v = try b.tmp(op.ty, op.c);
        return b.fmt("&{s}", .{v.c});
    }
    fn balanced(x: []const u8) bool {
        var d: i32 = 0;
        for (x) |c| {
            if (c == '(') d += 1;
            if (c == ')') d -= 1;
            if (d < 0) return false;
        }
        return d == 0;
    }
    fn deref(b: *Body, op0: Op) Fault!Op {
        var op = op0;
        while (true) switch (b.s.types.get(op.ty)) {
            .view => |x| op = .{ .ty = x, .c = try b.fmt("(*{s})", .{op.c}), .place = true, .fell = op.fell },
            else => return op,
        };
    }
    const nothing: Op = .{ .ty = T.unit, .c = "0" };
    fn gone(b: *Body) Op {
        _ = b;
        return .{ .ty = T.never, .c = "0" };
    }

    pub fn pushScope(b: *Body) Fault!void {
        try b.scopes.append(b.g.a, .{});
    }
    /// run the defers of every scope from the innermost down to `to`
    fn unwind(b: *Body, to: usize, failing: bool) Fault!void {
        var i = b.scopes.items.len;
        while (i > to) {
            i -= 1;
            var k = b.scopes.items[i].defers.items.len;
            while (k > 0) {
                k -= 1;
                const d = b.scopes.items[i].defers.items[k];
                if (d.on_fail and !failing) continue;
                // the action sees the names and scopes it was written under
                const locals = b.locals;
                const scopes = b.scopes;
                const env = b.env;
                var ls: std.ArrayList(Local) = .empty;
                try ls.appendSlice(b.g.a, locals.items[0..d.locals]);
                try ls.appendSlice(b.g.a, d.extra);
                b.locals = ls;
                var sc: std.ArrayList(Scope) = .empty;
                try sc.appendSlice(b.g.a, scopes.items[0..i]);
                try sc.append(b.g.a, .{});
                b.scopes = sc;
                b.env = d.env;
                defer {
                    b.locals = locals;
                    b.scopes = scopes;
                    b.env = env;
                }
                try b.o("{{ void *keep = bl_fail;\n", .{});
                _ = try b.expr(d.action, null);
                try b.o("bl_fail = keep; }}\n", .{});
            }
        }
    }
    fn popScope(b: *Body, live: bool) Fault!void {
        if (live) try b.unwind(b.scopes.items.len - 1, false);
        _ = b.scopes.pop();
    }

    // ---- results of branching expressions ----

    fn newRes(b: *Body, want: ?Ty) Fault!Res {
        return .{ .ty = if (want) |w| (if (w == T.never) null else w) else null, .v = try b.fmt("r{d}", .{b.g.next()}) };
    }
    fn store(b: *Body, r: *Res, op: Op, at: u32) Fault!void {
        if (op.ty == T.never) return;
        if (r.ty) |t| {
            if (b.s.types.isLit(t) and !b.s.types.isLit(op.ty)) r.ty = op.ty;
        } else r.ty = op.ty;
        r.stored = true;
        const x = if (b.s.types.isLit(r.ty.?)) op else try b.coerce(op, r.ty.?, at);
        if (r.ty.? == T.unit) return;
        try b.o("{s} = {s};\n", .{ r.v, x.c });
    }
    fn finish(b: *Body, r: *Res) Fault!Op {
        const t = r.ty orelse return b.gone();
        if (!r.stored) {
            if (r.declared) return b.gone();
            r.declared = true;
            try b.decls.print(b.g.a, "{s} {s};\n", .{ try b.g.ct(t), r.v });
            return b.gone();
        }
        if (t == T.unit) return nothing;
        const real: Ty = if (t == T.lit_int) T.u64_ else if (t == T.lit_float) T.f64_ else t;
        if (!r.declared) try b.decls.print(b.g.a, "{s} {s};\n", .{ try b.g.ct(real), r.v });
        r.declared = true;
        return .{ .ty = real, .c = r.v };
    }

    // ---- names ----

    fn addLocal(b: *Body, name: []const u8, t: Ty, c: []const u8) Fault!void {
        try b.locals.append(b.g.a, .{ .name = name, .ty = t, .c = c });
    }

    fn findLocal(b: *Body, name: []const u8, service: ?*Decl) Fault!?Local {
        var i = b.locals.items.len;
        while (i > 0) {
            i -= 1;
            const l = b.locals.items[i];
            if (service) |sv| {
                if (l.service == sv) return l;
            } else if (l.service == null and eql(u8, l.name, name)) return l;
        }
        const p = b.parent orelse return null;
        const l = try p.findLocal(name, service) orelse return null;
        if (l.service == null and b.isConstLocal(l)) return l;
        const ct = if (l.service != null) "bl_ev" else try b.g.ct(l.ty);
        const k = for (b.captures.items, 0..) |c, k| {
            if (eql(u8, c.outer, l.c)) break k;
        } else blk: {
            try b.captures.append(b.g.a, .{ .local = 0, .body = p, .outer = l.c });
            break :blk b.captures.items.len - 1;
        };
        var r = l;
        r.c = try b.fmt("(*({s}*)env[{d}])", .{ ct, k });
        return r;
    }
    fn isConstLocal(b: *Body, l: Local) bool {
        _ = b;
        _ = l;
        return false;
    }

    pub fn evidence(b: *Body, sv: *Decl, at: u32) Fault![]const u8 {
        if (try b.findLocal("", sv)) |l| return l.c;
        // nothing provided it: the service's own default
        const v = sv.item.kind.service;
        if (v.default_layer) |t| if (t.kind == .path) {
            const env = b.s.declEnv(sv);
            if (try b.s.look(&env, t.kind.path.name)) |hit| if (hit.decl.item.kind == .layer) {
                return b.buildLayer(hit.decl, &.{}, at);
            };
        };
        if (b.s.names.map.get("std.sys.Host")) |host| if (host.item.kind == .bundle) for (host.item.kind.bundle) |t| {
            const env = b.s.declEnv(host);
            const hit = try b.s.look(&env, t.kind.path.name) orelse continue;
            if (hit.decl.item.kind != .layer) continue;
            for (hit.decl.item.kind.layer.services) |st| {
                const le = b.s.declEnv(hit.decl);
                const sh = try b.s.look(&le, st.kind.path.name) orelse continue;
                if (sh.decl == sv) return b.buildLayer(hit.decl, &.{}, at);
            }
        };
        // stage 0's `assert` stops the program by itself
        if (eql(u8, sv.full, "std.test.Asserts")) return "((bl_ev){ 0, 0 })";
        return b.err(at, "nothing provides {s}", .{sv.full});
    }

    // ---- function bodies ----

    fn emitFn(b: *Body, x: *Inst) Fault!void {
        const f = x.f;
        if (x.item.attr("overflow")) |at| b.wrap = at.args.len > 0 and at.args[0].value.kind == .path and eql(u8, at.args[0].value.kind.path, "wrap");
        for (x.params, 0..) |p, i| {
            const by = p.access == .mut or (p.access == .view and b.s.byPtr(p.ty));
            try b.addLocal(p.name, p.ty, if (by) try b.fmt("(*p{d})", .{i}) else try b.fmt("p{d}", .{i}));
        }
        for (x.needs, 0..) |sv, i| try b.locals.append(b.g.a, .{ .name = "", .ty = 0, .c = try b.fmt("ev{d}", .{i}), .service = sv });
        if (x.layer) |l| {
            try b.o("struct {s} *me = st; (void)me;\n", .{l.cname});
            for (l.needs, 0..) |sv, i| try b.locals.append(b.g.a, .{ .name = "", .ty = 0, .c = try b.fmt("me->ev{d}", .{i}), .service = sv });
            if (x.service) |sv| if (x.item.ns.len > 0 and std.mem.indexOfScalar(*Decl, l.needs, sv) == null) {
                // a default op body calls the other ops of the layer it runs in
                try b.decls.print(b.g.a, "bl_ev self_ev;\n", .{});
                try b.o("self_ev.st = st; self_ev.vt = {s};\n", .{try b.vtable(l)});
                try b.locals.append(b.g.a, .{ .name = "", .ty = 0, .c = "self_ev", .service = sv });
            };
            var ls: std.ArrayList(Local) = .empty;
            for (l.params) |p| try ls.append(b.g.a, .{ .name = p.name, .ty = p.ty, .c = try b.fmt("me->f_{s}", .{p.name}) });
            for (l.lets.items) |p| try ls.append(b.g.a, .{ .name = p.name, .ty = p.ty, .c = try b.fmt("me->f_{s}", .{p.name}) });
            // parameters of the op hide the layer's state
            try b.locals.insertSlice(b.g.a, 0, ls.items);
        }
        if (f.intrinsic) |name| {
            const r = try intr.emit(b, name, x);
            return b.o("{s}\n", .{r});
        }
        if (f.symbol) |sym| return b.emitForeign(x, sym);
        if (runtime.body(x.title)) |text| return b.o("{s}\n", .{try std.mem.replaceOwned(u8, b.g.a, text, "$R", try b.g.ct(x.ret))});
        const body = f.body orelse return b.err(x.item.lo, "{s} has no body", .{x.title});
        try b.pushScope();
        const op = try b.expr(body, x.ret);
        try b.leave(op, body.lo);
    }

    /// finish the function with `op`
    fn leave(b: *Body, op: Op, at: u32) Fault!void {
        if (op.ty == T.never) {
            _ = b.scopes.pop();
            try b.o("__builtin_unreachable();\n", .{});
            return;
        }
        var v = try b.coerce(if (b.s.types.get(b.ret.?) == .view) op else try b.takeOut(op), b.ret.?, at);
        if (b.hasDefers(0)) {
            v = try b.spill(v);
            try b.unwind(0, false);
        }
        _ = b.scopes.pop();
        try b.giveBack(v);
    }
    fn hasDefers(b: *Body, from: usize) bool {
        for (b.scopes.items[from..]) |sc| if (sc.defers.items.len > 0) return true;
        return false;
    }
    fn giveBack(b: *Body, v: Op) Fault!void {
        if (b.fallible) try b.o("*ret = {s}; return 0;\n", .{v.c}) else try b.o("return {s};\n", .{v.c});
    }

    // ---- failing ----

    /// `code` holds the failure and `bl_fail` its payload: go to whoever handles it
    fn raise(b: *Body, code: []const u8, row: []const Ty, open: bool, at: u32) Fault!void {
        if (b.handlers.items.len > 0) {
            const h = b.handlers.items[b.handlers.items.len - 1];
            for (row) |t| try Gen.addRow(b.g.a, &h.row, b.s, t);
            h.open = h.open or open;
            h.used = true;
            try b.unwind(h.scopes, true);
            try b.o("ec{d} = {s}; goto L{d};\n", .{ h.label, code, h.label });
            return;
        }
        for (row) |t| try Gen.addRow(b.g.a, &b.row, b.s, t);
        b.open_row = b.open_row or open;
        if (!b.fallible) {
            // the real compiler proved this cannot happen, or it is a test
            try b.o("bl_uncaught({s});\n", .{code});
            return;
        }
        _ = at;
        try b.unwind(0, true);
        try b.o("return {s};\n", .{code});
    }

    /// `f(g()?) ?? x` and `try f(g()?)` handle what `f` fails with; `g` fails to whatever is outside.
    fn hideDirect(b: *Body) Fault![]*Handler {
        var n = b.handlers.items.len;
        while (n > 0 and b.handlers.items[n - 1].direct) n -= 1;
        const kept = try b.g.a.dupe(*Handler, b.handlers.items[n..]);
        b.handlers.shrinkRetainingCapacity(n);
        return kept;
    }
    fn calls(e: *const ast.Expr) bool {
        return e.kind == .call or e.kind == .dotcall;
    }

    /// Conditions about the target system: this compiler writes programs for x86-64 Linux only, and code
    /// for other systems is not even in the name table.
    fn targetIs(b: *Body, e: *const ast.Expr) ?bool {
        switch (e.kind) {
            .call => |x| {
                if (x.callee.kind != .path) return null;
                const p = x.callee.kind.path;
                if (eql(u8, p, "std.os.linux")) return true;
                if (eql(u8, p, "std.os.windows") or eql(u8, p, "std.os.macos")) return false;
                return null;
            },
            .is => |x| return if (isTarget(x.value)) namesLinux(x.pat) else null,
            .unary => |x| return if (x.op == .not) (if (b.targetIs(x.operand)) |y| !y else null) else null,
            .binary => |x| {
                if (x.op == .eq or x.op == .ne) {
                    // std.os.target_os() is 0 on Linux
                    const eq: bool = if (x.lhs.kind == .call and x.lhs.kind.call.callee.kind == .path and x.rhs.kind == .int and
                        (eql(u8, x.lhs.kind.call.callee.kind.path, "std.os.target_os") or eql(u8, x.lhs.kind.call.callee.kind.path, "target_os")))
                        x.rhs.kind.int.value == 0
                    else if (isTarget(x.lhs) and x.rhs.kind == .path) std.mem.endsWith(u8, x.rhs.kind.path, ".Linux") else return null;
                    return eq == (x.op == .eq);
                }
                if (x.op != .and_ and x.op != .or_) return null;
                const stop = x.op == .or_;
                const l = b.targetIs(x.lhs);
                const r = b.targetIs(x.rhs);
                if (l != null and l.? == stop) return stop;
                if (r != null and r.? == stop) return stop;
                return if (l != null and r != null) !stop else null;
            },
            .block => |x| return if (x.stmts.len == 0 and x.tail != null) b.targetIs(x.tail.?) else null,
            else => return null,
        }
    }
    fn isTarget(e: *const ast.Expr) bool {
        return e.kind == .call and e.kind.call.callee.kind == .path and eql(u8, e.kind.call.callee.kind.path, "std.os.target");
    }
    fn namesLinux(p: *const ast.Pat) ?bool {
        switch (p.kind) {
            .variant => |v| return std.mem.endsWith(u8, v.path, "Linux"),
            .wild => return true,
            .alt => |ps| {
                for (ps) |q| if (namesLinux(q) orelse return null) return true;
                return false;
            },
            else => return null,
        }
    }

    fn openHandler(b: *Body) Fault!*Handler {
        const h = try b.g.a.create(Handler);
        h.* = .{ .label = b.g.next(), .scopes = b.scopes.items.len };
        try b.decls.print(b.g.a, "uint32_t ec{d};\n", .{h.label});
        try b.handlers.append(b.g.a, h);
        return h;
    }

    // ---- conversions the language does by itself ----

    pub fn coerce(b: *Body, op: Op, want: Ty, at: u32) Fault!Op {
        const s = b.s;
        if (op.ty == want) return op;
        if (op.ty == T.never) return .{ .ty = want, .c = try b.declare(want, "dead") };
        const w = s.types.get(want);
        if (op.ty == T.lit_int) {
            if (s.types.isInt(want) or s.types.isFloat(want)) return .{ .ty = want, .c = try b.fmt("(({s}){s})", .{ try b.g.ct(want), op.c }) };
            if (w == .view) return b.coerceView(try b.coerce(op, w.view, at), want, at);
            return b.err(at, "a number where {s} is wanted", .{s.tyName(want)});
        }
        if (op.ty == T.lit_float and s.types.isFloat(want)) return .{ .ty = want, .c = try b.fmt("(({s}){s})", .{ try b.g.ct(want), op.c }) };
        const have = s.types.get(op.ty);
        if (w == .view) return b.coerceView(op, want, at);
        if (have == .view) return b.coerce(try b.deref(op), want, at);
        switch (w) {
            .unit => return .{ .ty = T.unit, .c = "0" },
            .slice => |e| {
                if (try b.asSlice(op)) |x| {
                    const xe = s.types.get(x.ty).slice;
                    if (xe == e) return x;
                    // [N]T elements as slices, views of the same thing
                    if (s.types.strip(xe) == s.types.strip(e)) return b.err(at, "{s} where {s} is wanted", .{ s.tyName(op.ty), s.tyName(want) });
                }
            },
            .closure => |sig| {
                if (have == .closure) return .{ .ty = want, .c = op.c, .place = op.place };
                if (have == .func) return b.fnToClosure(op, sig, want);
            },
            .func => if (have == .func) return .{ .ty = want, .c = op.c, .place = op.place },
            .row => |row| {
                if (have == .row) return .{ .ty = want, .c = op.c, .place = op.place };
                if (std.mem.indexOfScalar(Ty, row, op.ty) != null) return b.tmp(want, try b.fmt("(bl_err){{ {d}, bl_box({s}, sizeof({s})) }}", .{ op.ty, try b.addr(op), try b.g.ct(op.ty) }));
            },
            .nominal => |n| {
                if (n.decl == s.well.vec) if (try b.asSlice(op)) |x| if (s.types.get(x.ty).slice == n.args[0] and have != .nominal) {
                    const v = try b.tmp(x.ty, x.c);
                    const ec = try b.g.ct(n.args[0]);
                    const r = try b.declare(want, "t");
                    try b.o("{s}.f_items.len = {s}.f_items.cap = {s}.len; {s}.f_items.ptr = bl_alloc({s}.len * sizeof({s})); memcpy({s}.f_items.ptr, {s}.ptr, {s}.len * sizeof({s}));\n", .{ r, r, v.c, r, v.c, ec, r, v.c, v.c, ec });
                    return .{ .ty = want, .c = r };
                };
                // the same type apart from views inside: rebuild it
                if (have == .nominal and have.nominal.decl == n.decl) return b.rebuild(op, want, at);
            },
            .tuple => |xs| if (have == .tuple and have.tuple.len == xs.len) {
                const v = try b.spill(op);
                const r = try b.declare(want, "t");
                for (xs, have.tuple, 0..) |x, y, i| {
                    const part = try b.coerce(.{ .ty = y, .c = try b.fmt("{s}.f_{d}", .{ v.c, i }), .place = true }, x, at);
                    try b.o("{s}.f_{d} = {s};\n", .{ r, i, part.c });
                }
                return .{ .ty = want, .c = r };
            },
            else => {},
        }
        return b.err(at, "{s} where {s} is wanted", .{ s.tyName(op.ty), s.tyName(want) });
    }

    fn coerceView(b: *Body, op: Op, want: Ty, at: u32) Fault!Op {
        const inner = b.s.types.get(want).view;
        const base = if (b.s.types.get(inner) == .view) op else try b.deref(op);
        const x = try b.coerce(base, inner, at);
        if (x.place) return .{ .ty = want, .c = try b.addr(x) };
        // a view of a fresh value: give it a home that outlives this frame
        const c = try b.g.ct(inner);
        const v = try b.tmp(inner, x.c);
        return b.tmp(want, try b.fmt("bl_box(&{s}, sizeof({s}))", .{ v.c, c }));
    }

    fn rebuild(b: *Body, op0: Op, want: Ty, at: u32) Fault!Op {
        const s = b.s;
        const from = try s.nominal(op0.ty);
        const to = try s.nominal(want);
        for (s.types.get(op0.ty).nominal.args, s.types.get(want).nominal.args) |x, y| {
            const kx = s.types.get(x);
            const ky = s.types.get(y);
            const same = s.types.strip(x) == s.types.strip(y) or kx == .row or ky == .row or s.types.isLit(x) or ky == .slice or (kx == .nominal and ky == .nominal and kx.nominal.decl == ky.nominal.decl) or (kx == .tuple and ky == .tuple);
            if (!same) return b.err(at, "{s} where {s} is wanted", .{ s.tyName(op0.ty), s.tyName(want) });
        }
        const op: Op = if (op0.place) op0 else blk: {
            const t = try b.tmp(op0.ty, op0.c);
            break :blk .{ .ty = t.ty, .c = t.c, .place = true };
        };
        const r = try b.declare(want, "t");
        for (from.fields, to.fields) |x, y| {
            const part = try b.coerce(.{ .ty = x.ty, .c = try b.fmt("{s}.f_{s}", .{ op.c, x.name }), .place = true }, y.ty, at);
            try b.o("{s}.f_{s} = {s};\n", .{ r, x.name, part.c });
        }
        if (from.variants.len > 0) {
            try b.o("{s}.tag = {s}.tag;\n", .{ r, op.c });
            for (from.variants, to.variants, 0..) |x, y, i| {
                if (x.fields.len == 0) continue;
                try b.o("if ({s}.tag == {d}) {{\n", .{ op.c, i });
                for (x.fields, y.fields) |p, q| {
                    const part = try b.coerce(.{ .ty = p.ty, .c = try b.slot(op0.ty, op.c, i, p), .place = true }, q.ty, at);
                    try b.o("{s} = {s};\n", .{ try b.fresh(want, r, i, q), part.c });
                }
                try b.o("}}\n", .{});
            }
        }
        return .{ .ty = want, .c = r };
    }

    /// anything that lends itself as `[T]`
    pub fn asSlice(b: *Body, op0: Op) Fault!?Op {
        var op = try b.deref(op0);
        const k = b.s.types.get(op.ty);
        if (k == .slice) return op;
        const e = b.s.elemOf(op.ty) orelse return null;
        const st = try b.s.mk(.{ .slice = e });
        const c = try b.g.ct(st);
        if (!op.place) {
            const v = try b.tmp(op.ty, op.c);
            op = .{ .ty = v.ty, .c = v.c, .place = true };
        }
        return .{ .ty = st, .c = switch (k) {
            .array => |x| try b.fmt("(({s}){{ {s}.v, {d} }})", .{ c, op.c, x.len }),
            .str, .buf => try b.fmt("(({s}){{ {s}.ptr, {s}.len }})", .{ c, op.c, op.c }),
            else => if (b.s.isBytes(op.ty)) blk: {
                // Bytes is a struct around a Vec or buf with a length of its own
                const n = try b.s.nominal(op.ty);
                const f = n.fields[0];
                const inner: Op = .{ .ty = f.ty, .c = try b.fmt("{s}.f_{s}", .{ op.c, f.name }), .place = true };
                const x = (try b.asSlice(inner)).?;
                break :blk x.c;
            } else try b.fmt("(({s}){{ {s}.f_items.ptr, {s}.f_items.len }})", .{ c, op.c, op.c }),
        } };
    }

    fn sigC(b: *Body, sig: T.Sig, clo: bool) Fault![]const u8 {
        var out: Buf = .empty;
        const a = b.g.a;
        try out.print(a, "{s} (*)(", .{if (sig.fails) "uint32_t" else try b.g.ct(sig.ret)});
        var first = true;
        if (clo) {
            try out.appendSlice(a, "void **");
            first = false;
        }
        if (sig.fails) {
            try out.print(a, "{s}{s} *", .{ if (first) "" else ", ", try b.g.ct(sig.ret) });
            first = false;
        }
        for (sig.params) |p| {
            try out.print(a, "{s}{s}", .{ if (first) "" else ", ", try b.g.paramC(.{ .name = "", .access = p.access, .ty = p.ty }) });
            first = false;
        }
        if (first) try out.appendSlice(a, "void");
        try out.appendSlice(a, ")");
        return out.items;
    }

    fn fnToClosure(b: *Body, op: Op, sig: T.Sig, want: Ty) Fault!Op {
        // a function value called through a closure: the environment holds the function pointer
        const have = b.s.types.get(op.ty).func;
        const x = op.inst;
        const key = try b.fmt("{d}/{d}/{s}", .{ op.ty, want, if (x) |i| i.cname else "" });
        const got = try b.g.thunks.getOrPut(b.g.a, key);
        if (!got.found_existing) {
            const name = try b.fmt("thunk_{d}", .{b.g.next()});
            got.value_ptr.* = name;
            const a = b.g.a;
            var h: Buf = .empty;
            var args: Buf = .empty;
            const have_fails = if (x) |i| i.fallible else false;
            try h.print(a, "BL_FN {s} {s}(void **env", .{ if (sig.fails) "uint32_t" else try b.g.ct(sig.ret), name });
            if (sig.fails) try h.print(a, ", {s} *ret", .{try b.g.ct(sig.ret)});
            if (have_fails) try args.appendSlice(a, "ret");
            if (sig.params.len != have.params.len) return b.err(0, "function value with other parameters", .{});
            for (sig.params, have.params, 0..) |p, q, i| {
                const pc = try b.g.paramC(.{ .name = "", .access = p.access, .ty = p.ty });
                const qc = try b.g.paramC(.{ .name = "", .access = q.access, .ty = q.ty });
                try h.print(a, ", {s} p{d}", .{ pc, i });
                if (args.items.len > 0) try args.appendSlice(a, ", ");
                const pp = std.mem.endsWith(u8, pc, "*");
                const qp = std.mem.endsWith(u8, qc, "*");
                try args.print(a, "{s}p{d}", .{ if (pp == qp) "" else if (pp) "*" else "&", i });
            }
            try h.appendSlice(a, ")");
            try b.g.protos.print(a, "{s};\n", .{h.items});
            const callee = if (x) |i| i.cname else try b.fmt("(({s})env)", .{try b.sigC(have, false)});
            if (sig.fails and !have_fails) {
                try b.g.code.print(a, "{s} {{ (void)env; *ret = {s}({s}); return 0; }}\n", .{ h.items, callee, args.items });
            } else try b.g.code.print(a, "{s} {{ (void)env; return {s}({s}); }}\n", .{ h.items, callee, args.items });
        }
        return .{ .ty = want, .c = try b.fmt("((bl_clo){{ (bl_fn){s}, (void **){s} }})", .{ got.value_ptr.*, if (op.inst != null) "0" else op.c }) };
    }

    // ---- expressions ----

    pub fn expr(b: *Body, e: *ast.Expr, want: ?Ty) Fault!Op {
        const s = b.s;
        switch (e.kind) {
            .unit => return nothing,
            .bool => |x| return .{ .ty = T.bool_, .c = if (x) "true" else "false" },
            .int => |x| {
                if (x.suffix.len > 0) {
                    const t = S.Sema.prim(x.suffix) orelse return b.err(e.lo, "suffix {s}", .{x.suffix});
                    if (s.types.isFloat(t)) return .{ .ty = t, .c = try b.fmt("(({s}){s}{d}.0)", .{ try b.g.ct(t), if (x.neg) "-" else "", x.value }) };
                    return .{ .ty = t, .c = try b.fmt("(({s}){s}{d}ULL)", .{ try b.g.ct(t), if (x.neg) "-" else "", x.value }) };
                }
                return b.lit(.{ .ty = T.lit_int, .c = try b.fmt("{s}{d}ULL", .{ if (x.neg) "-" else "", x.value }) }, want, e.lo);
            },
            .char => |x| return b.lit(.{ .ty = T.lit_int, .c = try b.fmt("{d}ULL", .{x}) }, want, e.lo),
            .float => |x| {
                var text: Buf = .empty;
                for (x.text) |c| if (c != '_') try text.append(b.g.a, c);
                if (x.suffix.len > 0) {
                    const t = S.Sema.prim(x.suffix) orelse return b.err(e.lo, "suffix {s}", .{x.suffix});
                    return .{ .ty = t, .c = try b.fmt("(({s}){s})", .{ try b.g.ct(t), text.items }) };
                }
                return b.lit(.{ .ty = T.lit_float, .c = text.items }, want, e.lo);
            },
            .str => |x| {
                if (want) |w| if (s.isBytesSlice(w)) return .{ .ty = w, .c = try b.fmt("(({s}){{ (uint8_t *){s}, {d} }})", .{ try b.g.ct(w), try b.cstr(x), x.len }) };
                return .{ .ty = T.str, .c = try b.fmt("((bl_str){{ (uint8_t *){s}, {d}, 0 }})", .{ try b.cstr(x), x.len }) };
            },
            .cstr => |x| {
                const d = s.names.map.get("std.ffi.CStr") orelse return b.err(e.lo, "no CStr", .{});
                const t = try s.nominalTy(d, &.{}, 0, e.lo);
                const n = try s.nominal(t);
                const r = try b.declare(t, "t");
                const f = n.fields[0];
                if (s.types.get(f.ty) == .int) try b.o("{s}.f_{s} = (uint64_t){s};\n", .{ r, f.name, try b.cstr(x) }) else return b.err(e.lo, "CStr is not an address", .{});
                return .{ .ty = t, .c = r };
            },
            .bytes => |x| {
                if (want) |w| if (s.isBytesSlice(w)) return .{ .ty = w, .c = try b.fmt("(({s}){{ (uint8_t *){s}, {d} }})", .{ try b.g.ct(w), try b.cstr(x), x.len }) };
                const t = try s.mk(.{ .array = .{ .elem = T.u8_, .len = x.len } });
                return .{ .ty = t, .c = try b.fmt("(*({s} *){s})", .{ try b.g.ct(t), try b.cstr(x) }), .place = true };
            },
            .path, .field, .applied => return b.valueOf(try b.head(e, want), e, want),
            .implicit => |name| {
                const w = want orelse return b.err(e.lo, ".{s} with no type to belong to", .{name});
                const v = try b.variantOf(w, name, e.lo);
                return b.makeVariant(s.types.strip(w), v, &.{}, e.lo);
            },
            .call => |x| return b.call(e, x.callee, x.targs, x.args, x.labels, want),
            .dotcall => |x| return b.dotcall(e, x.recv, x.name, x.targs, x.args, x.labels, want),
            .closure => |x| return b.closure(x, null, e.lo, null),
            .construct => |x| return b.construct(e, x.head, x.fields, x.update, want),
            .unary => |x| {
                switch (x.op) {
                    .not => {
                        const v = try b.scalar(try b.expr(x.operand, T.bool_));
                        // a lane of a mask is 0 or -1
                        if (s.types.get(v.ty) == .simd and s.types.get(v.ty).simd.lane == T.bool_) return b.tmp(v.ty, try b.fmt("~{s}", .{v.c}));
                        if (v.ty != T.bool_) return b.err(e.lo, "! on {s}", .{s.tyName(v.ty)});
                        return .{ .ty = T.bool_, .c = try b.fmt("!{s}", .{v.c}) };
                    },
                    .neg => {
                        const v = try b.scalar(try b.expr(x.operand, want));
                        if (s.types.isLit(v.ty)) return .{ .ty = v.ty, .c = try b.fmt("-({s})", .{v.c}) };
                        if (s.types.isFloat(v.ty)) return b.tmp(v.ty, try b.fmt("-{s}", .{v.c}));
                        if (s.types.get(v.ty) == .simd) return b.tmp(v.ty, try b.fmt("-{s}", .{v.c}));
                        const tname = try b.tn(v.ty, e.lo);
                        return b.tmp(v.ty, try b.fmt("{s}_{s}(0, {s})", .{ if (b.wrap) "bl_wsub" else "bl_sub", tname, v.c }));
                    },
                    .bit_not => {
                        const v = try b.scalar(try b.expr(x.operand, want));
                        const t = if (v.ty == T.lit_int) T.u64_ else v.ty;
                        return b.tmp(t, try b.fmt("({s})~{s}", .{ try b.g.ct(t), v.c }));
                    },
                }
            },
            .binary => |x| return b.binary(e, x.op, x.lhs, x.rhs, want),
            .is => |x| {
                const v0 = try b.expr(x.value, null);
                const v = try b.home(v0);
                return .{ .ty = T.bool_, .c = (try b.testPat(x.pat, v, x.value.kind == .move)).c };
            },
            .assign => |x| return b.assign(e, x.place, x.op, x.value),
            .block => |x| return b.block(x, want),
            .if_ => |x| {
                if (b.targetIs(x.cond)) |yes| {
                    if (yes) return b.expr(x.then, if (x.otherwise == null) null else want);
                    return if (x.otherwise) |z| b.expr(z, want) else nothing;
                }
                if (want == null and x.otherwise != null and emptyList(x.then)) {
                    if (try b.typeOnly(x.otherwise.?)) |t| if (t != T.never) return b.expr(e, t);
                }
                const mark = b.locals.items.len;
                const c = try b.cond(x.cond);
                var r = try b.newRes(want);
                try b.o("if ({s}) {{\n", .{c});
                const y = try b.branch(x.then, want);
                if (x.otherwise != null) try b.store(&r, y, x.then.lo);
                b.locals.shrinkRetainingCapacity(mark);
                if (x.otherwise) |z| {
                    try b.o("}} else {{\n", .{});
                    try b.store(&r, try b.branch(z, want orelse if (r.ty) |t| (if (s.types.isLit(t)) null else t) else null), z.lo);
                    try b.o("}}\n", .{});
                    return b.finish(&r);
                }
                try b.o("}}\n", .{});
                return nothing;
            },
            .match => |x| return b.match(e, x.scrut, x.arms, want),
            .try_ => |x| {
                var r = try b.newRes(want);
                const h = try b.openHandler();
                const v = try b.expr(x.body, want);
                _ = b.handlers.pop();
                try b.store(&r, v, x.body.lo);
                if (!h.used) return b.finish(&r);
                const end = b.g.next();
                if (v.ty != T.never) try b.o("goto L{d};\n", .{end});
                try b.o("L{d}:;\n", .{h.label});
                const code = try b.fmt("ec{d}", .{h.label});
                const p = try b.fmt("fp{d}", .{h.label});
                try b.decls.print(b.g.a, "void *{s};\n", .{p});
                try b.o("{s} = bl_fail;\n", .{p});
                try b.errArms(code, p, h.row.items, h.open, x.arms, x.pass_on, &r, want, end);
                try b.o("L{d}:;\n", .{end});
                return b.finish(&r);
            },
            .try_result => |x| {
                const h = try b.openHandler();
                h.direct = x.kind != .block;
                const wk: ?T.Kind = if (want) |w| s.types.get(s.types.strip(w)) else null;
                const boxed = wk != null and wk.? == .nominal and (wk.?.nominal.decl == s.well.option or wk.?.nominal.decl == s.well.result);
                const v0 = try b.expr(x, if (boxed and calls(x)) wk.?.nominal.args[0] else null);
                _ = b.handlers.pop();
                if (boxed and wk.?.nominal.decl == s.well.option and v0.ty != s.types.strip(want.?)) {
                    // `try f()` where an Option is wanted
                    const rt = s.types.strip(want.?);
                    const r = try b.declare(rt, "t");
                    const end = b.g.next();
                    if (v0.ty != T.never) {
                        const some = try b.makeVariant(rt, b.indexOf(try s.nominal(rt), "Some"), &.{v0}, e.lo);
                        try b.o("{s} = {s};\ngoto L{d};\n", .{ r, some.c, end });
                    }
                    if (h.used) {
                        const none = try b.fmt("L{d}:;\n", .{h.label});
                        try b.o("{s}", .{none});
                        try b.o("{s} = {s};\n", .{ r, (try b.makeVariant(rt, b.indexOf(try s.nominal(rt), "None"), &.{}, e.lo)).c });
                    }
                    try b.o("L{d}:;\n", .{end});
                    return .{ .ty = rt, .c = r };
                }
                const v = if (v0.ty == T.lit_int) try b.coerce(v0, T.u64_, e.lo) else v0;
                const et = if (want != null and s.types.get(want.?) == .nominal and s.types.get(want.?).nominal.decl == s.well.result) s.types.get(want.?).nominal.args[1] else if (h.row.items.len == 1) h.row.items[0] else try s.mk(.{ .row = h.row.items });
                const vt = if (v.ty == T.never) (if (want != null and s.types.get(want.?) == .nominal and s.types.get(want.?).nominal.args.len == 2) s.types.get(want.?).nominal.args[0] else T.unit) else if (want != null and s.types.get(want.?) == .nominal and s.types.get(want.?).nominal.decl == s.well.result) s.types.get(want.?).nominal.args[0] else v.ty;
                const rt = try s.mk(.{ .nominal = .{ .decl = s.well.result, .args = &.{ vt, et } } });
                const n = try s.nominal(rt);
                const oki = b.indexOf(n, "Ok");
                const eri = b.indexOf(n, "Err");
                const r = try b.declare(rt, "t");
                const end = b.g.next();
                if (v.ty != T.never) {
                    const vv = try b.coerce(v, vt, e.lo);
                    try b.o("{s}.tag = {d}; {s} = {s};\n", .{ r, oki, try b.fresh(rt, r, oki, n.variants[oki].fields[0]), vv.c });
                }
                if (h.used) {
                    try b.o("goto L{d};\nL{d}:;\n{s}.tag = {d};\n", .{ end, h.label, r, eri });
                    const f = n.variants[eri].fields[0].name;
                    if (s.types.get(et) == .row) {
                        try b.o("{s}.u.v{d}.f_{s} = (bl_err){{ ec{d}, bl_fail }};\n", .{ r, eri, f, h.label });
                    } else try b.o("{s}.u.v{d}.f_{s} = *({s} *)bl_fail;\n", .{ r, eri, f, try b.g.ct(et) });
                    try b.o("L{d}:;\n", .{end});
                }
                return .{ .ty = rt, .c = r };
            },
            .propagate => |x| {
                const hidden = try b.hideDirect();
                const v = b.expr(x, if (calls(x)) want else null) catch |er| {
                    try b.handlers.appendSlice(b.g.a, hidden);
                    return er;
                };
                try b.handlers.appendSlice(b.g.a, hidden);
                if (v.fell or v.ty == T.never) return .{ .ty = v.ty, .c = v.c, .place = v.place };
                const d = try b.deref(v);
                const k = s.types.get(d.ty);
                if (k != .nominal or k.nominal.decl.item.kind != .enum_) return v;
                const q = try b.home(d);
                const n = try s.nominal(d.ty);
                const good: usize = if (k.nominal.decl == s.well.option) b.indexOf(n, "Some") else if (k.nominal.decl == s.well.result) b.indexOf(n, "Ok") else return v;
                try b.o("if ({s}.tag != {d}) {{\n", .{ q.c, good });
                const rk: ?T.Kind = if (b.ret) |t| s.types.get(t) else null;
                if (k.nominal.decl == s.well.result and (b.handlers.items.len > 0 or !(rk != null and rk.? == .nominal and rk.?.nominal.decl == s.well.result))) {
                    // a Result inside a function that fails: its error becomes the failure
                    const f = n.variants[1 - good].fields[0];
                    try b.failWith(.{ .ty = f.ty, .c = try b.slot(d.ty, q.c, 1 - good, f), .place = true }, e.lo);
                    try b.o("}}\n", .{});
                    const g = n.variants[good].fields[0];
                    return .{ .ty = g.ty, .c = try b.slot(q.ty, q.c, good, g), .place = true };
                }
                const rt = b.ret orelse return b.err(e.lo, "? in a closure without a known result", .{});
                const early = if (k.nominal.decl == s.well.option)
                    try b.makeVariant(rt, b.indexOf(try s.nominal(rt), "None"), &.{}, e.lo)
                else blk: {
                    const bad = 1 - good;
                    const f = n.variants[bad].fields[0];
                    break :blk try b.makeVariant(rt, bad, &.{.{ .ty = f.ty, .c = try b.slot(d.ty, q.c, bad, f), .place = true }}, e.lo);
                };
                try b.returnWith(early, e.lo);
                try b.o("}}\n", .{});
                const f = n.variants[good].fields[0];
                return .{ .ty = f.ty, .c = try b.slot(q.ty, q.c, good, f), .place = true };
            },
            .default => |x| {
                const h = try b.openHandler();
                h.direct = x.operand.kind != .block;
                const v0 = try b.expr(x.operand, if (calls(x.operand)) want else null);
                _ = b.handlers.pop();
                var r = try b.newRes(want);
                const end = b.g.next();
                const fb = b.g.next();
                const k = s.types.get(s.types.strip(v0.ty));
                if (v0.ty == T.never) {} else if (k == .nominal and (k.nominal.decl == s.well.option or k.nominal.decl == s.well.result) and !v0.fell) {
                    const q = try b.home(try b.deref(v0));
                    const n = try s.nominal(q.ty);
                    const good = b.indexOf(n, if (k.nominal.decl == s.well.option) "Some" else "Ok");
                    // the fallback may be an Option too: then the whole value stays one
                    if (want != null and s.types.strip(want.?) == q.ty) {
                        try b.o("if ({s}.tag == {d}) {{\n", .{ q.c, good });
                        try b.store(&r, q, e.lo);
                        try b.o("goto L{d}; }}\n", .{end});
                    } else {
                        const f = n.variants[good].fields[0];
                        try b.o("if ({s}.tag == {d}) {{\n", .{ q.c, good });
                        try b.store(&r, .{ .ty = f.ty, .c = try b.slot(q.ty, q.c, good, f), .place = true }, e.lo);
                        try b.o("goto L{d}; }}\n", .{end});
                    }
                } else {
                    try b.store(&r, v0, e.lo);
                    try b.o("goto L{d};\n", .{end});
                }
                if (h.used) try b.o("L{d}:;\n", .{h.label});
                _ = fb;
                const z = try b.expr(x.fallback, want orelse if (r.ty) |t| (if (s.types.isLit(t)) null else t) else null);
                try b.store(&r, z, x.fallback.lo);
                try b.o("L{d}:;\n", .{end});
                return b.finish(&r);
            },
            .for_ => return b.forLoop(e, want),
            .loop => |x| {
                const mark = b.locals.items.len;
                var state: std.ArrayList(Local) = .empty;
                for (x.init) |i| {
                    const t = if (i.ty) |t| try s.ty(&b.env, t) else null;
                    var v = try b.expr(i.value, t);
                    v = try b.settle(v, t, i.value.lo);
                    const c = try b.declare(v.ty, "x");
                    try b.o("{s} = {s};\n", .{ c, v.c });
                    try state.append(b.g.a, .{ .name = i.name, .ty = v.ty, .c = c });
                }
                try b.locals.appendSlice(b.g.a, state.items);
                var r = try b.newRes(want);
                var l: Loop = .{ .brk = b.g.next(), .cont = b.g.next(), .scopes = b.scopes.items.len, .res = &r, .state = state.items };
                try b.loops.append(b.g.a, &l);
                try b.o("for (;;) {{\n", .{});
                if (x.init.len > 0) {
                    // a loop with state goes round again only by `continue(..)`; otherwise the body's value is the loop's
                    const v = try b.expr(x.body, want);
                    if (v.ty != T.never) {
                        l.used_brk = true;
                        try b.store(&r, v, x.body.lo);
                        try b.o("goto L{d};\n", .{l.brk});
                    }
                } else _ = try b.expr(x.body, null);
                try b.o("L{d}:;\n}}\n", .{l.cont});
                _ = b.loops.pop();
                b.locals.shrinkRetainingCapacity(mark);
                if (!l.used_brk) return b.gone();
                try b.o("L{d}:;\n", .{l.brk});
                if (r.ty == null) return nothing;
                return b.finish(&r);
            },
            .while_ => |x| {
                const mark = b.locals.items.len;
                var l: Loop = .{ .brk = b.g.next(), .cont = b.g.next(), .scopes = b.scopes.items.len, .res = null, .state = &.{} };
                try b.loops.append(b.g.a, &l);
                try b.o("for (;;) {{\n", .{});
                const c = try b.cond(x.cond);
                try b.o("if (!({s})) break;\n", .{c});
                _ = try b.expr(x.body, null);
                try b.o("L{d}:;\n}}\n", .{l.cont});
                _ = b.loops.pop();
                b.locals.shrinkRetainingCapacity(mark);
                if (l.used_brk) try b.o("L{d}:;\n", .{l.brk});
                return nothing;
            },
            .continue_ => |xs| {
                if (b.loops.items.len == 0) return b.err(e.lo, "continue outside a loop", .{});
                const l = b.loops.items[b.loops.items.len - 1];
                if (xs.len > 0) {
                    const vals = try b.g.a.alloc(Op, xs.len);
                    for (xs, vals, 0..) |x, *v, i| v.* = try b.tmp(l.state[i].ty, (try b.coerce(try b.expr(x, l.state[i].ty), l.state[i].ty, x.lo)).c);
                    try b.unwind(l.scopes, false);
                    for (vals, 0..) |v, i| try b.o("{s} = {s};\n", .{ l.state[i].c, v.c });
                } else try b.unwind(l.scopes, false);
                try b.o("goto L{d};\n", .{l.cont});
                return b.gone();
            },
            .break_ => |x| {
                if (b.loops.items.len == 0) return b.err(e.lo, "break outside a loop", .{});
                const l = b.loops.items[b.loops.items.len - 1];
                l.used_brk = true;
                if (x) |v| {
                    const op = try b.expr(v, if (l.res) |r| r.ty else null);
                    if (l.res) |r| try b.store(r, op, v.lo);
                    if (op.ty == T.never) return b.gone();
                } else if (l.res) |r| if (r.ty == null or r.ty.? == T.unit) try b.store(r, nothing, e.lo);
                try b.unwind(l.scopes, false);
                try b.o("goto L{d};\n", .{l.brk});
                return b.gone();
            },
            .return_ => |x| {
                const v = if (x) |v| try b.expr(v, b.ret) else nothing;
                if (v.ty == T.never) return v;
                try b.returnWith(v, e.lo);
                return b.gone();
            },
            .fail => |x| {
                const hidden = try b.hideDirect();
                defer b.handlers.appendSlice(b.g.a, hidden) catch {};
                const w: ?Ty = if (x.kind == .implicit or x.kind == .construct or x.kind == .call) b.onlyFailure() else null;
                const v = try b.expr(x, if (x.kind == .implicit or (x.kind == .call and x.kind.call.callee.kind == .implicit) or (x.kind == .construct and x.kind.construct.head.kind == .implicit)) w else null);
                if (v.ty == T.never) return v;
                try b.failWith(v, e.lo);
                return b.gone();
            },
            .assert => |x| {
                const mark = b.locals.items.len;
                const c = try b.cond(x);
                _ = mark;
                const f = s.files[b.env.from.file];
                try b.o("bl_assert({s}, {s}, {d});\n", .{ c, try b.cstr(f.path), std.mem.count(u8, f.src[0..@min(e.lo, f.src.len)], "\n") + 1 });
                return nothing;
            },
            .provide => |x| return b.provide(x.items, x.body, want, e.lo),
            .index => |x| {
                const base = try b.expr(x.base, null);
                const ix0 = try b.expr(x.index, null);
                const i = try b.scalar(if (ix0.ty == T.lit_int) try b.coerce(ix0, T.u64_, e.lo) else ix0);
                const d = try b.home(try b.deref(base));
                switch (s.types.get(d.ty)) {
                    .array => |y| return .{ .ty = y.elem, .c = try b.fmt("{s}.v[bl_at({s}, {d})]", .{ d.c, i.c, y.len }), .place = true, .konst = d.konst },
                    .slice, .buf => |y| return .{ .ty = y, .c = try b.fmt("{s}.ptr[bl_at({s}, {s}.len)]", .{ d.c, i.c, d.c }), .place = true },
                    .simd => |y| return .{ .ty = y.lane, .c = try b.fmt("{s}[bl_at({s}, {d})]", .{ d.c, i.c, y.width }) },
                    .nominal => if (s.vecElem(d.ty)) |y| return .{ .ty = y, .c = try b.fmt("{s}.f_items.ptr[bl_at({s}, {s}.f_items.len)]", .{ d.c, i.c, d.c }), .place = true, .konst = d.konst },
                    else => {},
                }
                return b.err(e.lo, "cannot index {s}", .{s.tyName(d.ty)});
            },
            .slice => |x| {
                const base = try b.home(try b.deref(try b.expr(x.base, null)));
                const is_str = base.ty == T.str;
                const src: Op = if (is_str) base else try b.home(try b.asSlice(base) orelse return b.err(e.lo, "cannot slice {s}", .{s.tyName(base.ty)}));
                const lo = if (x.lo) |v| try b.settle(try b.expr(v, null), T.u64_, v.lo) else Op{ .ty = T.u64_, .c = "0" };
                const l2 = if (lo.place and x.hi != null and !simple(x.hi.?)) try b.spill(lo) else lo;
                const hi = if (x.hi) |v| try b.settle(try b.expr(v, null), T.u64_, v.lo) else Op{ .ty = T.u64_, .c = try b.fmt("{s}.len", .{src.c}) };
                if (is_str) return b.tmp(T.str, try b.fmt("bl_str_cut({s}, {s}, {s})", .{ src.c, l2.c, hi.c }));
                const c = try b.g.ct(src.ty);
                const r = try b.declare(src.ty, "t");
                try b.o("bl_range({s}, {s}, {s}.len); {s} = ({s}){{ {s}.ptr + {s}, {s} - {s} }};\n", .{ l2.c, hi.c, src.c, r, c, src.c, l2.c, hi.c, l2.c });
                return .{ .ty = src.ty, .c = r };
            },
            .tuple => |xs| {
                const wts: ?[]const Ty = if (want) |w| (if (s.types.get(s.types.strip(w)) == .tuple and s.types.get(s.types.strip(w)).tuple.len == xs.len) s.types.get(s.types.strip(w)).tuple else null) else null;
                const ops = try b.exprList(xs, wts, null);
                const ts = try b.g.a.alloc(Ty, xs.len);
                for (ops, ts, 0..) |*op, *t, i| {
                    op.* = try b.settle(op.*, if (wts) |w| w[i] else null, xs[i].lo);
                    t.* = op.ty;
                    if (op.ty == T.never) return b.gone();
                }
                const t = try s.mk(.{ .tuple = ts });
                const r = try b.declare(t, "t");
                for (ops, 0..) |op, i| try b.o("{s}.f_{d} = {s};\n", .{ r, i, op.c });
                return .{ .ty = t, .c = r };
            },
            .list => |xs| return b.list(e, xs, want),
            .repeat => |x| {
                const wt = if (want) |w| s.types.strip(w) else null;
                const v0 = try b.expr(x.value, if (wt) |w| s.elemOf(w) else null);
                const v = try b.settle(v0, if (wt) |w| s.elemOf(w) else null, e.lo);
                if (wt) |w| if (s.vecElem(w) != null) {
                    const r = try b.declare(w, "t");
                    const vv = try b.tmp(v.ty, v.c);
                    try b.o("{s}.f_items.len = {s}.f_items.cap = {d}; {s}.f_items.ptr = bl_alloc({d} * sizeof({s}));\nfor (uint64_t i = 0; i < {d}; i++) {s}.f_items.ptr[i] = {s};\n", .{ r, r, x.len, r, x.len, try b.g.ct(v.ty), x.len, r, try b.cloned(vv) });
                    return .{ .ty = w, .c = r };
                };
                const t = try s.mk(.{ .array = .{ .elem = v.ty, .len = x.len } });
                const r = try b.declare(t, "t");
                if (x.value.kind == .int and x.value.kind.int.value == 0) {
                    try b.o("memset(&{s}, 0, sizeof {s});\n", .{ r, r });
                } else {
                    const vv = try b.tmp(v.ty, v.c);
                    try b.o("for (uint64_t i = 0; i < {d}; i++) {s}.v[i] = {s};\n", .{ x.len, r, try b.cloned(vv) });
                }
                return .{ .ty = t, .c = r, .place = true };
            },
            .comprehension => return b.comprehension(e, want),
            .move => |x| {
                const v = try b.expr(x, want);
                return .{ .ty = v.ty, .c = v.c, .place = v.place, .inst = v.inst, .fell = v.fell };
            },
            .format => |parts| return b.format(parts),
            .hole => return b.err(e.lo, "a hole in the program", .{}),
            .scope => |x| return b.expr(x.body, want),
            .fork => |x| {
                // the job runs here and now: Blood allows it, and one thread is all stage 0 uses
                const v = try b.spill(try b.expr(x, null));
                const d = s.names.map.get("std.tasks.stage0_forked") orelse return b.err(e.lo, "std.tasks is missing", .{});
                return b.callDecl(d, &.{v.ty}, &.{.{ .op = v }}, &.{}, want, e.lo);
            },
            .all, .race, .with_timeout => return b.err(e.lo, "tasks are not supported yet: {s}", .{@tagName(e.kind)}),
            .tagged => return b.err(e.lo, "tagged text is not supported yet", .{}),
            .quote, .splice, .splice_list, .splice_field, .quote_record, .quote_match => return b.err(e.lo, "quotes are not supported yet", .{}),
        }
    }

    fn lit(b: *Body, op: Op, want: ?Ty, at: u32) Fault!Op {
        const w0 = want orelse return op;
        const w = b.s.types.strip(w0);
        if (b.s.types.isInt(w) or b.s.types.isFloat(w)) return b.coerce(op, w, at);
        return op;
    }
    pub fn cstr(b: *Body, x: []const u8) Fault![]const u8 {
        var out: Buf = .empty;
        try out.append(b.g.a, '"');
        for (x) |c| switch (c) {
            '"', '\\' => try out.print(b.g.a, "\\{c}", .{c}),
            '\n' => try out.appendSlice(b.g.a, "\\n"),
            '?' => try out.appendSlice(b.g.a, "\\?"),
            ' ', '!', '#'...'>', '@'...'[', ']'...'~' => try out.append(b.g.a, c),
            else => try out.print(b.g.a, "\\{o:0>3}", .{c}),
        };
        try out.append(b.g.a, '"');
        return out.items;
    }
    /// strips views and gives untyped literals their default type
    fn scalar(b: *Body, op: Op) Fault!Op {
        return b.deref(op);
    }
    /// a definite type: `want` if there is one, else a literal's default
    fn settle(b: *Body, op: Op, want: ?Ty, at: u32) Fault!Op {
        if (want) |w| return b.coerce(op, w, at);
        if (op.ty == T.lit_int) return b.coerce(op, T.u64_, at);
        if (op.ty == T.lit_float) return b.coerce(op, T.f64_, at);
        return op;
    }
    /// something with an address
    fn home(b: *Body, op: Op) Fault!Op {
        if (op.place or op.ty == T.never) return op;
        const v = try b.tmp(op.ty, op.c);
        return .{ .ty = op.ty, .c = v.c, .place = true, .fell = op.fell };
    }
    fn tn(b: *Body, t: Ty, at: u32) Fault![]const u8 {
        return switch (b.s.types.get(t)) {
            .int => |i| @tagName(i),
            .float => |i| @tagName(i),
            .lit_int => "u64",
            else => b.err(at, "arithmetic on {s}", .{b.s.tyName(t)}),
        };
    }
    /// a value taken out of a constant is a copy with its own memory
    fn takeOut(b: *Body, op: Op) Fault!Op {
        if (!op.konst or !op.place or b.s.types.get(op.ty) == .view or try b.s.isPlain(op.ty)) return op;
        return .{ .ty = op.ty, .c = try b.cloned(op) };
    }
    fn cloned(b: *Body, op: Op) Fault![]const u8 {
        if (try b.s.isPlain(op.ty)) return op.c;
        return b.fmt("{s}({s})", .{ try b.g.cloneFn(op.ty), try b.addr(if (op.place) op else .{ .ty = op.ty, .c = op.c, .place = true }) });
    }

    /// no calls, no writes: evaluating it late or twice is the same
    fn simple(e: *const ast.Expr) bool {
        return switch (e.kind) {
            .unit, .bool, .int, .float, .char, .str, .cstr, .bytes, .path, .implicit, .closure => true,
            .field => |x| simple(x.base),
            .applied => true,
            .unary => |x| simple(x.operand),
            .binary => |x| simple(x.lhs) and simple(x.rhs),
            .index => |x| simple(x.base) and simple(x.index),
            .move => |x| simple(x),
            .is => |x| simple(x.value),
            else => false,
        };
    }
    fn exprList(b: *Body, xs: []const *ast.Expr, wants: ?[]const Ty, one: ?Ty) Fault![]Op {
        const ops = try b.g.a.alloc(Op, xs.len);
        for (xs, ops, 0..) |x, *op, i| {
            op.* = try b.expr(x, if (wants) |w| w[i] else one);
            if (op.place and i + 1 < xs.len) for (xs[i + 1 ..]) |y| if (!simple(y)) {
                op.* = try b.spill(op.*);
                break;
            };
        }
        return ops;
    }

    fn cond(b: *Body, e: *ast.Expr) Fault![]const u8 {
        const v = try b.scalar(try b.expr(e, T.bool_));
        if (v.ty == T.never) return "true";
        if (v.ty != T.bool_) return b.err(e.lo, "{s} as a condition", .{b.s.tyName(v.ty)});
        return v.c;
    }

    fn isLitExpr(e: *const ast.Expr) bool {
        return switch (e.kind) {
            .int => |x| x.suffix.len == 0,
            .float => |x| x.suffix.len == 0,
            .char, .implicit, .list, .str => true,
            .unary => |x| isLitExpr(x.operand),
            .binary => |x| isLitExpr(x.lhs) and isLitExpr(x.rhs),
            .call => |x| x.callee.kind == .implicit,
            .construct => |x| x.head.kind == .implicit,
            else => false,
        };
    }

    fn binary(b: *Body, e: *ast.Expr, op: ast.BinOp, lhs: *ast.Expr, rhs: *ast.Expr, want: ?Ty) Fault!Op {
        const s = b.s;
        switch (op) {
            .and_, .or_ => {
                const l = try b.cond(lhs);
                if (simple(rhs)) {
                    const mark = b.out.items.len;
                    const r = try b.cond(rhs);
                    if (b.out.items.len == mark) return .{ .ty = T.bool_, .c = try b.fmt("({s} {s} {s})", .{ l, if (op == .and_) "&&" else "||", r }) };
                    // it needed statements after all: put them behind the test
                    const tail = try b.g.a.dupe(u8, b.out.items[mark..]);
                    b.out.shrinkRetainingCapacity(mark);
                    const v = try b.declare(T.bool_, "t");
                    try b.o("{s} = {s};\nif ({s}{s}) {{\n{s}{s} = {s};\n}}\n", .{ v, l, if (op == .and_) "" else "!", v, tail, v, r });
                    return .{ .ty = T.bool_, .c = v };
                }
                const v = try b.declare(T.bool_, "t");
                try b.o("{s} = {s};\nif ({s}{s}) {{\n", .{ v, l, if (op == .and_) "" else "!", v });
                const r = try b.cond(rhs);
                try b.o("{s} = {s};\n}}\n", .{ v, r });
                return .{ .ty = T.bool_, .c = v };
            },
            else => {},
        }
        const compare = switch (op) {
            .lt, .le, .gt, .ge, .eq, .ne => true,
            else => false,
        };
        const shift = op == .shl or op == .shr;
        const w: ?Ty = if (compare) null else if (want) |x| (if (s.types.isInt(s.types.strip(x)) or s.types.isFloat(s.types.strip(x)) or s.types.get(s.types.strip(x)) == .simd) s.types.strip(x) else null) else null;
        var l: Op = undefined;
        var r: Op = undefined;
        if (isLitExpr(lhs) and !shift) {
            r = try b.scalar(try b.expr(rhs, w));
            l = try b.scalar(try b.expr(lhs, if (s.types.isLit(r.ty)) w else r.ty));
        } else {
            l = try b.scalar(try b.expr(lhs, w));
            if (l.place and !simple(rhs) and !(s.byPtr(l.ty))) l = try b.spill(l);
            r = try b.scalar(try b.expr(rhs, if (shift) null else if (s.types.isLit(l.ty)) w else l.ty));
            if (s.types.isLit(l.ty) and !s.types.isLit(r.ty) and !shift) l = try b.coerce(l, b.laneOr(r.ty), e.lo);
        }
        if (l.ty == T.never or r.ty == T.never) return b.gone();
        if (shift) {
            if (s.types.isLit(l.ty)) l = try b.coerce(l, w orelse T.u64_, e.lo);
            if (s.types.get(l.ty) == .simd) return b.tmp(l.ty, try b.fmt("{s} {s} {s}", .{ l.c, if (op == .shl) "<<" else ">>", r.c }));
            return b.tmp(l.ty, try b.fmt("bl_{s}{s}_{s}({s}, (uint64_t){s})", .{ if (b.wrap) "w" else "", @tagName(op), try b.tn(l.ty, e.lo), l.c, r.c }));
        }
        if (s.types.isLit(r.ty) and !s.types.isLit(l.ty)) r = try b.coerce(r, b.laneOr(l.ty), e.lo);
        if (s.types.isLit(l.ty) and s.types.isLit(r.ty)) {
            const t: Ty = if (w) |x| x else if (l.ty == T.lit_float or r.ty == T.lit_float) T.f64_ else T.u64_;
            l = try b.coerce(l, t, e.lo);
            r = try b.coerce(r, t, e.lo);
        }
        const sym = switch (op) {
            .lt => "<",
            .le => "<=",
            .gt => ">",
            .ge => ">=",
            .eq => "==",
            .ne => "!=",
            .bit_and => "&",
            .bit_or => "|",
            .bit_xor => "^",
            .add => "+",
            .sub => "-",
            .mul => "*",
            .div => "/",
            .rem => "%",
            else => unreachable,
        };
        const num = s.types.isInt(l.ty) or s.types.isFloat(l.ty);
        // a lone number beside a vector stands for a vector full of it
        const lk = s.types.get(l.ty);
        const rk = s.types.get(r.ty);
        if (lk == .simd and r.ty == lk.simd.lane) r = try b.tmp(l.ty, try b.fmt("({s})({s})", .{ try b.g.ct(l.ty), r.c }));
        if (rk == .simd and l.ty == rk.simd.lane) l = try b.tmp(r.ty, try b.fmt("({s})({s})", .{ try b.g.ct(r.ty), l.c }));
        if (compare and s.types.get(l.ty) == .simd) {
            const mt = try s.mk(.{ .simd = .{ .lane = T.bool_, .width = s.types.get(l.ty).simd.width } });
            return b.tmp(mt, try b.fmt("__builtin_convertvector({s} {s} {s}, {s})", .{ l.c, sym, r.c, try b.g.ct(mt) }));
        }
        if (compare) {
            const flat = num or l.ty == T.bool_ or l.ty == T.unit;
            if (flat and (l.ty == r.ty or (s.types.isUnsigned(l.ty) and s.types.isUnsigned(r.ty)))) return .{ .ty = T.bool_, .c = try b.fmt("({s} {s} {s})", .{ l.c, sym, r.c }) };
            return b.compareBy(op, sym, l, r, e.lo);
        }
        if (l.ty != r.ty) return b.err(e.lo, "{s} {s} {s}", .{ s.tyName(l.ty), sym, s.tyName(r.ty) });
        if (s.types.get(l.ty) == .simd or s.types.isFloat(l.ty)) {
            if (op == .rem and s.types.isFloat(l.ty)) return b.tmp(l.ty, try b.fmt("__builtin_fmod({s}, {s})", .{ l.c, r.c }));
            return b.tmp(l.ty, try b.fmt("{s} {s} {s}", .{ l.c, sym, r.c }));
        }
        switch (op) {
            .bit_and, .bit_or, .bit_xor => {
                if (l.ty != T.bool_ and !s.types.isInt(l.ty)) return b.err(e.lo, "{s} on {s}", .{ sym, s.tyName(l.ty) });
                return .{ .ty = l.ty, .c = try b.fmt("(({s})({s} {s} {s}))", .{ try b.g.ct(l.ty), l.c, sym, r.c }) };
            },
            else => {},
        }
        const wraps = b.wrap and op != .div and op != .rem;
        return b.tmp(l.ty, try b.fmt("bl_{s}{s}_{s}({s}, {s})", .{ if (wraps) "w" else "", @tagName(op), try b.tn(l.ty, e.lo), l.c, r.c }));
    }

    fn laneOr(b: *Body, t: Ty) Ty {
        const k = b.s.types.get(t);
        return if (k == .simd) k.simd.lane else t;
    }

    fn compareBy(b: *Body, op: ast.BinOp, sym: []const u8, l0: Op, r0: Op, at: u32) Fault!Op {
        const s = b.s;
        var l = l0;
        var r = r0;
        if (l.ty == T.str and r.ty == T.str and (op == .eq or op == .ne)) return b.tmp(T.bool_, try b.fmt("{s}bl_str_eq({s}, {s})", .{ if (op == .ne) "!" else "", l.c, r.c }));
        if (l.ty != r.ty) {
            // two shapes of the same sequence
            if (s.elemOf(l.ty) != null and s.elemOf(l.ty) == s.elemOf(r.ty)) {
                l = (try b.asSlice(l)).?;
                r = (try b.asSlice(r)).?;
            } else r = try b.coerce(r, l.ty, at);
        }
        if (s.types.get(l.ty) == .array) {
            l = (try b.asSlice(l)).?;
            r = (try b.asSlice(r)).?;
        }
        if (op == .eq or op == .ne) {
            const c = try b.traitCall(s.well.eq, "eq", l.ty, &.{ l, r }, at);
            return if (op == .ne) .{ .ty = T.bool_, .c = try b.fmt("!{s}", .{c.c}) } else c;
        }
        const c = try b.traitCall(s.well.ord, "cmp", l.ty, &.{ l, r }, at);
        // Less, Equal, Greater in that order
        return .{ .ty = T.bool_, .c = try b.fmt("({s}.tag {s} 1)", .{ (try b.home(c)).c, sym }) };
    }

    /// `Trait.op(args)` where the implementing type is known
    fn traitCall(b: *Body, trait: *Decl, name: []const u8, self: Ty, ops: []const Op, at: u32) Fault!Op {
        const x = try b.traitInst(trait, &.{}, name, self, &.{}, at);
        const args = try b.g.a.alloc(Arg, ops.len);
        for (ops, args) |op, *o_| o_.* = .{ .op = op };
        return b.emitCall(x, args, &.{}, at);
    }

    fn traitInst(b: *Body, trait: *Decl, targs: []const Bind, name: []const u8, self: Ty, op_binds: []const Bind, at: u32) Fault!*Inst {
        const s = b.s;
        const hit = try s.findImpl(trait, self, targs) orelse return b.err(at, "{s} is not implemented for {s}", .{ trait.full, s.tyName(self) });
        const im = hit.impl.item.kind.impl;
        var item: ?*ast.Item = null;
        for (im.members) |m| if (eql(u8, m.name, name)) {
            item = m;
        };
        var env: Env = .{ .from = .{ .ns = hit.impl.ns, .bind_ns = hit.impl.ns, .file = hit.impl.item.file }, .self = self, .generics = hit.impl.item.generics };
        var binds: std.ArrayList(Bind) = .empty;
        try binds.appendSlice(b.g.a, hit.binds);
        if (item) |it| {
            for (it.generics, 0..) |g, i| try binds.append(b.g.a, .{ .name = g.name, .ty = if (i < op_binds.len) op_binds[i].ty else null });
        } else {
            // the trait's own default body
            for (trait.item.kind.trait) |m| if (eql(u8, m.name, name)) {
                item = m;
            };
            env.from = .{ .ns = trait.ns, .bind_ns = trait.bind_ns, .file = trait.item.file };
            binds = .empty;
            const written = if (im.trait.kind == .path) im.trait.kind.path.args else &.{};
            for (trait.item.generics, 0..) |g, i| {
                var ty_: ?Ty = if (i < targs.len) targs[i].ty else null;
                if (i < written.len) {
                    const ie: Env = .{ .from = .{ .ns = hit.impl.ns, .bind_ns = hit.impl.ns, .file = hit.impl.item.file }, .self = self, .binds = hit.binds };
                    ty_ = try s.ty(&ie, written[i]);
                }
                try binds.append(b.g.a, .{ .name = g.name, .ty = ty_ });
            }
            try binds.appendSlice(b.g.a, op_binds);
        }
        env.binds = binds.items;
        const it = item orelse return b.err(at, "{s} has no op {s}", .{ trait.full, name });
        return b.g.instance(.{ .item = it, .env = env, .title = try b.fmt("{s}.{s} for {s}", .{ trait.full, name, s.tyName(self) }) });
    }

    fn assign(b: *Body, e: *ast.Expr, place: *ast.Expr, op: ?ast.BinOp, value: *ast.Expr) Fault!Op {
        if (place.kind == .path and eql(u8, place.kind.path, "_")) {
            _ = try b.expr(value, null);
            return nothing;
        }
        if (op) |bop| {
            // the place is worked out once
            var p = try b.expr(place, null);
            if (b.s.types.get(p.ty) == .view) p = try b.deref(p);
            if (!p.place) return b.err(e.lo, "cannot assign to this", .{});
            if (!simple(value)) {
                const ptr = try b.fmt("w{d}", .{b.g.next()});
                try b.decls.print(b.g.a, "{s} *{s};\n", .{ try b.g.ct(p.ty), ptr });
                try b.o("{s} = {s};\n", .{ ptr, try b.addr(p) });
                p = .{ .ty = p.ty, .c = try b.fmt("(*{s})", .{ptr}), .place = true };
            }
            const mark = b.locals.items.len;
            try b.addLocal("stage0 place", p.ty, p.c);
            var pe: ast.Expr = .{ .lo = place.lo, .hi = place.hi, .kind = .{ .path = "stage0 place" } };
            const r = try b.binary(e, bop, &pe, value, p.ty);
            b.locals.shrinkRetainingCapacity(mark);
            const c = try b.coerce(r, p.ty, e.lo);
            try b.o("{s} = {s};\n", .{ p.c, c.c });
            return nothing;
        }
        if (simple(place)) {
            const p = try b.expr(place, null);
            if (!p.place) return b.err(e.lo, "cannot assign to this", .{});
            const want = p.ty;
            const v0 = try b.expr(value, want);
            if (v0.ty == T.never) return v0;
            // a view parameter or local given a plain value writes through it
            const target = if (b.s.types.get(want) == .view and b.s.types.get(v0.ty) != .view and !v0.place) try b.deref(p) else p;
            const v = try b.coerce(v0, target.ty, value.lo);
            try b.o("{s} = {s};\n", .{ target.c, v.c });
            return nothing;
        }
        const v0 = try b.expr(value, try b.typeOnly(place));
        if (v0.ty == T.never) return v0;
        const v1 = try b.spill(v0);
        const p = try b.expr(place, null);
        if (!p.place) return b.err(e.lo, "cannot assign to this", .{});
        const v = try b.coerce(v1, p.ty, value.lo);
        try b.o("{s} = {s};\n", .{ p.c, v.c });
        return nothing;
    }

    /// the type of `e`, with everything it would write thrown away
    fn emptyList(e: *const ast.Expr) bool {
        if (e.kind == .block and e.kind.block.stmts.len == 0 and e.kind.block.tail != null) return emptyList(e.kind.block.tail.?);
        return e.kind == .list and e.kind.list.len == 0;
    }
    /// One branch of an `if` or `match`. If it cannot be compiled the rest of the function still can:
    /// the branch stops the program, by name, when it is reached.
    fn branch(b: *Body, e: *ast.Expr, want: ?Ty) Fault!Op {
        const a = b.g.a;
        const out = b.out.items.len;
        const locals = b.locals.items.len;
        const loops = b.loops.items.len;
        const handlers = try a.dupe(*Handler, b.handlers.items);
        const defers = try a.alloc(usize, b.scopes.items.len);
        for (b.scopes.items, defers) |x, *n| n.* = x.defers.items.len;
        return b.expr(e, want) catch |er| {
            if (er == error.OutOfMemory) return er;
            try b.g.note(b.title);
            b.out.shrinkRetainingCapacity(out);
            b.locals.shrinkRetainingCapacity(locals);
            b.loops.shrinkRetainingCapacity(loops);
            b.handlers.clearRetainingCapacity();
            try b.handlers.appendSlice(a, handlers);
            b.scopes.shrinkRetainingCapacity(defers.len);
            for (b.scopes.items, defers) |*x, n| x.defers.shrinkRetainingCapacity(n);
            try b.o("bl_missing({s});\n", .{try b.cstr(try b.fmt("{s}: {s}", .{ b.title, b.s.err_msg }))});
            return b.gone();
        };
    }
    fn typeOnly(b: *Body, e: *ast.Expr) Fault!?Ty {
        const n1 = b.out.items.len;
        const n2 = b.locals.items.len;
        const op = try b.expr(e, null);
        b.out.shrinkRetainingCapacity(n1);
        b.locals.shrinkRetainingCapacity(n2);
        return if (b.s.types.isLit(op.ty)) null else op.ty;
    }

    fn block(b: *Body, x: ast.Block, want: ?Ty) Fault!Op {
        const s = b.s;
        const mark = b.locals.items.len;
        try b.pushScope();
        var dead = false;
        for (x.stmts) |st| {
            if (dead) break;
            switch (st.kind) {
                .expr => |e| {
                    const op = try b.expr(e, null);
                    dead = op.ty == T.never;
                },
                .let => |l| {
                    const t = if (l.ty) |t| try s.ty(&b.env, t) else null;
                    var v = try b.expr(l.value, t);
                    if (v.ty == T.never) {
                        dead = true;
                        continue;
                    }
                    if (eql(u8, l.name, "_")) continue;
                    if (v.place and t == null and try s.isCell(v.ty)) {
                        try b.addLocal(l.name, try s.mk(.{ .view = v.ty }), try b.pin(v));
                        continue;
                    }
                    v = try b.settle(try b.takeOut(v), t, l.value.lo);
                    const c = try b.declare(v.ty, "x");
                    try b.o("{s} = {s};\n", .{ c, v.c });
                    try b.addLocal(l.name, v.ty, c);
                },
                .let_pat => |l| {
                    const t = if (l.ty) |t| try s.ty(&b.env, t) else null;
                    const v0 = try b.expr(l.value, t);
                    if (v0.ty == T.never) {
                        dead = true;
                        continue;
                    }
                    const v = try b.home(try b.deref(try b.settle(v0, t, l.value.lo)));
                    const c = try b.testPat(l.pat, v, true);
                    if (l.otherwise) |z| {
                        const keep = b.locals.items.len;
                        // the else branch does not see the bindings
                        const bound = try b.g.a.dupe(Local, b.locals.items[c.first..keep]);
                        b.locals.shrinkRetainingCapacity(c.first);
                        try b.o("if (!{s}) {{\n", .{c.c});
                        const y = try b.expr(z, null);
                        if (y.ty != T.never) try b.o("bl_trap(\"let else fell through\");\n", .{});
                        try b.o("}}\n", .{});
                        try b.locals.appendSlice(b.g.a, bound);
                    } else if (!eql(u8, c.c, "true")) try b.o("(void)({s});\n", .{c.c});
                },
                .defer_ => |d| try b.scopes.items[b.scopes.items.len - 1].defers.append(b.g.a, .{ .action = d.action, .on_fail = d.on_fail, .locals = b.locals.items.len, .env = b.env }),
            }
        }
        var r = nothing;
        if (dead) {
            r = b.gone();
        } else if (x.tail) |t| {
            r = try b.expr(t, want);
            dead = r.ty == T.never;
            if (!dead and b.hasDefers(b.scopes.items.len - 1)) r = try b.spill(r);
        }
        try b.popScope(!dead);
        b.locals.shrinkRetainingCapacity(mark);
        return r;
    }

    /// keep the address of a place in a pointer variable
    fn pin(b: *Body, op: Op) Fault![]const u8 {
        const t = try b.s.mk(.{ .view = op.ty });
        return (try b.tmp(t, try b.addr(op))).c;
    }

    pub fn returnWith(b: *Body, v0: Op, at: u32) Fault!void {
        if (b.ret_res) |r| {
            // a closure whose result type is still open
            try b.store(r, v0, at);
            try b.unwind(0, false);
            return b.o("goto Lret;\n", .{});
        }
        var v = try b.coerce(if (b.s.types.get(b.ret.?) == .view) v0 else try b.takeOut(v0), b.ret.?, at);
        if (b.hasDefers(0)) {
            v = try b.spill(v);
            try b.unwind(0, false);
        }
        try b.giveBack(v);
    }

    fn onlyFailure(b: *Body) ?Ty {
        if (b.inst) |x| if (x.row.len == 1) return x.row[0];
        return null;
    }

    fn failWith(b: *Body, v0: Op, at: u32) Fault!void {
        const v = try b.deref(v0);
        if (b.s.types.get(v.ty) == .row) {
            const q = try b.home(v);
            try b.o("bl_fail = {s}.ptr;\n", .{q.c});
            const code = try b.tmp(T.u32_, try b.fmt("{s}.code", .{q.c}));
            return b.raise(code.c, b.s.types.get(v.ty).row, false, at);
        }
        try b.o("bl_fail = bl_box({s}, sizeof({s}));\n", .{ try b.addr(v), try b.g.ct(v.ty) });
        try b.raise(try b.fmt("{d}", .{v.ty}), &.{v.ty}, false, at);
    }

    // ---- patterns ----

    const Test = struct { c: []const u8, first: usize };

    /// C text that is true when `pat` fits; names it binds become locals, filled in on the way
    fn testPat(b: *Body, pat: *ast.Pat, v: Op, own: bool) Fault!Test {
        const first = b.locals.items.len;
        const c = try b.pattern(pat, v, own);
        return .{ .c = c, .first = first };
    }

    fn bindName(b: *Body, name: []const u8, v: Op, own: bool) Fault![]const u8 {
        const s = b.s;
        // alternatives of one pattern bind the same names again
        if (!own and v.place and (try s.isCell(v.ty))) {
            const t = try s.mk(.{ .view = v.ty });
            const p = try b.declare(t, "b");
            try b.addLocal(name, t, p);
            return b.fmt("({s} = {s}, true)", .{ p, try b.addr(v) });
        }
        const c = try b.declare(v.ty, "b");
        try b.addLocal(name, v.ty, c);
        return b.fmt("({s} = {s}, true)", .{ c, v.c });
    }


    fn pattern(b: *Body, pat: *ast.Pat, v0: Op, own: bool) Fault![]const u8 {
        const s = b.s;
        switch (pat.kind) {
            .wild => return "true",
            .name => |name| {
                const v = try b.deref(v0);
                const k = s.types.get(v.ty);
                if (k == .nominal and k.nominal.decl.item.kind == .enum_ and std.ascii.isUpper(name[0])) {
                    const n = try s.nominal(v.ty);
                    for (n.variants, 0..) |x, i| if (eql(u8, x.name, name)) return b.fmt("({s}.tag == {d})", .{ v.c, i });
                }
                if (std.ascii.isUpper(name[0])) if (try s.look(&b.env, name)) |hit| if (hit.decl.item.kind == .const_ and hit.rest.len == 0) {
                    return b.equals(v, try b.g.constant(hit.decl), pat.lo);
                };
                if (b.mut_pat and v0.place) {
                    const t = try s.mk(.{ .view = v0.ty });
                    const p = try b.declare(t, "b");
                    try b.locals.append(b.g.a, .{ .name = name, .ty = v0.ty, .c = try b.fmt("(*{s})", .{p}) });
                    return b.fmt("({s} = {s}, true)", .{ p, try b.addr(v0) });
                }
                return b.bindName(name, v0, own);
            },
            .lit => |e| {
                const v = try b.deref(v0);
                if (e.kind == .call or e.kind == .binary) {
                    // a range
                    if (e.kind == .call and e.kind.call.args.len == 2) {
                        const lo = try b.coerce(try b.expr(e.kind.call.args[0].value, v.ty), v.ty, e.lo);
                        const hi = try b.coerce(try b.expr(e.kind.call.args[1].value, v.ty), v.ty, e.lo);
                        const incl = e.kind.call.callee.kind == .path and std.mem.endsWith(u8, e.kind.call.callee.kind.path, "inclusive");
                        return b.fmt("({s} >= {s} && {s} {s} {s})", .{ v.c, lo.c, v.c, if (incl) "<=" else "<", hi.c });
                    }
                }
                return b.equals(v, try b.coerce(try b.expr(e, v.ty), v.ty, e.lo), pat.lo);
            },
            .tuple => |xs| {
                const v = try b.deref(v0);
                const k = s.types.get(v.ty);
                if (k != .tuple or k.tuple.len != xs.len) return b.err(pat.lo, "tuple pattern on {s}", .{s.tyName(v.ty)});
                var out: Buf = .empty;
                for (xs, k.tuple, 0..) |x, t, i| try b.both(&out, try b.pattern(x, .{ .ty = t, .c = try b.fmt("{s}.f_{d}", .{ v.c, i }), .place = true }, own));
                return if (out.items.len == 0) "true" else b.fmt("({s})", .{out.items});
            },
            .alt => |xs| {
                var out: Buf = .empty;
                const first = b.locals.items.len;
                var end = first;
                for (xs, 0..) |x, i| {
                    const c = try b.pattern(x, v0, own);
                    if (i == 0) {
                        end = b.locals.items.len;
                        try out.appendSlice(b.g.a, c);
                        continue;
                    }
                    // copy what this alternative bound into the first one's names
                    var fix: Buf = .empty;
                    for (b.locals.items[end..]) |l| for (b.locals.items[first..end]) |m| if (eql(u8, l.name, m.name)) {
                        if (std.mem.startsWith(u8, l.c, "(*")) {
                            try fix.print(b.g.a, "{s} = {s}, ", .{ m.c[2 .. m.c.len - 1], l.c[2 .. l.c.len - 1] });
                        } else try fix.print(b.g.a, "{s} = {s}, ", .{ m.c, l.c });
                    };
                    b.locals.shrinkRetainingCapacity(end);
                    if (fix.items.len > 0) try out.print(b.g.a, " || ({s} && ({s}true))", .{ c, fix.items }) else try out.print(b.g.a, " || {s}", .{c});
                }
                return b.fmt("({s})", .{out.items});
            },
            .variant => |p| {
                const v = try b.deref(v0);
                const k = s.types.get(v.ty);
                if (k == .row) {
                    const t = try b.failureOf(pat, k.row);
                    const f: Op = .{ .ty = t, .c = try b.fmt("(*({s} *){s}.ptr)", .{ try b.g.ct(t), v.c }), .place = true };
                    const whole = s.types.get(t).nominal.decl.item.kind == .enum_ and !p.implicit and blk: {
                        const hit = try s.look(&b.env, p.path) orelse break :blk false;
                        break :blk hit.decl == s.types.get(t).nominal.decl and hit.rest.len == 0;
                    };
                    const rest = if (whole) "true" else try b.pattern(pat, f, own);
                    return b.fmt("({s}.code == {d} && {s})", .{ v.c, t, rest });
                }
                if (k != .nominal) {
                    if (!p.implicit) if (try s.look(&b.env, p.path)) |hit| if (hit.decl.item.kind == .const_) return b.equals(v, try b.g.constant(hit.decl), pat.lo);
                    return b.err(pat.lo, "pattern {s} on {s}", .{ p.path, s.tyName(v.ty) });
                }
                const n = try s.nominal(v.ty);
                var out: Buf = .empty;
                var fields: []const S.FieldInfo = n.fields;
                var vi: ?usize = null;
                if (k.nominal.decl.item.kind == .enum_) {
                    const leaf = if (std.mem.lastIndexOfScalar(u8, p.path, '.')) |d| p.path[d + 1 ..] else p.path;
                    const i = for (n.variants, 0..) |x, i| {
                        if (eql(u8, x.name, leaf)) break i;
                    } else {
                        if (!p.implicit) if (try s.look(&b.env, p.path)) |hit| if (hit.decl.item.kind == .const_) return b.equals(v, try b.g.constant(hit.decl), pat.lo);
                        return b.err(pat.lo, "{s} has no variant {s}", .{ s.tyName(v.ty), leaf });
                    };
                    try out.print(b.g.a, "{s}.tag == {d}", .{ v.c, i });
                    fields = n.variants[i].fields;
                    vi = i;
                } else if (!p.implicit and p.fields.len == 0) if (try s.look(&b.env, p.path)) |hit| if (hit.decl.item.kind == .const_) return b.equals(v, try b.g.constant(hit.decl), pat.lo);
                for (p.fields, 0..) |f, i| {
                    const fi = if (p.positional) (if (i < fields.len) fields[i] else return b.err(pat.lo, "too many fields", .{})) else for (fields) |x| {
                        if (eql(u8, x.name, f.name)) break x;
                    } else return b.err(pat.lo, "no field {s} in {s}", .{ f.name, p.path });
                    try b.both(&out, try b.pattern(f.pat, .{ .ty = fi.ty, .c = if (vi) |i_| try b.slot(v.ty, v.c, i_, fi) else try b.fmt("{s}.f_{s}", .{ v.c, fi.name }), .place = true }, own));
                }
                return if (out.items.len == 0) "true" else b.fmt("({s})", .{out.items});
            },
            .splice, .quote_variant => return b.err(pat.lo, "quoted patterns are not supported yet", .{}),
        }
    }
    fn both(b: *Body, out: *Buf, c: []const u8) Fault!void {
        if (eql(u8, c, "true")) return;
        if (out.items.len > 0) try out.appendSlice(b.g.a, " && ");
        try out.appendSlice(b.g.a, c);
    }
    fn equals(b: *Body, v: Op, w: Op, at: u32) Fault![]const u8 {
        if (v.ty == T.str) return b.fmt("bl_str_eq({s}, {s})", .{ v.c, w.c });
        const k = b.s.types.get(v.ty);
        if (k == .int or k == .bool or k == .float or k == .unit) return b.fmt("({s} == {s})", .{ v.c, w.c });
        // calls cannot sit inside a test, but equality has no side effects: name the function directly
        const x = try b.traitInst(b.s.well.eq, &.{}, "eq", v.ty, &.{}, at);
        const l = if (b.s.byPtr(v.ty)) try b.addr(v) else v.c;
        const r = if (b.s.byPtr(v.ty)) try b.addr(try b.home(w)) else w.c;
        return b.fmt("{s}({s}, {s})", .{ x.cname, l, r });
    }

    fn match(b: *Body, e: *ast.Expr, scrut: *ast.Expr, arms: []ast.Arm, want: ?Ty) Fault!Op {
        const s = b.s;
        const v0 = try b.expr(scrut, null);
        if (v0.ty == T.never) return v0;
        const v = try b.home(if (s.types.isLit(v0.ty)) try b.settle(v0, null, e.lo) else v0);
        var r = try b.newRes(want);
        const end = b.g.next();
        const d = try b.deref(v);
        if (s.types.get(d.ty) == .row) {
            const code = try b.tmp(T.u32_, try b.fmt("{s}.code", .{d.c}));
            try b.errArms(code.c, try b.fmt("{s}.ptr", .{d.c}), s.types.get(d.ty).row, false, arms, false, &r, want, end);
            try b.o("L{d}:;\n", .{end});
            return b.finish(&r);
        }
        const place = if (d.place and !stable(d.c)) blk: {
            const p = try b.pin(d);
            break :blk Op{ .ty = d.ty, .c = try b.fmt("(*{s})", .{p}), .place = true };
        } else d;
        const own = scrut.kind == .move;
        const on_target = isTarget(scrut);
        for (arms) |arm| {
            if (on_target) if (namesLinux(arm.pat)) |x| if (!x) continue;
            try b.oneArm(arm, place, own, &r, want, end);
        }
        try b.o("bl_trap(\"no match arm\");\nL{d}:;\n", .{end});
        return b.finish(&r);
    }
    fn stable(c: []const u8) bool {
        for (c) |x| if (!std.ascii.isAlphanumeric(x) and x != '_') return false;
        return true;
    }

    fn oneArm(b: *Body, arm: ast.Arm, v: Op, own: bool, r: *Res, want: ?Ty, end: u32) Fault!void {
        const mark = b.locals.items.len;
        const c = try b.testPat(arm.pat, v, own);
        try b.o("if ({s}) {{\n", .{c.c});
        if (arm.guard) |g| try b.o("if ({s}) {{\n", .{try b.cond(g)});
        const y = try b.branch(arm.body, want orelse if (r.ty) |t| (if (b.s.types.isLit(t)) null else t) else null);
        try b.store(r, y, arm.body.lo);
        if (y.ty != T.never) try b.o("goto L{d};\n", .{end});
        if (arm.guard != null) try b.o("}}\n", .{});
        try b.o("}}\n", .{});
        b.locals.shrinkRetainingCapacity(mark);
    }

    /// arms over a failure whose type is decided by `code`
    fn errArms(b: *Body, code: []const u8, ptr: []const u8, row0: []const Ty, open: bool, arms0: []ast.Arm, pass_on: bool, r: *Res, want: ?Ty, end: u32) Fault!void {
        const s = b.s;
        var left: std.ArrayList(Ty) = .empty;
        try left.appendSlice(b.g.a, row0);
        var seen: std.AutoHashMapUnmanaged(struct { Ty, usize }, void) = .empty;
        // `A { .. } | B { .. } => x` over two failure types is two arms
        var split: std.ArrayList(ast.Arm) = .empty;
        for (arms0) |arm| {
            if (arm.pat.kind != .alt or arm.pat.kind.alt[0].kind != .variant) {
                try split.append(b.g.a, arm);
                continue;
            }
            var types: std.ArrayList(Ty) = .empty;
            for (arm.pat.kind.alt) |q| {
                const t = try b.failureOf(q, row0);
                if (std.mem.indexOfScalar(Ty, types.items, t) != null) continue;
                try types.append(b.g.a, t);
                var same: std.ArrayList(*ast.Pat) = .empty;
                for (arm.pat.kind.alt) |q2| if (try b.failureOf(q2, row0) == t) try same.append(b.g.a, q2);
                const one = try b.g.a.create(ast.Pat);
                one.* = if (same.items.len == 1) same.items[0].* else .{ .lo = arm.pat.lo, .kind = .{ .alt = same.items } };
                try split.append(b.g.a, .{ .pat = one, .guard = arm.guard, .body = arm.body });
            }
        }
        const arms = split.items;
        for (arms) |arm| {
            const row = left.items;
            const alts: []const *ast.Pat = if (arm.pat.kind == .alt) arm.pat.kind.alt else &.{arm.pat};
            const mark = b.locals.items.len;
            if (alts[0].kind == .variant or (alts[0].kind == .name and std.ascii.isUpper(alts[0].kind.name[0]))) {
                const t = try b.failureOf(alts[0], row);
                try b.o("if ({s} == {d}) {{\n", .{ code, t });
                const place: Op = .{ .ty = t, .c = try b.fmt("(*({s} *){s})", .{ try b.g.ct(t), ptr }), .place = true };
                // naming the whole type takes any value of it
                const n = s.types.get(t).nominal;
                const whole = n.decl.item.kind == .enum_ and alts[0].kind == .variant and !alts[0].kind.variant.implicit and alts[0].kind.variant.fields.len == 0 and blk: {
                    const hit = try s.look(&b.env, alts[0].kind.variant.path) orelse break :blk false;
                    break :blk hit.decl == n.decl and hit.rest.len == 0;
                };
                if (whole) {
                    var wild: ast.Pat = .{ .lo = arm.pat.lo, .kind = .wild };
                    try b.oneArm(.{ .pat = &wild, .guard = arm.guard, .body = arm.body }, place, false, r, want, end);
                } else try b.oneArm(arm, place, false, r, want, end);
                try b.o("}}\n", .{});
                // later arms and a final name see only what is left
                var all = false;
                if (arm.guard == null and !whole and n.decl.item.kind == .enum_) {
                    const vs = (try s.nominal(t)).variants;
                    for (alts) |q| if (allNames(q)) {
                        const written = if (q.kind == .name) q.kind.name else if (q.kind == .variant) q.kind.variant.path else continue;
                        const leaf = written[if (std.mem.lastIndexOfScalar(u8, written, '.')) |d| d + 1 else 0..];
                        for (vs, 0..) |v, i| if (eql(u8, v.name, leaf)) try seen.put(b.g.a, .{ t, i }, {});
                    };
                    all = for (0..vs.len) |i| {
                        if (!seen.contains(.{ t, i })) break false;
                    } else true;
                }
                if (arm.guard == null and (whole or all or n.decl.item.kind == .struct_ and alts.len == 1 and allNames(alts[0]))) {
                    if (std.mem.indexOfScalar(Ty, left.items, t)) |i| {
                        left = try left.clone(b.g.a);
                        _ = left.orderedRemove(i);
                    }
                }
            } else {
                try b.o("{{\n", .{});
                if (arm.pat.kind == .name) {
                    if (row.len == 1 and !open) {
                        const x = try b.tmp(row[0], try b.fmt("*({s} *){s}", .{ try b.g.ct(row[0]), ptr }));
                        try b.addLocal(arm.pat.kind.name, row[0], x.c);
                    } else {
                        const rt = try s.mk(.{ .row = row });
                        const x = try b.tmp(rt, try b.fmt("(bl_err){{ {s}, {s} }}", .{ code, ptr }));
                        try b.addLocal(arm.pat.kind.name, rt, x.c);
                    }
                } else if (arm.pat.kind != .wild) return b.err(arm.pat.lo, "this pattern on a failure", .{});
                if (arm.guard) |g| try b.o("if ({s}) {{\n", .{try b.cond(g)});
                // `_ => ?` passes it on
                const y = if (arm.body.kind == .propagate and arm.body.kind.propagate.kind == .unit) blk: {
                    try b.o("bl_fail = {s};\n", .{ptr});
                    try b.raise(code, row, open, arm.body.lo);
                    break :blk b.gone();
                } else try b.branch(arm.body, want orelse r.ty);
                try b.store(r, y, arm.body.lo);
                if (y.ty != T.never) try b.o("goto L{d};\n", .{end});
                if (arm.guard != null) try b.o("}}\n", .{});
                try b.o("}}\n", .{});
            }
            b.locals.shrinkRetainingCapacity(mark);
        }
        if (pass_on) {
            try b.o("bl_fail = {s};\n", .{ptr});
            try b.raise(code, left.items, open, 0);
        } else try b.o("bl_trap(\"unhandled failure\");\n", .{});
    }

    fn allNames(p: *const ast.Pat) bool {
        if (p.kind != .variant) return p.kind == .wild or p.kind == .name;
        for (p.kind.variant.fields) |f| if (f.pat.kind != .name and f.pat.kind != .wild) return false;
        return true;
    }
    fn failureOf(b: *Body, pat: *ast.Pat, row: []const Ty) Fault!Ty {
        const s = b.s;
        const written = if (pat.kind == .name) pat.kind.name else pat.kind.variant.path;
        const implicit = pat.kind == .variant and pat.kind.variant.implicit;
        if (!implicit) if (try s.look(&b.env, written)) |hit| switch (hit.decl.item.kind) {
            .struct_, .enum_ => {
                for (row) |t| if (s.types.get(t) == .nominal and s.types.get(t).nominal.decl == hit.decl) return t;
                return s.nominalTy(hit.decl, &.{}, b.env.from.file, pat.lo);
            },
            else => {},
        };
        for (row) |t| if (s.types.get(t) == .nominal and s.types.get(t).nominal.decl.item.kind == .enum_) {
            for ((try s.nominal(t)).variants) |v| if (eql(u8, v.name, written)) return t;
        };
        return b.err(pat.lo, "no failure {s} here", .{written});
    }

    // ---- loops ----

    fn forLoop(b: *Body, e: *ast.Expr, want: ?Ty) Fault!Op {
        const s = b.s;
        const x = e.kind.for_;
        const mark = b.locals.items.len;
        var r = try b.newRes(if (x.otherwise == null) null else want);
        var l: Loop = .{ .brk = b.g.next(), .cont = b.g.next(), .scopes = b.scopes.items.len, .res = &r, .state = &.{} };
        const ann = if (x.ty) |t| try s.ty(&b.env, t) else null;
        try b.enterLoop(x.pat, ann, x.access, x.start, x.end, e.lo);
        try b.loops.append(b.g.a, &l);
        _ = try b.expr(x.body, null);
        _ = b.loops.pop();
        try b.o("L{d}:;\n}}\n", .{l.cont});
        b.locals.shrinkRetainingCapacity(mark);
        if (x.otherwise) |z| {
            const y = try b.expr(z, want orelse if (r.ty) |t| (if (s.types.isLit(t)) null else t) else null);
            try b.store(&r, y, z.lo);
        }
        if (l.used_brk) try b.o("L{d}:;\n", .{l.brk});
        if (x.otherwise == null or r.ty == null) return nothing;
        return b.finish(&r);
    }

    /// opens a C loop with the pattern bound; the caller closes it
    fn enterLoop(b: *Body, pat: *ast.Pat, ann: ?Ty, access: ast.Access, start: *ast.Expr, end: ?*ast.Expr, at: u32) Fault!void {
        const s = b.s;
        var lo_e: ?*ast.Expr = null;
        var hi_e: ?*ast.Expr = end;
        var incl = false;
        if (end != null) lo_e = start;
        if (start.kind == .call and start.kind.call.callee.kind == .path and start.kind.call.args.len == 2) {
            const p = start.kind.call.callee.kind.path;
            if (eql(u8, p, "std.iter.range") or eql(u8, p, "std.iter.range_inclusive")) {
                lo_e = start.kind.call.args[0].value;
                hi_e = start.kind.call.args[1].value;
                incl = p.len > 15;
            }
        }
        if (lo_e) |le| {
            var he = hi_e.?;
            if (he.kind == .call and he.kind.call.callee.kind == .path and eql(u8, he.kind.call.callee.kind.path, "std.iter.inclusive_bound")) {
                incl = true;
                he = he.kind.call.args[0].value;
            }
            var lo = try b.scalar(try b.expr(le, ann));
            if (!simple(he)) lo = try b.spill(lo);
            var hi = try b.scalar(try b.expr(he, ann orelse if (s.types.isLit(lo.ty)) null else lo.ty));
            const t = ann orelse if (!s.types.isLit(lo.ty)) lo.ty else if (!s.types.isLit(hi.ty)) hi.ty else T.u64_;
            const wide = if (s.types.isUnsigned(lo.ty) and s.types.isUnsigned(hi.ty) and ann == null) (if (s.types.bits(lo.ty) > s.types.bits(hi.ty)) lo.ty else hi.ty) else t;
            if (!(s.types.isUnsigned(lo.ty) and s.types.isUnsigned(wide))) lo = try b.coerce(lo, wide, at);
            if (!(s.types.isUnsigned(hi.ty) and s.types.isUnsigned(wide))) hi = try b.coerce(hi, wide, at);
            const c = try b.g.ct(wide);
            const i = try b.fmt("i{d}", .{b.g.next()});
            try b.o("for ({s} {s} = {s}, {s}_end = {s}, {s}_on = {s} {s} {s}_end; {s}_on; ", .{ c, i, lo.c, i, hi.c, i, i, if (incl) "<=" else "<", i, i });
            if (incl) try b.o("{s}_on = {s} != {s}_end, {s}++) {{\n", .{ i, i, i, i }) else try b.o("{s}++, {s}_on = {s} < {s}_end) {{\n", .{ i, i, i, i });
            if (pat.kind == .wild) return;
            const v = try b.tmp(wide, i);
            _ = try b.testInto(pat, .{ .ty = wide, .c = v.c, .place = true }, true);
            return;
        }
        const src0 = try b.expr(start, null);
        const src = try b.deref(src0);
        const k = s.types.get(src.ty);
        const seq = k == .slice or k == .array or (k == .nominal and s.vecElem(src.ty) != null) or s.isBytes(src.ty);
        if (seq) {
            const x = (try b.asSlice(src)).?;
            const el = s.types.get(x.ty).slice;
            const v = try b.tmp(x.ty, x.c);
            const i = try b.fmt("i{d}", .{b.g.next()});
            try b.o("for (uint64_t {s} = 0; {s} < {s}.len; {s}++) {{\n", .{ i, i, v.c, i });
            const item: Op = .{ .ty = el, .c = try b.fmt("{s}.ptr[{s}]", .{ v.c, i }), .place = true };
            if (pat.kind == .wild) return;
            if (access != .move and (access == .mut or !s.isCopy(el)) and pat.kind == .name) {
                const p = try b.pin(item);
                try b.addLocal(pat.kind.name, el, try b.fmt("(*{s})", .{p}));
                return;
            }
            b.mut_pat = access == .mut;
            defer b.mut_pat = false;
            _ = try b.testInto(pat, item, access == .move);
            return;
        }
        // anything with `next`
        const h = try b.home(src);
        const it: Op = if (src0.place) h else h;
        const tdecl = s.well.iter;
        const hit = try s.findImpl(tdecl, it.ty, &.{}) orelse return b.err(at, "cannot loop over {s}", .{s.tyName(src.ty)});
        _ = hit;
        const state = if (access == .mut) it else blk: {
            const c = try b.tmp(it.ty, it.c);
            break :blk Op{ .ty = c.ty, .c = c.c, .place = true };
        };
        const f = try b.traitInst(tdecl, &.{}, "next", it.ty, &.{}, at);
        try b.o("for (;;) {{\n", .{});
        const got = try b.emitCall(f, &.{.{ .access = .mut, .op = state }}, &.{}, at);
        const q = try b.home(got);
        const n = try s.nominal(q.ty);
        const some = b.indexOf(n, "Some");
        try b.o("if ({s}.tag != {d}) break;\n", .{ q.c, some });
        if (pat.kind != .wild) _ = try b.testInto(pat, .{ .ty = n.variants[some].fields[0].ty, .c = try b.slot(q.ty, q.c, some, n.variants[some].fields[0]), .place = true }, true);
    }
    fn testInto(b: *Body, pat: *ast.Pat, v: Op, own: bool) Fault!void {
        const c = try b.testPat(pat, v, own);
        if (!eql(u8, c.c, "true")) try b.o("(void)({s});\n", .{c.c});
    }

    fn comprehension(b: *Body, e: *ast.Expr, want: ?Ty) Fault!Op {
        const s = b.s;
        const x = e.kind.comprehension;
        const mark = b.locals.items.len;
        const el: ?Ty = if (want) |w| s.elemOf(s.types.strip(w)) else null;
        const rname = try b.fmt("t{d}", .{b.g.next()});
        const at0 = b.out.items.len;
        const ann = if (x.ty) |t| try s.ty(&b.env, t) else null;
        try b.enterLoop(x.pat, ann, .view, x.source, x.end, e.lo);
        if (x.filter) |f| try b.o("if ({s}) {{\n", .{try b.cond(f)});
        const v = try b.settle(try b.expr(x.item, el), el, e.lo);
        const vt = try s.vecOf(v.ty);
        const q = try b.home(v);
        try b.o("bl_push(&{s}, {s}, sizeof({s}));\n", .{ rname, try b.addr(q), try b.g.ct(v.ty) });
        if (x.filter != null) try b.o("}}\n", .{});
        try b.o("}}\n", .{});
        b.locals.shrinkRetainingCapacity(mark);
        try b.decls.print(b.g.a, "{s} {s};\n", .{ try b.g.ct(vt), rname });
        const tail = try b.g.a.dupe(u8, b.out.items[at0..]);
        b.out.shrinkRetainingCapacity(at0);
        try b.o("memset(&{s}, 0, sizeof {s});\n{s}", .{ rname, rname, tail });
        return .{ .ty = vt, .c = rname };
    }

    fn list(b: *Body, e: *ast.Expr, xs: []*ast.Expr, want: ?Ty) Fault!Op {
        const s = b.s;
        const w = if (want) |x| s.types.strip(x) else null;
        const k: ?T.Kind = if (w) |x| s.types.get(x) else null;
        if (xs.len == 0) {
            const t = w orelse return b.err(e.lo, "[] with no type", .{});
            if (k.? == .slice) return .{ .ty = t, .c = try b.fmt("(({s}){{ 0, 0 }})", .{try b.g.ct(t)}) };
            if (k.? == .nominal and s.vecElem(t) == null) {
                // Map, Set
                const d = s.names.map.get(try b.fmt("{s}.new", .{k.?.nominal.decl.full})) orelse return b.err(e.lo, "[] as {s}", .{s.tyName(t)});
                return b.callDecl(d, k.?.nominal.args, &.{}, &.{}, t, e.lo);
            }
            const r = try b.declare(t, "t");
            try b.o("memset(&{s}, 0, sizeof {s});\n", .{ r, r });
            return .{ .ty = t, .c = r };
        }
        if (k != null and k.? == .nominal and k.?.nominal.args.len == 1 and s.vecElem(w.?) == null and s.names.map.get(try b.fmt("{s}.insert", .{k.?.nominal.decl.full})) != null) {
            // a Set
            const new = s.names.map.get(try b.fmt("{s}.new", .{k.?.nominal.decl.full})) orelse return b.err(e.lo, "[..] as {s}", .{s.tyName(w.?)});
            const ins = s.names.map.get(try b.fmt("{s}.insert", .{k.?.nominal.decl.full})).?;
            const set = try b.home(try b.callDecl(new, k.?.nominal.args, &.{}, &.{}, w, e.lo));
            for (xs) |x| _ = try b.callDecl(ins, k.?.nominal.args, &.{ .{ .access = .mut, .op = set }, .{ .access = .move, .e = x } }, &.{}, null, x.lo);
            return set;
        }
        var el: ?Ty = if (w) |x| s.elemOf(x) else null;
        if (el == null and xs.len > 1) for (xs) |x| if (needsType(x)) {
            // `[Option<T>.None, .Some(..)]`: the elements that say their type speak for the rest
            for (xs) |y| if (!needsType(y) or y.kind == .path) {
                el = try b.typeOnly(y) orelse continue;
                break;
            };
            break;
        };
        const ops = try b.exprList(xs, null, el);
        if (el == null) for (ops) |op| if (!s.types.isLit(op.ty) and op.ty != T.never) {
            el = op.ty;
            break;
        };
        for (ops, xs) |*op, x| {
            op.* = try b.settle(op.*, el, x.lo);
            el = el orelse op.ty;
        }
        const ec = try b.g.ct(el.?);
        if (k != null and k.? == .array) {
            const r = try b.declare(w.?, "t");
            for (ops, 0..) |op, i| try b.o("{s}.v[{d}] = {s};\n", .{ r, i, op.c });
            return .{ .ty = w.?, .c = r, .place = true };
        }
        const t = if (k != null and (k.? == .slice or (k.? == .nominal and s.vecElem(w.?) != null))) w.? else try s.vecOf(el.?);
        const r = try b.declare(t, "t");
        const dot = if (k != null and k.? == .slice) "" else ".f_items";
        try b.o("{s}{s}.ptr = bl_alloc({d} * sizeof({s})); {s}{s}.len = {d};\n", .{ r, dot, xs.len, ec, r, dot, xs.len });
        if (dot.len > 0) try b.o("{s}{s}.cap = {d};\n", .{ r, dot, xs.len });
        for (ops, 0..) |op, i| try b.o("{s}{s}.ptr[{d}] = {s};\n", .{ r, dot, i, op.c });
        return .{ .ty = t, .c = r };
    }

    /// a table of plain numbers can be C data
    fn constTable(b: *Body, e: *ast.Expr, t: Ty) Fault!?[]const u8 {
        const k = b.s.types.get(t);
        if (k != .array or e.kind != .list) return null;
        if (!b.s.types.isInt(k.array.elem)) return null;
        var out: Buf = .empty;
        try out.appendSlice(b.g.a, "{{");
        for (e.kind.list, 0..) |x, i| {
            if (x.kind != .int and x.kind != .char) return null;
            if (i > 0) try out.appendSlice(b.g.a, ", ");
            const v = if (x.kind == .char) x.kind.char else x.kind.int.value;
            try out.print(b.g.a, "({s}){s}{d}ULL", .{ try b.g.ct(k.array.elem), if (x.kind == .int and x.kind.int.neg) "-" else "", v });
        }
        try out.appendSlice(b.g.a, "}}");
        return out.items;
    }

    fn format(b: *Body, parts: []ast.Part) Fault!Op {
        const r = try b.declare(T.str, "s");
        try b.o("{s} = (bl_str){{ 0, 0, 0 }};\n", .{r});
        for (parts) |p| switch (p) {
            .text => |t| try b.o("bl_str_push(&{s}, (bl_str){{ (uint8_t *){s}, {d}, 0 }});\n", .{ r, try b.cstr(t), t.len }),
            .hole => |h| {
                const v = try b.settle(try b.deref(try b.expr(h, null)), null, h.lo);
                if (v.ty == T.never) return v;
                if (v.ty == T.str) {
                    try b.o("bl_str_push(&{s}, {s});\n", .{ r, v.c });
                } else _ = try b.traitCall(b.s.well.show, "show", v.ty, &.{ v, .{ .ty = T.str, .c = r, .place = true } }, h.lo);
            },
        };
        return .{ .ty = T.str, .c = r };
    }

    // ---- building values ----

    fn indexOf(b: *Body, n: *S.Nominal, name: []const u8) usize {
        _ = b;
        for (n.variants, 0..) |v, i| if (eql(u8, v.name, name)) return i;
        return 0;
    }
    fn variantOf(b: *Body, t0: Ty, name: []const u8, at: u32) Fault!usize {
        const t = b.s.types.strip(t0);
        const k = b.s.types.get(t);
        if (k == .nominal and k.nominal.decl.item.kind == .enum_) {
            for (k.nominal.decl.item.kind.enum_, 0..) |v, i| if (eql(u8, v.name, name)) return i;
        }
        return b.err(at, "{s} has no variant {s}", .{ b.s.tyName(t), name });
    }

    /// Field `f` of variant `i` of the enum at `c`. A field that would hold its own enum again is behind a pointer.
    fn slot(b: *Body, t: Ty, c: []const u8, i: usize, f: S.FieldInfo) Fault![]const u8 {
        if (try b.s.boxed(b.s.types.strip(t), f.ty)) return b.fmt("(*{s}.u.v{d}.f_{s})", .{ c, i, f.name });
        return b.fmt("{s}.u.v{d}.f_{s}", .{ c, i, f.name });
    }
    /// The same place in a value being built: makes room first.
    fn fresh(b: *Body, t: Ty, c: []const u8, i: usize, f: S.FieldInfo) Fault![]const u8 {
        if (try b.s.boxed(t, f.ty)) try b.o("{s}.u.v{d}.f_{s} = bl_alloc(sizeof({s}));\n", .{ c, i, f.name, try b.g.ct(f.ty) });
        return b.slot(t, c, i, f);
    }

    fn makeVariant(b: *Body, t: Ty, i: usize, ops: []const Op, at: u32) Fault!Op {
        const n = try b.s.nominal(t);
        const v = n.variants[i];
        const r = try b.declare(t, "t");
        const vals = try b.g.a.alloc([]const u8, ops.len);
        for (ops, vals, 0..) |op, *c, k| c.* = (try b.coerce(op, v.fields[k].ty, at)).c;
        try b.o("{s}.tag = {d};\n", .{ r, i });
        for (vals, 0..) |c, k| try b.o("{s} = {s};\n", .{ try b.fresh(t, r, i, v.fields[k]), c });
        for (v.fields[ops.len..]) |f| {
            const d = f.default orelse return b.err(at, "{s} needs {s}", .{ v.name, f.name });
            const op = try b.inEnv(n.env, d, f.ty);
            try b.o("{s} = {s};\n", .{ try b.fresh(t, r, i, f), op.c });
        }
        return .{ .ty = t, .c = r };
    }

    fn inEnv(b: *Body, env: Env, e: *ast.Expr, t: Ty) Fault!Op {
        const keep = b.env;
        const locals = b.locals;
        const parent = b.parent;
        b.env = env;
        b.locals = .empty;
        b.parent = null;
        defer {
            b.env = keep;
            b.locals = locals;
            b.parent = parent;
        }
        return b.coerce(try b.expr(e, t), t, e.lo);
    }

    /// `Option.Some(x)`: work out the enum's type arguments, then build it
    fn callVariant(b: *Body, d: *Decl, known: ?Ty, i: usize, args: []const ast.Arg, want: ?Ty, at: u32) Fault!Op {
        const s = b.s;
        const v = d.item.kind.enum_[i];
        var t: ?Ty = known;
        if (t == null) if (want) |w0| {
            const w = s.types.strip(w0);
            const k = s.types.get(w);
            if (k == .nominal and k.nominal.decl == d) t = w;
        };
        if (t == null and d.item.generics.len == 0) t = try s.nominalTy(d, &.{}, b.env.from.file, at);
        if (args.len > v.fields.len) return b.err(at, "too many values for {s}", .{v.name});
        const ops = try b.g.a.alloc(Op, args.len);
        if (t) |full| {
            const n = try s.nominal(full);
            const xs = try b.g.a.alloc(*ast.Expr, args.len);
            const ws = try b.g.a.alloc(Ty, args.len);
            for (args, xs, ws, 0..) |x, *y, *z, k| {
                y.* = x.value;
                z.* = n.variants[i].fields[k].ty;
            }
            return b.makeVariant(full, i, try b.exprList(xs, ws, null), at);
        }
        const binds = try b.g.a.alloc(Bind, d.item.generics.len);
        for (d.item.generics, binds) |g, *x| x.* = .{ .name = g.name, .ty = null };
        const env = s.declEnv(d);
        for (args, ops, 0..) |x, *op, k| {
            op.* = try b.settle(try b.expr(x.value, null), null, x.value.lo);
            if (op.ty == T.never) return b.gone();
            if (!try s.unify(&env, binds, v.fields[k].ty, op.ty)) return b.err(at, "value {d} of {s}", .{ k, v.name });
        }
        const targs = try b.g.a.alloc(Ty, binds.len);
        for (binds, targs) |x, *y| y.* = x.ty orelse return b.err(at, "cannot tell the type arguments of {s}", .{d.full});
        return b.makeVariant(try s.nominalTy(d, targs, b.env.from.file, at), i, ops, at);
    }

    fn construct(b: *Body, e: *ast.Expr, head_: *ast.Expr, fields: []ast.Field, update: ?*ast.Expr, want: ?Ty) Fault!Op {
        const s = b.s;
        var t: ?Ty = null;
        var decl: *Decl = undefined;
        var variant: ?usize = null;
        if (head_.kind == .implicit) {
            const w = s.types.strip(want orelse return b.err(e.lo, ".{{..}} with no type", .{}));
            const k = s.types.get(w);
            if (k != .nominal) return b.err(e.lo, ".{s}{{..}} as {s}", .{ head_.kind.implicit, s.tyName(w) });
            t = w;
            decl = k.nominal.decl;
            if (head_.kind.implicit.len > 0) variant = try b.variantOf(w, head_.kind.implicit, e.lo);
        } else switch (try b.head(head_, want)) {
            .type => |x| {
                decl = x.decl;
                t = x.ty;
            },
            .variant => |x| {
                decl = x.decl;
                t = x.ty;
                variant = x.index;
            },
            .ty => |x| {
                const k = s.types.get(x);
                if (k != .nominal) return b.err(e.lo, "cannot build {s}", .{s.tyName(x)});
                t = x;
                decl = k.nominal.decl;
            },
            else => return b.err(e.lo, "this cannot be built with braces", .{}),
        }
        if (t == null) if (want) |w0| {
            const w = s.types.strip(w0);
            if (s.types.get(w) == .nominal and s.types.get(w).nominal.decl == decl) t = w;
        };
        if (t == null and decl.item.generics.len == 0) t = try s.nominalTy(decl, &.{}, b.env.from.file, e.lo);
        const written: []const ast.StructField = if (variant) |i| decl.item.kind.enum_[i].fields else if (decl.item.kind == .struct_) decl.item.kind.struct_ else return b.err(e.lo, "{s} is not a struct", .{decl.full});
        const ops = try b.g.a.alloc(Op, fields.len);
        const env = s.declEnv(decl);
        const binds = try b.g.a.alloc(Bind, decl.item.generics.len);
        for (decl.item.generics, binds) |g, *x| x.* = .{ .name = g.name, .ty = null };
        for (fields, ops, 0..) |f, *op, i| {
            const at = for (written, 0..) |w, k| {
                if (eql(u8, w.name, f.name)) break k;
            } else return b.err(f.lo, "{s} has no field {s}", .{ decl.full, f.name });
            var ft: ?Ty = null;
            if (t) |x| {
                const n = try s.nominal(x);
                ft = if (variant) |v| n.variants[v].fields[at].ty else n.fields[at].ty;
            } else {
                var e2 = env;
                e2.binds = binds;
                ft = s.ty(&e2, written[at].ty) catch |er| if (er == error.OutOfMemory) return er else null;
            }
            op.* = try b.settle(try b.expr(f.value, ft), ft, f.value.lo);
            if (op.ty == T.never) return b.gone();
            if (t == null) _ = try s.unify(&env, binds, written[at].ty, op.ty);
            if (op.place) for (fields[i + 1 ..]) |g| if (!simple(g.value)) {
                op.* = try b.spill(op.*);
                break;
            };
        }
        const old: ?Op = if (update) |u| try b.home(try b.deref(try b.expr(u, t))) else null;
        if (t == null) {
            if (old) |x| t = x.ty else {
                const targs = try b.g.a.alloc(Ty, binds.len);
                for (binds, targs) |x, *y| y.* = x.ty orelse return b.err(e.lo, "cannot tell the type arguments of {s}", .{decl.full});
                t = try s.nominalTy(decl, targs, b.env.from.file, e.lo);
            }
        }
        const n = try s.nominal(t.?);
        const r = try b.declare(t.?, "t");
        const infos = if (variant) |v| n.variants[v].fields else n.fields;
        if (old) |x| try b.o("{s} = {s};\n", .{ r, x.c });
        if (variant) |v| try b.o("{s}.tag = {d};\n", .{ r, v });
        for (infos) |f| {
            const k = for (fields, 0..) |w, i| {
                if (eql(u8, w.name, f.name)) break i;
            } else {
                if (old != null) continue;
                const d = f.default orelse return b.err(e.lo, "{s} needs {s}", .{ decl.full, f.name });
                const op = try b.inEnv(n.env, d, f.ty);
                try b.o("{s} = {s};\n", .{ if (variant) |v| try b.fresh(t.?, r, v, f) else try b.fmt("{s}.f_{s}", .{ r, f.name }), op.c });
                continue;
            };
            const c = (try b.coerce(ops[k], f.ty, e.lo)).c;
            try b.o("{s} = {s};\n", .{ if (variant) |v| try b.fresh(t.?, r, v, f) else try b.fmt("{s}.f_{s}", .{ r, f.name }), c });
        }
        return .{ .ty = t.?, .c = r };
    }

    // ---- what a written name or path is ----

    fn head(b: *Body, e: *ast.Expr, want: ?Ty) Fault!Val {
        const s = b.s;
        switch (e.kind) {
            .path => |p| return b.path(p, e.lo, want),
            .applied => |x| {
                const v = try b.head(x.base, null);
                const targs = try b.g.a.alloc(Ty, x.targs.len);
                for (x.targs, targs) |t, *o_| o_.* = try s.ty(&b.env, t);
                switch (v) {
                    .type => |y| return .{ .type = .{ .decl = y.decl, .ty = if (y.decl.item.kind == .struct_ or y.decl.item.kind == .enum_ or y.decl.item.kind == .alias) try s.nominalTy(y.decl, targs, b.env.from.file, e.lo) else null } },
                    .func => |y| return .{ .func = .{ .decl = y.decl, .targs = targs } },
                    else => return b.err(e.lo, "type arguments here", .{}),
                }
            },
            .field => |x| {
                const base: Val = if (x.base.kind == .path or x.base.kind == .applied or x.base.kind == .field) try b.head(x.base, null) else .{ .op = try b.expr(x.base, null) };
                return b.member(base, x.name, e.lo);
            },
            else => return .{ .op = try b.expr(e, want) },
        }
    }

    fn path(b: *Body, p: []const u8, at: u32, want: ?Ty) Fault!Val {
        const s = b.s;
        const dot = std.mem.indexOfScalar(u8, p, '.');
        const first = if (dot) |d| p[0..d] else p;
        if (try b.findLocal(first, null)) |l| {
            const op: Op = .{ .ty = l.ty, .c = l.c, .place = true };
            return b.members(.{ .op = op }, if (dot) |d| p[d + 1 ..] else "", at);
        }
        if (b.env.find(first)) |x| if (x.ty) |t| return b.members(.{ .ty = t }, if (dot) |d| p[d + 1 ..] else "", at);
        if (eql(u8, first, "Self")) if (b.env.self) |t| return b.members(.{ .ty = t }, if (dot) |d| p[d + 1 ..] else "", at);
        if (try s.look(&b.env, p)) |hit| {
            const v: Val = switch (hit.decl.item.kind) {
                .func => .{ .func = .{ .decl = hit.decl, .targs = &.{} } },
                .const_ => .{ .op = try b.g.constant(hit.decl) },
                else => .{ .type = .{ .decl = hit.decl, .ty = null } },
            };
            return b.members(v, hit.rest, at);
        }
        if (S.Sema.prim(first)) |t| return b.members(.{ .ty = t }, if (dot) |d| p[d + 1 ..] else "", at);
        if (want) |w| if (dot == null and std.ascii.isUpper(p[0])) {
            const k = s.types.get(s.types.strip(w));
            if (k == .nominal and k.nominal.decl.item.kind == .enum_) for (k.nominal.decl.item.kind.enum_, 0..) |v, i| {
                if (eql(u8, v.name, p)) return .{ .variant = .{ .decl = k.nominal.decl, .ty = s.types.strip(w), .index = i } };
            };
        };
        return b.err(at, "unknown name {s}", .{p});
    }

    fn members(b: *Body, v0: Val, rest0: []const u8, at: u32) Fault!Val {
        var v = v0;
        var rest = rest0;
        while (rest.len > 0) {
            const dot = std.mem.indexOfScalar(u8, rest, '.');
            v = try b.member(v, if (dot) |d| rest[0..d] else rest, at);
            rest = if (dot) |d| rest[d + 1 ..] else "";
        }
        return v;
    }

    fn member(b: *Body, v: Val, name: []const u8, at: u32) Fault!Val {
        const s = b.s;
        switch (v) {
            .op => |op| return .{ .op = try b.field(op, name, at) orelse return b.err(at, "{s} has no field {s}", .{ s.tyName(op.ty), name }) },
            .type => |x| {
                switch (x.decl.item.kind) {
                    .enum_ => |vs| for (vs, 0..) |y, i| if (eql(u8, y.name, name)) return .{ .variant = .{ .decl = x.decl, .ty = x.ty, .index = i } },
                    .trait => |ops| for (ops) |y| if (eql(u8, y.name, name)) return .{ .trait_op = .{ .trait = x.decl, .targs = &.{}, .op = y, .self = null } },
                    .service => |sv| for (sv.members, 0..) |y, i| if (y.kind == .func and eql(u8, y.name, name)) return .{ .service_op = .{ .service = x.decl, .op = y, .index = i } },
                    else => {},
                }
                if (x.ty) |t| return b.member(.{ .ty = t }, name, at);
                if (s.names.get(b.env.from.file, try b.fmt("{s}.{s}", .{ x.decl.full, name }))) |d| return b.declVal(d, &.{});
                if (x.decl.item.kind == .struct_ or x.decl.item.kind == .enum_) if (s.trait_ops.get(name)) |ts| for (ts.items) |tr| {
                    if (x.decl.item.generics.len == 0) {
                        const t = try s.nominalTy(x.decl, &.{}, b.env.from.file, at);
                        if (try s.findImpl(tr, t, &.{}) != null) return b.member(.{ .ty = t }, name, at);
                    }
                };
                return b.err(at, "{s} has no {s}", .{ x.decl.full, name });
            },
            .ty => |t| {
                const k = s.types.get(t);
                if (k == .nominal) {
                    if (k.nominal.decl.item.kind == .enum_) for (k.nominal.decl.item.kind.enum_, 0..) |y, i| if (eql(u8, y.name, name)) return .{ .variant = .{ .decl = k.nominal.decl, .ty = t, .index = i } };
                }
                // a bound of the parameter this type fills comes first
                if (try b.boundOp(t, name)) |x| return x;
                if (k == .nominal) {
                    if (s.names.get(b.env.from.file, try b.fmt("{s}.{s}", .{ k.nominal.decl.full, name }))) |d| return b.declVal(d, k.nominal.args);
                } else if (b.builtinNs(t)) |ns| {
                    if (s.names.get(b.env.from.file, try b.fmt("{s}.{s}", .{ ns, name }))) |d| return b.declVal(d, &.{});
                }
                if (s.trait_ops.get(name)) |ts| for (ts.items) |tr| if (try s.findImpl(tr, t, &.{}) != null) {
                    for (tr.item.kind.trait) |y| if (eql(u8, y.name, name)) return .{ .trait_op = .{ .trait = tr, .targs = &.{}, .op = y, .self = t } };
                };
                return b.err(at, "{s} has no {s}", .{ s.tyName(t), name });
            },
            .variant, .func, .trait_op, .service_op => {
                const op = try b.valueOf(v, null, null);
                return b.member(.{ .op = op }, name, at);
            },
        }
    }

    fn declVal(b: *Body, d: *Decl, owner: []const Ty) Fault!Val {
        return switch (d.item.kind) {
            .func => .{ .func = .{ .decl = d, .targs = if (owner.len > 0 and owner.len == d.item.generics.len) owner else &.{} } },
            .const_ => .{ .op = try b.g.constant(d) },
            else => .{ .type = .{ .decl = d, .ty = null } },
        };
    }

    fn boundOp(b: *Body, t: Ty, name: []const u8) Fault!?Val {
        const s = b.s;
        for (b.env.generics) |g| {
            const x = b.env.find(g.name) orelse continue;
            if (x.ty == null or x.ty.? != t) continue;
            for (g.bounds) |bd| {
                if (bd.kind != .path) continue;
                const hit = try s.look(&b.env, std.mem.trimStart(u8, bd.kind.path.name, "?")) orelse continue;
                if (hit.decl.item.kind != .trait) continue;
                for (hit.decl.item.kind.trait) |y| if (eql(u8, y.name, name)) {
                    const targs = try b.g.a.alloc(Ty, bd.kind.path.args.len);
                    for (bd.kind.path.args, targs) |p, *q| q.* = try s.ty(&b.env, p);
                    return .{ .trait_op = .{ .trait = hit.decl, .targs = targs, .op = y, .self = t } };
                };
            }
        }
        return null;
    }

    fn builtinNs(b: *Body, t: Ty) ?[]const u8 {
        return switch (b.s.types.get(t)) {
            .int => |i| switch (i) {
                inline else => |x| "std." ++ @tagName(x),
            },
            .float => |i| switch (i) {
                inline else => |x| "std." ++ @tagName(x),
            },
            .bool => "std.bool",
            .str => "std.text",
            .slice, .array => "std.slice",
            .buf => "std.buf",
            .simd => |x| std.fmt.allocPrint(b.g.a, "std.simd.{s}x{d}", .{ b.s.tyName(x.lane), x.width }) catch null,
            else => null,
        };
    }

    fn field(b: *Body, op0: Op, name: []const u8, at: u32) Fault!?Op {
        const s = b.s;
        const op = try b.deref(op0);
        switch (s.types.get(op.ty)) {
            .nominal => |n| {
                if (n.decl.item.kind != .struct_) return null;
                for ((try s.nominal(op.ty)).fields) |f| if (eql(u8, f.name, name)) {
                    const h = try b.home(op);
                    return .{ .ty = f.ty, .c = try b.fmt("{s}.f_{s}", .{ h.c, f.name }), .place = true, .konst = h.konst };
                };
                if (eql(u8, name, "len")) if (try b.asSlice(op)) |x| return .{ .ty = T.u64_, .c = try b.fmt("{s}.len", .{x.c}) };
            },
            .tuple => |xs| {
                const i = std.fmt.parseInt(usize, name, 10) catch return null;
                if (i >= xs.len) return null;
                const h = try b.home(op);
                return .{ .ty = xs[i], .c = try b.fmt("{s}.f_{d}", .{ h.c, i }), .place = true, .konst = h.konst };
            },
            .str, .slice, .buf => if (eql(u8, name, "len")) return .{ .ty = T.u64_, .c = try b.fmt("{s}.len", .{(try b.home(op)).c}), .place = true },
            .array => |x| if (eql(u8, name, "len")) return .{ .ty = T.u64_, .c = try b.fmt("((uint64_t){d})", .{x.len}) },
            else => {},
        }
        _ = at;
        return null;
    }

    fn valueOf(b: *Body, v: Val, e: ?*ast.Expr, want: ?Ty) Fault!Op {
        const s = b.s;
        const at = if (e) |x| x.lo else 0;
        switch (v) {
            .op => |op| return op,
            .variant => |x| {
                const fs = x.decl.item.kind.enum_[x.index].fields;
                const need = for (fs) |f| {
                    if (f.default == null) break true;
                } else false;
                if (need) return b.err(at, "variant {s} as a function", .{x.decl.item.kind.enum_[x.index].name});
                return b.callVariant(x.decl, x.ty, x.index, &.{}, want, at);
            },
            .func => |x| {
                // a function as a value: its type arguments come from what is wanted
                const g = x.decl.item.generics;
                const f = &x.decl.item.kind.func;
                const binds = try b.g.a.alloc(Bind, g.len);
                for (g, binds, 0..) |y, *z, i| z.* = .{ .name = y.name, .ty = if (i < x.targs.len) x.targs[i] else null };
                const env = s.declEnv(x.decl);
                if (want) |w| {
                    const k = s.types.get(s.types.strip(w));
                    if (k == .closure or k == .func) {
                        const sig = if (k == .closure) k.closure else k.func;
                        for (f.params, 0..) |p, i| if (i < sig.params.len) {
                            _ = try s.unify(&env, binds, p.ty, sig.params[i].ty);
                        };
                        if (f.ret) |r| _ = try s.unify(&env, binds, r, sig.ret);
                    }
                }
                var e2 = env;
                e2.binds = binds;
                const inst = try b.g.instance(.{ .item = x.decl.item, .env = e2, .title = x.decl.full });
                return b.instValue(inst);
            },
            .trait_op => |x| {
                var self = x.self;
                if (self == null) if (want) |w| {
                    const k = s.types.get(s.types.strip(w));
                    if ((k == .closure or k == .func)) {
                        const sig = if (k == .closure) k.closure else k.func;
                        for (x.op.kind.func.params, 0..) |p, i| if (p.ty.kind == .path and eql(u8, p.ty.kind.path.name, "Self")) {
                            self = sig.params[i].ty;
                        };
                    }
                };
                return b.instValue(try b.traitInst(x.trait, &.{}, x.op.name, self orelse return b.err(at, "whose {s}?", .{x.op.name}), &.{}, at));
            },
            .type => |x| return b.err(at, "{s} is not a value", .{x.decl.full}),
            .ty => |x| return b.err(at, "{s} is not a value", .{s.tyName(x)}),
            .service_op => |x| return b.err(at, "{s}.{s} as a value", .{ x.service.full, x.op.name }),
        }
    }
    fn instValue(b: *Body, x: *Inst) Fault!Op {
        const ps = try b.g.a.alloc(T.Param, x.params.len);
        for (x.params, ps) |p, *q| q.* = .{ .access = p.access, .ty = p.ty };
        return .{ .ty = try b.s.mk(.{ .func = .{ .params = ps, .ret = x.ret, .fails = false } }), .c = try b.fmt("((bl_fn){s})", .{x.cname}), .inst = x };
    }

    // ---- calls ----

    fn call(b: *Body, e: *ast.Expr, callee: *ast.Expr, targs0: []*ast.Type, args: []ast.Arg, labels: []ast.Field, want: ?Ty) Fault!Op {
        const s = b.s;
        if (callee.kind == .implicit) {
            const w = s.types.strip(want orelse return b.err(e.lo, ".{s}(..) with no type", .{callee.kind.implicit}));
            const i = try b.variantOf(w, callee.kind.implicit, e.lo);
            return b.callVariant(s.types.get(w).nominal.decl, w, i, args, want, e.lo);
        }
        const targs = try b.g.a.alloc(Ty, targs0.len);
        for (targs0, targs) |t, *q| q.* = try s.ty(&b.env, t);
        if (callee.kind == .path) {
            const p = callee.kind.path;
            if (eql(u8, p, "stage0_tag")) {
                const v = try b.home(try b.deref(try b.expr(args[0].value, null)));
                return .{ .ty = T.u32_, .c = try b.fmt("{s}.tag", .{v.c}), .place = true };
            }
            if (eql(u8, p, "stage0_mix")) {
                const x = try b.expr(args[0].value, T.u64_);
                const y = try b.expr(args[1].value, T.u64_);
                return b.tmp(T.u64_, try b.fmt("bl_mix({s}, {s})", .{ x.c, y.c }));
            }
            if (eql(u8, p, "self") and b.inst != null and try b.findLocal("self", null) == null)
                return b.emitCall(b.inst.?, try b.astArgs(args), labels, e.lo);
            // `Enum.Variant.method(..)`
            if (std.mem.lastIndexOfScalar(u8, p, '.')) |d| if (try s.look(&b.env, p)) |hit| if (hit.decl.item.kind == .enum_ and std.mem.endsWith(u8, p, hit.rest)) {
                if (std.mem.indexOfScalar(u8, hit.rest, '.')) |i| if (hit.rest.len - i == p.len - d) for (hit.decl.item.kind.enum_) |v| if (eql(u8, v.name, hit.rest[0..i])) {
                    const recv = try b.valueOf(try b.path(p[0..d], callee.lo, null), callee, null);
                    return b.method(recv, p[d + 1 ..], targs, args, labels, want, e.lo);
                };
            };
            // `a.b.c(..)` where the last part is a method of a value
            if (std.mem.lastIndexOfScalar(u8, p, '.')) |d| {
                const first = p[0..std.mem.indexOfScalar(u8, p, '.').?];
                const is_local = try b.findLocal(first, null) != null;
                const hit = if (is_local) null else try s.look(&b.env, p);
                const on_value = is_local or (hit != null and hit.?.decl.item.kind == .const_);
                if (on_value and !(hit != null and hit.?.rest.len == 0)) {
                    const recv = switch (try b.path(p[0..d], callee.lo, null)) {
                        .op => |op| op,
                        else => return b.err(e.lo, "method on something that is not a value", .{}),
                    };
                    return b.method(recv, p[d + 1 ..], targs, args, labels, want, e.lo);
                }
            }
        }
        if (callee.kind == .field) {
            const base: Val = if (callee.kind.field.base.kind == .path or callee.kind.field.base.kind == .applied or callee.kind.field.base.kind == .field) try b.head(callee.kind.field.base, null) else .{ .op = try b.expr(callee.kind.field.base, null) };
            if (base == .op) return b.method(base.op, callee.kind.field.name, targs, args, labels, want, e.lo);
            return b.callVal(try b.member(base, callee.kind.field.name, e.lo), targs, args, labels, want, e.lo);
        }
        return b.callVal(try b.head(callee, null), targs, args, labels, want, e.lo);
    }

    fn astArgs(b: *Body, args: []const ast.Arg) Fault![]Arg {
        const out = try b.g.a.alloc(Arg, args.len);
        for (args, out) |x, *q| q.* = .{ .access = x.access, .e = x.value };
        return out;
    }

    fn callVal(b: *Body, v: Val, targs: []const Ty, args: []const ast.Arg, labels: []ast.Field, want: ?Ty, at: u32) Fault!Op {
        const s = b.s;
        switch (v) {
            .func => |x| return b.callDecl(x.decl, if (targs.len > 0) targs else x.targs, try b.astArgs(args), labels, want, at),
            .variant => |x| return b.callVariant(x.decl, x.ty, x.index, args, want, at),
            .trait_op => |x| return b.callTrait(x.trait, x.targs, x.op, x.self, targs, try b.astArgs(args), labels, want, at),
            .service_op => |x| return b.callService(x.service, x.op, x.index, try b.astArgs(args), labels, at),
            .op => |op| return b.callValue(op, try b.astArgs(args), at),
            .type => |x| {
                if (x.decl.item.kind == .alias) {
                    const t = try s.nominalTy(x.decl, &.{}, b.env.from.file, at);
                    return b.coerce(try b.expr(args[0].value, t), t, at);
                }
                return b.err(at, "{s} cannot be called", .{x.decl.full});
            },
            .ty => |t| return b.err(at, "{s} cannot be called", .{s.tyName(t)}),
        }
    }

    fn callValue(b: *Body, op0: Op, args: []const Arg, at: u32) Fault!Op {
        const op = try b.deref(op0);
        const k = b.s.types.get(op.ty);
        const sig = switch (k) {
            .closure, .func => |x| x,
            else => return b.err(at, "{s} cannot be called", .{b.s.tyName(op.ty)}),
        };
        if (sig.params.len != args.len) return b.err(at, "{d} arguments for {d}", .{ args.len, sig.params.len });
        const cs = try b.g.a.alloc([]const u8, args.len);
        for (args, sig.params, cs, 0..) |x, p, *c, i| c.* = try b.passArg(x, p.access, p.ty, b.restSimple(args[i + 1 ..]), at);
        var text: Buf = .empty;
        const a = b.g.a;
        try text.print(a, "(({s}){s}{s})(", .{ try b.sigC(sig, k == .closure), op.c, if (k == .closure) ".fn" else "" });
        if (k == .closure) try text.print(a, "{s}.env", .{op.c});
        return b.finishCall(&text, k == .closure, cs, sig.ret, sig.fails, &.{}, true, at);
    }

    /// arguments are in: write the call and send a failure on its way
    fn finishCall(b: *Body, text: *Buf, some: bool, cs: []const []const u8, ret: Ty, fallible: bool, row: []const Ty, open: bool, at: u32) Fault!Op {
        const a = b.g.a;
        var first = !some;
        if (fallible) {
            const r = try b.declare(ret, "t");
            try text.print(a, "{s}&{s}", .{ if (first) "" else ", ", r });
            for (cs) |c| try text.print(a, ", {s}", .{c});
            const code = try b.fmt("e{d}", .{b.g.next()});
            try b.decls.print(a, "uint32_t {s};\n", .{code});
            try b.o("{s} = {s});\nif ({s}) {{\n", .{ code, text.items, code });
            try b.raise(code, row, open, at);
            try b.o("}}\n", .{});
            if (ret == T.never) {
                try b.o("__builtin_unreachable();\n", .{});
                return b.gone();
            }
            return .{ .ty = ret, .c = r, .fell = true };
        }
        for (cs) |c| {
            try text.print(a, "{s}{s}", .{ if (first) "" else ", ", c });
            first = false;
        }
        if (ret == T.unit or ret == T.never) {
            try b.o("{s});\n", .{text.items});
            if (ret == T.never) {
                try b.o("__builtin_unreachable();\n", .{});
                return b.gone();
            }
            return nothing;
        }
        return b.tmp(ret, try b.fmt("{s})", .{text.items}));
    }

    fn restSimple(b: *Body, rest: []const Arg) bool {
        _ = b;
        for (rest) |x| if (x.e) |e| if (!simple(e)) return false;
        return true;
    }

    fn passArg(b: *Body, x: Arg, access: ast.Access, t: Ty, rest_simple: bool, at: u32) Fault![]const u8 {
        const s = b.s;
        const pos = if (x.e) |e| e.lo else at;
        const op0 = x.op orelse if (x.e.?.kind == .closure)
            try b.closure(x.e.?.kind.closure, if (s.types.get(s.types.strip(t)) == .closure) s.types.get(s.types.strip(t)).closure else null, pos, null)
        else
            try b.expr(x.e.?, t);
        if (op0.ty == T.never) return (try b.coerceDead(t, access));
        switch (access) {
            .mut => {
                const op = if (s.types.get(op0.ty) == .view and s.types.get(t) != .view) try b.deref(op0) else op0;
                if (op.ty == t) return b.addr(op);
                return b.addr(try b.home(try b.coerce(op, t, pos)));
            },
            .view => {
                var op = try b.coerce(op0, t, pos);
                if (s.byPtr(t)) return b.addr(op);
                if (!rest_simple) op = try b.spill(op);
                return op.c;
            },
            .move => {
                var op = try b.coerce(op0, t, pos);
                if (!rest_simple) op = try b.spill(op);
                return op.c;
            },
        }
    }
    fn coerceDead(b: *Body, t: Ty, access: ast.Access) Fault![]const u8 {
        const v = try b.declare(t, "dead");
        return if (access == .mut or (access == .view and b.s.byPtr(t))) b.fmt("&{s}", .{v}) else v;
    }

    /// a type must flow into this expression before it means anything
    /// A call whose own type arguments show only in its result, such as `Ordinal.of(0)`.
    fn vague(b: *Body, e: *const ast.Expr) Fault!bool {
        switch (e.kind) {
            .propagate => |x| return b.vague(x),
            .move => |x| return b.vague(x),
            .path => |p| {
                // `Memo.Fresh`, a variant without fields of a generic enum
                const first = p[0 .. std.mem.indexOfScalar(u8, p, '.') orelse return false];
                if (try b.findLocal(first, null) != null) return false;
                const hit = try b.s.look(&b.env, p) orelse return false;
                return hit.decl.item.kind == .enum_ and hit.decl.item.generics.len > 0 and hit.rest.len > 0;
            },
            .call => |x| {
                if (x.targs.len > 0 or x.callee.kind != .path) return false;
                const p = x.callee.kind.path;
                const first = p[0 .. std.mem.indexOfScalar(u8, p, '.') orelse p.len];
                if (try b.findLocal(first, null) != null or b.env.find(first) != null) return false;
                const hit = try b.s.look(&b.env, p) orelse return false;
                switch (hit.decl.item.kind) {
                    .func => |f| {
                        if (hit.rest.len > 0) return false;
                        for (hit.decl.item.generics) |g| {
                            const seen = for (f.params) |q| {
                                if (mentions(q.ty, g.name)) break true;
                            } else for (f.fails) |n| {
                                if (eql(u8, n, g.name)) break true;
                            } else false;
                            if (!seen) return true;
                        }
                        return false;
                    },
                    .trait => |ops| {
                        for (ops) |op| if (eql(u8, op.name, hit.rest)) {
                            for (op.kind.func.params) |q| if (mentions(q.ty, "Self")) return false;
                            return true;
                        };
                        return false;
                    },
                    else => return false,
                }
            },
            else => return false,
        }
    }
    fn mentions(t: *const ast.Type, name: []const u8) bool {
        switch (t.kind) {
            .path => |p| {
                if (eql(u8, p.name, name)) return true;
                for (p.args) |x| if (mentions(x, name)) return true;
                return false;
            },
            .slice, .view, .buf, .dyn => |x| return mentions(x, name),
            .array => |x| return mentions(x.elem, name),
            .tuple => |xs| {
                for (xs) |x| if (mentions(x, name)) return true;
                return false;
            },
            .closure => |x| {
                for (x.params) |q| if (mentions(q.ty, name)) return true;
                return x.ret != null and mentions(x.ret.?, name);
            },
            .func => |x| {
                for (x.params) |q| if (mentions(q.ty, name)) return true;
                return x.ret != null and mentions(x.ret.?, name);
            },
            .simd => |x| return eql(u8, x.lane, name),
            .unit, .splice => return false,
        }
    }

    fn needsType(e: *const ast.Expr) bool {
        return switch (e.kind) {
            .closure, .implicit, .list, .format => e.kind != .format,
            .int => |x| x.suffix.len == 0,
            .float => |x| x.suffix.len == 0,
            .char => true,
            .call => |x| x.callee.kind == .implicit or (x.args.len == 0 and x.targs.len == 0 and x.callee.kind == .path and std.mem.endsWith(u8, x.callee.kind.path, ".new")) or (x.callee.kind == .path and x.targs.len == 0 and std.mem.endsWith(u8, x.callee.kind.path, ".with_capacity")),
            .construct => |x| x.head.kind == .implicit,
            .block => |x| x.tail != null and needsType(x.tail.?),
            .if_ => |x| needsType(x.then),
            .match => |x| x.arms.len > 0 and needsType(x.arms[0].body),
            .unary => |x| needsType(x.operand),
            .binary => |x| needsType(x.lhs) and needsType(x.rhs),
            .tuple => |xs| for (xs) |y| {
                if (needsType(y)) break true;
            } else false,
            .path => |p| std.mem.endsWith(u8, p, ".None"),
            .move => |x| needsType(x),
            else => false,
        };
    }

    fn argFor(params: []const ast.Param, i: usize, args: []Arg, labels: []ast.Field) ?Arg {
        if (i < args.len) return args[i];
        for (labels) |l| if (eql(u8, l.name, params[i].name)) {
            var v = l.value;
            var acc: ast.Access = .view;
            if (v.kind == .move) {
                acc = .move;
                v = v.kind.move;
            }
            return .{ .access = acc, .e = v };
        };
        return null;
    }

    /// Find the type arguments of a call. Arguments that carry their own type go first, then the wanted
    /// result, then literals and closures. Anything evaluated on the way is kept in `args`.
    fn infer(b: *Body, env: *const Env, binds: []Bind, params: []const ast.Param, ret: ?*const ast.Type, args: []Arg, want: ?Ty, at: u32) Fault!void {
        const s = b.s;
        const open = struct {
            fn f(bs: []const Bind) bool {
                for (bs) |x| if (x.ty == null) return true;
                return false;
            }
        }.f;
        if (!open(binds)) return;
        var e2 = env.*;
        e2.binds = binds;
        for (params, args, 0..) |p, *x, i| {
            if (x.op == null) {
                if (needsType(x.e.?) or try b.vague(x.e.?)) continue;
                const known = b.tryTy(&e2, p.ty);
                x.op = try b.expr(x.e.?, known);
                if (x.op.?.place and !b.restSimple(args[i + 1 ..]) and !s.byPtr(x.op.?.ty) and x.access != .mut and p.access != .mut) x.op = try b.spill(x.op.?);
            }
            if (!try s.unify(env, binds, p.ty, x.op.?.ty)) if (x.op.?.ty != T.never) return b.err(at, "argument {d}: {s} does not fit", .{ i + 1, s.tyName(x.op.?.ty) });
        }
        if (open(binds)) if (want) |w| if (ret) |r| {
            const keep = try b.g.a.dupe(Bind, binds);
            if (!try s.unify(env, binds, r, w)) {
                @memcpy(binds, keep);
                // under `?` or `??` the wanted value may be inside an Option
                if (!try s.unify(env, binds, r, try s.optionOf(w))) @memcpy(binds, keep);
            }
        };
        if (!open(binds)) return;
        for (0..2) |round| for (params, args) |p, *x| {
            if (x.op != null) continue;
            const e = x.e.?;
            if ((e.kind == .closure) != (round == 1)) continue;
            if (!open(binds)) return;
            if (e.kind == .closure and p.ty.kind == .closure) {
                const c = p.ty.kind.closure;
                // parameter types must be known by now; the result may come from the body
                const ps = try b.g.a.alloc(T.Param, c.params.len);
                for (c.params, ps, 0..) |q, *z, i| {
                    const ann = if (i < e.kind.closure.params.len) e.kind.closure.params[i].ty else null;
                    const t = b.tryTy(&e2, q.ty) orelse if (ann) |y| blk: {
                        const yt = try s.ty(&b.env, y);
                        _ = try s.unify(env, binds, q.ty, yt);
                        break :blk yt;
                    } else return b.err(e.lo, "cannot tell a closure's parameter type", .{});
                    z.* = .{ .access = q.access, .ty = t };
                }
                const rt: ?Ty = if (c.ret) |r| b.tryTy(&e2, r) else T.unit;
                const op = try b.closure(e.kind.closure, .{ .params = ps, .ret = rt orelse T.never, .fails = c.fails }, e.lo, if (rt == null) true else null);
                x.op = op;
                if (c.ret) |r| _ = try s.unify(env, binds, r, s.types.get(op.ty).closure.ret);
                continue;
            }
            const op = try b.expr(e, b.tryTy(&e2, p.ty));
            x.op = op;
            const t = if (op.ty == T.lit_int) T.u64_ else if (op.ty == T.lit_float) T.f64_ else op.ty;
            if (!try s.unify(env, binds, p.ty, t)) return b.err(e.lo, "{s} does not fit", .{s.tyName(op.ty)});
        };
    }

    fn tryTy(b: *Body, env: *const Env, t: *const ast.Type) ?Ty {
        const keep = .{ b.s.err_file, b.s.err_at, b.s.err_msg };
        return b.s.ty(env, t) catch {
            b.s.err_file, b.s.err_at, b.s.err_msg = keep;
            return null;
        };
    }

    fn order(b: *Body, params: []const ast.Param, args: []const Arg, labels: []ast.Field, at: u32) Fault![]Arg {
        if (args.len > params.len) return b.err(at, "{d} arguments for {d} parameters", .{ args.len, params.len });
        const given = args.len + labels.len;
        const out = try b.g.a.alloc(Arg, @min(params.len, @max(given, 0)));
        var n: usize = 0;
        for (params, 0..) |_, i| {
            const x = argFor(params, i, @constCast(args), labels) orelse break;
            out[n] = x;
            n += 1;
        }
        if (n < given) {
            // a default sits between given arguments: keep positions, fill the hole later
            const full = try b.g.a.alloc(Arg, params.len);
            for (params, full, 0..) |_, *q, i| q.* = argFor(params, i, @constCast(args), labels) orelse .{};
            return full;
        }
        return out[0..n];
    }

    pub fn callDecl(b: *Body, d: *Decl, targs: []const Ty, args0: []const Arg, labels: []ast.Field, want: ?Ty, at: u32) Fault!Op {
        const s = b.s;
        if (d.item.kind != .func) return b.err(at, "{s} is not a function", .{d.full});
        const f = &d.item.kind.func;
        const args = try b.order(f.params, args0, labels, at);
        const g = d.item.generics;
        const binds = try b.g.a.alloc(Bind, g.len);
        for (g, binds, 0..) |x, *y, i| y.* = .{ .name = x.name, .ty = if (i < targs.len) targs[i] else null };
        var env = s.declEnv(d);
        try b.inferHoles(&env, binds, f, args, want, at);
        for (binds) |*x| if (x.ty == null) return b.err(at, "cannot tell {s} in {s}", .{ x.name, d.full });
        env.binds = binds;
        const x = try b.g.instance(.{ .item = d.item, .env = env, .title = d.full });
        return b.emitCall(x, args, &.{}, at);
    }

    fn inferHoles(b: *Body, env: *const Env, binds: []Bind, f: *ast.Fn, args: []Arg, want: ?Ty, at: u32) Fault!void {
        var n = args.len;
        for (args, 0..) |x, i| if (x.e == null and x.op == null) {
            n = i;
            break;
        };
        try b.infer(env, binds, f.params[0..n], f.ret, args[0..n], want, at);
        for (binds) |*x| if (x.ty) |t| {
            if (t == T.lit_int) x.ty = T.u64_;
            if (t == T.lit_float) x.ty = T.f64_;
        };
        // `fails E` names a parameter only the closure decides
        for (binds) |*x| if (x.ty == null) for (f.fails) |name| if (eql(u8, name, x.name)) {
            x.ty = try b.s.mk(.{ .row = &.{} });
        };
    }

    fn callTrait(b: *Body, trait: *Decl, trait_targs: []const Ty, op: *ast.Item, self1: ?Ty, targs1: []const Ty, args0: []const Arg, labels: []ast.Field, want: ?Ty, at: u32) Fault!Op {
        const s = b.s;
        // `Pack.unpack<T>(..)`: the first type argument is Self
        const named = self1 == null and targs1.len == op.generics.len + 1;
        const self0 = if (named) targs1[0] else self1;
        const targs = if (named) targs1[1..] else targs1;
        const f = &op.kind.func;
        const args = try b.order(f.params, args0, labels, at);
        const tg = trait.item.generics;
        const binds = try b.g.a.alloc(Bind, 1 + tg.len + op.generics.len);
        binds[0] = .{ .name = "Self", .ty = self0 };
        for (tg, 0..) |x, i| binds[1 + i] = .{ .name = x.name, .ty = if (i < trait_targs.len) trait_targs[i] else null };
        for (op.generics, 0..) |x, i| binds[1 + tg.len + i] = .{ .name = x.name, .ty = if (i < targs.len) targs[i] else null };
        var env = s.declEnv(trait);
        env.generics = &.{};
        // evaluate receivers first so an impl can say what the trait's own parameters are
        if (binds[0].ty == null) for (f.params, args) |p, *x| if (p.ty.kind == .path and eql(u8, p.ty.kind.path.name, "Self") and x.op == null and !needsType(x.e.?) and !try b.vague(x.e.?)) {
            x.op = try b.expr(x.e.?, null);
            const t = x.op.?.ty;
            if (t != T.never) binds[0].ty = if (s.types.get(t) == .view and try s.findImpl(trait, t, &.{}) == null) s.types.strip(t) else if (s.types.isLit(t)) null else t;
            break;
        };
        if (tg.len > 0) if (binds[0].ty) |st| if (try s.findImpl(trait, st, &.{})) |hit| {
            const written = hit.impl.item.kind.impl.trait.kind.path.args;
            const only = b.oneImpl(trait, st);
            const ie: Env = .{ .from = .{ .ns = hit.impl.ns, .bind_ns = hit.impl.ns, .file = hit.impl.item.file }, .self = st, .binds = hit.binds };
            if (only) for (written, 0..) |w, i| if (i < tg.len and binds[1 + i].ty == null) {
                binds[1 + i].ty = b.tryTy(&ie, w);
            };
        };
        try b.infer(&env, binds, f.params[0..args.len], f.ret, args, want, at);
        const self = binds[0].ty orelse return b.err(at, "cannot tell whose {s}.{s}", .{ trait.full, op.name });
        const real = if (self == T.lit_int) T.u64_ else if (self == T.lit_float) T.f64_ else self;
        const x = try b.traitInst(trait, binds[1 .. 1 + tg.len], op.name, real, binds[1 + tg.len ..], at);
        return b.emitCall(x, args, &.{}, at);
    }
    fn oneImpl(b: *Body, trait: *Decl, t: Ty) bool {
        const l = b.s.impls.get(trait) orelse return true;
        var n: usize = 0;
        for (l.items) |im| {
            const binds = b.g.a.alloc(Bind, im.item.generics.len) catch return false;
            for (im.item.generics, binds) |g, *q| q.* = .{ .name = g.name, .ty = null };
            const env: Env = .{ .from = .{ .ns = im.ns, .bind_ns = im.ns, .file = im.item.file } };
            if (b.s.unify(&env, binds, im.item.kind.impl.target, t) catch false) n += 1;
        }
        return n <= 1;
    }

    /// Call an instance: evaluate what is left, fill defaults, hand over evidence.
    fn emitCall(b: *Body, x: *Inst, args: []const Arg, labels: []ast.Field, at: u32) Fault!Op {
        _ = labels;
        const s = b.s;
        const cs = try b.g.a.alloc([]const u8, x.params.len + x.needs.len);
        var row: std.ArrayList(Ty) = .empty;
        try row.appendSlice(b.g.a, x.row);
        var open = false;
        const m = x.needs.len;
        for (x.params, 0..) |p, i| {
            if (i < args.len and (args[i].e != null or args[i].op != null)) {
                const r0 = b.last_row;
                b.last_row = null;
                if (args[i].op) |op| b.last_row = b.closure_rows.get(op.c);
                cs[m + i] = try b.passArg(args[i], p.access, p.ty, b.restSimple(args[@min(i + 1, args.len)..]), at);
                if (s.types.get(p.ty) == .closure and x.f.forwards) {
                    if (b.last_row) |lr| {
                        for (lr.row) |t| try Gen.addRow(b.g.a, &row, s, t);
                        open = open or lr.open;
                    } else open = true;
                }
                b.last_row = r0;
            } else {
                const d = x.f.params[i].default orelse return b.err(at, "{s} needs {s}", .{ x.title, p.name });
                const op = try b.inEnv(x.env, d, p.ty);
                cs[m + i] = try b.passArg(.{ .op = op }, p.access, p.ty, true, at);
            }
        }
        for (x.needs, 0..) |sv, i| cs[i] = try b.evidence(sv, at);
        var text: Buf = .empty;
        try text.print(b.g.a, "{s}(", .{x.cname});
        return b.finishCall(&text, false, cs, x.ret, x.fallible, row.items, open, at);
    }

    const RowInfo = struct { row: []const Ty, open: bool };

    fn dotcall(b: *Body, e: *ast.Expr, recv: *ast.Expr, name: []const u8, targs0: []*ast.Type, args: []ast.Arg, labels: []ast.Field, want: ?Ty) Fault!Op {
        const targs = try b.g.a.alloc(Ty, targs0.len);
        for (targs0, targs) |t, *q| q.* = try b.s.ty(&b.env, t);
        if (recv.kind == .path or recv.kind == .applied or recv.kind == .field) {
            const v = try b.head(recv, null);
            if (v == .op) return b.method(v.op, name, targs, args, labels, want, e.lo);
            if (v != .variant) return b.callVal(try b.member(v, name, e.lo), targs, args, labels, want, e.lo);
            return b.method(try b.valueOf(v, recv, null), name, targs, args, labels, want, e.lo);
        }
        const r = try b.expr(recv, null);
        if (r.ty == T.never) return r;
        return b.method(try b.settle(r, null, e.lo), name, targs, args, labels, want, e.lo);
    }

    /// `recv.name(args)` on a value
    fn method(b: *Body, recv0: Op, name: []const u8, targs: []const Ty, args: []const ast.Arg, labels: []ast.Field, want: ?Ty, at: u32) Fault!Op {
        const s = b.s;
        const recv = recv0;
        const t = s.types.strip(recv.ty);
        const k = s.types.get(t);
        const all = try b.g.a.alloc(Arg, args.len + 1);
        all[0] = .{ .op = recv };
        for (args, all[1..]) |x, *q| q.* = .{ .access = x.access, .e = x.value };
        if (eql(u8, name, "clone") and args.len == 0) {
            if (s.types.get(recv.ty) == .view and want != null and s.types.get(want.?) == .view) return recv;
            const h = try b.home(try b.deref(recv));
            if (try s.isPlain(t)) return b.tmp(t, h.c);
            return b.tmp(t, try b.cloned(h));
        }
        if (eql(u8, name, "to_owned") and args.len == 0) {
            const d = try b.deref(recv);
            if (k == .slice or k == .array) {
                const x = try b.home((try b.asSlice(d)).?);
                const el = s.types.get(x.ty).slice;
                const vt = try s.vecOf(el);
                const bt = try s.mk(.{ .buf = el });
                const r = try b.declare(vt, "t");
                try b.o("{{ {s} from = {{ {s}.ptr, {s}.len, {s}.len }}; {s}.f_items = {s}(&from); }}\n", .{ try b.g.ct(bt), x.c, x.c, x.c, r, try b.g.cloneFn(bt) });
                return .{ .ty = vt, .c = r };
            }
            return b.tmp(t, try b.cloned(try b.home(d)));
        }
        if (try b.boundOp(t, name)) |v| return b.callTrait(v.trait_op.trait, v.trait_op.targs, v.trait_op.op, t, targs, all, labels, want, at);
        if (k == .nominal) {
            if (s.names.get(b.env.from.file, try b.fmt("{s}.{s}", .{ k.nominal.decl.full, name }))) |d| if (d.item.kind == .func) return b.callDecl(d, targs, all, labels, want, at);
        }
        // a field that holds a function
        if (try b.field(recv, name, at)) |f| {
            const fk = s.types.get(s.types.strip(f.ty));
            if (fk == .closure or fk == .func) return b.callValue(f, all[1..], at);
        }
        if (eql(u8, name, "len") and args.len == 0) if (try b.field(recv, "len", at)) |f| return .{ .ty = f.ty, .c = f.c, .place = f.place };
        var spaces: [3]?[]const u8 = .{ null, null, null };
        if (s.elemOf(t)) |el| {
            if (t == T.str) {
                spaces = .{ "std.text", "std.bytes", "std.slice" };
            } else if (k == .buf) {
                spaces = .{ "std.buf", if (el == T.u8_) "std.bytes" else null, "std.slice" };
            } else spaces = .{ if (el == T.u8_) "std.bytes" else null, "std.slice", null };
        } else spaces[0] = b.builtinNs(t);
        for (spaces) |ns| if (ns) |x| if (s.names.get(b.env.from.file, try b.fmt("{s}.{s}", .{ x, name }))) |d| if (d.item.kind == .func) {
            if (d.item.kind.func.params.len > 0) return b.callDecl(d, targs, all, labels, want, at);
        };
        if (s.trait_ops.get(name)) |ts| {
            for (ts.items) |tr| if (try s.findImpl(tr, t, &.{}) != null) {
                for (tr.item.kind.trait) |y| if (eql(u8, y.name, name)) return b.callTrait(tr, &.{}, y, t, targs, all, labels, want, at);
            };
        }
        return b.err(at, "{s} has no method {s}", .{ s.tyName(t), name });
    }

    // ---- closures ----

    /// `infer_ret`: the result type comes from the body
    fn closure(b: *Body, x: *ast.Closure, sig: ?T.Sig, at: u32, infer_ret: ?bool) Fault!Op {
        const s = b.s;
        const g = b.g;
        var c: Body = .{ .g = g, .s = s, .env = b.env, .title = b.title, .ret = null, .fallible = if (sig) |y| y.fails else false, .inst = b.inst, .parent = b, .wrap = b.wrap };
        const ps = try g.a.alloc(T.Param, x.params.len);
        if (sig) |y| if (y.params.len != x.params.len) return b.err(at, "closure with {d} parameters for {d}", .{ x.params.len, y.params.len });
        for (x.params, ps, 0..) |p, *q, i| {
            const t = if (p.ty) |y| try s.ty(&b.env, y) else if (sig) |y| y.params[i].ty else return b.err(at, "cannot tell a closure's parameter type", .{});
            q.* = .{ .access = if (sig) |y| y.params[i].access else p.access, .ty = if (sig) |y| y.params[i].ty else t };
            const by = q.access == .mut or (q.access == .view and s.byPtr(q.ty));
            if (!eql(u8, p.name, "_")) try c.addLocal(p.name, q.ty, if (by) try b.fmt("(*p{d})", .{i}) else try b.fmt("p{d}", .{i}));
        }
        const known: ?Ty = if (x.ret) |r| try s.ty(&b.env, r) else if (infer_ret == null and sig != null) sig.?.ret else null;
        c.ret = known;
        var res: Res = .{ .ty = known, .v = "rv" };
        c.ret_res = &res;
        try c.pushScope();
        const v = try c.expr(x.body, known);
        try c.store(&res, v, x.body.lo);
        try c.popScope(v.ty != T.never);
        const lit_ = res.ty != null and s.types.isLit(res.ty.?);
        const ret: Ty = if (res.ty) |t| (if (lit_) (if (t == T.lit_int) T.u64_ else T.f64_) else t) else if (known) |t| t else T.never;
        const full: T.Sig = .{ .params = ps, .ret = ret, .fails = c.fallible };
        const name = try b.fmt("fn_{d}", .{g.next()});
        var h: Buf = .empty;
        const rc = try g.ct(ret);
        try h.print(g.a, "BL_FN {s} {s}(void **env", .{ if (c.fallible) "uint32_t" else rc, name });
        if (c.fallible) try h.print(g.a, ", {s} *ret", .{rc});
        for (ps, 0..) |p, i| try h.print(g.a, ", {s} p{d}", .{ try g.paramC(.{ .name = "", .access = p.access, .ty = p.ty }), i });
        try h.appendSlice(g.a, ")");
        try g.protos.print(g.a, "{s};\n", .{h.items});
        try g.into(b.title).print(g.a, "/* closure in {s} */\n{s} {{\n{s} rv;\n{s}{s}Lret:;\n{s}}}\n", .{ b.title, h.items, rc, c.decls.items, c.out.items, if (c.fallible) "*ret = rv; return 0;\n" else "return rv;\n" });
        var env_: []const u8 = "0";
        if (c.captures.items.len > 0) {
            // the word before a closure's environment holds its size, which Blood's task pool reads
            const n = c.captures.items.len;
            env_ = try b.fmt("(env{d} + 1)", .{g.next()});
            const v_ = env_[1 .. env_.len - 5];
            try b.decls.print(g.a, "void *{s}[{d}];\n", .{ v_, n + 1 });
            try b.o("{s}[0] = (void *){d};\n", .{ v_, n * 8 });
            for (c.captures.items, 1..) |cap, i| try b.o("{s}[{d}] = (void *)&{s};\n", .{ v_, i, cap.outer });
        }
        const t = try s.mk(.{ .closure = full });
        const r = try b.tmp(t, try b.fmt("(bl_clo){{ (bl_fn){s}, {s} }}", .{ name, env_ }));
        const info: RowInfo = .{ .row = c.row.items, .open = c.open_row };
        try b.closure_rows.put(g.a, r.c, info);
        b.last_row = info;
        return r;
    }

    // ---- services ----

    fn callService(b: *Body, sv: *Decl, op: *ast.Item, index: usize, args0: []const Arg, labels: []ast.Field, at: u32) Fault!Op {
        const s = b.s;
        const f = &op.kind.func;
        var env = s.declEnv(sv);
        env.binds = &.{};
        const args = try b.order(f.params, args0, labels, at);
        if (sv.item.kind.service.foreign or f.intrinsic != null) {
            if (op.generics.len > 0) {
                const binds = try b.g.a.alloc(Bind, op.generics.len);
                for (op.generics, binds) |g, *q| q.* = .{ .name = g.name, .ty = null };
                try b.infer(&env, binds, f.params[0..args.len], f.ret, args, null, at);
                env.binds = binds;
            }
            const x = try b.g.instance(.{ .item = op, .env = env, .title = try b.fmt("{s}.{s}", .{ sv.full, op.name }) });
            return b.emitCall(x, args, &.{}, at);
        }
        const ps = try b.g.paramInfos(&env, f.params);
        const ret = if (f.ret) |r| try s.ty(&env, r) else T.unit;
        const row = try b.g.rowOf(&env, f.fails, op.lo);
        const cs = try b.g.a.alloc([]const u8, ps.len);
        for (ps, cs, 0..) |p, *c, i| {
            if (i < args.len and (args[i].e != null or args[i].op != null)) {
                c.* = try b.passArg(args[i], p.access, p.ty, b.restSimple(args[@min(i + 1, args.len)..]), at);
            } else {
                const d = f.params[i].default orelse return b.err(at, "{s}.{s} needs {s}", .{ sv.full, op.name, p.name });
                c.* = try b.passArg(.{ .op = try b.inEnv(env, d, p.ty) }, p.access, p.ty, true, at);
            }
        }
        const ev = try b.evidence(sv, at);
        const fallible = f.fails.len > 0 or f.forwards;
        var text: Buf = .empty;
        const a = b.g.a;
        try text.print(a, "(({s} (*)(void *", .{if (fallible) "uint32_t" else try b.g.ct(ret)});
        if (fallible) try text.print(a, ", {s} *", .{try b.g.ct(ret)});
        for (ps) |p| try text.print(a, ", {s}", .{try b.g.paramC(p)});
        try text.print(a, ")){s}.vt[{d}])({s}.st", .{ ev, index, ev });
        return b.finishCall(&text, true, cs, ret, fallible, row, f.forwards, at);
    }

    fn layerOf(b: *Body, d: *Decl, at: u32) Fault!*Layer {
        if (b.g.layers.get(d)) |l| return l;
        const x = d.item.kind.layer;
        const env = b.s.declEnv(d);
        if (x.services.len != 1 or x.services[0].kind != .path) return b.err(at, "layer {s} serves several services", .{d.full});
        const hit = try b.s.look(&env, x.services[0].kind.path.name) orelse return b.err(at, "unknown service", .{});
        const l = try b.g.a.create(Layer);
        l.* = .{ .decl = d, .service = hit.decl, .env = env, .cname = try b.fmt("L_{s}_{d}", .{ try b.g.sane(d.full), b.g.next() }), .needs = try b.g.needsOf(&env, x.needs, d.item.lo), .params = try b.g.paramInfos(&env, x.params) };
        try b.g.layers.put(b.g.a, d, l);
        return l;
    }

    fn vtable(b: *Body, l: *Layer) Fault![]const u8 {
        if (l.vt) |v| return v;
        const g = b.g;
        const name = try b.fmt("vt_{s}", .{l.cname});
        l.vt = name;
        try g.protos.print(g.a, "BL_EXT bl_fn {s}[];\n", .{name});
        var out: Buf = .empty;
        const ops = l.service.item.kind.service.members;
        try out.print(g.a, "BL_FN bl_fn {s}[] = {{", .{name});
        for (ops) |op| {
            if (op.kind != .func) {
                try out.appendSlice(g.a, "0, ");
                continue;
            }
            const own = for (l.decl.item.kind.layer.members) |m| {
                if (m.kind == .func and eql(u8, m.name, op.name)) break m;
            } else null;
            const x = if (own) |m|
                try g.instance(.{ .item = m, .env = l.env, .title = try b.fmt("{s}.{s}", .{ l.decl.full, m.name }), .layer = l, .service = l.service })
            else if (op.kind.func.body != null and !l.decl.item.kind.layer.forward)
                try g.instance(.{ .item = op, .env = b.s.declEnv(l.service), .title = try b.fmt("{s}.{s} (default)", .{ l.decl.full, op.name }), .layer = l, .service = l.service })
            else if (l.decl.item.kind.layer.forward)
                try b.forwardOp(l, op)
            else
                return b.err(l.decl.item.lo, "layer {s} lacks {s}", .{ l.decl.full, op.name });
            // a layer may fail less than its service says: the caller still expects a code
            const wants = op.kind.func.fails.len > 0 or op.kind.func.forwards;
            if (wants and !x.fallible) {
                const w = try b.fmt("{s}_ok", .{x.cname});
                var ps: Buf = .empty;
                var as: Buf = .empty;
                for (x.params, 0..) |p, i| {
                    try ps.print(g.a, ", {s} p{d}", .{ try g.paramC(p), i });
                    try as.print(g.a, ", p{d}", .{i});
                }
                try g.protos.print(g.a, "BL_FN uint32_t {s}(void *st, {s} *ret{s});\n", .{ w, try g.ct(x.ret), ps.items });
                try g.code.print(g.a, "BL_FN uint32_t {s}(void *st, {s} *ret{s}) {{ *ret = {s}(st{s}); return 0; }}\n", .{ w, try g.ct(x.ret), ps.items, x.cname, as.items });
                try out.print(g.a, "(bl_fn){s}, ", .{w});
            } else try out.print(g.a, "(bl_fn){s}, ", .{x.cname});
        }
        try out.appendSlice(g.a, "0};\n");
        try g.code.appendSlice(g.a, out.items);
        // the state's shape
        try g.layer_defs.append(g.a, l);
        return name;
    }

    /// `..` in a layer: hand the op to the layer outside
    fn forwardOp(b: *Body, l: *Layer, op: *ast.Item) Fault!*Inst {
        const a = b.g.a;
        const it = try a.create(ast.Item);
        it.* = op.*;
        const args = try a.alloc(ast.Arg, op.kind.func.params.len);
        for (op.kind.func.params, args) |p, *q| {
            const v = try a.create(ast.Expr);
            v.* = .{ .lo = op.lo, .hi = op.lo, .kind = .{ .path = p.name } };
            q.* = .{ .access = p.access, .value = v };
        }
        const callee = try a.create(ast.Expr);
        callee.* = .{ .lo = op.lo, .hi = op.lo, .kind = .{ .path = try b.fmt("{s}.{s}", .{ l.service.full, op.name }) } };
        const c = try a.create(ast.Expr);
        c.* = .{ .lo = op.lo, .hi = op.lo, .kind = .{ .call = .{ .callee = callee, .targs = &.{}, .args = args, .labels = &.{} } } };
        it.kind.func.body = c;
        return b.g.instance(.{ .item = it, .env = b.s.declEnv(l.service), .title = try b.fmt("{s}.{s} (forwarded)", .{ l.decl.full, op.name }), .layer = l, .service = l.service });
    }

    /// make the layer's state in this frame; answers its evidence
    fn buildLayer(b: *Body, d: *Decl, args: []const ast.Arg, at: u32) Fault![]const u8 {
        const l = try b.layerOf(d, at);
        const x = d.item.kind.layer;
        const st = try b.fmt("st{d}", .{b.g.next()});
        try b.decls.print(b.g.a, "struct {s} {s};\n", .{ l.cname, st });
        for (l.needs, 0..) |sv, i| try b.o("{s}.ev{d} = {s};\n", .{ st, i, try b.evidence(sv, at) });
        var mine: std.ArrayList(Local) = .empty;
        for (l.params, 0..) |p, i| {
            const v = if (i < args.len) try b.coerce(try b.expr(args[i].value, p.ty), p.ty, at) else blk: {
                const dv = x.params[i].default orelse return b.err(at, "layer {s} needs {s}", .{ d.full, p.name });
                break :blk try b.inEnv(l.env, dv, p.ty);
            };
            try b.o("{s}.f_{s} = {s};\n", .{ st, p.name, v.c });
            try mine.append(b.g.a, .{ .name = p.name, .ty = p.ty, .c = try b.fmt("{s}.f_{s}", .{ st, p.name }) });
        }
        // lets and cleanups run here, seeing only the layer's own names
        const outer = b.locals;
        const parent = b.parent;
        const env = b.env;
        var n: usize = 0;
        for (x.members) |m| switch (m.kind) {
            .layer_let => |y| {
                var ls: std.ArrayList(Local) = .empty;
                for (outer.items) |q| if (q.service != null) try ls.append(b.g.a, q);
                try ls.appendSlice(b.g.a, mine.items);
                b.locals = ls;
                b.env = l.env;
                b.parent = null;
                defer {
                    b.locals = outer;
                    b.env = env;
                    b.parent = parent;
                }
                const t = try b.s.ty(&l.env, y.ty);
                const v = try b.coerce(try b.expr(y.value, t), t, m.lo);
                try b.o("{s}.f_{s} = {s};\n", .{ st, m.name, v.c });
                if (l.lets.items.len <= n) try l.lets.append(b.g.a, .{ .name = m.name, .access = .move, .ty = t });
                n += 1;
                try mine.append(b.g.a, .{ .name = m.name, .ty = t, .c = try b.fmt("{s}.f_{s}", .{ st, m.name }) });
            },
            .cleanup => |y| try b.scopes.items[b.scopes.items.len - 1].defers.append(b.g.a, .{ .action = y.action, .on_fail = y.on_fail, .locals = b.locals.items.len, .env = l.env, .extra = try b.g.a.dupe(Local, mine.items) }),
            else => {},
        };
        const ev = try b.fmt("ev_{d}", .{b.g.next()});
        try b.decls.print(b.g.a, "bl_ev {s};\n", .{ev});
        try b.o("{s}.st = &{s}; {s}.vt = {s};\n", .{ ev, st, ev, try b.vtable(l) });
        return ev;
    }

    const Wanted = struct { decl: *Decl, args: []const ast.Arg, done: bool = false };

    fn provide(b: *Body, items: []const ast.Arg, body: *ast.Expr, want: ?Ty, at: u32) Fault!Op {
        const mark = b.locals.items.len;
        try b.pushScope();
        var list_: std.ArrayList(Wanted) = .empty;
        for (items) |x| try b.wanted(x.value, &b.env, &list_);
        // bases before the layers that ask for them
        var left = list_.items.len;
        while (left > 0) {
            var moved = false;
            for (list_.items) |*w| {
                if (w.done) continue;
                const l = try b.layerOf(w.decl, at);
                const blocked = for (list_.items) |v| {
                    if (v.done or v.decl == w.decl) continue;
                    const vl = try b.layerOf(v.decl, at);
                    if (vl.service == l.service) {
                        // a wrapper waits for the base it wraps
                        if (std.mem.indexOfScalar(*Decl, l.needs, l.service) != null and std.mem.indexOfScalar(*Decl, vl.needs, vl.service) == null) break true;
                    } else if (std.mem.indexOfScalar(*Decl, l.needs, vl.service) != null) break true;
                } else false;
                if (blocked) continue;
                const ev = try b.buildLayer(w.decl, w.args, at);
                try b.locals.append(b.g.a, .{ .name = "", .ty = 0, .c = ev, .service = l.service });
                w.done = true;
                moved = true;
                left -= 1;
                break;
            }
            if (!moved) return b.err(at, "these layers need each other", .{});
        }
        var r = try b.expr(body, want);
        if (r.ty != T.never and b.hasDefers(b.scopes.items.len - 1)) r = try b.spill(r);
        try b.popScope(r.ty != T.never);
        b.locals.shrinkRetainingCapacity(mark);
        return r;
    }

    fn wanted(b: *Body, e: *ast.Expr, env: *const Env, out: *std.ArrayList(Wanted)) Fault!void {
        switch (e.kind) {
            .assign => |x| return b.wanted(x.value, env, out),
            .call => |x| {
                if (x.callee.kind != .path) return b.err(e.lo, "layer", .{});
                const hit = try b.s.look(env, x.callee.kind.path) orelse return b.err(e.lo, "unknown layer {s}", .{x.callee.kind.path});
                return out.append(b.g.a, .{ .decl = hit.decl, .args = x.args });
            },
            .path => |p| {
                const hit = try b.s.look(env, p) orelse {
                    if (Gen.elsewhere(p)) return;
                    return b.err(e.lo, "unknown layer {s}", .{p});
                };
                switch (hit.decl.item.kind) {
                    .layer => |l| {
                        const le = b.s.declEnv(hit.decl);
                        for (l.services) |t| if (try b.s.look(&le, t.kind.path.name)) |sh| if (sh.decl.item.kind == .service and (sh.decl.item.kind.service.foreign or !Gen.hasOps(sh.decl))) return;
                        try out.append(b.g.a, .{ .decl = hit.decl, .args = &.{} });
                    },
                    .bundle => |ts| {
                        const be = b.s.declEnv(hit.decl);
                        for (ts) |t| {
                            var pe: ast.Expr = .{ .lo = e.lo, .hi = e.hi, .kind = .{ .path = t.kind.path.name } };
                            try b.wanted(&pe, &be, out);
                        }
                    },
                    .service => |sv| {
                        if (sv.foreign or !Gen.hasOps(hit.decl)) return;
                        return b.err(e.lo, "service {s} provided without a layer", .{hit.decl.full});
                    },
                    else => return b.err(e.lo, "{s} is not a layer", .{p}),
                }
            },
            else => return b.err(e.lo, "layer", .{}),
        }
    }

    // ---- C functions of the platform ----

    /// A Blood function C may call: `@c_fn("name")`. Its parameters are plain numbers.
    fn exported(b: *Body, d: *Decl, sym: []const u8) Fault![]const u8 {
        const g = b.g;
        const got = try g.exports.getOrPut(g.a, sym);
        if (got.found_existing) return got.value_ptr.*;
        const w = try b.fmt("c_{s}", .{sym});
        got.value_ptr.* = w;
        const x = try g.instance(.{ .item = d.item, .env = b.s.declEnv(d), .title = d.full });
        if (x.needs.len > 0 or x.fallible) return b.err(d.item.lo, "{s} cannot be called from C", .{d.full});
        const none = x.ret == T.unit or x.ret == T.never;
        var ps: Buf = .empty;
        var as: Buf = .empty;
        for (x.params, 0..) |p, i| {
            try ps.print(g.a, "{s}{s} p{d}", .{ if (i > 0) ", " else "", try g.paramC(p), i });
            try as.print(g.a, "{s}p{d}", .{ if (i > 0) ", " else "", i });
        }
        const h = try b.fmt("{s} {s}({s})", .{ if (none) "void" else try g.ct(x.ret), w, if (ps.items.len == 0) "void" else ps.items });
        try g.protos.print(g.a, "BL_EXT {s};\n", .{h});
        try g.code.print(g.a, "BL_FN {s} {{ {s}{s}({s}); }}\n", .{ h, if (none) "" else "return ", x.cname, as.items });
        return w;
    }

    fn emitForeign(b: *Body, x: *Inst, sym0: []const u8) Fault!void {
        const s = b.s;
        const a = b.g.a;
        const sym = if (std.mem.indexOfScalar(u8, sym0, ':')) |i| sym0[i + 1 ..] else sym0;
        if (std.mem.startsWith(u8, sym0, "objc")) return b.err(x.item.lo, "Objective-C", .{});
        const variadic = x.f.variadic_from;
        var sig: Buf = .empty;
        var args: Buf = .empty;
        for (x.params, 0..) |p, i| {
            if (variadic) |v| if (i == v) try sig.appendSlice(a, if (sig.items.len > 0) ", ..." else "...");
            const named = variadic == null or i < variadic.?;
            const c = try b.g.paramC(p);
            const by = p.access == .mut or (p.access == .view and s.byPtr(p.ty));
            const v = if (by) try b.fmt("(*p{d})", .{i}) else try b.fmt("p{d}", .{i});
            const sep = if (args.items.len > 0) ", " else "";
            const sep2 = if (sig.items.len > 0) ", " else "";
            switch (s.types.get(p.ty)) {
                .str => {
                    if (named) try sig.print(a, "{s}const char *", .{sep2});
                    try args.print(a, "{s}bl_cstr({s})", .{ sep, v });
                },
                .slice => {
                    if (named) try sig.print(a, "{s}void *, uint64_t", .{sep2});
                    try args.print(a, "{s}{s}.ptr, {s}.len", .{ sep, v, v });
                },
                .nominal => |vn| if (p.access != .mut and vn.decl == s.well.vec and vn.args[0] == T.str) {
                    if (named) try sig.print(a, "{s}void *", .{sep2});
                    try args.print(a, "{s}bl_cstrs({s}.f_items.ptr, {s}.f_items.len)", .{ sep, v, v });
                } else if (p.access == .mut or try s.isCell(p.ty)) {
                    if (named) try sig.print(a, "{s}void *", .{sep2});
                    try args.print(a, "{s}p{d}", .{ sep, i });
                } else {
                    // a handle around one number passes as the number; anything larger by address
                    const inner = try b.thin(p.ty, v);
                    if (try b.nullable(p.ty)) |y| {
                        const q = (try b.thin(y.ty, try b.fmt("{s}.u.v{d}.f_{s}", .{ v, y.at, y.name }))).?;
                        if (named) try sig.print(a, "{s}{s}", .{ sep2, try b.g.ct(q.ty) });
                        try args.print(a, "{s}({s}.tag == {d} ? {s} : 0)", .{ sep, v, y.at, q.c });
                    } else if (inner) |q| {
                        if (named) try sig.print(a, "{s}{s}", .{ sep2, try b.g.ct(q.ty) });
                        try args.print(a, "{s}{s}", .{ sep, q.c });
                    } else {
                        if (named) try sig.print(a, "{s}void *", .{sep2});
                        if (vn.decl == s.well.option) {
                            // the address of what is inside, or null: never that of the Option itself
                            const n = try s.nominal(p.ty);
                            const at = b.indexOf(n, "Some");
                            try args.print(a, "{s}({s}.tag == {d} ? (void *)&{s}.u.v{d}.f_{s} : 0)", .{ sep, v, at, v, at, n.variants[at].fields[0].name });
                        } else try args.print(a, "{s}p{d}", .{ sep, i });
                    }
                },
                else => {
                    if (named) try sig.print(a, "{s}{s}", .{ sep2, c });
                    try args.print(a, "{s}p{d}", .{ sep, i });
                },
            }
        }
        const some = try b.nullable(x.ret);
        const rthin = if (some) |z| try b.thin(z.ty, try b.fmt("r.u.v{d}.f_{s}", .{ z.at, z.name })) else if (s.types.get(x.ret) == .nominal) try b.thin(x.ret, "r") else null;
        if (eql(u8, sym, "blood_arg")) {
            // the program's arguments, as Option<str>
            const n = try s.nominal(x.ret);
            const si = b.indexOf(n, "Some");
            return b.o("{s} r; memset(&r, 0, sizeof r); r.tag = {d}; if (p0 + 1 < (uint64_t)bl_argc) {{ r.tag = {d}; r.u.v{d}.f_{s} = (bl_str){{ (uint8_t *)bl_argv[p0 + 1], strlen(bl_argv[p0 + 1]), 0 }}; }} return r;\n", .{ try b.g.ct(x.ret), b.indexOf(n, "None"), si, si, n.variants[si].fields[0].name });
        }
        if (std.mem.startsWith(u8, sym0, "@c_symbol:")) {
            const q = rthin orelse return b.err(x.item.lo, "address of {s}", .{sym});
            const d = s.c_fns.get(sym) orelse return b.err(x.item.lo, "no function is exported as {s}", .{sym});
            const w = try b.exported(d, sym);
            return b.o("{s} r; memset(&r, 0, sizeof r); {s} = (uint64_t)&{s}; return r;\n", .{ try b.g.ct(x.ret), q.c, w });
        }
        const rc = if (x.ret == T.unit or x.ret == T.never) "void" else if (rthin) |q| try b.g.ct(q.ty) else try b.g.ct(x.ret);
        const key = try b.fmt("{s} {s}({s})", .{ rc, sym, sig.items });
        const got = try b.g.externs.getOrPut(a, key);
        if (eql(u8, sym, "@indirect")) {
            // the first parameter is the address to call
            const c1 = std.mem.indexOfScalar(u8, sig.items, ',');
            const all_args = args.items;
            const c2 = std.mem.indexOfScalar(u8, all_args, ',');
            got.value_ptr.* = try b.fmt("(({s} (*)({s}))p0)", .{ rc, if (c1) |c| sig.items[c + 2 ..] else "void" });
            args = .empty;
            const rest = if (c2) |c| all_args[c + 2 ..] else "";
            try args.appendSlice(a, rest);
        } else if (!got.found_existing) {
            got.value_ptr.* = try b.fmt("x_{d}", .{b.g.next()});
            try b.g.protos.print(a, "extern {s} {s}({s}) __asm__(\"{s}\");\n", .{ rc, got.value_ptr.*, if (sig.items.len == 0) "void" else sig.items, if (eql(u8, sym, "mmap")) "bl_mmap" else if (eql(u8, sym, "munmap")) "bl_munmap" else sym });
        }
        const f = got.value_ptr.*;
        if (x.ret == T.unit or x.ret == T.never) {
            if (x.fallible) return b.err(x.item.lo, "a C function that fails and returns nothing", .{});
            return b.o("{s}({s}); return 0;\n", .{ f, args.items });
        }
        try b.o("{s} v = {s}({s});\n", .{ rc, f, args.items });
        const back = if (some) |z| blk: {
            try b.o("{s} r; memset(&r, 0, sizeof r); r.tag = v ? {d} : {d}; if (v) {s} = v;\n", .{ try b.g.ct(x.ret), z.at, 1 - z.at, rthin.?.c });
            break :blk "r";
        } else if (rthin != null) blk: {
            try b.o("{s} r; memset(&r, 0, sizeof r); {s} = v;\n", .{ try b.g.ct(x.ret), rthin.?.c });
            break :blk "r";
        } else "v";
        if (!x.fallible) return b.o("return {s};\n", .{back});
        // the C way of failing: -1 and errno
        const et = x.row[0];
        const n = try s.nominal(et);
        const signed = !s.types.isUnsigned(if (rthin) |q| q.ty else x.ret);
        try b.o("if ({s}) {{ {s} e; memset(&e, 0, sizeof e); e.f_{s} = errno; bl_fail = bl_box(&e, sizeof e); return {d}; }}\n*ret = {s}; return 0;\n", .{ if (signed) "v < 0" else "v == 0 || v == (uint64_t)-1", try b.g.ct(et), n.fields[0].name, et, back });
    }

    /// `Option` of a pointer: C's null is `None`
    fn nullable(b: *Body, t: Ty) Fault!?Nullable {
        const s = b.s;
        const k = s.types.get(t);
        if (k != .nominal or k.nominal.decl != s.well.option) return null;
        if (try b.thin(k.nominal.args[0], "") == null) return null;
        const n = try s.nominal(t);
        const at = b.indexOf(n, "Some");
        return .{ .ty = k.nominal.args[0], .at = at, .name = n.variants[at].fields[0].name };
    }

    /// a struct holding a single scalar, all the way down
    fn thin(b: *Body, t: Ty, c: []const u8) Fault!?Op {
        const s = b.s;
        switch (s.types.get(t)) {
            .int, .bool, .float => return .{ .ty = t, .c = c },
            .nominal => |n| {
                const x = try s.nominal(t);
                if (n.decl.item.kind == .enum_) {
                    // one case holding one number
                    if (x.variants.len != 1 or x.variants[0].fields.len != 1) return null;
                    return b.thin(x.variants[0].fields[0].ty, try b.fmt("{s}.u.v0.f_{s}", .{ c, x.variants[0].fields[0].name }));
                }
                if (n.decl.item.kind != .struct_) return null;
                if (x.fields.len != 1) return null;
                return b.thin(x.fields[0].ty, try b.fmt("{s}.f_{s}", .{ c, x.fields[0].name }));
            },
            else => return null,
        }
    }
};
