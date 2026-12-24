//! Types, signatures and implementations: everything about definitions that does not need a function body.
//! `body.zig` checks bodies and writes C.
const std = @import("std");
const ast = @import("ast.zig");
const ty_ = @import("types.zig");
const names_ = @import("names.zig");
const parse = @import("parse.zig");
const derive = @import("derive.zig");
const Ty = ty_.Ty;
const Decl = names_.Decl;
const Impl = names_.Impl;

pub const Fault = error{ OutOfMemory, Check };

pub const Bind = struct { name: []const u8, ty: ?Ty };

/// What names mean around a piece of code.
pub const Env = struct {
    from: names_.Names.From,
    binds: []const Bind = &.{},
    self: ?Ty = null,
    generics: []const ast.Generic = &.{},

    pub fn find(e: *const Env, name: []const u8) ?*const Bind {
        for (e.binds) |*b| if (std.mem.eql(u8, b.name, name)) return b;
        return null;
    }
};

pub const PInfo = struct { name: []const u8, access: ast.Access, ty: Ty };

/// One C function: a definition with its type arguments filled in.
pub const Inst = struct {
    item: *ast.Item,
    f: *ast.Fn,
    env: Env,
    cname: []const u8,
    title: []const u8,
    params: []PInfo,
    ret: Ty,
    row: []const Ty,
    fallible: bool,
    needs: []const *Decl,
    layer: ?*Layer = null,
    service: ?*Decl = null,
    done: bool = false,
};

pub const Layer = struct {
    decl: *Decl,
    service: *Decl,
    env: Env,
    cname: []const u8,
    needs: []const *Decl,
    params: []PInfo,
    lets: std.ArrayList(PInfo) = .empty,
    vt: ?[]const u8 = null,
};

pub const FieldInfo = struct { name: []const u8, ty: Ty, default: ?*ast.Expr };
pub const Nominal = struct {
    fields: []FieldInfo = &.{},
    variants: []VariantInfo = &.{},
    env: Env,
};
pub const VariantInfo = struct { name: []const u8, fields: []FieldInfo };

pub const ImplHit = struct { impl: *Impl, binds: []const Bind };

pub const File = struct { path: []const u8, src: []const u8 };

pub const Sema = struct {
    a: std.mem.Allocator,
    names: names_.Names,
    types: ty_.Table,
    files: []File = &.{},
    decls: std.ArrayList(*Decl) = .empty,
    impls: std.AutoHashMapUnmanaged(*Decl, *std.ArrayList(*Impl)) = .empty,
    trait_ops: std.StringHashMapUnmanaged(*std.ArrayList(*Decl)) = .empty,
    derives: std.AutoHashMapUnmanaged(*ast.Item, *std.ArrayList(*Decl)) = .empty,
    derive_done: std.AutoHashMapUnmanaged(struct { *ast.Item, *Decl }, ?*Impl) = .empty,
    impl_memo: std.AutoHashMapUnmanaged(struct { *Decl, Ty, u64 }, ?ImplHit) = .empty,
    noms: std.AutoHashMapUnmanaged(Ty, *Nominal) = .empty,
    cell_memo: std.AutoHashMapUnmanaged(Ty, bool) = .empty,
    /// `@c_fn("name")`
    c_fns: std.StringHashMapUnmanaged(*Decl) = .empty,
    box_memo: std.AutoHashMapUnmanaged(struct { Ty, Ty }, bool) = .empty,
    plain_memo: std.AutoHashMapUnmanaged(Ty, bool) = .empty,
    err_file: u32 = 0,
    err_at: u32 = 0,
    err_msg: []const u8 = "",
    well: struct { eq: *Decl = undefined, ord: *Decl = undefined, show: *Decl = undefined, hash: *Decl = undefined, default: *Decl = undefined, copy: *Decl = undefined, option: *Decl = undefined, result: *Decl = undefined, vec: *Decl = undefined, iter: *Decl = undefined, ordering: *Decl = undefined } = .{},

    pub fn fail(s: *Sema, file: u32, at: u32, comptime fmt: []const u8, args: anytype) Fault {
        s.err_file = file;
        s.err_at = at;
        s.err_msg = try std.fmt.allocPrint(s.a, fmt, args);
        return error.Check;
    }

    pub fn tyName(s: *Sema, t: Ty) []const u8 {
        return s.types.name(s.a, t);
    }

    // ---- loading ----

    pub fn load(s: *Sema, items: []const *ast.Item) !void {
        for (items) |it| switch (it.kind) {
            .impl, .test_, .layer_let, .cleanup => {},
            else => try s.decls.append(s.a, try s.names.add(it)),
        };
        try s.names.settleLocals(s.decls.items);
        inline for (.{ .{ "eq", "std.Eq" }, .{ "ord", "std.Ord" }, .{ "show", "std.Show" }, .{ "hash", "std.Hash" }, .{ "default", "std.Default" }, .{ "copy", "std.Copy" }, .{ "option", "std.Option" }, .{ "result", "std.Result" }, .{ "vec", "std.Vec" }, .{ "iter", "std.Iter" }, .{ "ordering", "std.Ordering" } }) |w| {
            @field(s.well, w[0]) = s.names.map.get(w[1]) orelse {
                std.debug.print("standard library has no {s}\n", .{w[1]});
                return error.Check;
            };
        }
        for (s.decls.items) |d| {
            if (d.item.kind == .trait) for (d.item.kind.trait) |op| {
                const got = try s.trait_ops.getOrPut(s.a, op.name);
                if (!got.found_existing) {
                    got.value_ptr.* = try s.a.create(std.ArrayList(*Decl));
                    got.value_ptr.*.* = .empty;
                }
                try got.value_ptr.*.append(s.a, d);
            };
            for (d.item.attrs) |at| if (std.mem.eql(u8, at.path, "c_fn")) for (at.args) |x| {
                if (x.key.len == 0 and x.value.kind == .str) try s.c_fns.put(s.a, x.value.kind.str, d);
            };
            for (d.item.attrs) |at| if (std.mem.eql(u8, at.path, "derive")) for (at.args) |x| {
                if (x.value.kind != .path) continue;
                try s.addDerive(d.item, x.value.kind.path);
            };
        }
        for (items) |it| if (it.kind == .impl) try s.addImpl(it, false);
        const n = s.decls.items.len;
        for (0..n) |i| {
            const d = s.decls.items[i];
            const l = s.derives.get(d.item) orelse continue;
            if (d.item.kind == .struct_) for (l.items) |t| for (try derive.forStruct(s, d, t)) |it| try s.decls.append(s.a, try s.names.add(it));
            if (d.item.kind != .func) continue;
            for (l.items) |t| if (try derive.forFunction(s, d, t)) |it| try s.decls.append(s.a, try s.names.add(it));
        }
    }

    fn addDerive(s: *Sema, item: *ast.Item, path: []const u8) !void {
        const hit = try s.look(&.{ .from = .{ .ns = item.ns, .bind_ns = item.ns, .file = item.file } }, path) orelse return;
        if (hit.decl.item.kind != .trait) return;
        const got = try s.derives.getOrPut(s.a, item);
        if (!got.found_existing) {
            got.value_ptr.* = try s.a.create(std.ArrayList(*Decl));
            got.value_ptr.*.* = .empty;
        }
        try got.value_ptr.*.append(s.a, hit.decl);
    }

    pub fn addImpl(s: *Sema, it: *ast.Item, derived: bool) !void {
        const im = it.kind.impl;
        const from: names_.Names.From = .{ .ns = it.ns, .bind_ns = it.ns, .file = it.file };
        if (im.trait.kind != .path) return;
        const hit = try s.look(&.{ .from = from }, im.trait.kind.path.name) orelse {
            return s.fail(it.file, it.lo, "impl of unknown trait {s}", .{im.trait.kind.path.name});
        };
        // `@derive impl Trait for Type;`
        if (it.attr("derive") != null and !derived) {
            if (im.target.kind == .path) if (try s.look(&.{ .from = from }, im.target.kind.path.name)) |t| {
                return s.addDerive(t.decl.item, hit.decl.full);
            };
            return;
        }
        const got = try s.impls.getOrPut(s.a, hit.decl);
        if (!got.found_existing) {
            got.value_ptr.* = try s.a.create(std.ArrayList(*Impl));
            got.value_ptr.*.* = .empty;
        }
        const x = try s.a.create(Impl);
        x.* = .{ .item = it, .trait = hit.decl, .ns = it.ns, .derived = derived };
        try got.value_ptr.*.append(s.a, x);
    }

    // ---- written types ----

    pub fn declEnv(s: *Sema, d: *Decl) Env {
        _ = s;
        return .{ .from = .{ .ns = d.ns, .bind_ns = d.bind_ns, .file = d.item.file }, .generics = d.item.generics };
    }

    pub fn prim(name: []const u8) ?Ty {
        const list = .{ .{ "u64", ty_.u64_ }, .{ "u8", ty_.u8_ }, .{ "u32", ty_.u32_ }, .{ "bool", ty_.bool_ }, .{ "str", ty_.str }, .{ "i64", ty_.i64_ }, .{ "u16", ty_.u16_ }, .{ "i32", ty_.i32_ }, .{ "f64", ty_.f64_ }, .{ "f32", ty_.f32_ }, .{ "i8", ty_.i8_ }, .{ "i16", ty_.i16_ }, .{ "f16", ty_.f16_ }, .{ "never", ty_.never } };
        inline for (list) |x| if (std.mem.eql(u8, x[0], name)) return x[1];
        return null;
    }

    pub fn ty(s: *Sema, env: *const Env, t: *const ast.Type) Fault!Ty {
        switch (t.kind) {
            .unit => return ty_.unit,
            .path => |p| {
                if (env.find(p.name)) |b| return b.ty orelse s.fail(env.from.file, t.lo, "type parameter {s} is not known here", .{p.name});
                if (std.mem.eql(u8, p.name, "Self")) return env.self orelse s.fail(env.from.file, t.lo, "no Self here", .{});
                if (prim(p.name)) |x| return x;
                const hit = try s.look(env, p.name) orelse return s.fail(env.from.file, t.lo, "unknown type {s}", .{p.name});
                if (hit.rest.len > 0) return s.fail(env.from.file, t.lo, "unknown type {s}", .{p.name});
                const args = try s.a.alloc(Ty, p.args.len);
                for (p.args, args) |x, *o| o.* = try s.ty(env, x);
                return s.nominalTy(hit.decl, args, env.from.file, t.lo);
            },
            .slice => |x| return s.types.intern(.{ .slice = try s.ty(env, x) }),
            .array => |x| return s.types.intern(.{ .array = .{ .elem = try s.ty(env, x.elem), .len = x.len } }),
            .tuple => |xs| {
                const out = try s.a.alloc(Ty, xs.len);
                for (xs, out) |x, *o| o.* = try s.ty(env, x);
                return s.types.intern(.{ .tuple = out });
            },
            .closure => |c| return s.types.intern(.{ .closure = try s.sigTy(env, c.params, c.ret, c.fails) }),
            .func => |c| return s.types.intern(.{ .func = try s.sigTy(env, c.params, c.ret, false) }),
            .view => |x| return s.types.intern(.{ .view = try s.ty(env, x) }),
            .buf => |x| return s.types.intern(.{ .buf = try s.ty(env, x) }),
            .simd => |x| {
                const lane = if (env.find(x.lane)) |b| b.ty orelse return s.fail(env.from.file, t.lo, "simd lane", .{}) else prim(x.lane) orelse return s.fail(env.from.file, t.lo, "simd lane {s}", .{x.lane});
                return s.types.intern(.{ .simd = .{ .lane = lane, .width = x.width } });
            },
            .dyn => return s.fail(env.from.file, t.lo, "dyn is not supported", .{}),
            .splice => return s.fail(env.from.file, t.lo, "a spliced type outside a quote", .{}),
        }
    }

    pub fn nominalTy(s: *Sema, d: *Decl, args: []const Ty, file: u32, at: u32) Fault!Ty {
        switch (d.item.kind) {
            .struct_, .enum_ => {},
            .alias => |x| {
                const env = s.declEnv(d);
                return s.ty(&env, x.ty);
            },
            else => return s.fail(file, at, "{s} is not a type", .{d.full}),
        }
        const g = d.item.generics;
        if (args.len == g.len) return s.types.intern(.{ .nominal = .{ .decl = d, .args = args } });
        if (args.len > g.len) return s.fail(file, at, "too many type arguments for {s}", .{d.full});
        const full = try s.a.alloc(Ty, g.len);
        const binds = try s.a.alloc(Bind, g.len);
        var env = s.declEnv(d);
        for (g, 0..) |x, i| {
            if (i < args.len) {
                full[i] = args[i];
            } else {
                const dt = x.default orelse return s.fail(file, at, "{s} needs type arguments", .{d.full});
                env.binds = binds[0..i];
                full[i] = try s.ty(&env, dt);
            }
            binds[i] = .{ .name = x.name, .ty = full[i] };
        }
        return s.types.intern(.{ .nominal = .{ .decl = d, .args = full } });
    }

    fn sigTy(s: *Sema, env: *const Env, params: []ast.TArg, ret: ?*ast.Type, fails: bool) Fault!ty_.Sig {
        const ps = try s.a.alloc(ty_.Param, params.len);
        for (params, ps) |p, *o| o.* = .{ .access = p.access, .ty = try s.ty(env, p.ty) };
        return .{ .params = ps, .ret = if (ret) |r| try s.ty(env, r) else ty_.unit, .fails = fails };
    }

    pub fn look(s: *Sema, env: *const Env, path: []const u8) Fault!?names_.Names.Hit {
        return s.names.lookup(env.from, path) catch s.fail(env.from.file, 0, "name too long: {s}", .{path});
    }

    pub fn mk(s: *Sema, k: ty_.Kind) Fault!Ty {
        return s.types.intern(k);
    }
    pub fn vecOf(s: *Sema, e: Ty) Fault!Ty {
        return s.types.intern(.{ .nominal = .{ .decl = s.well.vec, .args = &.{e} } });
    }
    pub fn optionOf(s: *Sema, e: Ty) Fault!Ty {
        return s.types.intern(.{ .nominal = .{ .decl = s.well.option, .args = &.{e} } });
    }
    /// the element type when `t` is `Vec<E>`
    pub fn vecElem(s: *Sema, t: Ty) ?Ty {
        const k = s.types.get(t);
        if (k == .nominal and k.nominal.decl == s.well.vec) return k.nominal.args[0];
        return null;
    }
    pub fn isBytesSlice(s: *Sema, t: Ty) bool {
        const k = s.types.get(t);
        return k == .slice and k.slice == ty_.u8_;
    }
    pub fn isBytes(s: *Sema, t: Ty) bool {
        const k = s.types.get(t);
        return k == .nominal and std.mem.eql(u8, k.nominal.decl.full, "std.bytes.Bytes");
    }

    pub fn nominal(s: *Sema, t: Ty) Fault!*Nominal {
        if (s.noms.get(t)) |n| return n;
        const k = s.types.get(t).nominal;
        const binds = try s.a.alloc(Bind, k.args.len);
        for (k.decl.item.generics, k.args, binds) |g, x, *o| o.* = .{ .name = g.name, .ty = x };
        var env = s.declEnv(k.decl);
        env.binds = binds;
        env.self = t;
        const n = try s.a.create(Nominal);
        n.* = .{ .env = env };
        try s.noms.put(s.a, t, n);
        switch (k.decl.item.kind) {
            .struct_ => |fs| n.fields = try s.fieldInfos(&env, fs),
            .enum_ => |vs| {
                n.variants = try s.a.alloc(VariantInfo, vs.len);
                for (vs, n.variants) |v, *o| o.* = .{ .name = v.name, .fields = try s.fieldInfos(&env, v.fields) };
            },
            else => unreachable,
        }
        return n;
    }
    fn fieldInfos(s: *Sema, env: *const Env, fs: []ast.StructField) Fault![]FieldInfo {
        const out = try s.a.alloc(FieldInfo, fs.len);
        for (fs, out, 0..) |f, *o, i| o.* = .{
            .name = if (f.name.len > 0) f.name else try std.fmt.allocPrint(s.a, "{d}", .{i}),
            .ty = try s.ty(env, f.ty),
            .default = f.default,
        };
        return out;
    }

    // ---- facts about types ----

    pub fn isCopy(s: *Sema, t: Ty) bool {
        return switch (s.types.get(t)) {
            .str, .buf, .row => false,
            .nominal => |n| n.decl.item.attr("derive") != null and s.derivesTrait(n.decl.item, s.well.copy) and for (n.args) |x| {
                if (!s.isCopy(x)) break false;
            } else true,
            .array => |x| s.isCopy(x.elem),
            .tuple => |xs| for (xs) |x| {
                if (!s.isCopy(x)) break false;
            } else true,
            else => true,
        };
    }
    pub fn derivesTrait(s: *Sema, item: *ast.Item, trait: *Decl) bool {
        const l = s.derives.get(item) orelse return false;
        for (l.items) |d| if (d == trait) return true;
        return false;
    }
    /// Something inside changes through a shared reference, so its address matters.
    pub fn isCell(s: *Sema, t: Ty) Fault!bool {
        if (s.cell_memo.get(t)) |x| return x;
        try s.cell_memo.put(s.a, t, false);
        const r = try s.isCellSlow(t);
        try s.cell_memo.put(s.a, t, r);
        return r;
    }
    fn isCellSlow(s: *Sema, t: Ty) Fault!bool {
        switch (s.types.get(t)) {
            .nominal => |n| {
                if (n.decl.item.attr("interior_mut") != null) return true;
                const x = try s.nominal(t);
                for (x.fields) |f| if (f.ty != t and try s.isCell(f.ty)) return true;
                for (x.variants) |v| for (v.fields) |f| if (f.ty != t and try s.isCell(f.ty)) return true;
                return false;
            },
            .array => |x| return s.isCell(x.elem),
            .tuple => |xs| {
                for (xs) |x| if (try s.isCell(x)) return true;
                return false;
            },
            else => return false,
        }
    }
    /// Field type `f` of a variant of enum `t` holds `t` again by value, so C needs a pointer there.
    pub fn boxed(s: *Sema, t: Ty, f: Ty) Fault!bool {
        if (s.types.get(f) != .nominal and s.types.get(f) != .tuple and s.types.get(f) != .array) return false;
        if (s.box_memo.get(.{ t, f })) |x| return x;
        var seen: std.AutoHashMapUnmanaged(Ty, void) = .empty;
        const r = try s.holds(f, t, &seen);
        try s.box_memo.put(s.a, .{ t, f }, r);
        return r;
    }
    fn holds(s: *Sema, x: Ty, t: Ty, seen: *std.AutoHashMapUnmanaged(Ty, void)) Fault!bool {
        if (x == t) return true;
        const k = s.types.get(x);
        switch (k) {
            .nominal, .tuple, .array => {},
            else => return false,
        }
        if ((try seen.getOrPut(s.a, x)).found_existing) return false;
        switch (k) {
            .tuple => |xs| for (xs) |y| if (try s.holds(y, t, seen)) return true,
            .array => |y| return s.holds(y.elem, t, seen),
            else => {
                const n = try s.nominal(x);
                for (n.fields) |f| if (try s.holds(f.ty, t, seen)) return true;
                for (n.variants) |v| for (v.fields) |f| if (try s.holds(f.ty, t, seen)) return true;
            },
        }
        return false;
    }
    /// Bitwise copies share nothing that can be written through.
    pub fn isPlain(s: *Sema, t: Ty) Fault!bool {
        if (s.plain_memo.get(t)) |x| return x;
        try s.plain_memo.put(s.a, t, true);
        const r = try s.isPlainSlow(t);
        try s.plain_memo.put(s.a, t, r);
        return r;
    }
    fn isPlainSlow(s: *Sema, t: Ty) Fault!bool {
        switch (s.types.get(t)) {
            .str, .buf => return false,
            .nominal => {
                const x = try s.nominal(t);
                for (x.fields) |f| if (!try s.isPlain(f.ty)) return false;
                for (x.variants) |v| for (v.fields) |f| if (!try s.isPlain(f.ty) or try s.boxed(t, f.ty)) return false;
                return true;
            },
            .array => |x| return s.isPlain(x.elem),
            .tuple => |xs| {
                for (xs) |x| if (!try s.isPlain(x)) return false;
                return true;
            },
            else => return true,
        }
    }
    pub fn byPtr(s: *Sema, t: Ty) bool {
        return switch (s.types.get(t)) {
            .str, .nominal, .array, .tuple, .buf => true,
            else => false,
        };
    }

    // ---- matching a written type against a real one ----

    pub fn unify(s: *Sema, env: *const Env, binds: []Bind, pat: *const ast.Type, t0: Ty) Fault!bool {
        var t = t0;
        if (pat.kind == .path and pat.kind.path.args.len == 0) {
            for (binds) |*b| if (std.mem.eql(u8, b.name, pat.kind.path.name)) {
                if (b.ty) |have| {
                    if (have == t) return true;
                    if (s.types.isLit(t)) return true;
                    if (s.types.isLit(have)) {
                        b.ty = t;
                        return true;
                    }
                    return s.types.strip(have) == s.types.strip(t);
                }
                if (t == ty_.never) return true;
                b.ty = t;
                return true;
            };
        }
        if (pat.kind != .view) t = s.types.strip(t);
        const k = s.types.get(t);
        switch (pat.kind) {
            .path => |p| {
                if (std.mem.eql(u8, p.name, "Self")) if (env.self) |me| return me == t;
                if (env.find(p.name)) |b| if (b.ty) |x| return x == t;
                if (prim(p.name)) |x| return x == t or (s.types.isLit(t) and x != ty_.str and x != ty_.bool_);
                const hit = try s.look(env, p.name) orelse return false;
                if (hit.decl.item.kind == .alias) return s.unify(env, binds, hit.decl.item.kind.alias.ty, t);
                if (k != .nominal or k.nominal.decl != hit.decl) return false;
                for (p.args, 0..) |x, i| if (!try s.unify(env, binds, x, k.nominal.args[i])) return false;
                return true;
            },
            .unit => return t == ty_.unit,
            .view => |x| return s.unify(env, binds, x, if (k == .view) k.view else t),
            .slice => |x| {
                const e = s.elemOf(t) orelse return false;
                return s.unify(env, binds, x, e);
            },
            .array => |x| return k == .array and k.array.len == x.len and try s.unify(env, binds, x.elem, k.array.elem),
            .buf => |x| return k == .buf and try s.unify(env, binds, x, k.buf),
            .tuple => |xs| {
                if (k != .tuple or k.tuple.len != xs.len) return false;
                for (xs, k.tuple) |x, y| if (!try s.unify(env, binds, x, y)) return false;
                return true;
            },
            .closure => |c| {
                const sig = switch (k) {
                    .closure, .func => |z| z,
                    else => return false,
                };
                if (sig.params.len != c.params.len) return false;
                for (c.params, sig.params) |x, y| if (!try s.unify(env, binds, x.ty, y.ty)) return false;
                return if (c.ret) |r| s.unify(env, binds, r, sig.ret) else true;
            },
            .func => |c| {
                if (k != .func or k.func.params.len != c.params.len) return false;
                for (c.params, k.func.params) |x, y| if (!try s.unify(env, binds, x.ty, y.ty)) return false;
                return if (c.ret) |r| s.unify(env, binds, r, k.func.ret) else true;
            },
            .simd => |x| {
                if (k != .simd or k.simd.width != x.width) return false;
                const l: ast.Type = .{ .lo = pat.lo, .kind = .{ .path = .{ .name = x.lane, .args = &.{} } } };
                return s.unify(env, binds, &l, k.simd.lane);
            },
            .dyn, .splice => return false,
        }
    }

    /// what `[T]` would see
    pub fn elemOf(s: *Sema, t: Ty) ?Ty {
        return switch (s.types.get(t)) {
            .slice, .buf => |x| x,
            .array => |x| x.elem,
            .str => ty_.u8_,
            .nominal => s.vecElem(t) orelse if (s.isBytes(t)) ty_.u8_ else null,
            else => null,
        };
    }

    // ---- implementations ----

    pub fn findImpl(s: *Sema, trait: *Decl, self_ty: Ty, targs: []const Bind) Fault!?ImplHit {
        var h: u64 = 7;
        for (targs) |b| h = h *% 1000003 +% (b.ty orelse 0xffffffff);
        const key = .{ trait, self_ty, h };
        if (s.impl_memo.get(key)) |x| return x;
        const r = try s.findImplSlow(trait, self_ty, targs);
        try s.impl_memo.put(s.a, key, r);
        return r;
    }

    fn findImplSlow(s: *Sema, trait: *Decl, self_ty: Ty, targs: []const Bind) Fault!?ImplHit {
        const k = s.types.get(self_ty);
        if (k == .nominal and s.derivesTrait(k.nominal.decl.item, trait)) {
            if (try s.derivedImpl(k.nominal.decl, trait)) |im| {
                const binds = try s.a.alloc(Bind, k.nominal.args.len);
                for (k.nominal.decl.item.generics, k.nominal.args, binds) |g, x, *o| o.* = .{ .name = g.name, .ty = x };
                return .{ .impl = im, .binds = binds };
            }
        }
        const list = s.impls.get(trait) orelse return null;
        for (list.items) |im| {
            const x = im.item.kind.impl;
            const binds = try s.a.alloc(Bind, im.item.generics.len);
            for (im.item.generics, binds) |g, *o| o.* = .{ .name = g.name, .ty = null };
            const env: Env = .{ .from = .{ .ns = im.ns, .bind_ns = im.ns, .file = im.item.file } };
            if (!s.headFits(x.target, k)) continue;
            if (!try s.unify(&env, binds, x.target, self_ty)) continue;
            if (targs.len > 0 and x.trait.kind == .path and x.trait.kind.path.args.len == targs.len) {
                const ok = for (x.trait.kind.path.args, targs) |p, b| {
                    if (b.ty) |bt| if (!s.types.isLit(bt)) if (!try s.unify(&env, binds, p, bt)) break false;
                } else true;
                if (!ok) continue;
            }
            const good = for (im.item.generics, binds) |g, b| {
                const bt = b.ty orelse continue;
                const ok = for (g.bounds) |bound| {
                    if (!try s.satisfies(&env, bound, bt)) break false;
                } else true;
                if (!ok) break false;
            } else true;
            if (good) return .{ .impl = im, .binds = binds };
        }
        return null;
    }

    /// `unify` lets a Vec stand in for a slice, which is right for arguments and wrong for `impl .. for [T]`.
    fn headFits(s: *Sema, pat: *const ast.Type, k: ty_.Kind) bool {
        _ = s;
        return switch (pat.kind) {
            .slice => k == .slice,
            .path => |p| if (k == .str) !std.mem.eql(u8, p.name, "u8") else true,
            .view => k == .view,
            else => true,
        };
    }

    const markers = [_][]const u8{ "std.Clone", "std.Discard", "std.Storable", "std.Portable", "std.Shareable", "std.Name", "std.Variants", "std.Enum", "std.EnumTag", "std.FromName" };

    pub fn satisfies(s: *Sema, env: *const Env, bound: *const ast.Type, t: Ty) Fault!bool {
        if (bound.kind != .path) return true;
        const name = bound.kind.path.name;
        if (name.len > 0 and name[0] == '?') return true;
        const hit = try s.look(env, name) orelse return true;
        if (hit.decl.item.kind != .trait) return true;
        if (hit.decl == s.well.copy) return s.isCopy(t);
        for (markers) |m| if (std.mem.eql(u8, m, hit.decl.full)) return true;
        return (try s.findImpl(hit.decl, t, &.{})) != null;
    }

    // ---- the common derives, written as Blood and parsed ----

    fn derivedImpl(s: *Sema, d: *Decl, trait: *Decl) Fault!?*Impl {
        const got = try s.derive_done.getOrPut(s.a, .{ d.item, trait });
        if (got.found_existing) return got.value_ptr.*;
        got.value_ptr.* = null;
        const text = try s.deriveText(d, trait) orelse return null;
        var p = parse.Parser.init(s.a, text, d.item.file) catch return s.fail(d.item.file, d.item.lo, "derived text for {s}", .{d.full});
        var items: std.ArrayList(*ast.Item) = .empty;
        p.parseFile(&items) catch |e| {
            if (e == error.OutOfMemory) return error.OutOfMemory;
            return s.fail(d.item.file, d.item.lo, "derived {s} for {s} does not parse: {s}\n{s}", .{ trait.full, d.full, p.err_msg, text });
        };
        const im = try s.a.create(Impl);
        im.* = .{ .item = items.items[0], .trait = trait, .ns = d.ns, .derived = true };
        im.item.ns = d.ns;
        try s.derive_done.put(s.a, .{ d.item, trait }, im);
        return im;
    }

    fn deriveText(s: *Sema, d: *Decl, trait: *Decl) Fault!?[]const u8 {
        var o: std.ArrayList(u8) = .empty;
        const a = s.a;
        const which: enum { eq, ord, show, hash, default } = if (trait == s.well.eq) .eq else if (trait == s.well.ord) .ord else if (trait == s.well.show) .show else if (trait == s.well.hash) .hash else if (trait == s.well.default) .default else return derive.text(s, d, trait);
        try o.appendSlice(a, "impl");
        const g = d.item.generics;
        if (g.len > 0) {
            for (g, 0..) |x, i| try o.print(a, "{s}{s}", .{ if (i == 0) "<" else ", ", x.name });
            try o.appendSlice(a, ">");
        }
        try o.print(a, " {s} for {s}", .{ trait.full, d.full });
        if (g.len > 0) {
            for (g, 0..) |x, i| try o.print(a, "{s}{s}", .{ if (i == 0) "<" else ", ", x.name });
            try o.appendSlice(a, ">");
        }
        try o.appendSlice(a, " {\n");
        const variants: []const ast.Variant = if (d.item.kind == .enum_) d.item.kind.enum_ else &.{};
        const fields: []const ast.StructField = if (d.item.kind == .struct_) d.item.kind.struct_ else &.{};
        switch (which) {
            .eq => {
                try o.appendSlice(a, "fn eq(a: Self, b: Self) -> bool {\n");
                if (d.item.kind == .struct_) {
                    for (fields) |f| try o.print(a, "if !std.Eq.eq(a.{s}, b.{s}) {{ return false }}\n", .{ f.name, f.name });
                    try o.appendSlice(a, "true }\n");
                } else {
                    try o.appendSlice(a, "if stage0_tag(a) != stage0_tag(b) { return false }\nmatch a {\n");
                    for (variants) |v| {
                        if (v.fields.len == 0) continue;
                        try patText(a, &o, v, "a");
                        try o.appendSlice(a, " => match b {\n");
                        try patText(a, &o, v, "b");
                        try o.appendSlice(a, " => ");
                        for (v.fields, 0..) |_, i| try o.print(a, "{s}std.Eq.eq(a{d}, b{d})", .{ if (i > 0) " && " else "", i, i });
                        try o.appendSlice(a, "\n_ => false\n}\n");
                    }
                    try o.appendSlice(a, "_ => true\n} }\n");
                }
            },
            .ord => {
                try o.appendSlice(a, "fn cmp(a: Self, b: Self) -> std.Ordering {\n");
                if (d.item.kind == .struct_) {
                    for (fields) |f| try o.print(a, "match std.Ord.cmp(a.{s}, b.{s}) {{ std.Ordering.Equal => (), other => return other }}\n", .{ f.name, f.name });
                    try o.appendSlice(a, "std.Ordering.Equal }\n");
                } else {
                    try o.appendSlice(a, "if stage0_tag(a) != stage0_tag(b) { return std.Ord.cmp(stage0_tag(a), stage0_tag(b)) }\nmatch a {\n");
                    for (variants) |v| {
                        if (v.fields.len == 0) continue;
                        try patText(a, &o, v, "a");
                        try o.appendSlice(a, " => match b {\n");
                        try patText(a, &o, v, "b");
                        try o.appendSlice(a, " => {\n");
                        for (v.fields, 0..) |_, i| try o.print(a, "match std.Ord.cmp(a{d}, b{d}) {{ std.Ordering.Equal => (), other => return other }}\n", .{ i, i });
                        try o.appendSlice(a, "std.Ordering.Equal }\n_ => std.Ordering.Equal\n}\n");
                    }
                    try o.appendSlice(a, "_ => std.Ordering.Equal\n} }\n");
                }
                try o.appendSlice(a, "fn unordered(a: Self) -> bool { false }\n");
            },
            .hash => {
                try o.appendSlice(a, "fn hash(a: Self) -> u64 {\n");
                if (d.item.kind == .struct_) {
                    try o.appendSlice(a, "let h: u64 = 14695981039346656037\n");
                    for (fields) |f| try o.print(a, "h = stage0_mix(h, std.Hash.hash(a.{s}))\n", .{f.name});
                } else {
                    try o.appendSlice(a, "let h: u64 = stage0_mix(14695981039346656037, stage0_tag(a).to_u64())\nmatch a {\n");
                    for (variants) |v| {
                        if (v.fields.len == 0) continue;
                        try patText(a, &o, v, "a");
                        try o.appendSlice(a, " => {\n");
                        for (v.fields, 0..) |_, i| try o.print(a, "h = stage0_mix(h, std.Hash.hash(a{d}))\n", .{i});
                        try o.appendSlice(a, "}\n");
                    }
                    try o.appendSlice(a, "_ => ()\n}\n");
                }
                try o.appendSlice(a, "h }\n");
            },
            .show => {
                try o.appendSlice(a, "fn show(a: Self, mut s: str) {\n");
                if (d.item.kind == .struct_) {
                    try o.print(a, "s.push(\"{s} {{ \")\n", .{d.leaf});
                    for (fields, 0..) |f, i| try o.print(a, "s.push(\"{s}{s}: \")\nstd.Show.show(a.{s}, mut s)\n", .{ if (i > 0) ", " else "", f.name, f.name });
                    try o.appendSlice(a, "s.push(\" }\") }\n");
                } else {
                    try o.appendSlice(a, "match a {\n");
                    for (variants) |v| {
                        try patText(a, &o, v, "a");
                        if (v.fields.len == 0) {
                            try o.print(a, " => s.push(\"{s}.{s}\")\n", .{ d.leaf, v.name });
                            continue;
                        }
                        try o.print(a, " => {{\ns.push(\"{s}.{s}{s}\")\n", .{ d.leaf, v.name, if (v.positional) "(" else " { " });
                        for (v.fields, 0..) |f, i| {
                            if (v.positional) {
                                if (i > 0) try o.appendSlice(a, "s.push(\", \")\n");
                            } else try o.print(a, "s.push(\"{s}{s}: \")\n", .{ if (i > 0) ", " else "", f.name });
                            try o.print(a, "std.Show.show(a{d}, mut s)\n", .{i});
                        }
                        try o.print(a, "s.push(\"{s}\")\n}}\n", .{if (v.positional) ")" else " }"});
                    }
                    try o.appendSlice(a, "} }\n");
                }
            },
            .default => {
                try o.appendSlice(a, "fn default() -> Self {\n");
                if (d.item.kind == .struct_) {
                    try o.appendSlice(a, "Self { ");
                    for (fields) |f| if (f.default == null) try o.print(a, "{s}: std.Default.default(), ", .{f.name});
                    try o.appendSlice(a, "} }\n");
                } else {
                    var pick: usize = 0;
                    for (variants, 0..) |v, i| for (v.attrs) |at| if (std.mem.eql(u8, at.path, "default")) {
                        pick = i;
                    };
                    try o.print(a, "Self.{s} }}\n", .{variants[pick].name});
                }
            },
        }
        try o.appendSlice(a, "}\n");
        return o.items;
    }

    pub fn patText(a: std.mem.Allocator, o: *std.ArrayList(u8), v: ast.Variant, pre: []const u8) !void {
        try o.print(a, "Self.{s}", .{v.name});
        if (v.fields.len == 0) return;
        try o.appendSlice(a, if (v.positional) "(" else " { ");
        for (v.fields, 0..) |f, i| {
            if (i > 0) try o.appendSlice(a, ", ");
            if (!v.positional) try o.print(a, "{s}: ", .{f.name});
            try o.print(a, "{s}{d}", .{ pre, i });
        }
        try o.appendSlice(a, if (v.positional) ")" else " }");
    }
};
