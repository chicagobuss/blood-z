//! Blood's own derives, written by hand. In Blood a derive is a Blood function that builds code while
//! compiling; running those here would need a Blood interpreter. Each one the compiler uses is instead
//! written out below as the Blood text it would produce, then parsed like any other source.
//! The rules come from the derivers themselves; each function names its source.
const std = @import("std");
const ast = @import("ast.zig");
const ty_ = @import("types.zig");
const names_ = @import("names.zig");
const parse = @import("parse.zig");
const S = @import("sema.zig");
const Sema = S.Sema;
const Fault = S.Fault;
const Ty = ty_.Ty;
const T = ty_;
const Decl = names_.Decl;
const Buf = std.ArrayList(u8);
const eql = std.mem.eql;

fn last(p: []const u8) []const u8 {
    return if (std.mem.lastIndexOfScalar(u8, p, '.')) |i| p[i + 1 ..] else p;
}
/// `@Trait(key: value)`
fn attrOf(attrs: []const ast.Attr, trait: []const u8, key: []const u8) ?*ast.Expr {
    for (attrs) |at| if (eql(u8, last(at.path), trait)) for (at.args) |x| if (eql(u8, x.key, key)) return x.value;
    return null;
}
fn attrStr(attrs: []const ast.Attr, trait: []const u8, key: []const u8) []const u8 {
    const v = attrOf(attrs, trait, key) orelse return "";
    return if (v.kind == .str) v.kind.str else "";
}

/// `ByteSlice` as `byte_slice` (std.text.camel_case)
fn snake(a: std.mem.Allocator, name: []const u8) ![]const u8 {
    var o: Buf = .empty;
    for (name, 0..) |c, i| {
        if (std.ascii.isUpper(c)) {
            if (i > 0) try o.append(a, '_');
            try o.append(a, std.ascii.toLower(c));
        } else try o.append(a, c);
    }
    return o.items;
}
fn quoted(a: std.mem.Allocator, x: []const u8) ![]const u8 {
    var o: Buf = .empty;
    try o.append(a, '"');
    for (x) |c| switch (c) {
        '"', '\\' => try o.print(a, "\\{c}", .{c}),
        '$' => try o.appendSlice(a, "$$"),
        else => try o.append(a, c),
    };
    try o.append(a, '"');
    return o.items;
}

const Shape = enum { one, opt, vec };
const Flat = struct { shape: Shape, elem: Ty };
fn flat(s: *Sema, t: Ty) Flat {
    const k = s.types.get(t);
    if (k == .nominal and k.nominal.args.len == 1) {
        if (k.nominal.decl == s.well.option) return .{ .shape = .opt, .elem = k.nominal.args[0] };
        if (k.nominal.decl == s.well.vec) return .{ .shape = .vec, .elem = k.nominal.args[0] };
    }
    return .{ .shape = .one, .elem = t };
}
fn nameOf(s: *Sema, t: Ty) []const u8 {
    const k = s.types.get(t);
    return if (k == .nominal) k.nominal.decl.full else "";
}

/// One struct, or one variant of an enum, seen the same way.
const Rec = struct { v: ?ast.Variant, fields: []ast.StructField, tys: []S.FieldInfo };

const Maker = struct {
    s: *Sema,
    a: std.mem.Allocator,
    o: Buf = .empty,
    d: *Decl,
    trait: *Decl,
    recs: []Rec = &.{},
    is_enum: bool,

    fn w(m: *Maker, comptime f: []const u8, args: anytype) !void {
        try m.o.print(m.a, f, args);
    }
    fn fail(m: *Maker, comptime f: []const u8, args: anytype) Fault {
        return m.s.fail(m.d.item.file, m.d.item.lo, f, args);
    }
    /// The value of field `i` inside the arm or function body that `each` opened.
    fn val(m: *Maker, r: Rec, i: usize) ![]const u8 {
        if (m.is_enum) return std.fmt.allocPrint(m.a, "a{d}", .{i});
        return std.fmt.allocPrint(m.a, "x.{s}", .{r.fields[i].name});
    }
    fn open(m: *Maker, r: Rec) !void {
        if (r.v) |v| {
            try Sema.patText(m.a, &m.o, v, "a");
            try m.w(" => {{\n", .{});
        }
    }
    fn close(m: *Maker, r: Rec) !void {
        if (r.v != null) try m.w("}}\n", .{});
    }
    fn begin(m: *Maker) !void {
        try m.w("{{\n", .{});
        if (m.is_enum) try m.w("match x {{\n", .{});
    }
    fn end(m: *Maker) !void {
        if (m.is_enum) try m.w("}}\n", .{});
        try m.w("}}\n", .{});
    }
    /// `Self { a: <0>, b: <1> }` or `Self.V(<0>, <1>)`; `part` writes one value
    fn build(m: *Maker, r: Rec, ctx: anytype, comptime part: fn (*Maker, @TypeOf(ctx), Rec, usize) Fault!void) Fault!void {
        const pos = if (r.v) |v| v.positional else false;
        if (r.v) |v| try m.w("Self.{s}", .{v.name}) else try m.w("Self", .{});
        if (r.fields.len == 0 and r.v != null) return;
        try m.w("{s}", .{if (pos) "(" else " { "});
        for (r.fields, 0..) |f, i| {
            if (i > 0) try m.w(", ", .{});
            if (!pos) try m.w("{s}: ", .{f.name});
            try part(m, ctx, r, i);
        }
        try m.w("{s}", .{if (pos) ")" else " }"});
    }

    // ---- blood.eval.Reflect: compiler/eval/reflect_derive.blood ----
    // a value as the bytecode machine sees it, and back

    fn reify(m: *Maker, x: []const u8) !void {
        if (m.is_enum) try m.w("match {s} {{\n", .{x});
        for (m.recs, 0..) |r, i| {
            try m.open(r);
            for (r.fields, 0..) |f, j| if (m.is_enum) try m.w("let p{d} = blood.eval.Reflect.reify(a{d}, mut heap)?\n", .{ j, j }) else try m.w("let p{d} = blood.eval.Reflect.reify({s}.{s}, mut heap)?\n", .{ j, x, f.name });
            if (m.is_enum) try m.w("blood.eval.rf_pack_enum({d}u64, [", .{i}) else try m.w("blood.eval.rf_pack_record([", .{});
            for (r.fields, 0..) |_, j| try m.w("{s}p{d}", .{ if (j > 0) ", " else "", j });
            try m.w("], mut heap)\n", .{});
            try m.close(r);
        }
        if (m.is_enum) try m.w("}}\n", .{});
    }
    fn readPart(m: *Maker, _: void, _: Rec, i: usize) Fault!void {
        try m.w("blood.eval.Reflect.materialize(rf.items[{d}], heap)?", .{i});
    }
    fn materialize(m: *Maker) Fault!void {
        if (m.is_enum) try m.w("match blood.eval.rf_tag(v, heap)? {{\n", .{});
        for (m.recs, 0..) |r, i| {
            if (m.is_enum) try m.w("{d} => {{\n", .{i});
            try m.w("{s} blood.eval.rf_fields(v, heap, {d}u64, {s})?\n", .{ if (r.fields.len > 0) "let rf =" else "let _ =", r.fields.len, if (m.is_enum) "true" else "false" });
            try m.build(r, {}, readPart);
            try m.w("\n", .{});
            if (m.is_enum) try m.w("}}\n", .{});
        }
        if (m.is_enum) try m.w("_ => fail blood.eval.Gap {{ what: \"reflection: unknown {s} variant\" }}\n}}\n", .{m.d.full});
    }

    // ---- bind.Pack: std/bind/pack_derive.blood ----
    // Struct fields in order without tags; a variant is its index, then its fields. The real derive also
    // charges each record's size against a budget, which only decides how soon a hostile input is refused:
    // here every record costs 1.

    fn packBytes(m: *Maker, r: Rec, i: usize) ?[]const u8 {
        if (r.tys.len == 0) return null;
        const k = m.s.types.get(r.tys[i].ty);
        if (k == .buf and k.buf == T.u8_) return "buf";
        const f = flat(m.s, r.tys[i].ty);
        return if (f.shape == .vec and f.elem == T.u8_) "vec" else null;
    }
    fn unpackPart(m: *Maker, _: void, r: Rec, i: usize) Fault!void {
        if (m.packBytes(r, i)) |k| return m.w("bind.unpack_u8_{s}(bytes, mut r)?", .{k});
        try m.w("bind.Pack.unpack(bytes, mut r)?", .{});
    }
    fn pack(m: *Maker) !void {
        try m.w("fn pack(x: Self, mut out: buf<u8>) ", .{});
        try m.begin();
        for (m.recs, 0..) |r, tag| {
            try m.open(r);
            if (m.is_enum) try m.w("bind.Pack.pack({d}u64, mut out)\n", .{tag});
            for (r.fields, 0..) |_, i| {
                if (m.packBytes(r, i)) |k| {
                    try m.w("bind.pack_u8_{s}({s}, mut out)\n", .{ k, try m.val(r, i) });
                } else try m.w("bind.Pack.pack({s}, mut out)\n", .{try m.val(r, i)});
            }
            try m.close(r);
        }
        try m.end();
        try m.w("fn unpack(bytes: [u8], mut r: bind.Reader) -> Self fails {{ std.Malformed }} {{\nbind.enter_record(mut r, 1)?\ndefer bind.leave(mut r)\n", .{});
        if (!m.is_enum) {
            try m.build(m.recs[0], {}, unpackPart);
        } else {
            try m.w("let start: u64 = r.at\nlet tag: u64 = bind.Pack.unpack(bytes, mut r)?\nmatch tag {{\n", .{});
            for (m.recs, 0..) |r, tag| {
                try m.w("{d} => ", .{tag});
                try m.build(r, {}, unpackPart);
                try m.w("\n", .{});
            }
            try m.w("_ => fail std.Malformed {{ at: start }}\n}}\n", .{});
        }
        try m.w("}}\n", .{});
    }

    // ---- compiler.BirIds: compiler/derive/bir_ids.blood ----

    const Plan = struct {
        kind: enum { via, carrier, call, ext, def, read, slot, passive },
        shape: Shape = .one,
        /// `Type`, `Callee`.. for ext; `place`, `buf_read`, `atom` for carrier
        what: []const u8 = "",
        /// "false", "true" or the flag field's index
        writing: ?bool = null,
        flag: usize = 0,
        order: i64 = 0,
    };
    fn plan(m: *Maker, r: Rec, i: usize) Fault!Plan {
        const f = r.fields[i];
        const fl = flat(m.s, r.tys[i].ty);
        var p: Plan = .{ .kind = .via, .shape = fl.shape };
        if (attrOf(f.attrs, "BirIds", "order")) |x| if (x.kind == .int) {
            p.order = @intCast(x.kind.int.value);
        };
        const role = attrStr(f.attrs, "BirIds", "role");
        const access = attrStr(f.attrs, "BirIds", "access");
        const write_if = attrStr(f.attrs, "BirIds", "write_if");
        if (write_if.len > 0) {
            for (r.fields, 0..) |q, k| if (eql(u8, q.name, write_if)) {
                p.flag = k;
            };
        } else p.writing = eql(u8, access, "write");
        if (m.s.types.isInt(fl.elem)) {
            const roles = .{ .{ "type", "Type" }, .{ "layout", "Layout" }, .{ "callee", "Callee" }, .{ "quote", "Quote" }, .{ "const", "Const" } };
            inline for (roles) |x| if (eql(u8, role, x[0])) {
                p.kind = .ext;
                p.what = x[1];
                return p;
            };
            if (eql(u8, role, "reg")) {
                p.kind = if (eql(u8, access, "def")) .def else .read;
            } else if (eql(u8, role, "slot")) {
                p.kind = .slot;
            } else if (eql(u8, role, "block") or eql(u8, role, "plain")) {
                p.kind = .passive;
            } else return m.fail("field {s} has no BirIds role", .{f.name});
            return p;
        }
        const n = nameOf(m.s, fl.elem);
        const carriers = .{ .{ "compiler.BirPlace", "place" }, .{ "compiler.BirBufRead", "buf_read" }, .{ "compiler.AtomTarget", "atom" } };
        inline for (carriers) |x| if (eql(u8, n, x[0])) {
            p.kind = .carrier;
            p.what = x[1];
        };
        if (eql(u8, n, "compiler.BirCallArg")) p.kind = .call;
        return p;
    }
    /// Whether some register this value defines is inside it.
    fn hasDefs(m: *Maker, t0: Ty) Fault!bool {
        const t = flat(m.s, t0).elem;
        if (m.s.types.get(t) != .nominal) return false;
        const it = m.s.types.get(t).nominal.decl.item;
        // written by hand outside Blood's own list: may define two
        if (it.attr("derive") == null and !std.mem.startsWith(u8, m.s.types.get(t).nominal.decl.full, "std.") and !eql(u8, it.name, "BirCallArg") and try m.s.findImpl(m.trait, t, &.{}) != null) return true;
        const has = struct {
            fn f(fs: []ast.StructField) bool {
                for (fs) |x| if (eql(u8, attrStr(x.attrs, "BirIds", "access"), "def")) return true;
                return false;
            }
        }.f;
        const n = try m.s.nominal(t);
        switch (it.kind) {
            .struct_ => |fs| {
                if (has(fs)) return true;
                for (n.fields) |x| if (x.ty != t and try m.hasDefs(x.ty)) return true;
            },
            .enum_ => |vs| for (vs, n.variants) |v, vt| {
                if (has(v.fields)) return true;
                for (vt.fields) |x| if (x.ty != t and try m.hasDefs(x.ty)) return true;
            },
            else => {},
        }
        return false;
    }
    fn writingText(m: *Maker, r: Rec, p: Plan) ![]const u8 {
        if (p.writing) |x| return if (x) "true" else "false";
        return m.val(r, p.flag);
    }
    fn mapPart(m: *Maker, plans: []const Plan, r: Rec, i: usize) Fault!void {
        const v = try m.val(r, i);
        const p = plans[i];
        const table = switch (p.kind) {
            .ext => if (eql(u8, p.what, "Type")) "types" else "defs",
            .def, .read => "regs",
            .slot => "slots",
            .passive => return m.w("{s}{s}", .{ v, if (p.shape == .vec) ".clone()" else "" }),
            else => return m.w("compiler.BirIds.map_ids({s}, maps)", .{v}),
        };
        try m.w("compiler.{s}(maps.{s}, {s})", .{ switch (p.shape) {
            .one => "mapped_id",
            .opt => "mapped_optional_id",
            .vec => "mapped_ids",
        }, table, v });
    }
    fn birIds(m: *Maker) Fault!void {
        const all = try m.a.alloc([]Plan, m.recs.len);
        const sorted = try m.a.alloc([]usize, m.recs.len);
        for (m.recs, all, sorted) |r, *ps, *ix| {
            ps.* = try m.a.alloc(Plan, r.fields.len);
            ix.* = try m.a.alloc(usize, r.fields.len);
            for (ps.*, ix.*, 0..) |*p, *x, i| {
                p.* = try m.plan(r, i);
                x.* = i;
            }
            std.mem.sort(usize, ix.*, @as([]const Plan, ps.*), struct {
                fn lt(q: []const Plan, x: usize, y: usize) bool {
                    return if (q[x].order != q[y].order) q[x].order < q[y].order else x < y;
                }
            }.lt);
        }
        const sfx = struct {
            fn f(x: Shape, one: []const u8, opt: []const u8, vec: []const u8) []const u8 {
                return switch (x) {
                    .one => one,
                    .opt => opt,
                    .vec => vec,
                };
            }
        }.f;
        const Visit = enum { ext, reads, writes, locals };
        inline for (.{ .{ Visit.ext, "push_operands", "Vec<compiler.OpOperand>" }, .{ Visit.reads, "push_reads", "Vec<u32>" }, .{ Visit.writes, "push_writes", "Vec<u32>" }, .{ Visit.locals, "push_locals", "compiler.LocalOperands" } }) |vis| {
            try m.w("fn {s}(x: Self, mut out: {s}) ", .{ vis[1], vis[2] });
            try m.begin();
            for (m.recs, all, sorted) |r, ps, ix| {
                try m.open(r);
                for (ix) |i| {
                    const p = ps[i];
                    const v = try m.val(r, i);
                    const wr = try m.writingText(r, p);
                    if (p.kind == .via or p.kind == .call or (p.kind == .carrier and vis[0] == .ext)) {
                        try m.w("compiler.BirIds.{s}({s}, mut out)\n", .{ vis[1], v });
                        continue;
                    }
                    switch (vis[0]) {
                        .ext => if (p.kind == .ext) try m.w("compiler.push_ext_{s}(mut out, compiler.BirExtRole.{s}, {s})\n", .{ sfx(p.shape, "id", "opt", "ids"), p.what, v }),
                        .reads => switch (p.kind) {
                            .read => try m.w("compiler.push_reg_{s}(mut out, {s})\n", .{ sfx(p.shape, "id", "opt", "ids"), v }),
                            .carrier => try m.w("compiler.push_{s}_reads{s}(mut out, {s})\n", .{ p.what, sfx(p.shape, "", "_opt", "_vec"), v }),
                            else => {},
                        },
                        .writes => switch (p.kind) {
                            .slot => try m.w("compiler.push_reg_{s}_if(mut out, {s}, {s})\n", .{ sfx(p.shape, "id", "opt", "ids"), wr, v }),
                            .carrier => try m.w("compiler.push_{s}_writes{s}(mut out, {s}, {s})\n", .{ p.what, sfx(p.shape, "", "_opt", "_vec"), v, wr }),
                            else => {},
                        },
                        .locals => switch (p.kind) {
                            .def => try m.w("compiler.push_local_def{s}(mut out, {s})\n", .{ sfx(p.shape, "", "_opt", "s"), v }),
                            .read => try m.w("compiler.push_local_read{s}(mut out, {s})\n", .{ sfx(p.shape, "", "_opt", "s"), v }),
                            .slot => try m.w("compiler.push_local_slot{s}(mut out, {s}, {s})\n", .{ sfx(p.shape, "", "_opt", "s"), v, wr }),
                            .carrier => try m.w("compiler.push_{s}_locals{s}(mut out, {s}, {s})\n", .{ p.what, sfx(p.shape, "", "_opt", "_vec"), v, wr }),
                            else => {},
                        },
                    }
                }
                try m.close(r);
            }
            try m.end();
        }
        try m.w("fn local_defs(x: Self) -> (Option<u32>, Option<u32>) ", .{});
        try m.begin();
        for (m.recs, all, sorted) |r, ps, ix| {
            try m.open(r);
            const D = struct { kind: enum { one, opt, via }, v: []const u8 };
            var ds: std.ArrayList(D) = .empty;
            for (ix) |i| {
                const v = try m.val(r, i);
                if (ps[i].kind == .def) try ds.append(m.a, .{ .kind = if (ps[i].shape == .one) .one else .opt, .v = v });
                if (ps[i].kind == .via and try m.hasDefs(r.tys[i].ty)) try ds.append(m.a, .{ .kind = .via, .v = v });
            }
            if (ds.items.len > 2) return m.fail("more than two registers defined", .{});
            if (ds.items.len == 0) try m.w("compiler.no_local_defs()\n", .{});
            if (ds.items.len == 1) switch (ds.items[0].kind) {
                .one => try m.w("compiler.one_local_def({s})\n", .{ds.items[0].v}),
                .opt => try m.w("compiler.one_opt_local_def({s})\n", .{ds.items[0].v}),
                .via => try m.w("compiler.BirIds.local_defs({s})\n", .{ds.items[0].v}),
            };
            if (ds.items.len == 2) {
                for (ds.items) |*q| if (q.kind == .via) {
                    q.v = try std.fmt.allocPrint(m.a, "(match compiler.BirIds.local_defs({s}) {{ (d, _) => d }})", .{q.v});
                };
                const x = ds.items[0];
                const y = ds.items[1];
                const f = if (x.kind == .one and y.kind == .one) "two_local_defs" else if (x.kind == .one) "local_def_and_opt" else if (y.kind == .one) "opt_and_local_def" else "pack_opt_local_defs";
                try m.w("compiler.{s}({s}, {s})\n", .{ f, x.v, y.v });
            }
            try m.close(r);
        }
        try m.end();
        try m.w("fn map_ids(x: Self, maps: compiler.BirIdMap) -> Self ", .{});
        try m.begin();
        for (m.recs, all) |r, ps| {
            try m.open(r);
            try m.build(r, @as([]const Plan, ps), mapPart);
            try m.w("\n", .{});
            try m.close(r);
        }
        try m.end();
        try m.w("fn map_ids_mut(mut x: Self, maps: compiler.BirIdMap) {{ x = compiler.BirIds.map_ids(x, maps) }}\n", .{});
    }

    // ---- blood.cfg.MapIds: compiler/derive/map_ids.blood ----

    fn mapIdsPart(m: *Maker, _: void, r: Rec, i: usize) Fault!void {
        const v = attrOf(r.fields[i].attrs, "MapIds", "scope");
        const scope = v != null and v.?.kind == .bool and v.?.kind.bool;
        try m.w("blood.cfg.{s}({s}, m)?", .{ if (scope) "rename_scope" else "MapIds.map_ids", try m.val(r, i) });
    }
    fn mapIds(m: *Maker) Fault!void {
        try m.w("fn map_ids(x: Self, m: blood.cfg.Renames) -> Self fails {{ blood.Unsupported }} ", .{});
        try m.begin();
        for (m.recs) |r| {
            try m.open(r);
            try m.build(r, {}, mapIdsPart);
            try m.w("\n", .{});
            try m.close(r);
        }
        try m.end();
    }

    // ---- blood.Name, std.Name: compiler/derive/name.blood, std/meta/name.blood ----

    fn text(m: *Maker, v: ast.Variant) ![]const u8 {
        const t = attrStr(v.attrs, "Name", "text");
        return if (t.len > 0) t else snake(m.a, v.name);
    }
    fn nameFn(m: *Maker) Fault!void {
        try m.w("fn name(x: Self) -> str ", .{});
        try m.begin();
        for (m.recs) |r| {
            const nested = r.fields.len == 1 and m.d.item.generics.len == 0 and try m.s.findImpl(m.trait, r.tys[0].ty, &.{}) != null;
            try m.open(r);
            if (nested) {
                try m.w("std.text.concat({s}, {s}.name(a0))\n", .{ try quoted(m.a, try std.fmt.allocPrint(m.a, "{s}: ", .{try m.text(r.v.?)})), m.trait.full });
            } else try m.w("{s}\n", .{try quoted(m.a, try m.text(r.v.?))});
            try m.close(r);
        }
        try m.end();
    }
    fn perVariant(m: *Maker, sig: []const u8, comptime key: enum { spell, name }) Fault!void {
        try m.w("{s} ", .{sig});
        try m.begin();
        for (m.recs) |r| {
            try m.open(r);
            try m.w("{s}\n", .{try quoted(m.a, if (key == .spell) attrStr(r.v.?.attrs, "Tokens", "spell") else r.v.?.name)});
            try m.close(r);
        }
        try m.end();
    }
    fn listAll(m: *Maker) Fault!void {
        try m.w("[", .{});
        for (m.recs, 0..) |r, i| try m.w("{s}{s}.{s}", .{ if (i > 0) ", " else "", m.d.full, r.v.?.name });
        try m.w("]", .{});
    }
    fn atIndex(m: *Maker) Fault!void {
        try m.w("match i {{\n", .{});
        for (m.recs, 0..) |r, i| try m.w("{d} => std.Option.Some(Self.{s})\n", .{ i, r.v.?.name });
        try m.w("_ => std.Option.None\n}} ", .{});
    }
};

/// The impl Blood's deriver for `trait` would write for `d`, or null when it is not one of these.
pub fn text(s: *Sema, d: *Decl, trait: *Decl) Fault!?[]const u8 {
    const a = s.a;
    const is_enum = d.item.kind == .enum_;
    if (!is_enum and d.item.kind != .struct_) return null;
    var m: Maker = .{ .s = s, .a = a, .d = d, .trait = trait, .is_enum = is_enum };
    try m.w("impl", .{});
    const g = d.item.generics;
    const is = struct {
        fn f(t: *Decl, n: []const u8) bool {
            return eql(u8, t.full, n);
        }
    }.f;
    const is_pack = is(trait, "bind.Pack");
    for (g, 0..) |x, i| try m.w("{s}{s}{s}{s}", .{ if (i == 0) "<" else ", ", x.name, if (is_pack) ": bind.Pack" else "", if (i + 1 == g.len) ">" else "" });
    try m.w(" {s} for {s}", .{ trait.full, d.full });
    for (g, 0..) |x, i| try m.w("{s}{s}{s}", .{ if (i == 0) "<" else ", ", x.name, if (i + 1 == g.len) ">" else "" });
    try m.w(" {{\n", .{});

    // field types are known only when nothing is generic
    const nom: ?*S.Nominal = if (g.len == 0) try s.nominal(try s.nominalTy(d, &.{}, d.item.file, d.item.lo)) else null;
    if (is_enum) {
        const vs = d.item.kind.enum_;
        m.recs = try a.alloc(Rec, vs.len);
        for (vs, m.recs, 0..) |v, *r, i| r.* = .{ .v = v, .fields = v.fields, .tys = if (nom) |n| n.variants[i].fields else &.{} };
    } else {
        m.recs = try a.alloc(Rec, 1);
        m.recs[0] = .{ .v = null, .fields = d.item.kind.struct_, .tys = if (nom) |n| n.fields else &.{} };
    }

    if (is_pack) {
        try m.pack();
    } else if (is(trait, "blood.eval.Reflect")) {
        try m.w("fn reify(x: Self, mut heap: blood.eval.Heap) -> blood.eval.Val fails {{ blood.eval.Gap }} {{\n", .{});
        try m.reify("x");
        try m.w("}}\nfn materialize(v: blood.eval.Val, heap: blood.eval.Heap) -> Self fails {{ blood.eval.Gap }} {{\n", .{});
        try m.materialize();
        try m.w("}}\n", .{});
    } else if (is(trait, "compiler.BirIds")) {
        if (nom == null) return null;
        try m.birIds();
    } else if (is(trait, "blood.cfg.MapIds")) {
        try m.mapIds();
    } else if (is(trait, "std.arena.Ordinal") and !is_enum) {
        const f = m.recs[0].fields[0];
        try m.w("fn of(value: u64) -> Self {{ Self {{ {s}: value.to_{s}() }} }}\nfn index(id: Self) -> u64 {{ id.{s}.to_u64() }}\n", .{ f.name, if (nom) |n| s.tyName(n.fields[0].ty) else "u32", f.name });
    } else if (!is_enum) {
        return null;
    } else if (is(trait, "blood.Name") or is(trait, "std.Name")) {
        try m.nameFn();
    } else if (is(trait, "blood.VariantName")) {
        try m.perVariant("fn variant_name(x: Self) -> str", .name);
    } else if (is(trait, "blood.Tokens")) {
        try m.perVariant("fn spelling(x: Self) -> str", .spell);
    } else if (is(trait, "blood.codec.WireOrdinal")) {
        try m.w("fn wire_ordinal(x: Self) -> u64 {{ stage0_tag(x).to_u64() }}\n", .{});
    } else if (is(trait, "std.EnumTag")) {
        try m.w("fn tag(x: Self) -> u64 {{ stage0_tag(x).to_u64() }}\n", .{});
    } else if (is(trait, "blood.codec.WireValues")) {
        try m.w("fn wire_values() -> Vec<Self> {{ ", .{});
        try m.listAll();
        try m.w(" }}\n", .{});
    } else if (is(trait, "std.BitFlags")) {
        const n = m.recs.len;
        const all: u64 = if (n >= 64) std.math.maxInt(u64) else (@as(u64, 1) << @intCast(n)) - 1;
        try m.w("fn to_mask(flag: Self) -> u64 {{ 1u64 << stage0_tag(flag).to_u64() }}\nfn all_mask() -> u64 {{ {d}u64 }}\n", .{all});
    } else if (is(trait, "std.Variants")) {
        try m.w("fn count() -> u64 {{ {d}u64 }}\nfn at(i: u64) -> std.Option<Self> {{ ", .{m.recs.len});
        try m.atIndex();
        try m.w("}}\nfn values() -> std.Vec<Self> {{ ", .{});
        try m.listAll();
        try m.w(" }}\n", .{});
    } else if (is(trait, "std.arena.Ordinal")) {
        try m.w("fn of(i: u64) -> Self {{ match i {{\n", .{});
        for (m.recs, 0..) |r, i| if (i + 1 < m.recs.len) try m.w("{d} => Self.{s}\n", .{ i, r.v.?.name }) else try m.w("_ => Self.{s}\n", .{r.v.?.name});
        try m.w("}} }}\nfn index(id: Self) -> u64 {{ stage0_tag(id).to_u64() }}\n", .{});
    } else if (is(trait, "std.FromName")) {
        try m.w("fn from_name(text: str) -> std.Option<Self> {{ match text {{\n", .{});
        for (m.recs) |r| try m.w("{s} => std.Option.Some(Self.{s})\n", .{ try quoted(a, try m.text(r.v.?)), r.v.?.name });
        try m.w("_ => std.Option.None\n}} }}\n", .{});
    } else return null;
    try m.w("}}\n", .{});
    return m.o.items;
}

/// `@derive(std.SoA) struct T` defines `struct T.SoA`, one `Vec` per field, and the few operations
/// the compiler asks of it: std/soa.blood. The rest (views, iteration, removal) is not written here.
pub fn forStruct(s: *Sema, d: *Decl, trait: *Decl) Fault![]const *ast.Item {
    const a = s.a;
    if (!eql(u8, trait.full, "std.SoA") or d.item.kind != .struct_ or d.item.generics.len > 0) return &.{};
    const fields = d.item.kind.struct_;
    const name = d.item.name;
    var o: Buf = .empty;
    try o.print(a, "priv struct {s}.SoA {{\n", .{name});
    for (fields) |f| try o.print(a, "{s}: std.Vec<u8>\n", .{f.name});
    try o.print(a, "}}\nfn {s}.SoA.with_capacity(cap: u64) -> {s}.SoA {{ {s}.SoA {{ ", .{ name, name, name });
    for (fields) |f| try o.print(a, "{s}: std.Vec.with_capacity(cap), ", .{f.name});
    try o.print(a, "}} }}\nfn {s}.SoA.push(mut s: {s}.SoA, move x: {s}) {{\n", .{ name, name, name });
    for (fields) |f| try o.print(a, "s.{s}.push(x.{s})\n", .{ f.name, f.name });
    try o.print(a, "}}\nfn {s}.SoA.len(s: {s}.SoA) -> u64 {{ s.{s}.len() }}\n", .{ name, name, fields[0].name });
    var ps = parse.Parser.init(a, o.items, d.item.file) catch return s.fail(d.item.file, d.item.lo, "derived SoA for {s}", .{d.full});
    var items: std.ArrayList(*ast.Item) = .empty;
    ps.parseFile(&items) catch |e| {
        if (e == error.OutOfMemory) return error.OutOfMemory;
        return s.fail(d.item.file, d.item.lo, "derived SoA for {s} does not parse: {s}\n{s}", .{ d.full, ps.err_msg, o.items });
    };
    for (items.items) |it| it.ns = d.item.ns;
    for (items.items[0].kind.struct_, fields) |*col, f| {
        const args = try a.alloc(*ast.Type, 1);
        args[0] = f.ty;
        col.ty.kind = .{ .path = .{ .name = "std.Vec", .args = args } };
    }
    return items.items;
}

/// `@derive(Trait) fn f(..)` defines `Trait_for_f` beside `f`.
pub fn forFunction(s: *Sema, d: *Decl, trait: *Decl) Fault!?*ast.Item {
    const a = s.a;
    const f = &d.item.kind.func;
    var o: Buf = .empty;
    const p = f.params;
    if (p.len == 0) return null;
    const env = s.declEnv(d);
    if (eql(u8, trait.full, "blood.eval.Reflect")) return try finish(s, d, trait, try reflectFn(s, d, trait), p);
    if (eql(u8, trait.full, "blood.eval.MetaCatalog")) return try finish(s, d, trait, try catalog(s, d), p);
    const target = (try s.look(&env, if (p[0].ty.kind == .path) p[0].ty.kind.path.name else return null)) orelse return null;
    if (target.decl.item.kind != .enum_) return null;
    var params = f.params;
    try o.appendSlice(a, "fn f() {\n");
    if (eql(u8, trait.full, "blood.codec.WireOrdinal")) {
        try o.print(a, "stage0_tag({s}).to_u64()\n", .{p[0].name});
    } else if (eql(u8, trait.full, "blood.codec.WireValues")) {
        params = &.{};
        try o.appendSlice(a, "[");
        for (target.decl.item.kind.enum_, 0..) |v, i| try o.print(a, "{s}{s}.{s}", .{ if (i > 0) ", " else "", target.decl.full, v.name });
        try o.appendSlice(a, "]\n");
    } else if (eql(u8, trait.full, "blood.Tokens")) {
        try tokens(s, &o, target.decl, p);
    } else return null;
    try o.appendSlice(a, "}\n");
    return try finish(s, d, trait, o.items, params);
}

fn finish(s: *Sema, d: *Decl, trait: *Decl, body: []const u8, params: []ast.Param) Fault!*ast.Item {
    const a = s.a;
    var ps = parse.Parser.init(a, body, d.item.file) catch return s.fail(d.item.file, d.item.lo, "derived function for {s}", .{d.full});
    var items: std.ArrayList(*ast.Item) = .empty;
    ps.parseFile(&items) catch |e| {
        if (e == error.OutOfMemory) return error.OutOfMemory;
        return s.fail(d.item.file, d.item.lo, "derived function for {s} does not parse: {s}\n{s}", .{ d.full, ps.err_msg, body });
    };
    const it = try a.create(ast.Item);
    it.* = d.item.*;
    it.attrs = &.{};
    const base = d.item.name[0 .. d.item.name.len - d.leaf.len];
    it.name = try std.fmt.allocPrint(a, "{s}{s}_for_{s}", .{ base, last(trait.full), d.leaf });
    it.kind.func.params = params;
    it.kind.func.body = items.items[0].kind.func.body;
    return it;
}

fn records(s: *Sema, d: *Decl) Fault![]Rec {
    const nom = try s.nominal(try s.nominalTy(d, &.{}, d.item.file, d.item.lo));
    if (d.item.kind == .struct_) {
        const r = try s.a.alloc(Rec, 1);
        r[0] = .{ .v = null, .fields = d.item.kind.struct_, .tys = nom.fields };
        return r;
    }
    const r = try s.a.alloc(Rec, d.item.kind.enum_.len);
    for (d.item.kind.enum_, r, 0..) |v, *x, i| x.* = .{ .v = v, .fields = v.fields, .tys = nom.variants[i].fields };
    return r;
}

/// `fn f(x: T, mut heap: Heap) -> Val` packs a `T`; `fn f(v: Val, heap: Heap) -> T` reads one
fn reflectFn(s: *Sema, d: *Decl, trait: *Decl) Fault![]const u8 {
    const f = &d.item.kind.func;
    const packs = f.params[1].access == .mut;
    const t = if (packs) f.params[0].ty else f.ret.?;
    const target = (try s.look(&s.declEnv(d), t.kind.path.name)).?.decl;
    var m: Maker = .{ .s = s, .a = s.a, .d = target, .trait = trait, .is_enum = target.item.kind == .enum_, .recs = try records(s, target) };
    try m.w("fn f() {{\n", .{});
    if (packs) try m.reify(f.params[0].name) else try m.materialize();
    try m.w("}}\n", .{});
    const o = m.o.items;
    // outside an impl there is no `Self`
    return std.mem.replaceOwned(u8, s.a, o, "Self", target.full);
}

/// The layout of the types a deriver receives and returns, as a table: compiler/eval/meta_adapt.blood.
const Catalog = struct {
    s: *Sema,
    d: *Decl,
    types: std.ArrayList([]const u8) = .empty,
    structs: std.ArrayList([]const u8) = .empty,
    enums: std.ArrayList([]const u8) = .empty,
    seen: std.AutoHashMapUnmanaged(Ty, u32) = .empty,

    fn put(c: *Catalog, t: Ty, comptime f: []const u8, args: anytype) !u32 {
        const id: u32 = @intCast(c.types.items.len);
        try c.types.append(c.s.a, try std.fmt.allocPrint(c.s.a, "blood.eval.MaTy." ++ f, args));
        try c.seen.put(c.s.a, t, id);
        return id;
    }
    fn lower(c: *Catalog, t: Ty) Fault!u32 {
        const s = c.s;
        if (c.seen.get(t)) |x| return x;
        const f = flat(s, t);
        if (f.shape != .one) {
            const e = try c.lower(f.elem);
            return if (f.shape == .vec) c.put(t, "Vec {{ elem: {d}u32 }}", .{e}) else c.put(t, "Option {{ elem: {d}u32 }}", .{e});
        }
        switch (s.types.get(t)) {
            .unit => return c.put(t, "Unit", .{}),
            .bool => return c.put(t, "Bool", .{}),
            .str => return c.put(t, "Str", .{}),
            .int => |k| {
                const up = try std.ascii.allocUpperString(s.a, @tagName(k));
                return c.put(t, "Scalar {{ kind: compiler.scalar_tag(blood.codec.scalar_row(std.meta.Scalar.{s}).bir).to_u8() }}", .{up});
            },
            .float => |k| {
                const up = try std.ascii.allocUpperString(s.a, @tagName(k));
                return c.put(t, "Scalar {{ kind: compiler.scalar_tag(blood.codec.scalar_row(std.meta.Scalar.{s}).bir).to_u8() }}", .{up});
            },
            .nominal => |n| {
                const recs = try records(s, n.decl);
                const en = n.decl.item.kind == .enum_;
                const all = if (en) &c.enums else &c.structs;
                const at = all.items.len;
                try all.append(s.a, "");
                const id = if (en) try c.put(t, "Enum {{ id: {d}u32 }}", .{at}) else try c.put(t, "Struct {{ id: {d}u32 }}", .{at});
                var o: Buf = .empty;
                try o.print(s.a, "blood.eval.{s} {{ name: \"{s}\", ", .{ if (en) "MaEnum" else "MaStruct", n.decl.full });
                if (en) try o.appendSlice(s.a, "variants: [");
                for (recs) |r| {
                    if (r.v) |v| try o.print(s.a, "blood.eval.MaVariant {{ name: \"{s}\", ", .{v.name});
                    try o.appendSlice(s.a, "fields: [");
                    for (r.fields, r.tys) |x, y| {
                        const ft = try c.lower(y.ty);
                        try o.print(s.a, "blood.eval.MaField {{ name: \"{s}\", ty: {d}u32, def: blood.eval.MaDefault.", .{ x.name, ft });
                        const shape = flat(s, y.ty).shape;
                        if (x.default) |e| switch (e.kind) {
                            .int => |v| try o.print(s.a, "Bits {{ value: {d}u64 }}", .{if (v.neg) 0 -% v.value else v.value}),
                            .bool => |v| try o.print(s.a, "Bool {{ value: {} }}", .{v}),
                            .str => |v| try o.print(s.a, "Str {{ value: {s} }}", .{try quoted(s.a, v)}),
                            else => try o.appendSlice(s.a, if (shape == .vec) "EmptyVec" else if (shape == .opt) "OptionNone" else "Required"),
                        } else try o.appendSlice(s.a, "Required");
                        try o.appendSlice(s.a, " }, ");
                    }
                    try o.appendSlice(s.a, if (r.v != null) "] }, " else "]");
                }
                try o.appendSlice(s.a, if (en) "] }" else " }");
                all.items[at] = o.items;
                return id;
            },
            else => return s.fail(c.d.item.file, c.d.item.lo, "MetaCatalog of {s}", .{s.tyName(t)}),
        }
    }
};
fn catalog(s: *Sema, d: *Decl) Fault![]const u8 {
    var c: Catalog = .{ .s = s, .d = d };
    var ids: [3]u32 = undefined;
    const env = s.declEnv(d);
    for (d.item.kind.func.params, &ids) |p, *id| id.* = try c.lower(try s.ty(&env, p.ty));
    var o: Buf = .empty;
    try o.appendSlice(s.a, "fn f() {\nblood.eval.MaCatalog { ");
    inline for (.{ .{ "types", &c.types }, .{ "structs", &c.structs }, .{ "enums", &c.enums } }) |x| {
        try o.print(s.a, "{s}: [", .{x[0]});
        for (x[1].items) |t| try o.print(s.a, "{s},\n", .{t});
        try o.appendSlice(s.a, "], ");
    }
    try o.print(s.a, "schema_ty: {d}u32, plan_ty: {d}u32, refused_ty: {d}u32 }}\n}}\n", .{ ids[0], ids[1], ids[2] });
    return o.items;
}

/// The keyword tables: compiler/syntax/parse/token/derive.blood. `Tok` variants with a field name the
/// families; each family is an enum whose variants carry their spelling.
fn tokens(s: *Sema, o: *Buf, tok: *Decl, p: []ast.Param) Fault!void {
    const a = s.a;
    const Entry = struct { text: []const u8, make: []const u8 };
    var all: std.ArrayList(Entry) = .empty;
    const env = s.declEnv(tok);
    for (tok.item.kind.enum_) |k| {
        if (k.fields.len == 0) continue;
        const fam = (try s.look(&env, k.fields[0].ty.kind.path.name)).?.decl;
        for (fam.item.kind.enum_) |v| {
            const t = attrStr(v.attrs, "Tokens", "spell");
            if (t.len == 0) return s.fail(fam.item.file, fam.item.lo, "{s}.{s} has no spelling", .{ fam.full, v.name });
            try all.append(a, .{ .text = t, .make = try std.fmt.allocPrint(a, "{s}.{s} {{ {s}: {s}.{s} }}", .{ tok.full, k.name, k.fields[0].name, fam.full, v.name }) });
        }
    }
    // longest first
    std.mem.sort(Entry, all.items, {}, struct {
        fn lt(_: void, x: Entry, y: Entry) bool {
            return x.text.len > y.text.len;
        }
    }.lt);
    const isWord = struct {
        fn f(c: u8) bool {
            return std.ascii.isAlphanumeric(c) or c == '_' or c >= 128;
        }
    }.f;
    if (p.len == 4) {
        const bytes = p[1].name;
        const at = p[2].name;
        const len = p[3].name;
        try o.print(a, "if {s} > {s}.len || {s}.len - {s} < {s} {{ return {s}.Word }}\nmatch {s} {{\n", .{ at, bytes, bytes, at, len, tok.full, len });
        var i: usize = 0;
        while (i < all.items.len) {
            const n = all.items[i].text.len;
            try o.print(a, "{d} => {{\n", .{n});
            while (i < all.items.len and all.items[i].text.len == n) : (i += 1) {
                const e = all.items[i];
                if (!isWord(e.text[0])) continue;
                try o.appendSlice(a, "if ");
                for (e.text, 0..) |c, k| try o.print(a, "{s}{s}[{s} + {d}u64] == {d}u8", .{ if (k > 0) " && " else "", bytes, at, k, c });
                try o.print(a, " {{ return {s} }}\n", .{e.make});
            }
            try o.appendSlice(a, "}\n");
        }
        try o.print(a, "_ => ()\n}}\n{s}.Word\n", .{tok.full});
        return;
    }
    const first = p[1].name;
    const src = p[2].name;
    const at = p[3].name;
    const end = p[4].name;
    try o.print(a, "if {s} >= {s} || {s} > {s}.len {{ return Option.None }}\nmatch {s} {{\n", .{ at, end, end, src, first });
    for (0..256) |c| {
        var any = false;
        for (all.items) |e| if (e.text[0] == c) {
            if (!any) try o.print(a, "{d} => {{\n", .{c});
            any = true;
            const n = e.text.len;
            try o.print(a, "if {s} - {s} >= {d}u64", .{ end, at, n });
            for (e.text[1..], 1..) |x, k| try o.print(a, " && {s}[{s} + {d}u64] == {d}u8", .{ src, at, k, x });
            if (isWord(@intCast(c))) try o.print(a, " && ({s} - {s} == {d}u64 || blood.lex_word_byte({s}[{s} + {d}u64]) == false)", .{ end, at, n, src, at, n });
            try o.print(a, " {{ return Option.Some {{ value: blood.FixedToken {{ width: {d}u64, kind: {s} }} }} }}\n", .{ n, e.make });
        };
        if (any) try o.appendSlice(a, "}\n");
    }
    try o.appendSlice(a, "_ => ()\n}\nOption.None\n");
}
