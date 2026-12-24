//! Interned types. A `Ty` is an index; equal types have equal indexes.
const std = @import("std");
const ast = @import("ast.zig");
const Decl = @import("names.zig").Decl;

pub const Ty = u32;

pub const Int = enum { i8, i16, i32, i64, u8, u16, u32, u64 };
pub const Float = enum { f16, f32, f64 };

pub const Kind = union(enum) {
    unit,
    never,
    bool,
    int: Int,
    float: Float,
    str,
    /// a literal nobody has given a type yet
    lit_int,
    lit_float,
    /// struct, enum
    nominal: struct { decl: *Decl, args: []const Ty },
    slice: Ty,
    array: struct { elem: Ty, len: u64 },
    tuple: []const Ty,
    closure: Sig,
    func: Sig,
    view: Ty,
    buf: Ty,
    simd: struct { lane: Ty, width: u32 },
    /// several possible failures: which one, and a pointer to it
    row: []const Ty,
};
pub const Param = struct { access: ast.Access, ty: Ty };
pub const Sig = struct { params: []const Param, ret: Ty, fails: bool };

pub const unit: Ty = 0;
pub const never: Ty = 1;
pub const bool_: Ty = 2;
pub const str: Ty = 3;
pub const lit_int: Ty = 4;
pub const lit_float: Ty = 5;
pub const u8_: Ty = 6;
pub const u16_: Ty = 7;
pub const u32_: Ty = 8;
pub const u64_: Ty = 9;
pub const i8_: Ty = 10;
pub const i16_: Ty = 11;
pub const i32_: Ty = 12;
pub const i64_: Ty = 13;
pub const f16_: Ty = 14;
pub const f32_: Ty = 15;
pub const f64_: Ty = 16;

pub const Table = struct {
    a: std.mem.Allocator,
    kinds: std.ArrayList(Kind) = .empty,
    map: std.StringHashMapUnmanaged(Ty) = .empty,

    pub fn init(a: std.mem.Allocator) !Table {
        var t: Table = .{ .a = a };
        const firsts = [_]Kind{ .unit, .never, .bool, .str, .lit_int, .lit_float, .{ .int = .u8 }, .{ .int = .u16 }, .{ .int = .u32 }, .{ .int = .u64 }, .{ .int = .i8 }, .{ .int = .i16 }, .{ .int = .i32 }, .{ .int = .i64 }, .{ .float = .f16 }, .{ .float = .f32 }, .{ .float = .f64 } };
        for (firsts) |k| _ = try t.intern(k);
        return t;
    }

    pub fn get(t: *const Table, ty: Ty) Kind {
        return t.kinds.items[ty];
    }

    pub fn intern(t: *Table, k: Kind) error{OutOfMemory}!Ty {
        var buf: [4096]u8 = undefined;
        var w: std.ArrayList(u8) = .initBuffer(&buf);
        const put = struct {
            fn n(l: *std.ArrayList(u8), v: u64) void {
                l.appendSliceAssumeCapacity(std.mem.asBytes(&v));
            }
            fn sig(l: *std.ArrayList(u8), s: Sig) void {
                n(l, s.params.len);
                for (s.params) |p| n(l, p.ty * 4 + @intFromEnum(p.access));
                n(l, s.ret);
                n(l, @intFromBool(s.fails));
            }
        };
        w.appendAssumeCapacity(@intFromEnum(std.meta.activeTag(k)));
        switch (k) {
            .unit, .never, .bool, .str, .lit_int, .lit_float => {},
            .int => |i| put.n(&w, @intFromEnum(i)),
            .float => |i| put.n(&w, @intFromEnum(i)),
            .nominal => |x| {
                put.n(&w, @intFromPtr(x.decl));
                for (x.args) |y| put.n(&w, y);
            },
            .slice, .view, .buf => |x| put.n(&w, x),
            .array => |x| {
                put.n(&w, x.elem);
                put.n(&w, x.len);
            },
            .tuple, .row => |x| for (x) |y| put.n(&w, y),
            .closure, .func => |x| put.sig(&w, x),
            .simd => |x| {
                put.n(&w, x.lane);
                put.n(&w, x.width);
            },
        }
        const got = try t.map.getOrPut(t.a, w.items);
        if (got.found_existing) return got.value_ptr.*;
        got.key_ptr.* = try t.a.dupe(u8, w.items);
        const id: Ty = @intCast(t.kinds.items.len);
        got.value_ptr.* = id;
        var own = k;
        switch (own) {
            .nominal => |*x| x.args = try t.a.dupe(Ty, x.args),
            .tuple, .row => |*x| x.* = try t.a.dupe(Ty, x.*),
            .closure, .func => |*x| x.params = try t.a.dupe(Param, x.params),
            else => {},
        }
        try t.kinds.append(t.a, own);
        return id;
    }

    pub fn isInt(t: *const Table, ty: Ty) bool {
        _ = t;
        return ty >= u8_ and ty <= i64_;
    }
    pub fn isUnsigned(t: *const Table, ty: Ty) bool {
        _ = t;
        return ty >= u8_ and ty <= u64_;
    }
    pub fn isFloat(t: *const Table, ty: Ty) bool {
        _ = t;
        return ty >= f16_ and ty <= f64_;
    }
    pub fn isLit(t: *const Table, ty: Ty) bool {
        _ = t;
        return ty == lit_int or ty == lit_float;
    }
    pub fn bits(t: *const Table, ty: Ty) u32 {
        _ = t;
        return switch (ty) {
            u8_, i8_ => 8,
            u16_, i16_, f16_ => 16,
            u32_, i32_, f32_ => 32,
            else => 64,
        };
    }
    /// through any number of views
    pub fn strip(t: *const Table, ty: Ty) Ty {
        var x = ty;
        while (true) switch (t.get(x)) {
            .view => |i| x = i,
            else => return x,
        };
    }

    pub fn name(t: *const Table, a: std.mem.Allocator, ty: Ty) []const u8 {
        var out: std.ArrayList(u8) = .empty;
        t.write(a, &out, ty) catch return "?";
        return out.items;
    }
    fn write(t: *const Table, a: std.mem.Allocator, out: *std.ArrayList(u8), ty: Ty) error{OutOfMemory}!void {
        switch (t.get(ty)) {
            .unit => try out.appendSlice(a, "()"),
            .int => |i| try out.appendSlice(a, @tagName(i)),
            .float => |i| try out.appendSlice(a, @tagName(i)),
            .nominal => |x| {
                try out.appendSlice(a, x.decl.full);
                if (x.args.len > 0) try t.list(a, out, "<", x.args, ">");
            },
            .slice => |x| try t.list(a, out, "[", &.{x}, "]"),
            .view => |x| try t.list(a, out, "view ", &.{x}, ""),
            .buf => |x| try t.list(a, out, "buf<", &.{x}, ">"),
            .array => |x| {
                try t.list(a, out, "[", &.{x.elem}, "; ");
                try out.print(a, "{d}]", .{x.len});
            },
            .tuple => |x| try t.list(a, out, "(", x, ")"),
            .row => |x| try t.list(a, out, "fails{", x, "}"),
            .closure, .func => |x| {
                try out.appendSlice(a, if (t.get(ty) == .func) "fn(" else "(");
                for (x.params, 0..) |p, i| {
                    if (i > 0) try out.appendSlice(a, ", ");
                    if (p.access != .view) try out.print(a, "{s} ", .{@tagName(p.access)});
                    try t.write(a, out, p.ty);
                }
                try out.appendSlice(a, ") -> ");
                try t.write(a, out, x.ret);
                if (x.fails) try out.appendSlice(a, " fails E");
            },
            .simd => |x| {
                try t.list(a, out, "simd<", &.{x.lane}, ", ");
                try out.print(a, "{d}>", .{x.width});
            },
            else => try out.appendSlice(a, @tagName(t.get(ty))),
        }
    }
    fn list(t: *const Table, a: std.mem.Allocator, out: *std.ArrayList(u8), l: []const u8, xs: []const Ty, r: []const u8) !void {
        try out.appendSlice(a, l);
        for (xs, 0..) |x, i| {
            if (i > 0) try out.appendSlice(a, ", ");
            try t.write(a, out, x);
        }
        try out.appendSlice(a, r);
    }
};
