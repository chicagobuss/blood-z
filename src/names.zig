//! Every definition by its full name, and what a written name means from inside a namespace.
//! Follows compiler/resolve/names.blood (`lookup`) and compiler/syntax/surface.blood (`declared_binding`).
const std = @import("std");
const ast = @import("ast.zig");

pub const Decl = struct {
    item: *ast.Item,
    ns: []const u8,
    bind_ns: []const u8,
    leaf: []const u8,
    full: []const u8,
    id: u32,
    /// service ops, trait ops and layer ops hang off their owner
    owner: ?*Decl = null,
};

pub const Impl = struct { item: *ast.Item, trait: *Decl, ns: []const u8, derived: bool = false };

pub const Names = struct {
    a: std.mem.Allocator,
    map: std.StringHashMapUnmanaged(*Decl) = .empty,
    prelude: std.StringHashMapUnmanaged(*Decl) = .empty,
    /// private names two packages both declare: found through the file that asks
    dups: std.ArrayList(*Decl) = .empty,
    count: u32 = 0,

    pub fn join(n: *Names, x: []const u8, y: []const u8) ![]const u8 {
        if (x.len == 0) return y;
        return std.fmt.allocPrint(n.a, "{s}.{s}", .{ x, y });
    }

    pub fn add(n: *Names, item: *ast.Item) !*Decl {
        const d = try n.a.create(Decl);
        d.* = .{ .item = item, .ns = item.ns, .bind_ns = item.ns, .leaf = item.name, .full = "", .id = n.count };
        n.count += 1;
        if (std.mem.lastIndexOfScalar(u8, item.name, '.')) |dot| {
            const owner = item.name[0..dot];
            d.leaf = item.name[dot + 1 ..];
            const local = item.ns.len > 0 and std.ascii.isUpper(owner[0]);
            d.bind_ns = if (local) try n.join(item.ns, owner) else owner;
        }
        d.full = try n.join(d.bind_ns, d.leaf);
        const got = try n.map.getOrPut(n.a, d.full);
        if (got.found_existing) {
            try n.dups.append(n.a, d);
        } else got.value_ptr.* = d;
        if (item.attr("prelude") != null) try n.prelude.put(n.a, d.leaf, d);
        return d;
    }

    /// `fn st_Foo.get` beside `struct st_Foo`: a lowercase owner declared in the same namespace.
    /// Run once every file is in.
    pub fn settleLocals(n: *Names, all: []const *Decl) !void {
        for (all) |d| {
            const dot = std.mem.lastIndexOfScalar(u8, d.item.name, '.') orelse continue;
            const owner = d.item.name[0..dot];
            if (d.ns.len == 0 or std.ascii.isUpper(owner[0])) continue;
            if (std.mem.indexOfScalar(u8, owner, '.') != null) continue;
            const full_owner = try n.join(d.ns, owner);
            const od = n.map.get(full_owner) orelse continue;
            if (od.item.kind != .struct_ and od.item.kind != .enum_) continue;
            if (n.map.get(d.full) == d) _ = n.map.remove(d.full);
            d.bind_ns = full_owner;
            d.full = try n.join(full_owner, d.leaf);
            try n.map.put(n.a, d.full, d);
        }
    }

    pub fn get(n: *Names, file: u32, full: []const u8) ?*Decl {
        const d = n.map.get(full) orelse return null;
        if (n.dups.items.len > 0 and d.item.file != file) {
            for (n.dups.items) |x| if (x.item.file == file and std.mem.eql(u8, x.full, full)) return x;
        }
        return d;
    }

    pub const Hit = struct { decl: *Decl, rest: []const u8 };
    pub const From = struct { ns: []const u8, bind_ns: []const u8, file: u32 };

    /// The longest head of `path` that names a definition, and what is left of it.
    pub fn lookup(n: *Names, from: From, path: []const u8) !?Hit {
        var end = path.len;
        while (true) {
            const head = path[0..end];
            if (try n.exact(from, head, path)) |d| return .{ .decl = d, .rest = if (end < path.len) path[end + 1 ..] else "" };
            end = std.mem.lastIndexOfScalar(u8, head, '.') orelse return null;
        }
    }

    fn exact(n: *Names, from: From, head: []const u8, path: []const u8) !?*Decl {
        var buf: [1024]u8 = undefined;
        const absolute = std.mem.startsWith(u8, path, "std.");
        if (!absolute) {
            if (n.get(from.file, try std.fmt.bufPrint(&buf, "{s}.{s}", .{ from.ns, head }))) |d| return d;
            const dotted = std.mem.indexOfScalar(u8, head, '.') != null;
            if (!dotted and from.bind_ns.len > 0)
                if (n.get(from.file, try std.fmt.bufPrint(&buf, "{s}.{s}", .{ from.bind_ns, head }))) |d| return d;
        }
        if (n.get(from.file, head)) |d| return d;
        if (!absolute) {
            const dot = std.mem.indexOfScalar(u8, head, '.') orelse return n.prelude.get(head);
            if (n.prelude.get(head[0..dot])) |p| {
                if (n.get(from.file, try std.fmt.bufPrint(&buf, "{s}.{s}", .{ p.full, head[dot + 1 ..] }))) |d| return d;
            }
        }
        return null;
    }
};
