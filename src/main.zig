//! stage0: a Blood v0.0.19 compiler in Zig, written to build the real one from source.
//!   stage0 parse PATH...                     parse and report
//!   stage0 emit ENTRY OUT.c PATH...          compile ENTRY and all it reaches to C
//!   stage0 test WORDS OUT.c PATH...          compile the tests in files whose path has one of WORDS
const std = @import("std");
const ast = @import("ast.zig");
const parse = @import("parse.zig");
const sema = @import("sema.zig");
const body = @import("body.zig");
const T = @import("types.zig");
const rt = @embedFile("rt.h");
const prelude = "std/stage0.blood";

pub fn main(init: std.process.Init) !void {
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    if (args.len < 3) usage();
    // `stage0 test WORDS OUT.c PATH...`: every test in files whose path has one of WORDS (a,b,c)
    const tests = std.mem.eql(u8, args[1], "test");
    const emit = tests or std.mem.eql(u8, args[1], "emit");
    if (!emit and !std.mem.eql(u8, args[1], "parse")) usage();
    if (emit and args.len < 5) usage();
    var files: std.ArrayList([]const u8) = .empty;
    for (args[if (emit) 4 else 2..]) |path| try collect(init.io, a, path, &files, if (tests) args[2] else "");
    if (emit) try files.append(a, prelude);
    var ok: usize = 0;
    var lines: usize = 0;
    var items: std.ArrayList(*ast.Item) = .empty;
    const srcs = try a.alloc(sema.File, files.items.len);
    for (files.items, 0..) |path, i| {
        const src = if (path.ptr == prelude.ptr) @embedFile("prelude.blood") else try std.Io.Dir.cwd().readFileAlloc(init.io, path, a, .unlimited);
        srcs[i] = .{ .path = path, .src = src };
        lines += std.mem.count(u8, src, "\n");
        var p = parse.Parser.init(a, src, @intCast(i)) catch |e| {
            std.debug.print("{s}: {t}\n", .{ path, e });
            continue;
        };
        const from = items.items.len;
        p.parseFile(&items) catch |e| {
            if (e == error.OutOfMemory) return e;
            const at = @min(p.err_at, src.len);
            std.debug.print("{s}:{d}: {s}\n", .{ path, std.mem.count(u8, src[0..at], "\n") + 1, p.err_msg });
            continue;
        };
        // standard library files without a namespace line are in `std`
        if (std.mem.startsWith(u8, path, "std/") or std.mem.indexOf(u8, path, "/std/") != null) for (items.items[from..]) |it| {
            if (it.ns.len == 0) it.ns = "std";
        };
        ok += 1;
    }
    std.debug.print("parsed {d} of {d} files, {d} lines, {d} definitions\n", .{ ok, files.items.len, lines, items.items.len });
    if (!emit) {
        if (ok != files.items.len) std.process.exit(1);
        return;
    }
    var kept: std.ArrayList(*ast.Item) = .empty;
    for (items.items) |it| if (forLinux(it)) {
        // helpers live in any test file; only the chosen files' tests run
        if (it.kind == .test_ and tests and !hasWord(files.items[it.file], args[2])) continue;
        switch (it.kind) {
            .service => |*s| s.members = try only(a, s.members),
            .layer => |*l| l.members = try only(a, l.members),
            .impl => |*l| l.members = try only(a, l.members),
            else => {},
        }
        try kept.append(a, it);
    };
    var s: sema.Sema = .{ .a = a, .names = .{ .a = a }, .types = try T.Table.init(a), .files = srcs };
    s.load(kept.items) catch |e| {
        std.debug.print("{s}: {s}\n", .{ if (srcs.len > 0) srcs[s.err_file].path else "", s.err_msg });
        return e;
    };
    std.debug.print("{d} names, {d} declared twice\n", .{ s.names.map.count(), s.names.dups.items.len });
    if (init.environ_map.get("BL_DUPS") != null) for (s.names.dups.items) |d| std.debug.print("  {s}  {s}\n", .{ d.full, srcs[d.item.file].path });
    var g: body.Gen = .{ .a = a, .s = &s };
    g.all_std = init.environ_map.get("BL_ALL_STD") != null;
    if (tests) try g.tests(kept.items) else {
        const d = s.names.map.get(args[2]) orelse {
            std.debug.print("no definition {s}\n", .{args[2]});
            std.process.exit(1);
        };
        const entry = g.instance(.{ .item = d.item, .env = s.declEnv(d), .title = d.full }) catch |e| {
            std.debug.print("{s}\n", .{s.err_msg});
            return e;
        };
        g.entry(entry) catch |e| {
            std.debug.print("{s}\n", .{s.err_msg});
            return e;
        };
    }
    try g.run();
    // BL_PARTS=8 writes OUT.h and OUT_0.c .. OUT_7.c so the C compiler can work on them side by side
    const parts = if (init.environ_map.get("BL_PARTS")) |x| try std.fmt.parseInt(usize, x, 10) else 1;
    var out: std.ArrayList(u8) = .empty;
    if (parts > 1) try out.appendSlice(a, "#define BL_PARTS\n");
    try out.appendSlice(a, rt);
    try out.appendSlice(a, try g.typeDefs());
    try out.appendSlice(a, try g.layerStructs());
    try out.appendSlice(a, g.protos.items);
    if (parts == 1) {
        try out.appendSlice(a, g.hot.items);
        try out.appendSlice(a, g.code.items);
        try std.Io.Dir.cwd().writeFile(init.io, .{ .sub_path = args[3], .data = out.items });
    } else {
        const base = if (std.mem.endsWith(u8, args[3], ".c")) args[3][0 .. args[3].len - 2] else args[3];
        try std.Io.Dir.cwd().writeFile(init.io, .{ .sub_path = try std.fmt.allocPrint(a, "{s}.h", .{base}), .data = out.items });
        // OUT_h0.c .. OUT_h2.c hold the functions worth optimising most
        const sets = .{ .{ "", parts, g.code.items, g.cuts.items }, .{ "h", @as(usize, 3), g.hot.items, g.hot_cuts.items } };
        inline for (sets) |set| {
            var from: usize = 0;
            var c: usize = 0;
            for (0..set[1]) |i| {
                const goal = set[2].len * (i + 1) / set[1];
                while (c < set[3].len and set[3][c] < goal) c += 1;
                const to = if (i + 1 == set[1] or c >= set[3].len) set[2].len else set[3][c];
                var o: std.ArrayList(u8) = .empty;
                try o.print(a, "{s}#include \"{s}.h\"\n", .{ if (i == 0 and set[0].len == 0) "#define BL_MAIN\n" else "", std.fs.path.basename(base) });
                try o.appendSlice(a, set[2][from..to]);
                try std.Io.Dir.cwd().writeFile(init.io, .{ .sub_path = try std.fmt.allocPrint(a, "{s}_{s}{d}.c", .{ base, set[0], i }), .data = o.items });
                from = to;
            }
        }
    }
    const show = if (init.environ_map.get("BL_FAULTS")) |x| std.fmt.parseInt(usize, x, 10) catch 40 else 40;
    for (g.faults.items, 0..) |f, i| {
        if (i >= show) break;
        std.debug.print("{s}\n    in {s}\n", .{ f.msg, f.title });
    }
    std.debug.print("{d} functions, {d} not compiled, {d} types, {d} MB of C\n", .{ g.bodies, g.faults.items.len, s.types.kinds.items.len, out.items.len >> 20 });
    if (g.faults.items.len > 0) std.process.exit(3);
}

fn usage() noreturn {
    std.debug.print("usage: stage0 parse PATH...\n       stage0 emit ENTRY OUT.c PATH...\n", .{});
    std.process.exit(2);
}

/// `@target(os: "macos")` and friends: keep what applies to x86-64 Linux
fn forLinux(it: *const ast.Item) bool {
    for (it.attrs) |at| {
        if (!std.mem.eql(u8, at.path, "target")) continue;
        var os: ?bool = null;
        var arch: ?bool = null;
        for (at.args) |x| {
            if (x.value.kind != .str) continue;
            const v = x.value.kind.str;
            if (std.mem.eql(u8, x.key, "os")) os = (os orelse false) or std.mem.eql(u8, v, "linux");
            if (std.mem.eql(u8, x.key, "arch")) arch = (arch orelse false) or std.mem.eql(u8, v, "x86_64");
        }
        if (os == false or arch == false) return false;
    }
    return true;
}
fn only(a: std.mem.Allocator, xs: []*ast.Item) ![]*ast.Item {
    var out: std.ArrayList(*ast.Item) = .empty;
    for (xs) |x| if (forLinux(x)) try out.append(a, x);
    return out.items;
}

fn hasWord(path: []const u8, words: []const u8) bool {
    var it = std.mem.tokenizeScalar(u8, words, ',');
    while (it.next()) |w| if (std.mem.indexOf(u8, path, w) != null) return true;
    return false;
}

fn collect(io: std.Io, a: std.mem.Allocator, path: []const u8, out: *std.ArrayList([]const u8), words: []const u8) !void {
    if (std.mem.endsWith(u8, path, ".blood")) return out.append(a, path);
    var dir = try std.Io.Dir.cwd().openDir(io, path, .{ .iterate = true });
    defer dir.close(io);
    var w = try dir.walk(a);
    defer w.deinit();
    while (try w.next(io)) |e| if (e.kind == .file and std.mem.endsWith(u8, e.basename, ".blood") and !std.mem.eql(u8, e.basename, "package.blood") and (words.len > 0 or !(std.mem.endsWith(u8, e.basename, "_tests.blood") or std.mem.endsWith(u8, e.basename, "_spec.blood"))))
        try out.append(a, try std.fmt.allocPrint(a, "{s}/{s}", .{ path, e.path }));
    std.mem.sort([]const u8, out.items, {}, struct {
        fn lt(_: void, x: []const u8, y: []const u8) bool {
            return std.mem.lessThan(u8, x, y);
        }
    }.lt);
}
