//! Functions of Blood's own runtime that stage 0 replaces: its memory pools, its checks for memory
//! mistakes, and its worker threads. Each body uses the parameter names p0, p1, ..
const std = @import("std");

const alloc = "uint64_t a = p2 > 16 ? p2 : 16, p = (uint64_t)bl_alloc(p0 * p1 + a); return p ? (p + a - 1) & ~(a - 1) : 0;";
const cell = "uint64_t a = p1 > 16 ? p1 : 16; return ((uint64_t)bl_alloc(p0 + a) + a - 1) & ~(a - 1);";
const nothing = "return 0;";
const reserve = "if (p0->cap < p0->len || p0->cap - p0->len < p1) { bl_str n = { bl_alloc_raw((p0->len + p1) * 2), p0->len, (p0->len + p1) * 2 }; if (p0->len) memcpy(n.ptr, p0->ptr, p0->len); *p0 = n; }";

const copied = "if (!p1) return (bl_str){ 0, 0, 0 }; bl_str r = { bl_alloc_raw(p1), p1, p1 }; memcpy(r.ptr, (void *)p0, p1); return r;";

const map = std.StaticStringMap([]const u8).initComptime(.{
    .{ "std.rt.str_with_capacity", "return (bl_str){ bl_alloc_raw(p0), 0, p0 };" },
    .{ "std.rt.str_copy_bytes", copied },
    .{ "std.rt.str_small", copied },
    .{ "std.rt.str_copy_bytes_heap", copied },
    .{ "std.rt.str_reserve", reserve ++ " return 0;" },
    .{ "std.rt.str_clear", "if (p0->cap) p0->len = 0; else *p0 = (bl_str){ 0, 0, 0 }; return 0;" },
    .{ "std.rt.str_spare_begin", "$R r = { 0, 0 }; if (!p1) return r; " ++ reserve ++ " r.f_addr = (uint64_t)p0->ptr + p0->len; r.f_len = p1; return r;" },
    .{ "std.rt.str_spare_commit", "if (p2 > p0->cap - p0->len) bl_trap(\"bounds_check\"); p0->len += p2; return 0;" },
    .{ "std.rt.buf_alloc_checked_aligned", alloc },
    .{ "std.rt.buf_alloc_exact_buf_aligned", alloc },
    .{ "std.rt.buf_alloc_checked", "return (uint64_t)bl_alloc(p0 * p1);" },
    .{ "std.rt.buf_alloc_zeroed_buf", "return (uint64_t)bl_alloc(p0 * p1);" },
    .{ "std.rt.buf_free_sized", nothing },
    .{ "std.rt.buf_free_bytes", nothing },
    .{ "std.rt.cell_alloc_aligned", cell },
    .{ "std.rt.cell_alloc_native", cell },
    .{ "std.rt.cell_free_aligned", nothing },
    .{ "std.rt.cell_free_native", nothing },
    .{ "std.rt.rt_host_alloc_aligned", cell },
    .{ "std.rt.rt_host_free", nothing },
    .{ "std.rt.rt_alloc", "return (uint64_t)bl_alloc(p0 ? p0 : 1);" },
    .{ "std.rt.rt_free", nothing },
    .{ "std.rt.arena_alloc", "uint64_t a = p2 > 16 ? p2 : 16; return ((uint64_t)bl_alloc(p1 + a) + a - 1) & ~(a - 1);" },
    .{ "std.rt.buf_heap_charge", nothing },
    .{ "std.rt.buf_copy_charge", nothing },
    .{ "std.rt.trim_heap", "return false;" },
    .{ "std.rt.rt_sanitize_flags", nothing },
    // no worker threads: whoever forks a job the pool refuses runs it itself
    .{ "std.rt.pool_fork", "return false;" },
    .{ "std.rt.pool_width", "return 1;" },
    .{ "std.rt.pool_carrier_limit", "return 1;" },
    .{ "std.rt.cpu_count", "return 1;" },
});

pub fn body(title: []const u8) ?[]const u8 {
    if (!std.mem.startsWith(u8, title, "std.rt.")) return null;
    return map.get(title);
}
