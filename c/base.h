// What Zig's standard library gives the other version: strings, lists, maps, printing, errors.
// Memory is never freed. A string is a pointer and a length; `p` is null where Zig has `null`.
#pragma once
#include <setjmp.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint8_t u8;
typedef uint32_t u32;
typedef int64_t i64;
typedef uint64_t u64;

typedef struct { const char *p; size_t n; } Str;
#define S(x) ((Str){ "" x, sizeof(x) - 1 })
#define NIL ((Str){ 0, 0 })

void *alloc(size_t n); // zeroed
#define new(T) ((T *)alloc(sizeof(T)))
_Noreturn void die(const char *why);

// ---- strings ----

static inline Str cstr(const char *s) { return (Str){ s, strlen(s) }; }
static inline Str same(Str s) { return s; }
#define STR(x) _Generic((x), Str: same, char *: cstr, const char *: cstr)(x)
static inline bool eq_(Str a, Str b) { return a.n == b.n && (a.n == 0 || memcmp(a.p, b.p, a.n) == 0); }
static inline bool starts_(Str a, Str b) { return a.n >= b.n && memcmp(a.p, b.p, b.n) == 0; }
static inline bool ends_(Str a, Str b) { return a.n >= b.n && memcmp(a.p + a.n - b.n, b.p, b.n) == 0; }
bool has_(Str a, Str b);
#define eq(a, b) eq_(a, STR(b))
#define starts(a, b) starts_(a, STR(b))
#define ends(a, b) ends_(a, STR(b))
#define has(a, b) has_(a, STR(b))
/// from `lo` up to but not including `hi`
static inline Str cut(Str s, size_t lo, size_t hi) { return (Str){ s.p + lo, hi - lo }; }
static inline Str from(Str s, size_t lo) { return cut(s, lo, s.n); }
/// where `c` is, or -1
static inline i64 find(Str s, char c) { for (size_t i = 0; i < s.n; i++) if (s.p[i] == c) return (i64)i; return -1; }
static inline i64 rfind(Str s, char c) { for (size_t i = s.n; i > 0; i--) if (s.p[i - 1] == c) return (i64)i - 1; return -1; }
static inline size_t count(Str s, char c) { size_t n = 0; for (size_t i = 0; i < s.n; i++) n += s.p[i] == c; return n; }
static inline bool is_upper(int c) { return c >= 'A' && c <= 'Z'; }
static inline bool is_lower(int c) { return c >= 'a' && c <= 'z'; }
static inline bool is_digit(int c) { return c >= '0' && c <= '9'; }
static inline bool is_alnum(int c) { return is_upper(c) || is_lower(c) || is_digit(c); }
/// whole of `s` as a number: a sign, `0x` and `_` as Zig's parseInt takes them (base 0 looks at the prefix)
bool parse_u64(Str s, int base, u64 *out);
/// one more digit behind a number: false when it no longer fits
bool add_digit(u64 *v, u64 base, u64 d);

// ---- lists ----

#define LIST(T) struct { T *v; size_t n, cap; }
void *grow(void *v, size_t n, size_t *cap, size_t size);
#define push(l, ...) do { __typeof__(*(l)->v) e_ = __VA_ARGS__; if ((l)->n >= (l)->cap) (l)->v = grow((l)->v, (l)->n, &(l)->cap, sizeof *(l)->v); (l)->v[(l)->n++] = e_; } while (0)
/// a list with room for exactly `k` zeroed items, all counted
#define sized(l, k) ((l)->n = (l)->cap = (k), (l)->v = alloc((l)->n * sizeof *(l)->v))
#define EACH(T, x, l) for (__typeof__(T) *x = (l).v, *x##_end = x + (l).n; x != x##_end; x++)
typedef bool Less(const void *x, const void *y, const void *ctx);
/// keeps the order of equal items
void sort(void *v, size_t n, size_t size, Less *less, const void *ctx);

typedef LIST(char) Buf;
typedef LIST(Str) Strs;
static inline Str str(const Buf *b) { return (Str){ b->v ? b->v : "", b->n }; }
void put_(Buf *b, Str s);
#define put(b, s) put_(b, STR(s))
static inline void putch(Buf *b, char c) { push(b, c); }

// ---- printing: Zig's `{s}` `{d}` `{x}` `{c}`, and `{{` for a brace ----

typedef struct { u64 v; const char *p; char k; } Arg;
static inline Arg arg_s(Str s) { return (Arg){ s.n, s.p, 's' }; }
static inline Arg arg_c(const char *s) { return (Arg){ strlen(s), s, 's' }; }
static inline Arg arg_i(i64 v) { return (Arg){ (u64)v, 0, 'i' }; }
static inline Arg arg_u(u64 v) { return (Arg){ v, 0, 'u' }; }
#define ARG(x) _Generic((x), Str: arg_s, char *: arg_c, const char *: arg_c, int: arg_i, long: arg_i, long long: arg_i, default: arg_u)(x)
#include "args.h"
void add_(Buf *b, const char *f, const Arg *a);
Str fmt_(const char *f, const Arg *a);
#define add(b, ...) add_(b, FIRST(__VA_ARGS__), ARGS(__VA_ARGS__))
#define fmt(...) fmt_(FIRST(__VA_ARGS__), ARGS(__VA_ARGS__))
/// to standard error
#define say(...) do { Str m_ = fmt(__VA_ARGS__); fwrite(m_.p, 1, m_.n, stderr); } while (0)

// ---- maps ----

typedef struct { Str key; void *val; bool gone; } Entry;
typedef struct { Entry *e; size_t n, cap, live; u32 *at; size_t slots; } Map;
/// the value's place, or null
void **map_at(Map *m, Str key);
/// the value's place, made when missing
void **map_put(Map *m, Str key, bool *found);
void map_remove(Map *m, Str key);
static inline void *map_get(Map *m, Str key) { void **v = map_at(m, key); return v ? *v : 0; }
static inline void map_set(Map *m, Str key, void *val) { bool f; *map_put(m, key, &f) = val; }
/// numbers and pointers as a key
#define KEY(...) ((Str){ (const char *)(u64[]){ __VA_ARGS__ }, sizeof((u64[]){ __VA_ARGS__ }) })
#define P(x) ((u64)(uintptr_t)(x))

u64 wyhash(u64 seed, Str s);

// ---- errors ----
// fail() goes back to the innermost guard:
//     Guard g; guard(&g);
//     if (!setjmp(g.at)) { ..; unguard(&g); } else { it failed }

typedef struct Guard { jmp_buf at; struct Guard *up; } Guard;
extern Guard *guards;
static inline void guard(Guard *g) { g->up = guards; guards = g; }
static inline void unguard(Guard *g) { guards = g->up; }
_Noreturn static inline void throw(void) { Guard *g = guards; if (!g) die("error outside a guard"); guards = g->up; longjmp(g->at, 1); }

/// `s` with every `what` replaced
Str replace(Str s, Str what, Str with);
