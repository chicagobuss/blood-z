/* What every program stage 0 writes starts with. */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <stdlib.h>
#include <stdio.h>
#include <errno.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <linux/futex.h>
#include <execinfo.h>

typedef uint8_t bl_unit;
typedef struct { uint8_t *ptr; uint64_t len, cap; } bl_str; /* cap 0: borrowed bytes, copied on the first push */
typedef struct { uint8_t *ptr; uint64_t len, cap; } bl_buf;
typedef void *bl_fn;
typedef struct { bl_fn fn; void **env; } bl_clo;
typedef struct { uint32_t code; void *ptr; } bl_err;
typedef struct { void *st; bl_fn *vt; } bl_ev;

/* one C file, or several that share these */
#ifdef BL_PARTS
#define BL_FN
#define BL_EXT extern
#ifdef BL_MAIN
#define BL_VAR
#else
#define BL_VAR extern
#endif
#else
#define BL_FN static
#define BL_EXT static
#define BL_VAR static
#endif

BL_VAR _Thread_local void *bl_fail;
BL_VAR uint64_t bl_heap_count, bl_heap_total;
BL_VAR int bl_argc; BL_VAR char **bl_argv;

__attribute__((noreturn, cold, noinline)) static void bl_trap(const char *why) {
    fflush(stdout);
    fprintf(stderr, "trap: %s\n", why);
    if (getenv("BL_TRACE")) { void *f[64]; int n = backtrace(f, 64); backtrace_symbols_fd(f, n, 2); }
    exit(134);
}
__attribute__((noreturn, cold, noinline)) static void bl_missing(const char *what) {
    fprintf(stderr, "stage0 could not compile: %s\n", what);
    bl_trap("missing function");
}
__attribute__((noreturn, cold, noinline)) static void bl_uncaught(uint32_t code) {
    fprintf(stderr, "failure %u\n", code);
    bl_trap("uncaught failure");
}
static void bl_assert(bool ok, const char *file, int line) {
    if (!ok) { fprintf(stderr, "assert failed: %s:%d\n", file, line); bl_trap("assert"); }
}

BL_VAR uint8_t *bl_root; /* Blood's table of process-wide words (std.rt.RtRoot), once used */
#include "../src/gc.h"
static inline void *bl_box(const void *x, uint64_t n) {
    void *p = bl_alloc(n ? n : 1);
    memcpy(p, x, n);
    return p;
}

#define bl_at(i, n) bl_index((uint64_t)(i), (uint64_t)(n))
static inline uint64_t bl_index(uint64_t i, uint64_t n) { if (__builtin_expect(i >= n, 0)) bl_trap("bounds_check"); return i; }
static inline void bl_range(uint64_t lo, uint64_t hi, uint64_t n) { if (__builtin_expect(lo > hi || hi > n, 0)) bl_trap("slice bounds"); }

/* growable buffers all share one layout */
static inline void bl_reserve(void *b0, uint64_t want, uint64_t size) {
    bl_buf *b = b0;
    if (want <= b->cap) return;
    uint64_t cap = b->cap * 2;
    if (cap < want) cap = want;
    if (cap * size < 16) cap = 16 / (size ? size : 1);
    uint8_t *p = size <= 4 ? bl_alloc_raw(cap * size) : bl_alloc(cap * size); /* an address takes 8 bytes */
    if (b->len) memcpy(p, b->ptr, b->len * size);
    b->ptr = p;
    b->cap = cap;
}
static inline void bl_push(void *b0, const void *x, uint64_t size) {
    bl_buf *b = b0;
    if (b->len == b->cap) bl_reserve(b, b->len + 1, size);
    memcpy(b->ptr + b->len * size, x, size);
    b->len++;
}
static inline void bl_truncate(void *b0, uint64_t n) { bl_buf *b = b0; if (n < b->len) b->len = n; }

/* text */
static inline bool bl_str_eq(bl_str a, bl_str b) { return a.len == b.len && (a.len == 0 || memcmp(a.ptr, b.ptr, a.len) == 0); }
static inline void bl_str_push(bl_str *s, bl_str x) {
    if (x.len == 0) return;
    if (s->len + x.len > s->cap) {
        uint64_t cap = s->cap * 2;
        if (cap < s->len + x.len) cap = s->len + x.len;
        if (cap < 24) cap = 24;
        uint8_t *p = bl_alloc_raw(cap);
        if (s->len) memcpy(p, s->ptr, s->len);
        s->ptr = p;
        s->cap = cap;
    }
    memmove(s->ptr + s->len, x.ptr, x.len);
    s->len += x.len;
}
static inline bl_str bl_str_clone(bl_str s) {
    bl_str r = { 0, 0, 0 };
    bl_str_push(&r, s);
    return r;
}
static inline bool bl_boundary(bl_str s, uint64_t i) { return i == 0 || i >= s.len || (s.ptr[i] & 0xC0) != 0x80; }
static inline bl_str bl_str_cut(bl_str s, uint64_t lo, uint64_t hi) {
    bl_range(lo, hi, s.len);
    if (!bl_boundary(s, lo) || !bl_boundary(s, hi)) bl_trap("slice inside a character");
    return (bl_str){ s.ptr + lo, hi - lo, 0 };
}
static inline char *bl_cstr(bl_str s) {
    char *p = bl_alloc_raw(s.len + 1);
    if (s.len) memcpy(p, s.ptr, s.len);
    p[s.len] = 0;
    return p;
}
/* a list of strings for C: pointers, then a null */
static inline char **bl_cstrs(bl_str *s, uint64_t n) {
    char **p = bl_alloc((n + 1) * 8);
    for (uint64_t i = 0; i < n; i++) p[i] = bl_cstr(s[i]);
    p[n] = 0;
    return p;
}
static bl_str bl_from_char(uint32_t c) {
    uint8_t *p = bl_alloc_raw(4);
    uint64_t n;
    if (c < 0x80) { p[0] = (uint8_t)c; n = 1; }
    else if (c < 0x800) { p[0] = (uint8_t)(0xC0 | c >> 6); p[1] = (uint8_t)(0x80 | (c & 63)); n = 2; }
    else if (c < 0x10000) { p[0] = (uint8_t)(0xE0 | c >> 12); p[1] = (uint8_t)(0x80 | (c >> 6 & 63)); p[2] = (uint8_t)(0x80 | (c & 63)); n = 3; }
    else { p[0] = (uint8_t)(0xF0 | c >> 18); p[1] = (uint8_t)(0x80 | (c >> 12 & 63)); p[2] = (uint8_t)(0x80 | (c >> 6 & 63)); p[3] = (uint8_t)(0x80 | (c & 63)); n = 4; }
    return (bl_str){ p, n, n };
}

static inline uint64_t bl_mix(uint64_t h, uint64_t x) {
    /* FNV-1a, as in Blood's own derive: some code hashes the parts of a key by hand */
    return (h ^ x) * UINT64_C(1099511628211);
}

/* checked arithmetic */
#define BL_INT(N, C, U, BITS, SIGNED) \
    static inline C bl_add_##N(C a, C b) { C r; if (__builtin_expect(__builtin_add_overflow(a, b, &r), 0)) bl_trap("overflow in +"); return r; } \
    static inline C bl_sub_##N(C a, C b) { C r; if (__builtin_expect(__builtin_sub_overflow(a, b, &r), 0)) bl_trap("overflow in -"); return r; } \
    static inline C bl_mul_##N(C a, C b) { C r; if (__builtin_expect(__builtin_mul_overflow(a, b, &r), 0)) bl_trap("overflow in *"); return r; } \
    static inline C bl_div_##N(C a, C b) { if (b == 0) bl_trap("division by zero"); if (SIGNED && b == (C)-1) return bl_sub_##N(0, a); return (C)(a / b); } \
    static inline C bl_rem_##N(C a, C b) { if (b == 0) bl_trap("division by zero"); if (SIGNED && b == (C)-1) { (void)bl_sub_##N(0, a); return 0; } return (C)(a % b); } \
    static inline C bl_shl_##N(C a, uint64_t n) { if (n >= BITS) bl_trap("shift too far"); return (C)((U)a << n); } \
    static inline C bl_shr_##N(C a, uint64_t n) { if (n >= BITS) bl_trap("shift too far"); return (C)(a >> n); } \
    static inline C bl_wadd_##N(C a, C b) { return (C)((U)((uint64_t)(U)a + (uint64_t)(U)b)); } \
    static inline C bl_wsub_##N(C a, C b) { return (C)((U)((uint64_t)(U)a - (uint64_t)(U)b)); } \
    static inline C bl_wmul_##N(C a, C b) { return (C)((U)((uint64_t)(U)a * (uint64_t)(U)b)); } \
    static inline C bl_wshl_##N(C a, uint64_t n) { return (C)((U)a << (n & (BITS - 1))); } \
    static inline C bl_wshr_##N(C a, uint64_t n) { return (C)(a >> (n & (BITS - 1))); } \
    static inline C bl_rotl_##N(C a, uint64_t n) { n &= BITS - 1; return n ? (C)(U)(((U)a << n) | ((U)a >> (BITS - n))) : a; } \
    static inline C bl_rotr_##N(C a, uint64_t n) { n &= BITS - 1; return n ? (C)(U)(((U)a >> n) | ((U)a << (BITS - n))) : a; }
BL_INT(u8, uint8_t, uint8_t, 8, 0)
BL_INT(u16, uint16_t, uint16_t, 16, 0)
BL_INT(u32, uint32_t, uint32_t, 32, 0)
BL_INT(u64, uint64_t, uint64_t, 64, 0)
BL_INT(i8, int8_t, uint8_t, 8, 1)
BL_INT(i16, int16_t, uint16_t, 16, 1)
BL_INT(i32, int32_t, uint32_t, 32, 1)
BL_INT(i64, int64_t, uint64_t, 64, 1)

/* float to integer: toward zero, NaN is 0, out of range clamps */
#define BL_SAT(N, C, LO, HI) static inline C bl_sat_##N(double x) { if (x != x) return 0; if (x <= (double)(LO)) return LO; if (x >= (double)(HI)) return HI; return (C)x; }
BL_SAT(u8, uint8_t, 0, UINT8_MAX)
BL_SAT(u16, uint16_t, 0, UINT16_MAX)
BL_SAT(u32, uint32_t, 0, UINT32_MAX)
BL_SAT(u64, uint64_t, 0, UINT64_MAX)
BL_SAT(i8, int8_t, INT8_MIN, INT8_MAX)
BL_SAT(i16, int16_t, INT16_MIN, INT16_MAX)
BL_SAT(i32, int32_t, INT32_MIN, INT32_MAX)
BL_SAT(i64, int64_t, INT64_MIN, INT64_MAX)

static uint64_t bl_clock(int which) { struct timespec t; clock_gettime(which, &t); return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec; }
BL_VAR uint64_t bl_state[256];
static uint64_t bl_futex(uint64_t addr, int op, uint32_t v) { return (uint64_t)syscall(SYS_futex, (uint32_t *)addr, op, v, 0, 0, 0); }

/* BL_STOP=N: after N seconds show three times, a second apart, where the program is; then stop */
#include <signal.h>
static pthread_t bl_watched;
static void bl_segv(int sig, siginfo_t *si, void *u) {
    (void)u; void *f[200]; int n = backtrace(f, 200);
    fprintf(stderr, "stage0: signal %d at address %p\n", sig, si->si_addr);
    if (getenv("BL_TRACE")) backtrace_symbols_fd(f, n, 2);
    _exit(139);
}
static void bl_catch(void) {
    stack_t st = { .ss_sp = malloc(1 << 20), .ss_size = 1 << 20 }; sigaltstack(&st, 0);
    struct sigaction sa; memset(&sa, 0, sizeof sa); sa.sa_sigaction = bl_segv; sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigaction(SIGSEGV, &sa, 0); sigaction(SIGBUS, &sa, 0); sigaction(SIGFPE, &sa, 0); sigaction(SIGILL, &sa, 0);
}
static void bl_here(int sig) { (void)sig; void *f[200]; int n = backtrace(f, 200); fprintf(stderr, "here:\n"); backtrace_symbols_fd(f, n, 2); }
static void bl_tick(int sig) { static int k; (void)sig; if (k++ == 1) _exit(124); pthread_kill(bl_watched, SIGUSR1); alarm(1); }
static void bl_watch(pthread_t t) {
    const char *s = getenv("BL_STOP");
    if (!s) return;
    bl_watched = t; signal(SIGUSR1, bl_here); signal(SIGALRM, bl_tick); alarm(atoi(s));
}

/* symbols the real compiler's own runtime defines */
#if !defined(BL_PARTS) || defined(BL_MAIN)
void __blood_rt_thread_init(void) {}
uint64_t __b2_stage_ids_ptr(void) { return 0; }
void blood_rt_run_job(uint64_t code, uint64_t env) { ((void (*)(void **))code)((void **)env); }
int32_t pthread_attr_set_qos_class_np(void *a, uint32_t c, int32_t p) { (void)a; (void)c; (void)p; return 0; }
#endif

static uint32_t bl_crc32(uint32_t c, const uint8_t *p, uint64_t n) {
    static uint32_t t[256];
    if (!t[1]) for (uint32_t i = 0; i < 256; i++) { uint32_t x = i; for (int k = 0; k < 8; k++) x = x & 1 ? 0xEDB88320u ^ (x >> 1) : x >> 1; t[i] = x; }
    for (uint64_t i = 0; i < n; i++) c = t[(c ^ p[i]) & 255] ^ (c >> 8);
    return c;
}
static void bl_sha256(uint32_t *s, const uint8_t *p, uint64_t n) {
    static const uint32_t k[64] = {
        0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
        0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
        0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
        0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2 };
#define BL_R(x, r) ((x) >> (r) | (x) << (32 - (r)))
    for (; n >= 64; n -= 64, p += 64) {
        uint32_t w[64], v[8];
        for (int i = 0; i < 16; i++) w[i] = (uint32_t)p[i * 4] << 24 | (uint32_t)p[i * 4 + 1] << 16 | (uint32_t)p[i * 4 + 2] << 8 | p[i * 4 + 3];
        for (int i = 16; i < 64; i++) w[i] = w[i - 16] + (BL_R(w[i - 15], 7) ^ BL_R(w[i - 15], 18) ^ w[i - 15] >> 3) + w[i - 7] + (BL_R(w[i - 2], 17) ^ BL_R(w[i - 2], 19) ^ w[i - 2] >> 10);
        memcpy(v, s, 32);
        for (int i = 0; i < 64; i++) {
            uint32_t a = v[7] + (BL_R(v[4], 6) ^ BL_R(v[4], 11) ^ BL_R(v[4], 25)) + ((v[4] & v[5]) ^ (~v[4] & v[6])) + k[i] + w[i];
            uint32_t b = (BL_R(v[0], 2) ^ BL_R(v[0], 13) ^ BL_R(v[0], 22)) + ((v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]));
            v[7] = v[6]; v[6] = v[5]; v[5] = v[4]; v[4] = v[3] + a; v[3] = v[2]; v[2] = v[1]; v[1] = v[0]; v[0] = a + b;
        }
        for (int i = 0; i < 8; i++) s[i] += v[i];
    }
}
