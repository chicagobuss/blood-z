#include "base.h"

Guard *guards;

_Noreturn void die(const char *why) { fprintf(stderr, "stage0: %s\n", why); exit(1); }

void *alloc(size_t n) {
    static char *at, *end;
    n = (n + 15) & ~(size_t)15;
    if (n > (size_t)(end - at)) {
        size_t size = n > (1 << 20) ? n : 4 << 20;
        char *p = calloc(1, size);
        if (!p) die("out of memory");
        if (size == n) return p;
        at = p; end = p + size;
    }
    void *r = at; at += n;
    return r;
}

void *grow(void *v, size_t n, size_t *cap, size_t size) {
    *cap = n < 4 ? 8 : n * 2;
    void *r = alloc(*cap * size);
    if (n) memcpy(r, v, n * size);
    return r;
}

void sort(void *v, size_t n, size_t size, Less *less, const void *ctx) {
    char *b = v, x[64];
    if (size > sizeof x) die("sort");
    for (size_t i = 1; i < n; i++) {
        size_t j = i;
        memcpy(x, b + i * size, size);
        while (j > 0 && less(x, b + (j - 1) * size, ctx)) j--;
        memmove(b + (j + 1) * size, b + j * size, (i - j) * size);
        memcpy(b + j * size, x, size);
    }
}

bool has_(Str a, Str b) {
    for (size_t i = 0; i + b.n <= a.n; i++) if (memcmp(a.p + i, b.p, b.n) == 0) return true;
    return false;
}

bool add_digit(u64 *v, u64 base, u64 d) {
    bool fits = *v <= (UINT64_MAX - d) / base;
    *v = *v * base + d;
    return fits;
}
bool parse_u64(Str s, int base, u64 *out) {
    if (base == 0) {
        base = 10;
        if (s.n > 2 && s.p[0] == '0') {
            char c = s.p[1] | 32;
            base = c == 'x' ? 16 : c == 'o' ? 8 : c == 'b' ? 2 : 10;
            if (base != 10) s = from(s, 2);
        }
    }
    if (!s.n || s.p[0] == '_' || s.p[s.n - 1] == '_') return false;
    u64 v = 0;
    for (size_t i = 0; i < s.n; i++) {
        int c = s.p[i], d = is_digit(c) ? c - '0' : is_upper(c) ? c - 'A' + 10 : is_lower(c) ? c - 'a' + 10 : 99;
        if (c == '_') continue;
        if (d >= base || !add_digit(&v, (u64)base, (u64)d)) return false;
    }
    *out = v;
    return true;
}

void put_(Buf *b, Str s) {
    if (b->n + s.n > b->cap) {
        size_t cap = b->cap * 2 > b->n + s.n ? b->cap * 2 : b->n + s.n + 32;
        char *v = alloc(cap);
        if (b->n) memcpy(v, b->v, b->n);
        b->v = v; b->cap = cap;
    }
    if (s.n) memcpy(b->v + b->n, s.p, s.n);
    b->n += s.n;
}

void add_(Buf *b, const char *f, const Arg *a) {
    while (*f) {
        size_t n = strcspn(f, "{}");
        if (n) { put_(b, (Str){ f, n }); f += n; continue; }
        if (f[1] == f[0]) { putch(b, *f); f += 2; continue; }
        if (f[0] != '{' || !f[1] || f[2] != '}') die("bad format");
        char t[24];
        switch (f[1]) {
            case 's': if (a->k != 's') die("{s} wants a string"); put_(b, (Str){ a->p, a->v }); break;
            case 'd': if (a->k == 's') die("{d} wants a number"); snprintf(t, sizeof t, a->k == 'i' ? "%lld" : "%llu", (long long)a->v); put(b, t); break;
            case 'x': snprintf(t, sizeof t, "%llx", (long long)a->v); put(b, t); break;
            case 'c': putch(b, (char)a->v); break;
            default: die("bad format");
        }
        a++; f += 3;
    }
}

Str fmt_(const char *f, const Arg *a) { Buf b = { 0 }; add_(&b, f, a); return str(&b); }

static u64 hash_key(Str s) {
    u64 h = 14695981039346656037u;
    for (size_t i = 0; i < s.n; i++) h = (h ^ (u8)s.p[i]) * 1099511628211u;
    return h ^ h >> 32;
}
static u32 *slot(Map *m, Str key) {
    size_t i = hash_key(key) & (m->slots - 1);
    while (m->at[i] && !eq_(m->e[m->at[i] - 1].key, key)) i = (i + 1) & (m->slots - 1);
    return &m->at[i];
}
void **map_at(Map *m, Str key) {
    if (!m->slots) return 0;
    u32 i = *slot(m, key);
    return i && !m->e[i - 1].gone ? &m->e[i - 1].val : 0;
}
void **map_put(Map *m, Str key, bool *found) {
    if (m->n * 2 >= m->slots) {
        m->slots = m->slots ? m->slots * 2 : 16;
        m->at = alloc(m->slots * sizeof *m->at);
        for (size_t i = 0; i < m->n; i++) *slot(m, m->e[i].key) = (u32)i + 1;
    }
    u32 *at = slot(m, key);
    *found = *at && !m->e[*at - 1].gone;
    if (!*at) {
        if (m->n == m->cap) m->e = grow(m->e, m->n, &m->cap, sizeof *m->e);
        char *k = alloc(key.n);
        if (key.n) memcpy(k, key.p, key.n);
        m->e[m->n++] = (Entry){ { k, key.n }, 0, true };
        *at = (u32)m->n;
    }
    Entry *e = &m->e[*at - 1];
    if (!*found) { e->gone = false; e->val = 0; m->live++; }
    return &e->val;
}
void map_remove(Map *m, Str key) {
    if (!map_at(m, key)) return;
    m->e[*slot(m, key) - 1].gone = true;
    m->live--;
}

// Wyhash as in Zig 0.17.1's std.hash.Wyhash: some names in the C are made from it.
static const u64 wy[4] = { 0xa0761d6478bd642f, 0xe7037ed1a0b428db, 0x8ebc6af09c88c6e3, 0x589965cc75374cc3 };
/// the low and high half of a * b
static void wymum(u64 *a, u64 *b) {
    u64 al = (u32)*a, ah = *a >> 32, bl = (u32)*b, bh = *b >> 32;
    u64 low = al * bl, m1 = ah * bl + (low >> 32), m2 = al * bh + (u32)m1;
    *a *= *b;
    *b = ah * bh + (m1 >> 32) + (m2 >> 32);
}
static u64 wymix(u64 a, u64 b) { wymum(&a, &b); return a ^ b; }
static u64 rd(const char *p, int n) { u64 v = 0; memcpy(&v, p, (size_t)n); return v; }
u64 wyhash(u64 seed, Str s) {
    const char *p = s.p;
    size_t n = s.n;
    seed ^= wymix(seed ^ wy[0], wy[1]);
    u64 a, b;
    if (n <= 16) {
        if (n >= 4) {
            size_t q = (n >> 3) << 2;
            a = rd(p, 4) << 32 | rd(p + q, 4);
            b = rd(p + n - 4, 4) << 32 | rd(p + n - 4 - q, 4);
        } else if (n > 0) {
            a = (u64)(u8)p[0] << 16 | (u64)(u8)p[n >> 1] << 8 | (u8)p[n - 1];
            b = 0;
        } else a = b = 0;
    } else {
        size_t i = 0;
        if (n >= 48) {
            u64 s1 = seed, s2 = seed;
            for (; i + 48 < n; i += 48) {
                seed = wymix(rd(p + i, 8) ^ wy[1], rd(p + i + 8, 8) ^ seed);
                s1 = wymix(rd(p + i + 16, 8) ^ wy[2], rd(p + i + 24, 8) ^ s1);
                s2 = wymix(rd(p + i + 32, 8) ^ wy[3], rd(p + i + 40, 8) ^ s2);
            }
            seed ^= s1 ^ s2;
        }
        for (; i + 16 < n; i += 16) seed = wymix(rd(p + i, 8) ^ wy[1], rd(p + i + 8, 8) ^ seed);
        a = rd(p + n - 16, 8);
        b = rd(p + n - 8, 8);
    }
    a ^= wy[1]; b ^= seed;
    wymum(&a, &b);
    return wymix(a ^ wy[0] ^ n, b ^ wy[1]);
}

Str replace(Str s, Str what, Str with) {
    Buf o = { 0 };
    for (size_t i = 0; i < s.n;) {
        if (starts_(from(s, i), what)) { put_(&o, with); i += what.n; } else putch(&o, s.p[i++]);
    }
    return str(&o);
}
