/* Memory. Blood frees by ownership, which stage 0 does not track; instead, unreachable memory is found
   and reused: a mark and sweep collector that takes any word that could be an address for one.

   One reserved range holds everything, in blocks of 32 KB. A block holds objects of one size, or is part
   of one large object. bl_blocks says which; bl_marks has a bit per object, set while it is reachable.
   After a collection the clear bits are the free places, and allocation walks through them in order.
   Memory is always handed out zeroed.

   Only the program's one working thread allocates here. Other threads (Blood's own thread tests) get
   memory that is never given back, and then nothing is ever collected.

   BL_GC=N collects every N MB; BL_GC_LOG=1 reports each; BL_POISON=1 overwrites dead objects;
   BL_HEAP=N allows at most N GB. */
#define BL_BLOCK 32768u
#define BL_RANGE (UINT64_C(1) << 38)
#define BL_BLOCKS (BL_RANGE / BL_BLOCK)
#define BL_CLASSES 36
#define BL_SMALL 16384u

typedef struct { uint8_t *at, *end; } bl_run;
/* kind: 0 free, 1 small objects, 2 first block of a large object, 3 a later one */
typedef struct { uint8_t kind, raw, cls, dirty; uint32_t n; } bl_blk;

BL_VAR _Thread_local bl_run bl_runs[2][BL_CLASSES];
BL_VAR uint8_t bl_class_of[BL_SMALL / 16 + 1];
BL_VAR uint32_t bl_class_size[BL_CLASSES];
void *bl_slow(uint64_t n, int raw);

/* raw: never holds addresses, so it is not searched for them */
static inline __attribute__((always_inline)) void *bl_get(uint64_t n, int raw) {
    if (n == 0) return 0;
    bl_heap_count++; bl_heap_total += n;
    if (__builtin_expect(n <= BL_SMALL, 1)) {
        uint32_t c = bl_class_of[(n + 15) >> 4], size = bl_class_size[c];
        bl_run *r = &bl_runs[raw][c];
        if (__builtin_expect((uint64_t)(r->end - r->at) >= size, 1) && size) { void *p = r->at; r->at += size; return p; }
    }
    return bl_slow(n, raw);
}
static inline void *bl_alloc(uint64_t n) { return bl_get(n, 0); }
static inline void *bl_alloc_raw(uint64_t n) { return bl_get(n, 1); }

#if !defined(BL_PARTS) || defined(BL_MAIN)
#include <link.h>

static uint8_t *bl_base;                 /* the reserved range */
static bl_blk *bl_blocks;
static uint64_t (*bl_marks)[32];         /* 2048 objects of 16 bytes at most */
static uint64_t bl_top;                  /* blocks below this have been used */
static uint32_t bl_class_n[BL_CLASSES];  /* objects per block */
static uint32_t bl_class_inv[BL_CLASSES];
static struct { uint32_t *v; uint64_t n, cap; } bl_part[2][BL_CLASSES]; /* blocks with free places */
static struct { uint64_t block, bit; } bl_cur[2][BL_CLASSES];
typedef struct { uint32_t at, n; } bl_span;
static struct { bl_span *v; uint64_t n, cap; } bl_free_spans[33];       /* by log2 of the length */
static uint64_t bl_since, bl_limit = UINT64_C(2) << 30, bl_fixed, bl_max_blocks = BL_BLOCKS, bl_live, bl_collections;
static bool bl_threads, bl_poison, bl_gc_log;
static pthread_t bl_owner;
static uint8_t *bl_stack_top;
static struct { uint8_t *p; uint64_t n; } bl_maps[4096];                /* memory Blood mapped itself */
static int bl_maps_n;
typedef struct { uint64_t *p, *e; } bl_todo;
static bl_todo *bl_stack; static uint64_t bl_stack_n;

static void *bl_map_lazily(uint64_t n) {
    void *p = mmap(0, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) bl_trap("out of memory");
    return p;
}

/* called by the working thread before anything else */
static void bl_gc_start(void) {
    uint8_t *p = bl_map_lazily(BL_RANGE + BL_BLOCK);
    bl_base = (uint8_t *)(((uint64_t)p + BL_BLOCK - 1) & ~(uint64_t)(BL_BLOCK - 1));
    bl_blocks = bl_map_lazily(BL_BLOCKS * sizeof(bl_blk));
    bl_marks = bl_map_lazily(BL_BLOCKS * sizeof *bl_marks);
    bl_stack = bl_map_lazily(UINT64_C(1) << 36);
    uint32_t c = 0, prev = 0;
    for (uint32_t s = 16; c < BL_CLASSES && s <= BL_SMALL; c++) {
        /* the largest size with as many objects to a block */
        uint32_t size = s <= 1024 ? s : (BL_BLOCK / (BL_BLOCK / s)) & ~15u;
        bl_class_size[c] = size; bl_class_n[c] = BL_BLOCK / size; bl_class_inv[c] = (uint32_t)((UINT64_C(1) << 32) / size + 1);
        for (uint32_t i = prev / 16 + 1; i <= size / 16; i++) bl_class_of[i] = (uint8_t)c;
        prev = size;
        uint32_t step = size < 128 ? 16 : (1u << (31 - __builtin_clz(size))) / 4;
        s = (size + step) & ~15u;
        if (size < BL_SMALL && s > BL_SMALL) s = BL_SMALL;
        if (size == BL_SMALL) { c++; break; }
    }
    if (prev != BL_SMALL) bl_trap("size classes");
    bl_owner = pthread_self();
    pthread_attr_t at; void *a; size_t n;
    pthread_getattr_np(bl_owner, &at); pthread_attr_getstack(&at, &a, &n); pthread_attr_destroy(&at);
    bl_stack_top = (uint8_t *)a + n;
    const char *s;
    if ((s = getenv("BL_GC"))) bl_fixed = bl_limit = strtoull(s, 0, 10) << 20;
    if ((s = getenv("BL_HEAP"))) bl_max_blocks = (strtoull(s, 0, 10) << 30) / BL_BLOCK;
    bl_poison = getenv("BL_POISON") != 0; bl_gc_log = getenv("BL_GC_LOG") != 0;
}

/* ---- marking ---- */

static inline uint32_t bl_place(uint32_t off, uint32_t c) { return (uint32_t)(((uint64_t)off * bl_class_inv[c]) >> 32); }

static inline void bl_mark_word(uint64_t w) {
    w = (w & ((UINT64_C(1) << 48) - 1)) - (uint64_t)bl_base; /* Blood keeps tags in the top 16 bits */
    if (w >= bl_top * BL_BLOCK) return;
    uint64_t b = w / BL_BLOCK;
    bl_blk *k = &bl_blocks[b];
    uint64_t start, size, i = 0;
    if (k->kind == 1) {
        i = bl_place((uint32_t)(w % BL_BLOCK), k->cls);
        if (i >= bl_class_n[k->cls]) return;
        size = bl_class_size[k->cls]; start = b * BL_BLOCK + i * size;
    } else if (k->kind) {
        if (k->kind == 3) { b -= k->n; k = &bl_blocks[b]; }
        start = b * BL_BLOCK; size = (uint64_t)k->n * BL_BLOCK;
    } else return;
    uint64_t *m = &bl_marks[b][i / 64], bit = UINT64_C(1) << (i % 64);
    if (*m & bit) return;
    *m |= bit;
    bl_live += size;
    if (k->raw) return;
    uint64_t *p = (uint64_t *)(bl_base + start);
    __builtin_prefetch(p);
    bl_stack[bl_stack_n++] = (bl_todo){ p, p + size / 8 };
}
static void bl_mark_from(void *lo, void *hi) {
    uint64_t *p = (uint64_t *)(((uint64_t)lo + 7) & ~UINT64_C(7));
    for (; p + 1 <= (uint64_t *)hi; p++) bl_mark_word(*p);
    while (bl_stack_n) {
        bl_todo t = bl_stack[--bl_stack_n];
        for (; t.p < t.e; t.p++) if (*t.p) bl_mark_word(*t.p);
    }
}
static int bl_mark_globals(struct dl_phdr_info *x, size_t n, void *_) {
    (void)n; (void)_;
    for (int i = 0; i < x->dlpi_phnum; i++) {
        const ElfW(Phdr) *h = &x->dlpi_phdr[i];
        if (h->p_type == PT_LOAD && (h->p_flags & PF_W)) bl_mark_from((void *)(x->dlpi_addr + h->p_vaddr), (void *)(x->dlpi_addr + h->p_vaddr + h->p_memsz));
    }
    return 1; /* the program itself comes first; libraries hold none of our addresses */
}

/* ---- sweeping ---- */

#define BL_ADD(l, x) do { if ((l).n == (l).cap) { (l).cap = (l).cap ? (l).cap * 2 : 64; (l).v = realloc((l).v, (l).cap * sizeof *(l).v); if (!(l).v) bl_trap("out of memory"); } (l).v[(l).n++] = (x); } while (0)

static void bl_give(uint64_t at, uint64_t n) { if (n) BL_ADD(bl_free_spans[63 - __builtin_clzll(n)], ((bl_span){ (uint32_t)at, (uint32_t)n })); }

static __attribute__((noinline)) void bl_collect(void) {
    if (bl_threads) { bl_since = 0; return; }
    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    uint64_t regs[6]; /* registers a caller may still keep addresses in */
    __asm__ volatile("movq %%rbx, 0(%0)\n movq %%rbp, 8(%0)\n movq %%r12, 16(%0)\n movq %%r13, 24(%0)\n movq %%r14, 32(%0)\n movq %%r15, 40(%0)" : : "r"(regs) : "memory");
    for (uint64_t b = 0; b < bl_top; b++) if (bl_blocks[b].kind == 1) memset(bl_marks[b], 0, (bl_class_n[bl_blocks[b].cls] + 63) / 64 * 8); else bl_marks[b][0] = 0;
    bl_live = 0;
    bl_mark_from(regs, regs + 6);
    bl_mark_from(__builtin_frame_address(0), bl_stack_top);
    bl_mark_from(&bl_fail, &bl_fail + 1);
    dl_iterate_phdr(bl_mark_globals, 0);
    if (bl_root) { /* one address is kept in two halves: ROOT_LIBLLVM_STATE_LO and _HI */
        uint64_t w = *(uint32_t *)(bl_root + 236) | (uint64_t)*(uint32_t *)(bl_root + 428) << 32;
        bl_mark_from(&w, &w + 1);
    }
    for (int i = 0; i < bl_maps_n; i++) if (bl_maps[i].p) bl_mark_from(bl_maps[i].p, bl_maps[i].p + bl_maps[i].n);

    memset(bl_runs, 0, sizeof bl_runs); memset(bl_cur, 0, sizeof bl_cur);
    for (int i = 0; i < 33; i++) bl_free_spans[i].n = 0;
    for (int r = 0; r < 2; r++) for (int c = 0; c < BL_CLASSES; c++) bl_part[r][c].n = 0;
    uint64_t span = 0; /* free blocks just before b */
    for (uint64_t b = 0; b < bl_top;) {
        bl_blk *k = &bl_blocks[b];
        uint64_t n = 1;
        bool dead = false;
        if (k->kind == 0) dead = true;
        else if (k->kind == 2) {
            n = k->n;
            if (!(bl_marks[b][0] & 1)) {
                dead = true;
                if (bl_poison) memset(bl_base + b * BL_BLOCK, 0xDB, n * BL_BLOCK);
                if (n >= 64 && !bl_poison) madvise(bl_base + b * BL_BLOCK, n * BL_BLOCK, MADV_DONTNEED);
                for (uint64_t i = 0; i < n; i++) bl_blocks[b + i] = (bl_blk){ .dirty = n < 64 || bl_poison };
            }
        } else {
            uint32_t all = bl_class_n[k->cls], used = 0;
            for (uint32_t i = 0; i < (all + 63) / 64; i++) used += (uint32_t)__builtin_popcountll(bl_marks[b][i]);
            if (bl_poison) for (uint32_t i = 0; i < all; i++) if (!(bl_marks[b][i / 64] >> (i % 64) & 1)) memset(bl_base + b * BL_BLOCK + (uint64_t)i * bl_class_size[k->cls], 0xDB, bl_class_size[k->cls]);
            if (!used) { dead = true; *k = (bl_blk){ .dirty = 1 }; }
            else if (used < all) BL_ADD(bl_part[k->raw][k->cls], (uint32_t)b);
        }
        if (dead) span += n; else { bl_give(b - span, span); span = 0; }
        b += n;
    }
    bl_top -= span; /* the last free blocks count as unused again, but stay dirty */
    clock_gettime(CLOCK_MONOTONIC, &t1);
    bl_collections++;
    if (bl_gc_log) fprintf(stderr, "gc %llu: %llu MB live, %llu MB in use, %.2f s\n", (unsigned long long)bl_collections, (unsigned long long)(bl_live >> 20), (unsigned long long)(bl_top * BL_BLOCK >> 20), (double)(t1.tv_sec - t0.tv_sec) + (double)(t1.tv_nsec - t0.tv_nsec) / 1e9);
    bl_since = 0;
    bl_limit = bl_fixed ? bl_fixed : bl_live < (UINT64_C(2) << 30) ? UINT64_C(2) << 30 : bl_live < (UINT64_C(8) << 30) ? bl_live : UINT64_C(8) << 30;
    /* close to the most memory allowed: collect more often */
    uint64_t room = bl_max_blocks * BL_BLOCK > bl_live ? (bl_max_blocks * BL_BLOCK - bl_live) / 2 : 0;
    if (!bl_fixed && bl_limit > room) bl_limit = room > (UINT64_C(256) << 20) ? room : UINT64_C(256) << 20;
}

/* ---- allocating ---- */

static uint64_t bl_take(uint64_t n) {
    for (uint32_t i = n > 1 ? 64 - (uint32_t)__builtin_clzll(n - 1) : 0; i < 33; i++) if (bl_free_spans[i].n) {
        bl_span s = bl_free_spans[i].v[--bl_free_spans[i].n];
        bl_give(s.at + n, s.n - n);
        return s.at;
    }
    uint64_t b = bl_top;
    if (b + n > bl_max_blocks) bl_trap("out of memory");
    bl_top += n;
    return b;
}
/* the next free places of block b from object i on, as one run; false when it is full */
static bool bl_next_run(int raw, uint32_t c, bl_run *r) {
    uint64_t b = bl_cur[raw][c].block; uint32_t i = (uint32_t)bl_cur[raw][c].bit, all = bl_class_n[c], size = bl_class_size[c];
    while (i < all && (bl_marks[b][i / 64] >> (i % 64) & 1)) i++;
    if (i >= all) return false;
    uint32_t j = i + 1;
    while (j < all && !(bl_marks[b][j / 64] >> (j % 64) & 1)) j++;
    bl_cur[raw][c].bit = j;
    r->at = bl_base + b * BL_BLOCK + (uint64_t)i * size; r->end = r->at + (uint64_t)(j - i) * size;
    if (bl_blocks[b].dirty) memset(r->at, 0, (size_t)(r->end - r->at));
    return true;
}
__attribute__((noinline)) void *bl_slow(uint64_t n, int raw) {
    if (n > (UINT64_C(1) << 37)) bl_trap("capacity overflow");
    if (!bl_base || !pthread_equal(pthread_self(), bl_owner)) {
        static _Thread_local uint8_t *at, *end;
        bl_threads = true;
        n = (n + 15) & ~UINT64_C(15);
        if ((uint64_t)(end - at) < n) {
            if (n > (4u << 20)) return bl_map_lazily(n);
            at = bl_map_lazily(16u << 20); end = at + (16u << 20);
        }
        void *p = at; at += n;
        return p;
    }
    if (bl_since >= bl_limit) bl_collect();
    if (n <= BL_SMALL) {
        uint32_t c = bl_class_of[(n + 15) >> 4], size = bl_class_size[c];
        bl_run *r = &bl_runs[raw][c];
        while (!bl_cur[raw][c].bit || !bl_next_run(raw, c, r)) {
            if (bl_part[raw][c].n) bl_cur[raw][c].block = bl_part[raw][c].v[--bl_part[raw][c].n];
            else {
                uint64_t b = bl_take(1);
                bl_blocks[b].kind = 1; bl_blocks[b].raw = (uint8_t)raw; bl_blocks[b].cls = (uint8_t)c;
                memset(bl_marks[b], 0, (bl_class_n[c] + 63) / 64 * 8);
                bl_cur[raw][c].block = b;
            }
            bl_cur[raw][c].bit = 0;
            if (bl_next_run(raw, c, r)) break;
        }
        if (!raw || 1) bl_since += (uint64_t)(r->end - r->at);
        bl_blocks[bl_cur[raw][c].block].dirty = 1;
        void *p = r->at; r->at += size;
        return p;
    }
    uint64_t k = (n + BL_BLOCK - 1) / BL_BLOCK, b = bl_take(k);
    bl_since += k * BL_BLOCK;
    uint8_t *p = bl_base + b * BL_BLOCK;
    for (uint64_t i = 0; i < k; i++) {
        if (bl_blocks[b + i].dirty) memset(p + i * BL_BLOCK, 0, BL_BLOCK);
        bl_blocks[b + i] = (bl_blk){ .kind = 3, .raw = (uint8_t)raw, .dirty = 1, .n = (uint32_t)i };
    }
    bl_blocks[b].kind = 2; bl_blocks[b].n = (uint32_t)k;
    bl_marks[b][0] = 0;
    return p;
}

/* memory Blood's runtime maps for itself may hold addresses of ours */
void *bl_mmap(void *at, size_t n, int prot, int flags, int fd, off_t off) {
    void *p = mmap(at, n, prot, flags, fd, off);
    if (p != MAP_FAILED && (prot & PROT_WRITE) && (flags & MAP_ANONYMOUS)) {
        int i = 0;
        while (i < bl_maps_n && bl_maps[i].p) i++;
        if (i == 4096) bl_trap("too many mappings");
        if (i == bl_maps_n) bl_maps_n++;
        bl_maps[i].p = p; bl_maps[i].n = n;
    }
    return p;
}
int bl_munmap(void *p, size_t n) {
    for (int i = 0; i < bl_maps_n; i++) if (bl_maps[i].p == p) bl_maps[i].p = 0;
    return munmap(p, n);
}
#else
void *bl_mmap(void *at, size_t n, int prot, int flags, int fd, off_t off);
int bl_munmap(void *p, size_t n);
#endif
