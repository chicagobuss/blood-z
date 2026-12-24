// stage0: a Blood v0.0.19 compiler in C, written to build the real one from source. It does what the Zig in
// ../src does and writes the same C, byte for byte.
//   stage0 parse PATH...                     parse and report
//   stage0 emit ENTRY OUT.c PATH...          compile ENTRY and all it reaches to C
//   stage0 test WORDS OUT.c PATH...          compile the tests in files whose path has one of WORDS
#include "stage0.h"
#include <dirent.h>
#include <errno.h>
#include <sys/stat.h>

// build.sh writes these from ../src/rt.h and ../src/prelude.blood
static const char rt[] =
#include "rt.inc"
;
static const char prelude[] =
#include "prelude.inc"
;

static const char *zstr(Str s) { char *p = alloc(s.n + 1); memcpy(p, s.p, s.n); return p; }
_Noreturn static void stop(const char *path) { say("{s}: {s}\n", path, strerror(errno)); exit(1); }

static Str read_file(Str path) {
    FILE *f = fopen(zstr(path), "rb");
    if (!f) stop(zstr(path));
    Buf b = { 0 };
    char part[1 << 16];
    for (size_t n; (n = fread(part, 1, sizeof part, f)) > 0;) put(&b, ((Str){ part, n }));
    if (ferror(f)) stop(zstr(path));
    fclose(f);
    return str(&b);
}
static void write_file(Str path, Str data) {
    FILE *f = fopen(zstr(path), "wb");
    if (!f || fwrite(data.p, 1, data.n, f) != data.n || fclose(f)) stop(zstr(path));
}

static bool path_less(const void *x, const void *y, const void *ctx) {
    (void)ctx;
    const Str *a = x, *b = y;
    int c = memcmp(a->p, b->p, a->n < b->n ? a->n : b->n);
    return c ? c < 0 : a->n < b->n;
}
static void walk(Str dir, Strs *out, bool tests) {
    DIR *d = opendir(zstr(dir));
    if (!d) stop(zstr(dir));
    for (struct dirent *e; (e = readdir(d));) {
        if (strcmp(e->d_name, ".") == 0 || strcmp(e->d_name, "..") == 0) continue;
        Str path = fmt("{s}/{s}", dir, e->d_name), name = cstr(e->d_name);
        struct stat st;
        if (lstat(zstr(path), &st)) stop(zstr(path));
        if (S_ISDIR(st.st_mode)) walk(path, out, tests);
        if (!S_ISREG(st.st_mode) || !ends(name, ".blood") || eq(name, "package.blood")) continue;
        if (tests || !(ends(name, "_tests.blood") || ends(name, "_spec.blood"))) push(out, path);
    }
    closedir(d);
}
static void collect(Str path, Strs *out, bool tests) {
    if (ends(path, ".blood")) { push(out, path); return; }
    walk(path, out, tests);
    sort(out->v, out->n, sizeof *out->v, path_less, 0);
}

/// `@target(os: "macos")` and friends: keep what applies to x86-64 Linux
static bool for_linux(const Item *it) {
    EACH(Attr, at, it->attrs) {
        if (!eq(at->path, "target")) continue;
        bool os = false, arch = false, asks_os = false, asks_arch = false;
        EACH(AttrArg, x, at->args) {
            if (x->value->kind != E_str) continue;
            if (eq(x->key, "os")) { asks_os = true; os = os || eq(x->value->str, "linux"); }
            if (eq(x->key, "arch")) { asks_arch = true; arch = arch || eq(x->value->str, "x86_64"); }
        }
        if ((asks_os && !os) || (asks_arch && !arch)) return false;
    }
    return true;
}
static Items only(Items xs) {
    Items out = { 0 };
    EACH(Item *, x, xs) if (for_linux(*x)) push(&out, *x);
    return out;
}
static bool has_word(Str path, Str words) {
    while (words.n > 0) {
        i64 c = find(words, ',');
        Str w = c < 0 ? words : cut(words, 0, (size_t)c);
        if (w.n > 0 && has(path, w)) return true;
        words = c < 0 ? S("") : from(words, (size_t)c + 1);
    }
    return false;
}

_Noreturn static void usage(void) {
    say("usage: stage0 parse PATH...\n       stage0 emit ENTRY OUT.c PATH...\n");
    exit(2);
}
static size_t env_number(const char *name, size_t or_) {
    u64 v;
    const char *x = getenv(name);
    return x && parse_u64(cstr(x), 10, &v) ? v : or_;
}

static Items parse_all(Strs paths, size_t *ok) {
    Items items = { 0 };
    size_t lines = 0;
    for (size_t i = 0; i < paths.n; i++) {
        File *f = &files.v[i];
        lines += count(f->src, '\n');
        size_t start = items.n;
        Parsed how = parse_file(f->src, (u32)i, &items);
        if (how == BAD_TOKEN) say("{s}: Lex\n", f->path);
        if (how == BAD_SYNTAX) say("{s}:{d}: {s}\n", f->path, count(cut(f->src, 0, parse_err_at < f->src.n ? parse_err_at : f->src.n), '\n') + 1, parse_err);
        if (how != PARSED) continue;
        // standard library files without a namespace line are in `std`
        if (starts(f->path, "std/") || has(f->path, "/std/")) for (size_t k = start; k < items.n; k++) if (items.v[k]->ns.n == 0) items.v[k]->ns = S("std");
        ++*ok;
    }
    say("parsed {d} of {d} files, {d} lines, {d} definitions\n", *ok, paths.n, lines, items.n);
    return items;
}

/// BASE_i.c, cut between functions into `n` files of about the same size
static void write_parts(Str base, const char *set, size_t n, Str all, Cuts at) {
    size_t start = 0, c = 0;
    for (size_t i = 0; i < n; i++) {
        size_t goal = all.n * (i + 1) / n;
        while (c < at.n && at.v[c] < goal) c++;
        size_t end = i + 1 == n || c >= at.n ? all.n : at.v[c];
        Buf o = { 0 };
        add(&o, "{s}#include \"{s}.h\"\n", i == 0 && !*set ? "#define BL_MAIN\n" : "", from(base, (size_t)(rfind(base, '/') + 1)));
        put(&o, cut(all, start, end));
        write_file(fmt("{s}_{s}{d}.c", base, set, i), str(&o));
        start = end;
    }
}

int main(int argc, char **argv) {
    if (argc < 3) usage();
    bool tests = strcmp(argv[1], "test") == 0, emit = tests || strcmp(argv[1], "emit") == 0;
    if (!emit && strcmp(argv[1], "parse") != 0) usage();
    if (emit && argc < 5) usage();
    Str words = cstr(argv[2]), out_path = emit ? cstr(argv[3]) : S("");
    Strs paths = { 0 };
    for (int i = emit ? 4 : 2; i < argc; i++) collect(cstr(argv[i]), &paths, tests && words.n > 0);
    EACH(Str, p, paths) push(&files, { *p, read_file(*p) });
    if (emit) {
        push(&paths, S("std/stage0.blood"));
        push(&files, { S("std/stage0.blood"), cstr(prelude) });
    }
    size_t ok = 0;
    Items items = parse_all(paths, &ok);
    if (!emit) return ok != paths.n;

    Items kept = { 0 };
    EACH(Item *, x, items) {
        Item *it = *x;
        if (!for_linux(it)) continue;
        // helpers live in any test file; only the chosen files' tests run
        if (it->kind == I_test && tests && !has_word(paths.v[it->file], words)) continue;
        if (it->kind == I_service) it->service.members = only(it->service.members);
        if (it->kind == I_layer) it->layer.members = only(it->layer.members);
        if (it->kind == I_impl) it->impl.members = only(it->impl.members);
        push(&kept, it);
    }

    static size_t step; // how far it got, when something fails
    Guard g;
    guard(&g);
    if (setjmp(g.at)) {
        if (step == 0) say("{s}: {s}\n", files.v[err_file].path, err_msg); else say("{s}\n", err_msg);
        return 1;
    }
    load(kept);
    step++;
    say("{d} names, {d} declared twice\n", name_count(), dup_decls.n);
    if (getenv("BL_DUPS")) EACH(Decl *, d, dup_decls) say("  {s}  {s}\n", (*d)->full, files.v[(*d)->item->file].path);
    all_std = getenv("BL_ALL_STD") != 0;
    if (tests) gen_tests(kept);
    else {
        Decl *d = decl_named(words);
        if (!d) { say("no definition {s}\n", words); return 1; }
        gen_entry(instance(d->item, decl_env(d), d->full, 0, 0));
    }
    gen_run();

    // BL_PARTS=8 writes OUT.h and OUT_0.c .. OUT_7.c so the C compiler can work on them side by side
    size_t parts = env_number("BL_PARTS", 1);
    Buf out = { 0 };
    if (parts > 1) put(&out, "#define BL_PARTS\n");
    put(&out, rt);
    put(&out, type_defs());
    put(&out, layer_structs());
    put(&out, str(&protos));
    if (parts <= 1) {
        put(&out, str(&hot));
        put(&out, str(&code));
        write_file(out_path, str(&out));
    } else {
        Str base = ends(out_path, ".c") ? cut(out_path, 0, out_path.n - 2) : out_path;
        write_file(fmt("{s}.h", base), str(&out));
        write_parts(base, "", parts, str(&code), cuts);
        // OUT_h0.c .. OUT_h2.c hold the functions worth optimising most
        write_parts(base, "h", 3, str(&hot), hot_cuts);
    }
    size_t show = env_number("BL_FAULTS", 40);
    for (size_t i = 0; i < faults.n && i < show; i++) say("{s}\n    in {s}\n", faults.v[i].msg, faults.v[i].title);
    say("{d} functions, {d} not compiled, {d} types, {d} MB of C\n", bodies, faults.n, type_count(), out.n >> 20);
    return faults.n > 0 ? 3 : 0;
}
