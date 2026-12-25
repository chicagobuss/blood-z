# blood-z

A second [Blood](https://github.com/anomalyco/blood) compiler, written in Zig and in C, that builds the real one without any
Blood binary. It answers [Blood's issue 277](https://github.com/anomalyco/blood/issues/277).

Blood is written in Blood, so building it takes a Blood program someone else built. A bad one could add something to every
compiler it builds, and reading the source would never show it. This is the way around that: about 8,700 lines of C
written to compile one program, the Blood compiler at v0.0.19.

    Blood source --stage 0--> C --clang--> a slow Blood compiler --> the Blood compiler

The result is the same, byte for byte, as when the released Blood 0.0.19 compiles that source. So the released one added
nothing of its own.

There are two versions of stage 0. The Zig one in `src` came first and is the easier one to read. The one in `c` is the same
program in C; gcc, clang and even the tiny [tcc](https://bellard.org/tcc/) compile it. Both write exactly the same C, so either
one checks the other.

> This was written mostly by an AI (Claude), directed by [chicagobuss](https://github.com/chicagobuss). Don't take its word
> for the result. Run it.

This is not a fork of Blood and has no connection to its authors.

## Check it

With docker, on x86-64 Linux with AVX2. It needs about 26 GB of memory and 15 to 30 minutes:

    docker build -t blood-z . && docker run --rm --memory 40g blood-z

That downloads Ubuntu, tcc, LLVM 19, Blood's source and Blood's release, runs the chain (with stage 0 built by tcc), and only
then lets the official compiler build the same source to compare. The last line is `SAME` or `DIFFERENT`. It also lists every
program the build ran, and records every file it opened. For the optimised compiler, add `-e FLAGS=` and allow 44 GB.

Without docker, see the top of `prove.sh`. The sums we got, with Ubuntu 24.04's LLVM 19:

    --dev       496531b2d0f67e2bda1e8d6f40d05dbfa582c8ec88ef30a1d6d0ba94d8d4c5ba
    optimised   5415a02cdac08c99e80f00e0e3af046ed62465ab4f3ed20e5ed56298f8b66d19

<a id="on-to-v0022"></a>

## Later releases

Blood's releases name the compiler each was built with: v0.0.20 and v0.0.21 were built with v0.0.19, and each one after that
with the one before it.
`release/release.sh` runs Blood's own Linux x86-64 release build for one of them, from the compiler you give it, and compares
the result with the public download. So this goes from C source to v0.0.23, using a Blood binary only for comparisons:

    FLAGS= ./prove.sh p
    VERSION=0.0.21 release/release.sh r21 p/result
    VERSION=0.0.22 release/release.sh r22 r21/out/blood
    VERSION=0.0.23 release/release.sh r23 r22/out/blood

| Release | Built with | `blood-dev` | `blood` |
| --- | --- | --- | --- |
| v0.0.20 | our v0.0.19 | same as published | differs |
| v0.0.21 | our v0.0.19 | same as published | differs |
| v0.0.22 | that v0.0.21 | same as published | differs |
| v0.0.23 | that v0.0.22 | same as published | differs |

- `blood` differs, most likely because the build first records a profile of the compiler at work, and no two recordings are
  alike. With one saved profile, repeated builds are identical, so the profile Blood's authors recorded is probably all that is
  missing.
- For v0.0.20 we also ran the build from the official v0.0.19. It gives the same 125 MB package as ours, byte for byte.
- v0.0.19's own download can't be checked this way: it was built with v0.0.18, which was never released.

[Soccera1](https://github.com/Soccera1/blood/tree/bootstrap-from-blood-z) built v0.0.22 from an earlier version of this on their
own machine, with LLVM 23. Their branch has one command for the whole route, for when you want a compiler and not a comparison.

## What this doesn't show

- You still trust LLVM, the linker, and the system they run on. The C compiler for stage 0 matters less: we built it with tcc,
  gcc, clang and, in its other version, Zig, and it wrote the same C each time.
- It says nothing about whether Blood's source is good or safe. It only makes reading the source worthwhile.
- Only x86-64 Linux was checked.
- It is not a Blood compiler for daily use. It skips most of the checks, runs everything on one thread, and can't compile
  much of Blood's standard library tests.

## Reading it

Start with `src/main.zig`, or `c/main.c`, then in this order. The C files have the same names, with a few put together:

| File | What it does |
| --- | --- |
| `lex`, `parse`, `ast` | text to a tree |
| `names`, `types`, `sema` | what each name means; types; which implementation of a trait applies |
| `body` | function bodies to C, in one pass; the largest part |
| `derive` | code that Blood generates by running Blood programs; here written by hand |
| `intrinsics`, `runtime` | the few operations Blood leaves to the compiler |
| `rt.h`, `gc.h` | C that every program starts with, and the memory collector; used by both versions |
| `c/base` | only in the C version: text, lists, maps, printing |

Useful to know:

- A body is checked only when something calls it, with real types filled in. There is no generic checking.
- Ownership is not checked, because the real compiler has already accepted this source. A collector frees memory instead.
- What it cannot compile becomes a stop with the reason. 83 of the compiler's 71,838 functions have one, and building Blood
  reaches none of them.
- Derived hashes must use Blood's exact formula: some lookups work out a key's hash by hand.

`test.sh` runs a few small programs in a few seconds. `same.sh DIR A B` checks that two builds of stage 0 do the same: it compares
about 750 MB of C and every message, from the compiler, the standard library and their tests.

## License

MIT, like Blood. Parts of this follow Blood's source closely, so its copyright is in `LICENSE` too.
