# blood-z

A second [Blood](https://github.com/anomalyco/blood) compiler, written in Zig, that builds the real one without any Blood binary.

Blood is written in Blood, so building it takes a Blood program someone else built. A bad one could add something to every
compiler it builds, and reading the source would never show it. This is the way around that: about 9,300 lines
(mostly Zig, some C) written to compile one program, the Blood compiler at v0.0.19.

    Blood source --stage 0 (Zig)--> C --zig cc--> a slow Blood compiler --> the Blood compiler

The result is the same, byte for byte, as when the released Blood 0.0.19 compiles that source. So the released one added
nothing of its own.

> This was written mostly by an AI (Claude), directed by [chicagobuss](https://github.com/chicagobuss). Don't take its word
> for the result. Run it.

This is not a fork of Blood and has no connection to its authors.

## Check it

With docker, on x86-64 Linux with AVX2. It needs about 26 GB of memory and 15 to 30 minutes:

    docker build -t blood-z . && docker run --rm --memory 40g blood-z

That downloads Ubuntu, LLVM 19, Zig 0.17.1, Blood's source and Blood's release, runs the chain, and only then lets the
official compiler build the same source to compare. The last line is `SAME` or `DIFFERENT`. It also lists every
program the build ran, and records every file it opened. For the optimised compiler, add `-e FLAGS=` and allow 44 GB.

Without docker, see the top of `prove.sh`. The sums we got, with Ubuntu 24.04's LLVM 19:

    --dev       496531b2d0f67e2bda1e8d6f40d05dbfa582c8ec88ef30a1d6d0ba94d8d4c5ba
    optimised   5415a02cdac08c99e80f00e0e3af046ed62465ab4f3ed20e5ed56298f8b66d19

## The files people download

`release/release.sh DIR SEED` runs Blood's own release build of v0.0.20, starting from the v0.0.19 compiler you give it:

- Started from our optimised v0.0.19 or from the official one, it gives the same 125 MB package, byte for byte.
- `blood-dev` in that package is identical to the one in the public v0.0.20 download.
- `blood` is not. The build first records a profile of the compiler at work, and no two recordings are alike. With one saved
  profile, repeated builds are identical, so the profile Blood's authors recorded is probably all that is missing.

v0.0.19's own download can't be checked this way: it was built with v0.0.18, which was never released.

## What this doesn't show

- You still trust Zig, LLVM, the linker, and the system they run on.
- It says nothing about whether Blood's source is good or safe. It only makes reading the source worthwhile.
- Only x86-64 Linux was checked.
- It is not a Blood compiler for daily use. It skips most of the checks, runs everything on one thread, and can't compile
  much of Blood's standard library tests.

## Reading it

Start with `src/main.zig`, then in this order:

| File | What it does |
| --- | --- |
| `lex`, `parse`, `ast` | text to a tree |
| `names`, `types`, `sema` | what each name means; types; which implementation of a trait applies |
| `body` | function bodies to C, in one pass; the largest part |
| `derive` | code that Blood generates by running Blood programs; here written by hand |
| `intrinsics`, `runtime` | the few operations Blood leaves to the compiler |
| `rt.h`, `gc.h` | C that every program starts with, and the memory collector |

Useful to know:

- A body is checked only when something calls it, with real types filled in. There is no generic checking.
- Ownership is not checked, because the real compiler has already accepted this source. A collector frees memory instead.
- What it cannot compile becomes a stop with the reason. 83 of the compiler's 71,838 functions have one, and building Blood
  reaches none of them.
- Derived hashes must use Blood's exact formula: some lookups work out a key's hash by hand.

`test.sh` runs a few small programs in about a minute.

## License

MIT, like Blood. Parts of this follow Blood's source closely, so its copyright is in `LICENSE` too.
