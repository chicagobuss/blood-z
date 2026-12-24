#!/bin/sh
# prove.sh DIR: stage 0 -> C -> a Blood compiler -> the Blood compiler, in the new folder DIR.
# Then an official Blood 0.0.19 (OFFICIAL) builds the same source, and the two results are compared.
#
#   BLOOD_SRC  Blood's source at v0.0.19           LLVM      folder with LLVM 19's clang and ld.lld
#   OFFICIAL   the released blood 0.0.19 program   CC        any C compiler, for stage 0 (LLVM's clang)
#   JOBS       C files compiled at once (3)        MEM       most GB of memory to use (36)
#   FLAGS      --dev (default); empty for the optimised compiler
#   ZIG        Zig 0.17.1: also builds the Zig version of stage 0, which must write the same C
#
# x86-64 Linux with AVX2, strace, 15 to 30 minutes, about 26 GB of memory (32 for the optimised compiler).
# OFFICIAL is not touched until our own result is finished.
set -eu
[ $# = 1 ] || { sed -n '2,14s/^# \{0,1\}//p' "$0"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "${BLOOD_SRC:?set BLOOD_SRC}" && pwd); llvm=${LLVM:-/usr/lib/llvm-19/bin}; flags=${FLAGS---dev}
for t in ${ZIG:-} strace "$llvm/clang" "$llvm/ld.lld"; do command -v "$t" > /dev/null || { echo "missing: $t"; exit 2; }; done
mkdir "$1"; d=$(cd "$1" && pwd); say() { date -u +"%T $*"; }

cc=${CC:-$llvm/clang}
say "stage 0, from $(cat "$here"/c/*.[ch] "$here"/src/*.h "$here"/src/*.blood | wc -l) lines, with $cc"
cp -r "$here/src" "$here/c" "$d/"; mkdir "$d/gen" "$d/home" "$d/ws" "$d/ws/pkg"
CC=$cc "$d/c/build.sh" "$d/stage0"

say "the Blood compiler, to C"
to_c() { # fails when it skipped any function; reaching one stops the build below
  (cd "$src" && BL_PARTS=7 BL_FAULTS=100000 "$1" emit blood.drive.main "$2/blood.c" std compiler pkg/binfmt pkg/core pkg/diff pkg/verify) > "$2.log" 2>&1 || true
}
to_c "$d/stage0" "$d/gen"; tail -1 "$d/gen.log"; [ -s "$d/gen/blood_6.c" ]
if [ -n "${ZIG:-}" ]; then
  mkdir "$d/gen-zig"
  (cd "$d" && "$ZIG" build-exe src/main.zig -O ReleaseSafe --name stage0-zig --cache-dir "$d/zig" --global-cache-dir "$d/zig" -femit-bin=stage0-zig)
  to_c "$d/stage0-zig" "$d/gen-zig"
  diff -r "$d/gen" "$d/gen-zig" && cmp "$d/gen.log" "$d/gen-zig.log" && say "the Zig version of stage 0 writes the same C"
fi

say "C to a program"
cd "$d/gen"; ls blood_*.c | xargs -P "${JOBS:-3}" -I{} "$llvm/clang" -w -std=gnu11 -fno-strict-aliasing -march=x86-64-v3 -O1 -c -o {}.o {}
"$llvm/clang" --ld-path="$llvm/ld.lld" -o "$d/blood" blood_*.o -lm

say "that program builds the Blood compiler"
for p in std compiler package.blood pkg/binfmt pkg/core pkg/diff pkg/verify; do cp -r "$src/$p" "$d/ws/$p"; done
echo 'Workspace { members: ["std", "compiler", "pkg/*"] }' > "$d/ws/workspace.blood"
cd "$d/ws"
env -i PATH="$llvm:/usr/bin:/bin" HOME="$d/home" LC_ALL=C BLOOD_OBJ_CACHE=0 BLOOD_JOBS=1 BL_HEAP="${MEM:-36}" \
  strace -f --seccomp-bpf -qq -e trace=execve,openat,open -e status=successful -o "$d/files" \
  "$d/blood" --db "$d/store" build $flags blood.drive.main -o "$d/result" > "$d/build.log" 2>&1 || { tail -5 "$d/build.log"; exit 1; }

say "programs it ran:"
grep -o 'execve("[^"]*"' "$d/files" | sort | uniq -c
grep -o 'open[a-z]*([^"]*"/[^"]*"' "$d/files" | cut -d'"' -f2 | grep -v "^$d/" | sort | uniq -c > "$d/outside"
say "files it opened outside $d: $(wc -l < "$d/outside"), listed in $d/outside"
# a file another Blood compiler left behind would spoil the proof (it may list its folder in /tmp, not read from it)
if grep -E '/\.blood/|/\.cache/blood|/tmp/blood-[a-z]*-[0-9]*/.' "$d/outside" | grep -vE '/libs$|/lock\.'; then say "READ ANOTHER BLOOD'S FILES"; exit 1; fi
got=$(sha256sum "$d/result" | cut -d' ' -f1); say "ours     $got"

if [ -z "${OFFICIAL:-}" ]; then say "set OFFICIAL to compare with an official Blood 0.0.19"; exit 0; fi
say "the official compiler builds the same source"
mkdir "$d/home2"
env -i PATH="$llvm:/usr/bin:/bin" HOME="$d/home2" LC_ALL=C BLOOD_OBJ_CACHE=0 BLOOD_JOBS=4 \
  "$OFFICIAL" --db "$d/store2" build $flags blood.drive.main -o "$d/official" > "$d/official.log" 2>&1 || { tail -5 "$d/official.log"; exit 1; }
say "official $(sha256sum "$d/official" | cut -d' ' -f1)"
if cmp "$d/result" "$d/official"; then say "SAME"; else say "DIFFERENT"; exit 1; fi
