#!/bin/sh
# test.sh: builds stage 0 and runs the small programs in tests/; each must exit 0. Takes about a minute.
# BLOOD_SRC is Blood's source at v0.0.19; ZIG is Zig 0.17.1.
cd "$(dirname "$0")" || exit 1
zig=${ZIG:-zig}; bad=0; mkdir -p out
./build.sh Debug || exit 1
for t in cow halves; do
  ./stage0 emit "tests.$t.main" "out/$t.c" "${BLOOD_SRC:?set BLOOD_SRC to the Blood source at v0.0.19}/std" tests > "out/$t.log" 2>&1 &&
    "$zig" cc -w -std=gnu11 -O0 -fno-strict-aliasing -fno-sanitize=all -march=x86_64_v3 -o "out/$t" "out/$t.c" -lm &&
    BL_GC=1 "out/$t"; r=$?
  echo "$t: exit $r"; [ $r = 0 ] || bad=1
done
exit $bad
