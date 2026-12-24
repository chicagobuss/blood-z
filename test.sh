#!/bin/sh
# test.sh: builds stage 0 and runs the small programs in tests/; each must exit 0. Takes a few seconds.
# BLOOD_SRC is Blood's source at v0.0.19; CLANG is clang 19 or newer.
cd "$(dirname "$0")" || exit 1
bad=0; mkdir -p out
c/build.sh ../out/stage0 || exit 1
for t in cow halves spawn; do
  out/stage0 emit "tests.$t.main" "out/$t.c" "${BLOOD_SRC:?set BLOOD_SRC to the Blood source at v0.0.19}/std" tests > "out/$t.log" 2>&1
  # 3: it skipped a function; reaching one stops the program
  case $? in 0|3) ;; *) tail -1 "out/$t.log"; bad=1; continue ;; esac
  "${CLANG:-clang}" -w -std=gnu11 -O0 -fno-strict-aliasing -march=x86-64-v3 -o "out/$t" "out/$t.c" -lm &&
    BL_GC=1 "out/$t"; r=$?
  echo "$t: exit $r"; [ $r = 0 ] || bad=1
done
exit $bad
