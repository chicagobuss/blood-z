#!/bin/sh
# same.sh DIR A B..: are A, B.. the same stage 0? Has each compile all sorts of things into DIR, and compares
# every file and message. Needs the v0.0.19 source
# (BLOOD_SRC) and about 15 GB of memory for a minute or two.
set -u
dir=$(mkdir -p "$1" && cd "$1" && pwd) || exit 1; shift
here=$(cd "$(dirname "$0")" && pwd)
src=${BLOOD_SRC:?the v0.0.19 source}
all="std compiler pkg/binfmt pkg/core pkg/diff pkg/verify"
i=0
for s0; do
    s0=$(realpath "$s0"); i=$((i + 1)); d=$dir/$i
    mkdir "$d" || exit 1
    # each line: a name, then what to do
    while read -r name what; do
        (cd "$src" && eval "BL_FAULTS=100000 $what" > "$d/$name.log" 2>&1; echo "exit $?" >> "$d/$name.log") &
    done <<LIST
compiler BL_PARTS=7 "$s0" emit blood.drive.main "$d/blood.c" $all
one      "$s0" emit blood.drive.main "$d/one.c" $all
everyfn  BL_ALL_STD=1 "$s0" emit blood.drive.main "$d/everyfn.c" $all
std      BL_PARTS=4 "$s0" test std/ "$d/std.c" std
tests    BL_PARTS=4 "$s0" test compiler/ "$d/tests.c" $all
cow      "$s0" emit tests.cow.main "$d/cow.c" std "$here/tests"
spawn    "$s0" emit tests.spawn.main "$d/spawn.c" std "$here/tests"
halves   "$s0" emit tests.halves.main "$d/halves.c" std "$here/tests"
parse    "$s0" parse .
noname   "$s0" emit no.such.name "$d/x.c" std
usage    "$s0"
LIST
    wait
done
cd "$dir" && n=0 && ok=0
for f in 1/*; do
    n=$((n + 1)); same=yes
    for k in $(seq 2 $i); do cmp "$f" "$k/${f#1/}" || same=no; done
    [ $same = yes ] && ok=$((ok + 1))
done
echo "$ok of $n files are the same, $(du -sh 1 | cut -f1) from each of $i builds"
[ $ok = $n ]
