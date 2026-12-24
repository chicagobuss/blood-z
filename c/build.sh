#!/bin/sh
# build.sh [OUT]: builds stage 0 from C, as OUT (./stage0). Needs a C compiler (CC, or cc) and sed, nothing else.
cd "$(dirname "$0")" || exit 1
quote() { sed 's/[\\"]/\\&/g; s/^/"/; s/$/\\n"/' "$1"; } # a file as a C string
quote ../src/rt.h > rt.inc && quote ../src/prelude.blood > prelude.inc || exit 1
exec "${CC:-cc}" ${CFLAGS:--O2} -std=gnu11 -o "${1:-stage0}" main.c base.c lex.c parse.c sema.c derive.c body.c intrinsics.c
