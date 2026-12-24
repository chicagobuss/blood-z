#!/bin/sh
# build.sh [Debug|ReleaseSafe]: builds ./stage0. Needs Zig 0.17.1 (ZIG, or zig on the path).
cd "$(dirname "$0")" || exit 1
exec "${ZIG:-zig}" build-exe src/main.zig -O "${1:-ReleaseSafe}" --name stage0 --cache-dir .cache --global-cache-dir .cache/global -femit-bin=stage0
