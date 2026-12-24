#!/bin/sh
# release.sh DIR SEED [PROFDATA]: Blood's own v0.0.20 Linux x86-64 release build, in the new folder DIR,
# started from the blood 0.0.19 program SEED; then a comparison with the published v0.0.20.
# Without PROFDATA it records a new profile, left in DIR/logs/blood.profdata, as Blood's release job does.
# Needs docker, git, curl; 10 to 20 minutes on 4 cores, about 8 GB of memory. The build itself has no network.
# Downloads are kept in ./cache next to this script.
set -eu
[ $# -ge 2 ] || { sed -n '2,7s/^# \{0,1\}//p' "$0"; exit 2; }
top=$(cd "$(dirname "$0")" && pwd); seed=$(readlink -f "$2"); prof=${3:+$(readlink -f "$3")}; k=$top/cache
mkdir "$1"; r=$(cd "$1" && pwd); mkdir -p "$k"
docker build -q -t blood-z-release "$top" > /dev/null
if [ ! -d "$k/src" ]; then git -c advice.detachedHead=false clone -q --depth 1 --branch v0.0.20 https://github.com/anomalyco/blood "$k/src.part"; mv "$k/src.part" "$k/src"; fi
[ "$(git -C "$k/src" rev-parse HEAD)" = aca318dd3399d2e5fd63f1c4ac201eb34419c615 ] || { echo "not the v0.0.20 source"; exit 1; }
if [ ! -d "$k/public" ]; then
  curl -fsSLo "$k/public.tar.gz" https://github.com/anomalyco/blood/releases/download/v0.0.20/blood-0.0.20-linux-x86_64.tar.gz
  echo "84c56ebaf9043debfb346ecb1e1463bfe58f95ad533884f2b26b890d7d7d91c7  $k/public.tar.gz" | sha256sum -c --quiet
  mkdir "$k/public.part"; tar -xzf "$k/public.tar.gz" -C "$k/public.part"; mv "$k/public.part" "$k/public"
fi
if [ ! -f "$k/sysroot.log" ]; then sh "$k/src/tools/prepare-almalinux8-sysroot.sh" "$k/sysroot" > "$k/sysroot.part" 2>&1; mv "$k/sysroot.part" "$k/sysroot.log"; fi

mkdir "$r/logs" "$r/tmp" "$r/prev-sigs" "$r/seed" "$r/sysroot-al8" "$r/out"; : > "$r/prev-sigs/none"
set -- -e BLOOD_RELEASE_PROFDATA_OUT=/scratch/logs/blood.profdata
if [ -n "$prof" ]; then cp "$prof" "$r/saved.profdata"; set -- -e BLOOD_RELEASE_PROFDATA=/scratch/saved.profdata; fi
docker run --rm --network none --cpus "${CPUS:-4}" --memory 14g --memory-swap 14g -e HOST="$(id -u):$(id -g)" \
  -v "$k/src:/workspace:ro" -v "$r:/scratch" -v "$seed:/scratch/seed/blood:ro" -v "$k/sysroot:/scratch/sysroot-al8:ro" \
  -e TMPDIR=/scratch/tmp -e BLOOD_JOBS=4 -e BLOOD_RELEASE_LTO=thin -e BLOOD_RELEASE_PGO=1 -e BLOOD_REQUIRE_UPGRADE=0 \
  -e BLOOD_PREV_SIGS_DIR=/scratch/prev-sigs -e BLOOD_META_OUT=/scratch/meta "$@" blood-z-release sh -eu -c '
    trap "chown -R $HOST /scratch/logs /scratch/tmp /scratch/dist /scratch/meta 2>/dev/null || :" EXIT
    sh /workspace/tools/build-linux-compiler-release.sh /scratch/seed/blood /scratch/sysroot-al8 /scratch/dist' > "$r/logs/build.log" 2>&1 ||
  { tail -5 "$r/logs/build.log"; exit 1; }
sha256sum "$r"/dist/*.tar.gz; tar -xzf "$r"/dist/*.tar.gz -C "$r/out"
for f in blood blood-dev; do
  if cmp -s "$r/out/$f" "$k/public/$f"; then echo "$f: same as the published v0.0.20"; else echo "$f: differs from the published v0.0.20"; fi
done
