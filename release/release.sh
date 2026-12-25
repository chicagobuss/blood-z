#!/bin/sh
# release.sh DIR SEED [PROFDATA]: Blood's own Linux x86-64 release build of VERSION (default 0.0.20), in the new
# folder DIR, started from the blood program SEED; then a comparison with the published release.
# Seeds, as Blood's releases use them: 0.0.20 and 0.0.21 start from 0.0.19, then each from the one before.
# Without PROFDATA it records a new profile, left in DIR/logs/blood.profdata, as Blood's release job does.
# Needs docker, git, curl; 10 to 20 minutes on 4 cores, about 8 GB of memory. The build itself has no network.
# Downloads are kept in ./cache next to this script.
set -eu
[ $# -ge 2 ] || { sed -n '2,8s/^# \{0,1\}//p' "$0"; exit 2; }
top=$(cd "$(dirname "$0")" && pwd); seed=$(readlink -f "$2"); prof=${3:+$(readlink -f "$3")}; v=${VERSION:-0.0.20}; k=$top/cache/$v
case $v in
  0.0.20) rev=aca318dd3399d2e5fd63f1c4ac201eb34419c615; sum=84c56ebaf9043debfb346ecb1e1463bfe58f95ad533884f2b26b890d7d7d91c7 ;;
  0.0.21) rev=37743b769c9addf5c6ed0357caede6d6e8979992; sum=d04da5052614a835d88a8b8f8e6a49d1a0351bdb8d20b0428f71d397247ab53c ;;
  0.0.22) rev=0d07ddcf89721ce27cff19f8a346029fc0f28937; sum=f2189452575967f00d754e8a9c67dc6a915f9d8e8110b65514dcf52547e20b7b ;;
  0.0.23) rev=f3fc22cb0beab5bef698feaf274a7d472deb61af; sum=22bc7b4896607dfc0d69dab91db54416b94367b81646e77d12054f682866ec9a ;;
  *) echo "VERSION is 0.0.20 to 0.0.23"; exit 2 ;;
esac
mkdir "$1"; r=$(cd "$1" && pwd); mkdir -p "$k"
docker build -q -t blood-z-release - < "$top/Dockerfile" > /dev/null
if [ ! -d "$k/src" ]; then git -c advice.detachedHead=false clone -q --depth 1 --branch "v$v" https://github.com/anomalyco/blood "$k/src.part"; mv "$k/src.part" "$k/src"; fi
[ "$(git -C "$k/src" rev-parse HEAD)" = "$rev" ] || { echo "not the v$v source"; exit 1; }
if [ ! -d "$k/public" ]; then
  curl -fsSLo "$k/public.tar.gz" "https://github.com/anomalyco/blood/releases/download/v$v/blood-$v-linux-x86_64.tar.gz"
  echo "$sum  $k/public.tar.gz" | sha256sum -c --quiet
  mkdir "$k/public.part"; tar -xzf "$k/public.tar.gz" -C "$k/public.part"; mv "$k/public.part" "$k/public"
fi
if [ ! -f "$top/cache/sysroot.log" ]; then sh "$k/src/tools/prepare-almalinux8-sysroot.sh" "$top/cache/sysroot" > "$top/cache/sysroot.part" 2>&1; mv "$top/cache/sysroot.part" "$top/cache/sysroot.log"; fi

mkdir "$r/logs" "$r/tmp" "$r/prev-sigs" "$r/seed" "$r/sysroot-al8" "$r/out"; : > "$r/prev-sigs/none"
set -- -e BLOOD_RELEASE_PROFDATA_OUT=/scratch/logs/blood.profdata
if [ -n "$prof" ]; then cp "$prof" "$r/saved.profdata"; set -- -e BLOOD_RELEASE_PROFDATA=/scratch/saved.profdata; fi
docker run --rm --network none --cpus "${CPUS:-4}" --memory 14g --memory-swap 14g -e HOST="$(id -u):$(id -g)" \
  -v "$k/src:/workspace:ro" -v "$r:/scratch" -v "$seed:/scratch/seed/blood:ro" -v "$top/cache/sysroot:/scratch/sysroot-al8:ro" \
  -e TMPDIR=/scratch/tmp -e BLOOD_JOBS=4 -e BLOOD_RELEASE_LTO=thin -e BLOOD_RELEASE_PGO=1 -e BLOOD_REQUIRE_UPGRADE=0 \
  -e BLOOD_PREV_SIGS_DIR=/scratch/prev-sigs -e BLOOD_META_OUT=/scratch/meta "$@" blood-z-release sh -eu -c '
    trap "chown -R $HOST /scratch/logs /scratch/tmp /scratch/dist /scratch/meta 2>/dev/null || :" EXIT
    sh /workspace/tools/build-linux-compiler-release.sh /scratch/seed/blood /scratch/sysroot-al8 /scratch/dist' > "$r/logs/build.log" 2>&1 ||
  { tail -5 "$r/logs/build.log"; exit 1; }
sha256sum "$r"/dist/*.tar.gz; tar -xzf "$r"/dist/*.tar.gz -C "$r/out"
for f in blood blood-dev; do
  if cmp -s "$r/out/$f" "$k/public/$f"; then echo "$f: same as the published v$v"; else echo "$f: differs from the published v$v"; fi
done
