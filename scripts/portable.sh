#!/usr/bin/env bash
# From a fresh copy with Lean 4.37.0 and its utilities on PATH.
set -euo pipefail
cd "$(dirname "$0")/.."
export MIMALLOC_PURGE_DELAY=0 MIMALLOC_PURGE_DECOMMITS=1 LEAN_NUM_THREADS=1 MATHLIB_NO_CACHE_ON_UPDATE=1 REPLAY_JOBS=1
# Build expensive kernels individually, even on a host with many cores.
for unit in KernA KernB KernC KernD SmallKern4 SmallKern5 SmallKern6A SmallKern6B SmallKern6C SmallKern6D; do
  lake build "JL01.$unit"
done
python3 scripts/replay.py replay
python3 scripts/check.py
python3 scripts/local.py
python3 scripts/exclude.py
