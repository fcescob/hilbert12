#!/bin/sh
# Check the paper and its dependency closure with the pinned Lean toolchain.
set -eu
if [ "$#" -ne 0 ]; then
  echo "Usage: sh verify.sh" >&2
  exit 2
fi
cd "$(dirname "$0")"
: "${LEAN_NUM_THREADS:=4}"
export LEAN_NUM_THREADS
if command -v mise >/dev/null 2>&1; then
  run_lake() { mise exec lean@4.35.0-rc2 -- lake "$@"; }
else
  run_lake() { lake "$@"; }
fi
run_lake env true
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  run_lake exe cache get
fi
run_lake build Universal
run_lake env lean -DwarningAsError=true Audit.lean
run_lake env lean -DwarningAsError=true --run audit/KernelReplay.lean
