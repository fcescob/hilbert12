#!/bin/sh
# Check the paper and its dependency closure with the pinned Lean toolchain.
set -eu
case "$#:${1-}" in
  0:) target=Universal ;;
  1:research) target=Research ;;
  *) echo "Usage: sh verify.sh [research]" >&2; exit 2 ;;
esac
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
run_lake build "$target"
run_lake env lean -DwarningAsError=true Audit.lean
run_lake env lean -DwarningAsError=true --run audit/KernelReplay.lean "$@"
