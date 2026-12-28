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
if [ "$target" = Research ]; then
  # Build the published statement by itself, without the class-field library.
  dir=.lake/combined-target
  spec=$dir/PublishedCombined.lean
  sha=a6326a4a459d998d61511b43c818ba57269e1ca27cb78b2ba48699aee88f6f4d
  src=https://raw.githubusercontent.com/conjectures-io/conjectures-validator/d2e4ba3398dd5a5337478154d483a50d240ac030
  mkdir -p "$dir"
  if [ ! -f "$spec" ]; then
    trap 'rm -f "$spec.part.$$"' EXIT
    curl -fsSL "$src/docs/review-decisions/2026-11-16-hilbert12-combined/Hilbert12Combined.lean" \
      -o "$spec.part.$$"
    mv "$spec.part.$$" "$spec"
  fi
  if command -v sha256sum >/dev/null 2>&1; then
    printf '%s  %s\n' "$sha" "$spec" | sha256sum -c -
  else
    printf '%s  %s\n' "$sha" "$spec" | shasum -a 256 -c -
  fi
  run_lake env lean -DwarningAsError=true -R "$dir" -o .lake/build/lib/lean/PublishedCombined.olean "$spec"
fi
run_lake env lean -DwarningAsError=true Audit.lean
run_lake env lean -DwarningAsError=true --run audit/KernelReplay.lean "$@"
