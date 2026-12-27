#!/bin/sh
# The public p-adic certificate uses Lean 4.34.1, not the ray paper's 4.35.0-rc2.
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
if command -v mise >/dev/null 2>&1; then
  PATH="$(mise exec lean@4.34.1 -- lean --print-prefix)/bin:$PATH"
fi
: "${LEAN_NUM_THREADS:=4}"
export LEAN_NUM_THREADS
work=.lake/certificates
mkdir -p "$work/Export"
check() {
  if command -v sha256sum >/dev/null 2>&1; then
    echo "$2  $1" | sha256sum -c -
  else
    echo "$2  $1" | shasum -a 256 -c -
  fi
}
fetch() {
  if [ ! -f "$2" ]; then
    mkdir -p "$(dirname "$2")"
    curl -fsSL "$1" -o "$2.part"
    mv "$2.part" "$2"
  fi
  check "$2" "$3"
}
fields() {
  path=OAI/NumberTheory/Transcendence/$1.lean
  fetch "https://raw.githubusercontent.com/openai/math/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/$path" ".lake/fields/$path" "$2"
}
fields Fields/Core 80a5df15e603f0f778f5cd563ea85833486641a100004b4de43176408a0f9def
fields Fields/Kaehler c798e3e4cabc25f9aa5bb203a78c563fd3d53eab880c2cc4ce1d10269ff83569
fields Shared/FieldDerivation 664d512c5c1ef08dc1a915c82087e67bd4bf3c301a6cd8b655bffb9b52a51f09
fetch https://raw.githubusercontent.com/leanprover/lean4export/076e8e57707e813375e8f9da8bf989799ace9680/Export/Parse.lean "$work/Export/Parse.lean" 1f943b5cc776eece6d528937b976509c8bd57d10bc69a39b1c119bfb6d664286
lake env true
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  lake exe cache get
fi
lake build OAI.NumberTheory.Transcendence.Fields.Kaehler
file=$work/PadicLogarithms.solution.ndjson
if [ ! -f "$file.zst" ]; then
  curl -fsSL https://math.mit.edu/~drew/leopoldt/exports/PadicLogarithms.solution.ndjson.zst -o "$file.zst.part"
  mv "$file.zst.part" "$file.zst"
fi
trap 'rm -f "$file"' EXIT
zstd -qdf "$file.zst" -o "$file"
check "$file" 09f9c68973d3c8f6be2539d0d887c1874eb5c270f83faf286d2e3a3c3ad8a446
(cd "$work" && lean -o Export/Parse.olean -c Parse.c Export/Parse.lean)
LEAN_PATH="$work" lean -c "$work/Replay.c" Replay.lean
leanc -O2 -o "$work/replay" "$work/Parse.c" "$work/Replay.c"
lake env "$work/replay" "$file"
mv PadicCertificates.olean .lake/build/lib/lean/
lake env lean -DwarningAsError=true LogRigidity.lean
