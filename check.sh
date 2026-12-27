#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
# Either run as 'lake env bash check.sh' (recommended), or supply MATHLIB_ROOT
# pointing to the pinned Mathlib checkout with prebuilt official dependencies.
if [[ -n "${MATHLIB_ROOT:-}" ]]; then
  export LEAN_PATH="$MATHLIB_ROOT/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
  for dep in "$MATHLIB_ROOT"/.lake/packages/*; do
    if [[ -d "$dep/.lake/build/lib/lean" ]]; then
      export LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib/lean"
    fi
  done
fi
lean --version
BLD="$(mktemp -d)"
cp "$ROOT"/src/*.lean "$BLD/"
cd "$BLD"
export LEAN_PATH="$BLD${LEAN_PATH:+:$LEAN_PATH}"
for mod in RestrictionProduct PowerClosure VerifiedCore Semantics Split CoreLift CoreCRT Tail Contraction SidesFromW Budget Basis Frame Six GroupGap Embed AllPowers Limit; do
  echo "== $mod =="
  lean -j 1 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
echo "Checks passed."
