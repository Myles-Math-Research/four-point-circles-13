#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Build the two-center lemmas in isolation, leaving the shared cache untouched.
set -euo pipefail
cd -- "$(dirname -- "$0")"
LEAN=${LEAN:-lean}
export LEAN_NUM_THREADS=1
version=$("$LEAN" --version)
printf '%s\n' "$version"
case "$version" in *'version 4.36.0,'*) ;; *) echo 'Expected Lean 4.36.0' >&2; exit 1;; esac
files=(CirclesModel CirclesCount CirclesGeometry compatEvents search searchRows
       exactNormalize exactTestNormalize exactTestBound)
tmp=$(mktemp -d "$PWD/exact-pair-replay.XXXXXXXX")
export LEAN_PATH="$tmp"
cleanup() {
  for source in "${files[@]}"; do
    rm -f -- "$tmp/$source.olean" "$tmp/$source.olean.server" "$tmp/$source.olean.private" "$tmp/$source.ir"
  done
  rmdir "$tmp"
}
trap cleanup EXIT
for source in "${files[@]}"; do
  sha256sum "$source.lean"
  verdict=$("$LEAN" -j1 -o "$tmp/$source.olean" "$source.lean") || {
    printf '%s\n' "$verdict" >&2
    exit 1
  }
  if [[ -n "$verdict" ]]; then printf '%s\n' "$verdict"; fi
  if [[ "$verdict" == *sorryAx* ]]; then exit 1; fi
  case "$source" in
    exactTestNormalize) declaration='Circles.MarkFormula.planes' ;;
    exactTestBound) declaration='Circles.PairBound.two_centers_53' ;;
    *) continue ;;
  esac
  expected="'$declaration' depends on axioms: [propext, Classical.choice, Quot.sound]"
  [[ "$verdict" == *"$expected"* ]]
done
echo 'PASS. The two-center lemmas accepted their explicit hypotheses.'
