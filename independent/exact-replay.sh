#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Run in a tree containing the nine Lean sources listed below.
set -euo pipefail
cd -- "$(dirname -- "$0")"
LEAN=${LEAN:-lean}
export LEAN_NUM_THREADS=1
version=$("$LEAN" --version)
printf '%s\n' "$version"
case "$version" in *'version 4.36.0,'*) ;; *) echo 'Expected Lean 4.36.0' >&2; exit 1;; esac
files=(CirclesModel CirclesCount EllipseIndex EllipseCount exact exactIVT exactComplete exactIsolate exactCheck)
if [[ "${1:-}" == --all ]]; then
  files=(CirclesModel CirclesCount EllipseIndex EllipseCount exact exactIVT exactComplete exactIsolate
         CirclesGeometry compatEvents search searchRows searchLift exactSupports exactNormalize exactCheck)
elif (( $# )); then
  echo 'Usage: bash exact-replay.sh [--all]' >&2
  exit 2
fi
tmp=$(mktemp -d "$PWD/exact-replay.XXXXXXXX")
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
done
expected="'Circles.Ellipse.Audit.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]"
[[ "$verdict" == *"$expected"* ]]
# Submit the weaker theorem to the same 55-circle type, leaving no fallback.
if bad=$(sed -e '/^  fail_if_success exact weak hc$/d' \
    -e 's/^  exact bridge (lower_complete hc)$/  exact weak hc/' exactCheck.lean | "$LEAN" -j1 --stdin); then
  echo 'A weaker theorem passed the acceptance check' >&2
  exit 1
fi
[[ "$bad" == *"error: Type mismatch"*"Statement K 54"*"Statement K 55"* ]]
echo 'PASS. Lean accepted 55, rejected 54 and proved the bad scaling counterexample.'
