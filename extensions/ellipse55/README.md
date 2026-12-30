# Degrees and pairs in the 55-circle ellipse construction

The labels and the 55 four-element sets are exactly the lower-bound witness in
`EllipseCount.lean`. The [ellipse construction of Lin et al.](https://arxiv.org/abs/1607.06597)
is used with the main proof's normalization. The [Lean coordinates](../../src/exact.lean) have semiaxes 2 and 4. The construction doubles the angle of each root of unity, which permutes the labels and preserves the zero-sum rule. Label zero lies at `(2, 0)` and belongs to 16 of the circles. The remaining twelve points
belong to 17 each. The total degree is 220.

For distinct labels `i,j` modulo 13, the pair lies on five circles if one of
`i+j`, `3i+j`, `i+3j` vanishes, and on four otherwise. The five-circle pairs
form two disjoint copies of the complete bipartite graph K₃,₃. Their parts
are {1,3,9} and {4,10,12}, then {2,5,6} and {7,8,11}. Label zero is isolated.
Thus 18 pairs lie on five circles and 60 lie on four.

## What Lean checks

All theorem names below are in `Circles.Ellipse.Degrees`.

- `occurrences_eq` and `shared_eq` check the individual entries with
  `decide +kernel`. Theorems `two_bipartite` and `pair_totals` check the graph
  and its counts.
- `profile` uses the incidence equivalence `on_iff` for the actual coordinates.
  The theorem `ellipse55` supplies a seed over a complete linearly ordered
  field of characteristic zero and verifies that all squared radii are positive.
- `exhaustive` proves that a valid family reaching a universal upper bound
  contains every qualifying circle. The theorem `full` uses the main
  proof's bound and adds all pair counts for every seed. The theorem
  `full_example` supplies such an example over the same complete field.

These statements describe the particular ellipse construction. They leave
open the classification of other extremal configurations.

## Replay

Use Lean 4.36.0. The supplement uses only the Lean distribution and the
kernel proof sources. The commands below start at the main release root
and use the source files in this directory.

For the label counts, geometry and conditional exhaustiveness, seven source
modules suffice. The last command checks the combined result conditional
on the universal upper bound.

~~~sh
set -eu
out=$(mktemp -d)
export LEAN_PATH="$out"
(
  cd src
  for m in CirclesModel CirclesCount EllipseIndex EllipseCount exact exactIVT exactComplete
  do
    lean -j1 -o "$out/$m.olean" "$m.lean"
  done
)
(
  cd extensions/ellipse55
  for m in EllipseDegrees EllipseExhaustive EllipsePairs EllipseGeometry EllipseMaximal
  do
    lean -j1 -o "$out/$m.olean" "$m.lean"
  done
)
~~~

For the unconditional upper bound use the full kernel build. Run the
following from the release root with a fresh output directory. Skip the
build command if an existing verified kernel is available there.

~~~sh
set -eu
python3 -B build.py kernel --out ../kernel-artifacts
cd extensions/ellipse55
out=$(mktemp -d)
export LEAN_PATH="$out:../../../kernel-artifacts"
for m in EllipseDegrees EllipseExhaustive EllipsePairs EllipseGeometry EllipseMaximal EllipseAll
do
  lean -j1 -o "$out/$m.olean" "$m.lean"
done
~~~

Each file prints the axioms of its main theorems. The final two theorems
use only `propext`, `Classical.choice` and `Quot.sound`.
