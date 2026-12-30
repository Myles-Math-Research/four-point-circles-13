# Lean replay record for the thirteen-point circle problem

The real theorem `OMA.S_maximum_four_point_circles_in_the_plane.main` gives the exact maximum **55**. It counts distinct circles of positive radius containing exactly four of thirteen distinct points in the real plane. The local statement and the proof use byte-identical definitions of `Attainable`.

## Kernel replay

Two successive runs of Lean 4.36.0 compiled 651 and 250 fresh local modules. The second run reused the 651 checked in the first. The dependency closure of `CirclesProof` contains all 901. Source hashes, ordered dependency keys, object hashes and compiler logs agree with the recorded build.

The local object scan counted 59,405 constants, including 36,192 theorem declarations. It found zero local axioms, placeholders, opaque declarations or references from safe declarations to unsafe constants. The three unsafe definitions are compiler-generated constructor-index helpers.

For 44 selected declarations, `#print axioms` and `Lean.collectAxioms` agreed. Forty-three use `propext`, `Classical.choice` and `Quot.sound`. The remaining declaration, `Circles.Ledger.of_model`, uses only `propext` and `Quot.sound`. The general theorem `Circles.Proof.answer` assumes `Circles.Ellipse.Complete K` over the specified ordered field.

## Real and geometric statements

Seven further modules use Mathlib and specialize the proof, including discharge of the real-field hypothesis. Six final targets passed fresh import checks with the same three standard axioms. Substituting 56 in each target produced six expected type mismatches. The kernel counts above exclude the adapters and Mathlib.

## Evidence and reproduction

The accompanying [JSON record](lean-audit.json) lists exact targets, toolchain details, source and log digests, and commands for the archived source layout. The recorded Mathlib revision comes from the cache history. Four direct dependency hashes are available for comparison. Set `MATHLIB_PATH` to the compiled Mathlib and dependency search path before the geometry replay.

The historical kernel audit log was last modified on 2026-12-29T12:12:48.478176Z and the last adapter control log on 2026-12-29T12:17:11.208158Z. These local filesystem times and the date of this offline review cannot establish priority or serve as independent timestamps. A new source replay verifies the mathematical result independently of those dates.
