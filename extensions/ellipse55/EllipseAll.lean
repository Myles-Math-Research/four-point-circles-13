/- SPDX-License-Identifier: MIT
   The only file in this supplement requiring the full upper-bound proof. -/
import EllipseMaximal
import CirclesProof

namespace Circles.Ellipse.Degrees
open Lean.Grind

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0]

/-- Every admissible seed gives this degree and pair-incidence distribution. -/
theorem full (r : Seed K) : FullProfile r :=
  of_upper (Space.upper_of_high (an := aniso) Main.sign
    Classify.Twenty.Kernel.covers20 (Circles.Proof.pair53 K)) r

/-- Completeness supplies a seed, hence an actual extremal example. -/
theorem full_example (hc : Complete K) : ∃ r : Seed K, FullProfile r := by
  obtain ⟨r⟩ := hasSeed (poly_ivt hc)
  exact ⟨r, full r⟩

#print axioms full
#print axioms full_example
end Circles.Ellipse.Degrees
