/- SPDX-License-Identifier: MIT -/
import CirclesKernel
import CirclesTwins
import compatBridge

/- The two explicit obligations left for the projection computation.
   Neither includes an inequality on the number of four-point planes. -/
namespace Circles.Reduction
open Lean.Grind Space Space.Retained

variable {K : Type} [Field K] {C : Coord K} {P : Idx → Vec K} {i j : Idx}
    {T : Twins P i j}

/-- The direction permutation preserves the block sizes. Both recovered
    parameters, and all remaining cross-ratio tests, agree. -/
structure Compatible (H : T.Pairing) : Prop where
  sizes : ∀ s, (T.left.bag s).length = (T.right.bag (H.perm s)).length
  projective : Ratios.Projective (T.left.m.rays T.left.root T.left.param) H.rightTable
  left : (T.left.m.formula T.left.root).get (T.left.m.query T.left.root H.rightTable) =
       T.left.param ∧ T.left.m.testPair T.left.root H.rightTable
  right : ∃ g : T.right.Slot → T.left.Slot,
      (∀ y, H.perm (g y) = y) ∧ (∀ x, g (H.perm x) = x) ∧
      let B := fun x y => T.left.m.rays T.left.root T.left.param (g x) (g y)
      (T.right.m.formula T.right.root).get (T.right.m.query T.right.root B) =
        T.right.param ∧ T.right.m.testPair T.right.root B

/-- Arithmetic task on pairs of retained rooted models. A witness of
    Matched uses a single labeling of the 13 points for the whole mask. -/
def Arithmetic (K : Type) [Field K] (C : Coord K) : Prop :=
  ∀ (P : Idx → Vec K) (i j : Idx), NormalizedPair P i j →
    ∀ (T : Twins P i j) (H : T.Pairing), Compatible H → Masks.Matched C P i j

variable [IsCharP K 0]

theorem compatible (h : NormalizedPair P i j) (H : T.Pairing) : Compatible H :=
  ⟨H.length,H.frame h,H.forced h,H.reverse h⟩

theorem projection (models : Retained.Coverage K) (tables : Arithmetic K C) :
    Masks.ProjectionCover K C := by
  intro P i j h
  obtain ⟨T⟩ := models.twins h
  obtain ⟨H⟩ := T.pairing h
  exact tables P i j h T H (compatible h H)

theorem coverage (models : Retained.Coverage K) (tables : Arithmetic K C) :
    Ledger.Coverage K :=
  Masks.covered (projection models tables)

theorem pair_bound (models : Retained.Coverage K) (tables : Arithmetic K C) :
    Main.PairBound K 53 :=
  Ledger.pair_bound (coverage models tables)

open Ellipse
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem upper55 (models : Retained.Coverage K) (tables : Arithmetic K (coord aniso)) :
    Main.AtMost K 55 :=
  Main.upper_bridge (Space.upper_of_high (an := aniso) Main.sign
    Classify.Twenty.Kernel.covers20 (pair_bound models tables))

theorem solution (hc : Complete K) (models : Retained.Coverage K)
    (tables : Arithmetic K (coord aniso)) : Main.Solution K 55 := by
  fail_if_success exact Kernel.interval61 hc
  exact Kernel.solution_of_coverage hc (coverage models tables)

#print axioms compatible
#print axioms projection
#print axioms coverage
#print axioms pair_bound
#print axioms upper55
#print axioms solution
end Circles.Reduction
