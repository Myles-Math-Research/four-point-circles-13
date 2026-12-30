/- SPDX-License-Identifier: MIT
   Identify the 55 listed circles with the full set of qualifying circles. -/
import EllipseExhaustive
import EllipseGeometry
import EllipsePairs

namespace Circles.Ellipse.Degrees
open Lean.Grind

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0]

/-- The coordinate predicates use the same center and squared radius as
    the lower-bound proof. Counting common circles refers to distinct points. -/
def FullProfile (r : Seed K) : Prop :=
  Profile aniso r ∧
  (∀ j, 0 < (family r j).rsq) ∧
  (∀ d : Circle K, 0 < d.rsq →
    count (fun i => @On K (coord aniso) (p r i) d) = 4 →
    ∃ j, family r j = d) ∧
  ∀ i j, i ≠ j →
    count (fun k => @On K (coord aniso) (p r i) (family r k) ∧
      @On K (coord aniso) (p r j) (family r k)) = if special i j then 5 else 4

theorem of_upper (bound : @Upper K (coord aniso) 55) (r : Seed K) : FullProfile r := by
  have hv := profile aniso r
  refine ⟨hv, positive r, ?_, ?_⟩
  · intro d hd hc
    have hn : d.rsq ≠ 0 := by grind
    exact @exhaustive K (coord aniso) 55 (p r) (family r) bound hv.1 d hn hc
  · exact @pairs_of_incidence K (coord aniso) (p r) (family r)
      (fun i k => on_iff aniso r _ (witness_good k) i)

#print axioms of_upper
end Circles.Ellipse.Degrees
