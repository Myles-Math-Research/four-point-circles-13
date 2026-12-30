/- SPDX-License-Identifier: MIT
   Coordinate interpretation of the checked label counts. -/
import EllipseDegrees
import exactComplete

namespace Circles.Ellipse.Degrees
open Lean.Grind

variable {K : Type} [Field K] [IsCharP K 0]

/-- The original construction, with the original label order. -/
def family (r : Seed K) (j : Fin 55) : Circle K := quadCircle r (witness j)

def Profile (an : Aniso K) (r : Seed K) : Prop :=
  let d := @degree K (coord an) 13 55 (p r) (family r)
  @Valid K (coord an) 13 55 (p r) (family r) ∧
  (∀ i, d i = if i = 0 then 16 else 17) ∧
  count (fun i => d i = 16) = 1 ∧ count (fun i => d i = 17) = 12

/-- Exact incidence, distinctness and degrees hold for every seed. -/
theorem profile (an : Aniso K) (r : Seed K) : Profile an r := by
  have inc (i j) : @On K (coord an) (p r i) (family r j) ↔ (witness j).has i :=
    on_iff an r _ (witness_good j) i
  refine ⟨⟨p_inj r, ?_, ?_⟩, @of_incidence K (coord an) (p r) (family r) inc⟩
  · intro j k he
    apply witness_distinct
    apply Quad.ext_has (witness_good j) (witness_good k)
    intro i
    rw [← inc i j, ← inc i k, he]
  · intro j
    exact ⟨rsq_ne_zero an r _ (witness_good j),
      (count_eq (fun i => inc i j)).trans (Quad.four (witness_good j))⟩

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem positive (r : Seed K) (j : Fin 55) : 0 < (family r j).rsq := by
  let x := p r (witness j).a
  let y := (family r j).center
  have he := (on_iff aniso r _ (witness_good j) (witness j).a).mpr (Or.inl rfl)
  change (x.1-y.1)*(x.1-y.1) + (x.2-y.2)*(x.2-y.2) = (family r j).rsq at he
  have hn : (family r j).rsq ≠ 0 := rsq_ne_zero aniso r _ (witness_good j)
  have hx := OrderedRing.sq_nonneg (a := x.1 - y.1)
  have hy := OrderedRing.sq_nonneg (a := x.2 - y.2)
  grind

/-- The ordered-field endpoint used for the real plane. -/
theorem ellipse55 (hc : Complete K) :
    ∃ r : Seed K, Profile aniso r ∧ ∀ j, 0 < (family r j).rsq := by
  obtain ⟨r⟩ := hasSeed (poly_ivt hc)
  exact ⟨r, profile aniso r, positive r⟩

#print axioms profile
#print axioms positive
#print axioms ellipse55
end Circles.Ellipse.Degrees
