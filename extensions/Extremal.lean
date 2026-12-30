/- SPDX-License-Identifier: MIT -/
import CirclesAndLines

namespace CircleAndLineSets
open CircleParameters

/-- Each distinct line through exactly four of the points uses up at least one
    unit of the sharp bound, even if we only know a subset of the lines. -/
theorem subtract_known_lines (P : Finset Point) (hp : P.card = 13)
    (C L : Finset (Set Point)) (hc : CircleSets.AllCircles P C)
    (hl : ∀ l ∈ L, FourLine P l) : C.card + L.card ≤ 55 := by
  obtain ⟨F,D,hh,le⟩ := exactMaximum.2 P hp
  have eq : F = C := Finset.ext fun l => (hh.1 l).trans (hc l).symm
  have sub : L ⊆ D := fun l h => (hh.2 l).mpr (hl l h)
  rw [eq] at le
  exact (Nat.add_le_add_left (Finset.card_le_card sub) _).trans le

theorem one_line (P : Finset Point) (hp : P.card = 13)
    (C : Finset (Set Point)) (hc : CircleSets.AllCircles P C)
    (l : Set Point) (hl : FourLine P l) : C.card ≤ 54 := by
  have le := subtract_known_lines P hp C {l} hc (by
    intro x hx
    rw [Finset.mem_singleton] at hx
    exact hx.symm ▸ hl)
  rw [Finset.card_singleton] at le
  omega

theorem extremal_excludes_four_lines (P : Finset Point) (hp : P.card = 13)
    (C : Finset (Set Point)) (hc : CircleSets.AllCircles P C)
    (h55 : C.card = 55) : ∀ l, ¬ FourLine P l := by
  intro l hl
  have := one_line P hp C hc l hl
  omega

#print axioms subtract_known_lines
#print axioms one_line
#print axioms extremal_excludes_four_lines
end CircleAndLineSets
