/- SPDX-License-Identifier: MIT
   Degrees in the 55-circle ellipse construction. The entries come
   directly from the original lower-bound witness in EllipseCount. -/
import EllipseCount

namespace Circles.Ellipse.Degrees

/-- Count a label inside the original 55 rows, using decidable membership. -/
def occurrences (i : Fin 13) : Nat :=
  sum (fun j : Fin 55 => if (witness j).has i then 1 else 0)

set_option maxHeartbeats 1000000 in
theorem occurrences_eq : ∀ i : Fin 13, occurrences i = if i = 0 then 16 else 17 := by
  decide +kernel

theorem count_witness (i : Fin 13) :
    count (fun j : Fin 55 => (witness j).has i) = if i = 0 then 16 else 17 := by
  refine Eq.trans ?_ (occurrences_eq i)
  unfold count occurrences
  apply sum_eq
  intro j
  by_cases h : (witness j).has i
  · rw [bit_yes h, ite_eq_left h]
  · rw [bit_no h, ite_eq_right h]

variable {K : Type} [Coord K] {x : Fin 13 → Point K} {c : Fin 55 → Circle K}

/-- Transfer the finite count through the exact incidence equivalences. -/
theorem of_incidence (h : ∀ i j, On (x i) (c j) ↔ (witness j).has i) :
    (∀ i, degree x c i = if i = 0 then 16 else 17) ∧
    count (fun i => degree x c i = 16) = 1 ∧
    count (fun i => degree x c i = 17) = 12 := by
  have row (i) : degree x c i = if i = 0 then 16 else 17 :=
    (count_eq (h i)).trans (count_witness i)
  refine ⟨row, ?_, ?_⟩
  · refine Eq.trans (count_eq ?_) (count_one (0 : Fin 13))
    intro i
    rw [row]
    split <;> omega
  · have hx := count_except (0 : Fin 13)
    have hz : count (fun i : Fin 13 => i ≠ 0) = 12 := by omega
    refine Eq.trans (count_eq ?_) hz
    intro i
    rw [row]
    split <;> omega

#print axioms occurrences_eq
#print axioms count_witness
#print axioms of_incidence
end Circles.Ellipse.Degrees
