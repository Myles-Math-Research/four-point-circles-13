/- SPDX-License-Identifier: MIT
   The five-circle pairs form two complete bipartite graphs on six
   labels each. Label zero has no five-circle partner. -/
import EllipseDegrees

namespace Circles.Ellipse.Degrees

def special (i j : Fin 13) : Prop :=
  i + j = 0 ∨ 3*i + j = 0 ∨ i + 3*j = 0

instance (i j : Fin 13) : Decidable (special i j) := by
  unfold special
  infer_instance

def shared (i j : Fin 13) : Nat :=
  sum (fun k : Fin 55 => if (witness k).has i ∧ (witness k).has j then 1 else 0)

/- The number of rows containing two distinct labels is four or five. -/
set_option maxHeartbeats 2000000 in
theorem shared_eq : ∀ i j : Fin 13, i ≠ j →
    shared i j = if special i j then 5 else 4 := by
  decide +kernel

/-- The four sides are {1,3,9}, {4,10,12}, {2,5,6} and {7,8,11}. -/
def side (i : Fin 13) : Nat :=
  match i.val with
  | 1 | 3 | 9 => 1
  | 4 | 10 | 12 => 2
  | 2 | 5 | 6 => 3
  | 7 | 8 | 11 => 4
  | _ => 0

theorem two_bipartite : ∀ i j : Fin 13, i ≠ j → (special i j ↔
    (side i = 1 ∧ side j = 2) ∨ (side i = 2 ∧ side j = 1) ∨
    (side i = 3 ∧ side j = 4) ∨ (side i = 4 ∧ side j = 3)) := by
  decide +kernel

def pairTotal (n : Nat) : Nat :=
  sum (fun i : Fin 13 => sum (fun j : Fin 13 =>
    if i < j ∧ (if special i j then 5 else 4) = n then 1 else 0))

theorem pair_totals : pairTotal 4 = 60 ∧ pairTotal 5 = 18 := by
  decide +kernel

variable {K : Type} [Coord K] {x : Fin 13 → Point K} {c : Fin 55 → Circle K}

theorem pairs_of_incidence (h : ∀ i k, On (x i) (c k) ↔ (witness k).has i)
    (i j : Fin 13) (hne : i ≠ j) :
    count (fun k => On (x i) (c k) ∧ On (x j) (c k)) =
      if special i j then 5 else 4 := by
  refine Eq.trans (count_eq (fun k => and_congr (h i k) (h j k))) ?_
  refine Eq.trans ?_ (shared_eq i j hne)
  unfold count shared
  apply sum_eq
  intro k
  by_cases he : (witness k).has i ∧ (witness k).has j
  · rw [bit_yes he, ite_eq_left he]
  · rw [bit_no he, ite_eq_right he]

#print axioms shared_eq
#print axioms two_bipartite
#print axioms pair_totals
#print axioms pairs_of_incidence
end Circles.Ellipse.Degrees
