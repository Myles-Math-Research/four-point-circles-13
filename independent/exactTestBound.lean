/- SPDX-License-Identifier: MIT
   A conservative upper count for the two-center computation.
   The finite table and the univariate identities are inputs. -/
import searchRows

namespace Circles.PairBound
open Events Space Lean.Grind

variable {n : Nat}
abbrev Mask (n : Nat) := Fin n → Prop
abbrev Rel (n : Nat) := Fin n → Fin n → Prop

/-- The row rank is the index of its residual polynomial in any fixed
    ordering. Equal polynomials may have the same rank. -/
structure Table (n : Nat) where
  fixed : Mask n
  possible : Mask n
  rank : Fin n → Nat
  shares : Rel n

variable (adj : Rel n) (A B U : Mask n) (D : Table n)

/-- U marks vanishing determinants. A and B mark rows containing the
    corresponding center. Discard a residual row sharing a triple with
    any vanishing row through either center. -/
def work (i : Fin n) : Prop :=
  ¬ (A i ∨ B i) ∧ ∀ j, (A j ∨ B j) → U j → ¬ adj i j

/-- A special row cannot share a triple with an always vanishing row. -/
def E (i : Fin n) : Prop :=
  work adj A B U i ∧ ¬ D.fixed i ∧ D.possible i ∧ ∀ j, D.fixed j → ¬ adj i j

def tail (i j : Fin n) : Prop :=
  E adj A B U D j ∧ D.rank i ≤ D.rank j ∧ D.shares i j

noncomputable def through (X : Mask n) : Nat :=
  count (fun i => X i ∧ single adj U i)

noncomputable def base : Nat :=
  through adj U A + through adj U B - through adj U (fun i => A i ∧ B i)
  + score adj D.fixed

theorem inclusion :
    through adj U (fun i => A i ∨ B i) + through adj U (fun i => A i ∧ B i) =
    through adj U A + through adj U B := by
  unfold through count
  rw [← sum_add, ← sum_add]
  apply sum_eq
  intro i
  by_cases ha : A i <;> by_cases hb : B i <;>
    simp [ha,hb,bit_no (show ¬ False from id)]

private theorem cover_count {X Y Z W : Mask n}
    (h : ∀ i, X i → Y i ∨ Z i ∨ W i) : count X ≤ count Y + count Z + count W := by
  unfold count
  rw [← sum_add, ← sum_add]
  apply sum_mono
  intro i
  by_cases hi : X i
  · rw [bit_yes hi]
    rcases h i hi with hy | hz | hw
    · rw [bit_yes hy]; omega
    · rw [bit_yes hz]; omega
    · rw [bit_yes hw]; omega
  · rw [bit_no hi]; exact Nat.zero_le _

/-- The pruning bound is pointwise. It allows losses of generic planes
    and collisions between special rows without having to track them. -/
theorem prune
    (always : ∀ i, D.fixed i → U i)
    (cover : ∀ i, work adj A B U i → ¬ D.fixed i → U i → D.possible i) :
    score adj U ≤ base adj A B U D + count (fun i => E adj A B U D i ∧ U i) := by
  unfold base
  rw [← inclusion adj A B U, Nat.add_sub_cancel]
  apply cover_count
  intro i hi
  by_cases h : A i ∨ B i
  · exact Or.inl ⟨h,hi⟩
  have w : work adj A B U i := by
    refine ⟨h,?_⟩
    intro j hj uj hij
    exact hi.2 j (by intro e; subst j; exact h hj) hij uj
  by_cases f : D.fixed i
  · exact Or.inr (Or.inl ⟨f, fun j hne hij fj => hi.2 j hne hij (always j fj)⟩)
  refine Or.inr (Or.inr ⟨⟨w,f,cover i w f hi.1,?_⟩,hi.1⟩)
  intro j fj hij
  exact hi.2 j (by intro e; subst j; exact f fj) hij (always j fj)

private theorem least {ι : Type} (r : ι → Nat) (T : ι → Prop)
    (h : ∃ i, T i) : ∃ i, T i ∧ ∀ j, T j → r i ≤ r j := by
  obtain ⟨i,hi⟩ := h
  suffices ∀ k, ∀ a, T a → r a = k → ∃ b, T b ∧ ∀ j, T j → r b ≤ r j from
    this (r i) i hi rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a ha e
    by_cases h : ∃ j, T j ∧ r j < k
    · obtain ⟨j,hj,hlt⟩ := h
      exact ih (r j) hlt j hj rfl
    · exact ⟨a,ha,fun j hj => by
        have h' : ¬ r j < k := fun z => h ⟨j,hj,z⟩
        omega⟩

/-- If any special row vanishes, every vanishing special row belongs to
    the tail of a least-rank vanishing row. -/
theorem first_hit {b : Nat}
    (always : ∀ i, D.fixed i → U i)
    (cover : ∀ i, work adj A B U i → ¬ D.fixed i → U i → D.possible i)
    (joint : ∀ i j, E adj A B U D i → E adj A B U D j → D.rank i ≤ D.rank j →
      U i → U j → D.shares i j)
    (regular : base adj A B U D ≤ b)
    (special : ∀ i, E adj A B U D i →
      base adj A B U D + count (tail adj A B U D i) ≤ b) :
    score adj U ≤ b := by
  apply Nat.le_trans (prune adj A B U D always cover)
  by_cases h : ∃ i, E adj A B U D i ∧ U i
  · obtain ⟨i,⟨ei,ui⟩,hm⟩ := least D.rank _ h
    refine Nat.le_trans (Nat.add_le_add_left (count_mono ?_) _) (special i ei)
    intro j hj
    exact ⟨hj.1,hm j hj,joint i j ei hj.1 (hm j hj) ui hj.2⟩
  · rw [count_empty _ (fun i hi => h ⟨i,hi⟩),Nat.add_zero]
    exact regular

/-- Replacing the tail count by the weight of equal polynomials counted
    once per row. A class can represent any one residual polynomial. -/
theorem weighted {m : Nat} (eligible : Mask n) (bucket : Fin n → Fin m)
    (keep : Mask m) :
    count (fun i => eligible i ∧ keep (bucket i)) =
      sum (fun j => bit (keep j) * count (fun i => eligible i ∧ bucket i = j)) := by
  let R (i : Fin n) (j : Fin m) := eligible i ∧ keep j ∧ j = bucket i
  calc
    _ = sum (fun i => count (R i)) := by
      apply sum_eq
      intro i
      by_cases h : eligible i ∧ keep (bucket i)
      · rw [bit_yes h, ← count_one (bucket i)]
        exact count_eq (fun j => ⟨fun e => ⟨h.1, by rw [e]; exact h.2, e⟩,fun e => e.2.2⟩)
      · rw [bit_no h]
        exact (count_empty (R i) (fun j e => h ⟨e.1, e.2.2 ▸ e.2.1⟩)).symm
    _ = sum (fun j => count (fun i => R i j)) := sum_count_swap R
    _ = _ := by
      apply sum_eq
      intro j
      by_cases h : keep j
      · rw [bit_yes h, Nat.one_mul]
        exact count_eq (fun i => ⟨fun e => ⟨e.1,e.2.2.symm⟩,fun e => ⟨e.1,h,e.2.symm⟩⟩)
      · rw [bit_no h, Nat.zero_mul]
        exact count_empty _ (fun i e => h e.2.1)

variable {K : Type} [Field K]

/-- Coprimality of residual polynomials is used only via this identity.
    Polynomials are represented by their evaluation functions. -/
def separated (p q : K → K) : Prop :=
  ∃ u v : K → K, ∀ y, u y * p y + v y * q y = 1

theorem no_common {p q : K → K} (h : separated p q) (x : K)
    (hp : p x = 0) (hq : q x = 0) : False := by
  obtain ⟨u,v,h⟩ := h
  have e := h x
  rw [hp,hq] at e
  grind

/-- Application to the 715 four-subsets of the actual point set.
    The finite arithmetic for each chart is a separate input. -/
theorem two_centers_53 (P : Fin 13 → Vec K) (H : noLines P) (a b : Fin 13)
    (table : Table 715) (x : K) (residual : Fin 715 → K → K)
    (always : ∀ i, table.fixed i → zeroRow P (row i))
    (cover : ∀ i, work near (fun j => member a (row j)) (fun j => member b (row j))
      (fun j => zeroRow P (row j)) i → ¬ table.fixed i →
      zeroRow P (row i) → table.possible i)
    (vanish : ∀ i, table.possible i → zeroRow P (row i) → residual i x = 0)
    (bezout : ∀ i j, table.possible i → table.possible j → table.rank i ≤ table.rank j →
      ¬ table.shares i j → separated (residual i) (residual j))
    (bounds : let A := fun i => member a (row i)
              let B := fun i => member b (row i)
              let U := fun i => zeroRow P (row i)
              let s := base near A B U table
              s ≤ 53 ∧ ∀ i, E near A B U table i → s + count (tail near A B U table i) ≤ 53) :
    count (fun i => exactRow P (row i)) ≤ 53 := by
  rw [count715 P H]
  refine first_hit near (fun i => member a (row i)) (fun i => member b (row i))
    _ table always cover ?_ bounds.1 bounds.2
  intro i j ei ej hij ui uj
  apply Classical.byContradiction
  intro h
  exact no_common (bezout i j ei.2.2.1 ej.2.2.1 hij h) x
    (vanish i ei.2.2.1 ui) (vanish j ej.2.2.1 uj)

#print axioms prune
#print axioms first_hit
#print axioms weighted
#print axioms two_centers_53
end Circles.PairBound
