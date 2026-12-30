/- SPDX-License-Identifier: MIT
Upper bounds by covering the remaining rows with pairwise incompatible classes.
The cover need not be disjoint and need not describe all actual zero rows. -/
import searchPerm

namespace Circles.Space.Buckets
open Lean.Grind

theorem by_cover {n : Nat} {α : Type} (p : Fin n → Prop) (L : List α)
    (W : α → Fin n → Prop)
    (cover : ∀ i, p i → ∃ l ∈ L, W l i)
    (unique : ∀ l ∈ L, ∀ i j, p i → p j → W l i → W l j → i = j) :
    count p ≤ L.length := by
  let M (i : Fin n) (j : Fin L.length) := p i ∧ W (L.get j) i
  have le : count p ≤ sum (fun i => count (M i)) := by
    apply sum_mono
    intro i
    change bit (p i) ≤ count (M i)
    by_cases hi : p i
    · obtain ⟨l,hl,hw⟩ := cover i hi
      obtain ⟨j,rfl⟩ := List.get_of_mem hl
      rw [bit_yes hi,← count_one j]
      exact count_mono fun k hk => hk.symm ▸ (show M i j from ⟨hi,hw⟩)
    · rw [bit_no hi]
      exact Nat.zero_le _
  rw [sum_count_swap M] at le
  have right (j : Fin L.length) : count (fun i => M i j) ≤ 1 :=
    count_at_most_one fun i k hi hk =>
      unique _ (List.get_mem L j) i k hi.1 hk.1 hi.2 hk.2
  exact Nat.le_trans le (Nat.le_trans (sum_mono right)
    (by rw [sum_const,Nat.one_mul]; exact Nat.le_refl _))

private theorem pair_or {α : Type} {R : α → α → Prop}
    {L : List α} (h : L.Pairwise R) {u v : α}
    (hu : u ∈ L) (hv : v ∈ L) : u = v ∨ R u v ∨ R v u := by
  induction L with
  | nil => cases hu
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hu with rfl | hu'
    · rcases List.mem_cons.mp hv with rfl | hv'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (head v hv'))
    · rcases List.mem_cons.mp hv with e | hv'
      · subst x
        exact Or.inr (Or.inr (head u hu'))
      · exact ih tail hu' hv'

variable {K : Type} [Field K] (P : Idx → Vec K)

def apart (q r : Block Idx) : Prop :=
  neighboring q r ∨ ¬(zeroRow P q ∧ zeroRow P r)

private theorem same {i j : Cell}
    (hi : Events.single near (fun s => zeroRow P (row s)) i)
    (hj : Events.single near (fun s => zeroRow P (row s)) j)
    (h : apart P (row i) (row j)) : i = j := by
  apply Classical.byContradiction
  intro he
  rcases h with h|h
  · exact hi.2 j (Ne.symm he) h hj.1
  · exact h ⟨hi.1,hj.1⟩

/-- Covers can include spurious candidate rows. Two rows in a class need
only share three entries or have incompatible vanishing conditions. -/
theorem bound (R : Block Idx → Prop) (B : List (List (Block Idx)))
    (cover : ∀ q, ordered q → R q → zeroRow P q → ∃ L ∈ B, q ∈ L)
    (sep : ∀ L ∈ B, L.Pairwise (apart P)) :
    count (fun r => R (row r) ∧ Events.single near (fun s => zeroRow P (row s)) r)
      ≤ B.length := by
  apply by_cover _ B (fun L r => row r ∈ L)
  · intro r h
    exact cover _ (row_ordered r) h.1 h.2.1
  · intro L hL i j hi hj u v
    rcases pair_or (sep L hL) u v with e|e|e
    · exact row_census.unique i j fun _ h => e ▸ h
    · exact same P hi.2 hj.2 e
    · exact (same P hj.2 hi.2 e).symm

#print axioms by_cover
#print axioms bound
end Circles.Space.Buckets
