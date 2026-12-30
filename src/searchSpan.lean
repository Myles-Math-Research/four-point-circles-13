/- SPDX-License-Identifier: MIT -/
import searchChoice

namespace Circles.Space
open Lean.Grind

variable {K : Type} [Field K] {P : Idx → Vec K} {i : Idx}

/-- One exact row rules out containment of the full configuration in a plane. -/
theorem span_of_exact (h : noLines P) {r : Cell} (hr : exactRow P (row r))
    (n : Vec K) (hn : n ≠ (0,0,0,0)) : ∃ k, dot4 n (P k) ≠ 0 := by
  by_cases g : ∃ k, dot4 n (P k) ≠ 0
  · exact g
  have all (k : Idx) : dot4 n (P k) = 0 := Classical.byContradiction fun e => g ⟨k,e⟩
  let x := (row r).1
  let y := (row r).2.1
  let z := (row r).2.2.1
  have ht := h x y z (row_census.valid r).1
  obtain ⟨m,hm,supp⟩ := hr
  change ∀ k, dot4 m (P k) = 0 ↔ member k (row r) at supp
  have eq₁ := plane_iff ht hn (all _) (all _) (all _)
  have eq₂ := plane_iff ht hm ((supp _).mpr (Or.inl rfl)) ((supp _).mpr (Or.inr (Or.inl rfl)))
    ((supp _).mpr (Or.inr (Or.inr (Or.inl rfl))))
  have q := count_all (fun k => member k (row r)) fun k =>
    (supp _).mp ((eq₂ _).mpr ((eq₁ _).mp (all k)))
  rw [row_four] at q
  contradiction

theorem exact_of_high (h : noLines P) (hi : High P i) : ∃ r, exactRow P (row r) := by
  by_cases g : ∃ r, exactRow P (row r)
  · exact g
  have e : valence P i = 0 := by
    unfold valence
    rw [← exact715 P h]
    exact count_empty _ (fun r hr => g ⟨r,hr.2⟩)
  unfold High at hi
  omega

theorem nonzero_extension (h : noLines P) (hi : High P i)
    {u v w : Idx} (ht : distinct3 u v w) :
    ∃ k : Idx, d4 (P u) (P v) (P w) (P k) ≠ 0 := by
  obtain ⟨r,hr⟩ := exact_of_high h hi
  exact span_of_exact h hr _ (h u v w ht)

/-- The ten four-subsets extending a triple cannot all be zero rows. -/
theorem extension_cell (h : noLines P) (hi : High P i)
    {u v w : Idx} (ht : distinct3 u v w) :
    ∃ r, member u (row r) ∧ member v (row r) ∧ member w (row r) ∧ ¬zeroRow P (row r) := by
  obtain ⟨k,hk⟩ := nonzero_extension h hi ht
  obtain ⟨hu,hv,hw⟩ := normal_orthogonal (P u) (P v) (P w)
  have hd : distinct4 (u,v,w,k) := by
    unfold d4 at hk
    simp only [distinct4]
    exact ⟨ht, by intro e; subst k; contradiction,
      by intro e; subst k; contradiction,by intro e; subst k; contradiction⟩
  obtain ⟨r,hr⟩ := row_census.complete _ hd
  have a := (hr _).mpr (Or.inl rfl)
  have b := (hr _).mpr (Or.inr (Or.inl rfl))
  have c := (hr _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have d := (hr _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨r,a,b,c,?_⟩
  intro e
  obtain ⟨n,hn,he⟩ := (plane_on_row h (row_census.valid r)).mp e
  exact hk ((coplanar_iff (h _ _ _ ht)).mp ⟨n,hn,he _ a,he _ b,he _ c,he _ d⟩)

def full_star (Z : Cell → Prop) : Prop :=
  ∃ u v w, distinct3 u v w ∧ ∀ r, member u (row r) → member v (row r) → member w (row r) → Z r

theorem reject_star (h : noLines P) (hi : High P i) {Z : Cell → Prop} (hz : full_star Z)
    (generic : ∀ r, Z r → zeroRow P (row r)) : False := by
  obtain ⟨u,v,w,ht,all⟩ := hz
  obtain ⟨r,a,b,c,d⟩ := extension_cell h hi ht
  exact d (generic r (all r a b c))

#print axioms nonzero_extension
#print axioms extension_cell
#print axioms reject_star
end Circles.Space

