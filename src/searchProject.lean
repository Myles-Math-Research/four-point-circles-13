/- SPDX-License-Identifier: MIT -/
import searchPerm

namespace Circles.Space
open Lean.Grind Classify.Twelve
abbrev Tri := Classify.Twelve.Triple
abbrev Slot := Fin 220

set_option maxRecDepth 4096 in
theorem triple_count : blocks.length = 220 := by decide

theorem triple_nodup : blocks.Nodup := by
  have hp := List.nodup_iff_pairwise_ne.mp (List.nodup_finRange 12)
  rw [List.nodup_iff_pairwise_ne,blocks,List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_flatMap]
    constructor
    · intro j _
      rw [List.pairwise_map,List.pairwise_filter]
      exact hp.imp (by intros; grind)
    · rw [List.pairwise_filter]
      refine hp.imp ?_
      intro j k h _ _ x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      grind
  · refine hp.imp ?_
    intro i j h x hx y hy
    obtain ⟨_,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨_,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    grind

def tri (t : Slot) : Tri := blocks.get (Fin.cast triple_count.symm t)

theorem tri_valid (t : Slot) :
    (tri t).1 < (tri t).2.1 ∧ (tri t).2.1 < (tri t).2.2 :=
  (mem_blocks _ _ _).mp (List.get_mem _ _)

theorem tri_unique (t u : Slot)
    (h : ∀ i, Orientation.marked (tri t) i ↔ Orientation.marked (tri u) i) : t = u := by
  have p := tri_valid t
  have q := tri_valid u
  have x := (h _).mp (Or.inl rfl)
  have y := (h _).mp (Or.inr (Or.inl rfl))
  have z := (h _).mp (Or.inr (Or.inr rfl))
  unfold Orientation.marked at x y z
  have eq : tri t = tri u := by grind
  unfold tri at eq
  exact cast_inj triple_count.symm (nodup_get triple_nodup eq)

abbrev Others (i : Idx) := Orientation.Label (fun j => j ≠ i)
variable {i : Idx}

/-- Identification of a projected three-set with a four-set through i. -/
def around (e : Others i) (r : Cell) (t : Slot) : Prop :=
  member i (row r) ∧
    ∀ j, member (e.index j) (row r) ↔ Orientation.marked (tri t) j

theorem around_onto (e : Others i) (r : Cell) (h : member i (row r)) :
    ∃ t, around e r t := by
  have hc := e.count_reindex (fun j => member j (row r))
  have he := count_erase (fun j => member j (row r)) i h
  rw [row_four] at he
  have h3 : count (fun j => member (e.index j) (row r)) = 3 := by rw [hc]; omega
  obtain ⟨s,hs,m⟩ := Orientation.triple_exists _ h3
  obtain ⟨t,ht⟩ := List.get_of_mem hs
  have htr : tri (Fin.cast triple_count t) = s := by
    unfold tri
    rw [Fin.cast_cast]; exact ht
  exact ⟨_,h,by rw [htr]; exact m⟩

theorem around_from (e : Others i) (t : Slot) : ∃ r, around e r t := by
  let u := (tri t).1
  let v := (tri t).2.1
  let w := (tri t).2.2
  have ho : u < v ∧ v < w := tri_valid t
  have eq (j k) : e.index j = e.index k ↔ j=k := ⟨e.inj _ _,congrArg e.index⟩
  have ne (k) : e.index k ≠ i := e.mem k
  have valid : distinct4 (e.index u,e.index v,e.index w,i) := by
    simp only [distinct4,distinct3,Ne,eq]
    have h1 := ne u
    have h2 := ne v
    have h3 := ne w
    grind
  obtain ⟨r,hr⟩ := row_census.complete _ valid
  refine ⟨r,(hr i).mpr (Or.inr (Or.inr (Or.inr rfl))),?_⟩
  intro j
  rw [hr]
  simp only [member,Orientation.marked,eq,ne j,or_false]
  exact Iff.rfl

theorem around_unique (e : Others i) (r s : Cell) (t : Slot)
    (hr : around e r t) (hs : around e s t) : r=s := by
  apply row_census.unique
  intro j hj
  by_cases ij : j=i
  · exact ij.symm ▸ hs.1
  · obtain ⟨k,rfl⟩ := e.onto j ij
    exact (hs.2 k).mpr ((hr.2 k).mp hj)

theorem around_single (e : Others i) (r : Cell) (s t : Slot)
    (hs : around e r s) (ht : around e r t) : s=t :=
  tri_unique s t fun j => (hs.2 j).symm.trans (ht.2 j)

variable {K : Type} [Field K] {P : Idx → Vec K}

def exactLine (S : V → Triple K) (t : Slot) : Prop :=
  ∀ j, d3 (S (tri t).1) (S (tri t).2.1) (S j) = 0 ↔ Orientation.marked (tri t) j

def projects (P : Idx → Vec K) (e : Others i) (S : V → Triple K) : Prop :=
  ∀ u v w, d4 (P (e.index u)) (P (e.index v)) (P i) (P (e.index w)) = 0 ↔
    d3 (S u) (S v) (S w) = 0

theorem projected_iff (h : noLines P) {e : Others i} {S : V → Triple K}
    (hp : projects P e S) {r : Cell} {t : Slot} (m : around e r t) :
    exactRow P (row r) ↔ exactLine S t := by
  let u := (tri t).1
  let v := (tri t).2.1
  have hu : member (e.index u) (row r) := (m.2 u).mpr (Or.inl rfl)
  have hv : member (e.index v) (row r) := (m.2 v).mpr (Or.inr (Or.inl rfl))
  have huv : e.index u ≠ e.index v := fun he => Fin.ne_of_lt (tri_valid t).1 (e.inj _ _ he)
  have ht := h _ _ _ ⟨huv,e.mem u,e.mem v⟩
  constructor
  · rintro ⟨n,hn,supp⟩ j
    change ∀ a, dot4 n (P a) = 0 ↔ member a (row r) at supp
    have hvp := plane_iff ht hn ((supp _).mpr hu) ((supp _).mpr hv) ((supp _).mpr m.1)
    exact (hp u v j).symm.trans ((hvp _).symm.trans ((supp _).trans (m.2 j)))
  · intro he
    refine ⟨normal (P (e.index u)) (P (e.index v)) (P i),ht,?_⟩
    intro j
    by_cases hj : j=i
    · subst j
      exact ⟨fun _ => m.1,fun _ => (normal_orthogonal _ _ _).2.2⟩
    obtain ⟨k,rfl⟩ := e.onto j hj
    exact (hp u v k).trans ((he k).trans (m.2 k).symm)

theorem projected_count (h : noLines P) {e : Others i} {S : V → Triple K}
    (hp : projects P e S) : valence P i = count (exactLine S) := by
  unfold valence
  rw [← exact715 P h]
  apply match_count _ _ (around e)
  · exact fun r hr => around_onto e r hr.1
  · exact fun t _ => around_from e t
  · exact around_unique e
  · exact around_single e
  · intro r t m
    exact (and_iff_right m.1).trans (projected_iff h hp m)

#print axioms projected_iff
#print axioms projected_count

theorem d4_swap34 (x y z w : Vec K) : d4 x y z w = -d4 x y w z := by
  simp only [d4,dot4,normal,d3,d2,dropA,dropB,dropX,dropY]
  grind

theorem project_a (e : Others i) (hi : P i = a) :
    projects P e (fun u => dropA (P (e.index u))) := by
  intro u v w
  rw [hi,d4_swap34,d4_a]
  grind

theorem project_b (e : Others i) (hi : P i = b) :
    projects P e (fun u => dropB (P (e.index u))) := by
  intro u v w
  rw [hi,d4_swap34,d4_b]
  grind

theorem count_a (h : noLines P) (e : Others i) (hi : P i = a) :
    valence P i = count (exactLine (fun u => dropA (P (e.index u)))) :=
  projected_count h (project_a e hi)

theorem count_b (h : noLines P) (e : Others i) (hi : P i = b) :
    valence P i = count (exactLine (fun u => dropB (P (e.index u)))) :=
  projected_count h (project_b e hi)

/-- Projected points are distinct as projective points. -/
def separated (S : V → Triple K) : Prop :=
  ∀ u v, u ≠ v → ∃ w : Triple K, d3 (S u) (S v) w ≠ 0

theorem separated_a (h : noLines P) (e : Others i) (hi : P i = a) :
    separated (fun u => dropA (P (e.index u))) := by
  intro u v hv
  have hu : e.index u ≠ e.index v := fun he => hv (e.inj _ _ he)
  obtain ⟨w,hw⟩ := (noThree_iff _ _ _).mp (h _ _ _ ⟨hu,e.mem u,e.mem v⟩)
  rw [hi,d4_swap34,d4_a] at hw
  exact ⟨dropA w, by grind⟩

theorem separated_b (h : noLines P) (e : Others i) (hi : P i = b) :
    separated (fun u => dropB (P (e.index u))) := by
  intro u v hv
  have hu : e.index u ≠ e.index v := fun he => hv (e.inj _ _ he)
  obtain ⟨w,hw⟩ := (noThree_iff _ _ _).mp (h _ _ _ ⟨hu,e.mem u,e.mem v⟩)
  rw [hi,d4_swap34,d4_b] at hw
  exact ⟨dropB w, by grind⟩

#print axioms count_a
#print axioms count_b
#print axioms separated_a
#print axioms separated_b
end Circles.Space

