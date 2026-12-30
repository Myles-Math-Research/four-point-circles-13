import search
import compatEvents

namespace Circles.Space
open Lean.Grind

variable {n : Nat}
def rows (n : Nat) : List (Block (Fin n)) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => i < j).flatMap fun j =>
      ((List.finRange n).filter fun k => j < k).flatMap fun k =>
        ((List.finRange n).filter fun l => k < l).map fun l => (i,j,k,l)

def ordered (q : Block (Fin n)) : Prop :=
  q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2

theorem rows_mem (q : Block (Fin n)) : q ∈ rows n ↔ ordered q := by
  rcases q with ⟨i,j,k,l⟩
  simp [rows,ordered,List.mem_flatMap,List.mem_filter,List.mem_map]
  exact ⟨by grind, fun ⟨u,v,w⟩ => ⟨i,j,u,k,v,l,w,rfl,rfl,rfl,rfl⟩⟩

theorem rows_nodup (n : Nat) : (rows n).Nodup := by
  have hg := List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)
  rw [List.nodup_iff_pairwise_ne,rows,List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_flatMap]
    constructor
    · intro j _
      rw [List.pairwise_flatMap]
      constructor
      · intro k _
        rw [List.pairwise_map, List.pairwise_filter]
        exact hg.imp (by intros; grind)
      · rw [List.pairwise_filter]
        refine hg.imp ?_
        intro k l h _ _ a ha b hb
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
        grind
    · rw [List.pairwise_filter]
      refine hg.imp ?_
      intro j k h _ _ a ha b hb
      obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨_,_,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      grind
  · refine hg.imp ?_
    intro i j h a ha b hb
    obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨_,_,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨_,_,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    grind

theorem ordered_distinct {q : Block (Fin n)} (h : ordered q) : distinct4 q := by
  unfold ordered at h
  unfold distinct4 distinct3
  omega

theorem same_sorted {p q : Block (Fin n)} (hp : ordered p) (hq : ordered q)
    (h : ∀ u, member u p → member u q) : p = q := by
  have h1 := h p.1 (Or.inl rfl)
  have h2 := h p.2.1 (Or.inr (Or.inl rfl))
  have h3 := h p.2.2.1 (Or.inr (Or.inr (Or.inl rfl)))
  have h4 := h p.2.2.2 (Or.inr (Or.inr (Or.inr rfl)))
  unfold ordered at hp hq
  unfold member at h1 h2 h3 h4
  grind

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem rows_length : (rows 13).length = 715 := by decide

def row (r : Fin 715) : Block (Fin 13) :=
  (rows 13).get (Fin.cast rows_length.symm r)
#print axioms rows_length

/-- Two sorted two-element lists merge into a canonical row. -/
theorem merge {i j k l : Fin n} (hi : i < j) (hk : k < l) (h : distinct4 (i,j,k,l)) :
    ∃ s : Block (Fin n), ordered s ∧ ∀ u, member u s ↔ member u (i,j,k,l) := by
  simp only [distinct4,distinct3] at h
  by_cases h0 : i < k
  · by_cases h1 : j < k
    · exact ⟨(i,j,k,l), ⟨hi,h1,hk⟩,fun _ => Iff.rfl⟩
    · by_cases h2 : j < l
      · exact ⟨(i,k,j,l), by simp only [ordered]; omega, by simp only [member]; grind⟩
      · exact ⟨(i,k,l,j), by simp only [ordered]; omega, by simp only [member]; grind⟩
  · by_cases h1 : l < i
    · exact ⟨(k,l,i,j), ⟨hk,h1,hi⟩, by simp only [member]; grind⟩
    · by_cases h2 : j < l
      · exact ⟨(k,i,j,l), by simp only [ordered]; omega, by simp only [member]; grind⟩
      · exact ⟨(k,i,l,j), by simp only [ordered]; omega, by simp only [member]; grind⟩

theorem some_sorted (q : Block (Fin n)) (h : distinct4 q) :
    ∃ s : Block (Fin n), ordered s ∧ ∀ u, member u s ↔ member u q := by
  rcases q with ⟨i,j,k,l⟩
  simp only [distinct4,distinct3] at h
  by_cases h1 : i < j
  · by_cases h2 : k < l
    · exact merge h1 h2 h
    · obtain ⟨s,hs,mem⟩ := merge h1 (show l < k by omega)
        (by simp only [distinct4,distinct3]; omega)
      exact ⟨s,hs, fun u => (mem u).trans (by simp only [member]; grind)⟩
  · by_cases h2 : k < l
    · obtain ⟨s,hs,mem⟩ := merge (show j < i by omega) h2
        (by simp only [distinct4,distinct3]; omega)
      exact ⟨s,hs, fun u => (mem u).trans (by simp only [member]; grind)⟩
    · obtain ⟨s,hs,mem⟩ := merge (show j < i by omega) (show l < k by omega)
        (by simp only [distinct4,distinct3]; omega)
      exact ⟨s,hs, fun u => (mem u).trans (by simp only [member]; grind)⟩

theorem row_ordered (r : Fin 715) : ordered (row r) :=
  (rows_mem _).mp (List.get_mem _ _)

theorem nodup_get {α : Type} {l : List α} (h : l.Nodup)
    {i j : Fin l.length} (he : l.get i = l.get j) : i = j := by
  have hp := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp h)
  have hp' : i.val < j.val → False := fun lt => hp _ _ i.isLt j.isLt lt he
  have hp'' : j.val < i.val → False := fun lt => hp _ _ j.isLt i.isLt lt he.symm
  exact Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt hp'') (Nat.le_of_not_gt hp'))

theorem cast_inj {u v : Nat} (eq : u = v) {i j : Fin u}
    (he : Fin.cast eq i = Fin.cast eq j) : i = j := by cases eq; exact he

theorem row_census : Census row := by
  constructor
  · exact fun r => ordered_distinct (row_ordered r)
  · intro q h
    obtain ⟨s,hs,mem⟩ := some_sorted q h
    obtain ⟨r,hr⟩ := List.get_of_mem ((rows_mem _).mpr hs)
    refine ⟨Fin.cast rows_length r,?_⟩
    have got : row (Fin.cast rows_length r) = s := by
      unfold row
      rw [Fin.cast_cast]
      exact hr
    rw [got]
    exact mem
  · intro r s h
    have he := same_sorted (row_ordered r) (row_ordered s) h
    unfold row at he
    have e := nodup_get (rows_nodup 13) he
    exact cast_inj rows_length.symm e

def near (r s : Fin 715) : Prop := neighboring (row r) (row s)
theorem exact715 {K : Type} [Field K] (P : Fin 13 → Vec K) (H : noLines P) :
    (fun r => exactRow P (row r)) = Events.single near (fun r => zeroRow P (row r)) :=
  funext fun r => propext (isolated_iff row_census H r)

theorem count715 {K : Type} [Field K] (P : Fin 13 → Vec K) (H : noLines P) :
    count (fun r => exactRow P (row r)) = Events.score near (fun r => zeroRow P (row r)) := by
  rw [exact715 P H]
  rfl

#print axioms row_census
#print axioms exact715
#print axioms count715
end Circles.Space

