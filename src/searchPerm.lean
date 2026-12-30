/- SPDX-License-Identifier: MIT -/
import searchFull
namespace Circles.Space
open Lean.Grind

/-- Count objects once using any bijective relation, with a predicate on each
    side. There is no assumption of a fixed canonical ordering. -/
theorem match_count {n m : Nat} (L : Fin n → Prop) (R : Fin m → Prop)
    (M : Fin n → Fin m → Prop)
    (left : ∀ i, L i → ∃ j, M i j)
    (right : ∀ j, R j → ∃ i, M i j)
    (uniqL : ∀ i i' j, M i j → M i' j → i = i')
    (uniqR : ∀ i j j', M i j → M i j' → j = j')
    (pred : ∀ i j, M i j → (L i ↔ R j)) : count L = count R := by
  let B (i : Fin n) (j : Fin m) := L i ∧ M i j
  have l (i : Fin n) : bit (L i) = count (B i) := by
    by_cases h : L i
    · obtain ⟨j,hj⟩ := left i h
      rw [bit_yes h, ← count_one j]
      exact count_eq fun t =>
        ⟨fun e => e.symm ▸ (show B i j from ⟨h,hj⟩), fun ht => uniqR i _ _ ht.2 hj⟩
    · rw [bit_no h, count_empty (B i) (fun _ he => h he.1)]
  have r (j : Fin m) : count (fun i => B i j) = bit (R j) := by
    by_cases h : R j
    · obtain ⟨i,hi⟩ := right j h
      rw [bit_yes h, ← count_one i]
      exact count_eq fun u =>
        ⟨fun hu => uniqL _ _ j hu.2 hi, fun e => e.symm ▸
          (show B i j from ⟨(pred i j hi).mpr h,hi⟩)⟩
    · rw [bit_no h, count_empty (fun i => B i j)
        (fun i he => h ((pred i j he.2).mp he.1))]
  exact (sum_eq l).trans ((sum_count_swap B).trans (sum_eq r))

abbrev Idx := Fin 13
abbrev Cell := Fin 715
structure LabelMap (f : Idx → Idx) : Prop where
  inj : Distinct f
  onto : ∀ j, ∃ i, f i = j

def mapsRow (f : Idx → Idx) (r s : Cell) := ∀ i, member i (row r) ↔ member (f i) (row s)
def mapBlock (f : Idx → Idx) (q : Block Idx) := (f q.1, f q.2.1, f q.2.2.1, f q.2.2.2)
variable {f : Idx → Idx}

theorem LabelMap.eq (h : LabelMap f) (i j) : f i = f j ↔ i = j :=
  ⟨h.inj i j,congrArg f⟩

theorem LabelMap.map_valid (h : LabelMap f) {q : Block Idx}
    (hq : distinct4 q) : distinct4 (mapBlock f q) := by
  simp only [mapBlock,distinct4,distinct3,Ne,h.eq]
  exact hq

theorem LabelMap.mem (h : LabelMap f) (i : Idx) (q : Block Idx) :
    member (f i) (mapBlock f q) ↔ member i q := by
  simp only [member,mapBlock,h.eq]

theorem LabelMap.row_to (h : LabelMap f) (r : Cell) : ∃ s, mapsRow f r s := by
  obtain ⟨s,hs⟩ := row_census.complete _ (h.map_valid (row_census.valid r))
  exact ⟨s,fun i => ((hs (f i)).trans (h.mem i _)).symm⟩

theorem LabelMap.row_from (h : LabelMap f) (s : Cell) : ∃ r, mapsRow f r s := by
  obtain ⟨i,hi⟩ := h.onto (row s).1
  obtain ⟨j,hj⟩ := h.onto (row s).2.1
  obtain ⟨k,hk⟩ := h.onto (row s).2.2.1
  obtain ⟨l,hl⟩ := h.onto (row s).2.2.2
  have ht : row s = mapBlock f (i,j,k,l) := by simp only [mapBlock,hi,hj,hk,hl]
  have hv := row_census.valid s
  rw [ht] at hv
  simp only [mapBlock,distinct4,distinct3,Ne,h.eq] at hv
  obtain ⟨r,hr⟩ := row_census.complete (i,j,k,l) hv
  exact ⟨r,fun t => by rw [ht, h.mem];exact hr t⟩

theorem LabelMap.unique_to (h : LabelMap f) (r s t : Cell)
    (hs : mapsRow f r s) (ht : mapsRow f r t) : s=t := by
  apply row_census.unique
  intro i hi
  obtain ⟨a,rfl⟩ := h.onto i
  exact (ht a).mp ((hs a).mpr hi)

theorem mapsRow.unique_from (r s t : Cell) (hr : mapsRow f r t)
    (hs : mapsRow f s t) : r=s :=
  row_census.unique _ _ (fun i hi => (hs i).mpr ((hr i).mp hi))

variable {K : Type} [Field K] {P Q : Idx → Vec K}
def det_map (P Q : Idx → Vec K) (f : Idx → Idx) : Prop :=
  ∀ i j k l, d4 (P i) (P j) (P k) (P l) = 0 ↔
    d4 (Q (f i)) (Q (f j)) (Q (f k)) (Q (f l)) = 0

theorem LabelMap.exact (h : LabelMap f) (p : noLines P) (q : noLines Q)
    (he : det_map P Q f) {r s : Cell} (hs : mapsRow f r s) :
    exactRow P (row r) ↔ exactRow Q (row s) := by
  let i := (row r).1
  let j := (row r).2.1
  let k := (row r).2.2.1
  let l := (row r).2.2.2
  have ht : distinct3 i j k := (row_census.valid r).1
  have hu : distinct3 (f i) (f j) (f k) := (h.map_valid (row_census.valid r)).1
  have perm : exactRow Q (mapBlock f (row r)) ↔ exactRow Q (row s) := by
    have hh (u : Idx) : member u (mapBlock f (row r)) ↔ member u (row s) := by
      obtain ⟨v,rfl⟩ := h.onto u
      exact (h.mem _ _).trans (hs v)
    constructor
    · rintro ⟨n,hn,e⟩
      exact ⟨n,hn,fun u => (e u).trans (hh u)⟩
    · rintro ⟨n,hn,e⟩
      exact ⟨n,hn,fun u => (e u).trans (hh u).symm⟩
  rw [← perm]
  change ExactPlane P i j k l ↔ ExactPlane Q (f i) (f j) (f k) (f l)
  rw [exact_iff (p i j k ht), exact_iff (q _ _ _ hu), he]
  apply and_congr_right
  intro _
  constructor
  · intro e v
    obtain ⟨u,rfl⟩ := h.onto v
    simp only [Ne,h.eq,← he i j k u]
    exact e u
  · intro e u
    have a := e (f u)
    simp only [Ne,h.eq,← he i j k u] at a
    exact a

theorem relabel (h : LabelMap f) (p : noLines P) (q : noLines Q)
    (he : det_map P Q f) :
    planes P = planes Q ∧ ∀ i, valence P i = valence Q (f i) := by
  unfold planes valence Events.score
  rw [← exact715 P p,← exact715 Q q]
  constructor
  · exact match_count _ _ (mapsRow f) (fun r _ => h.row_to r) (fun s _ => h.row_from s)
      mapsRow.unique_from h.unique_to (fun _ _ => h.exact p q he)
  · intro i
    exact match_count _ _ (mapsRow f) (fun r _ => h.row_to r) (fun s _ => h.row_from s)
      mapsRow.unique_from h.unique_to (fun _ _ e => and_congr (e i) (h.exact p q he e))

#print axioms relabel

theorem permute_only (h : LabelMap f) (q : noLines Q) :
    planes (fun i => Q (f i)) = planes Q ∧
      ∀ i, valence (fun j => Q (f j)) i = valence Q (f i) := by
  have p : noLines (fun i => Q (f i)) := by
    intro i j k ht
    apply q
    simp only [distinct3,Ne,h.eq]
    exact ht
  exact relabel h p q (fun _ _ _ _ => Iff.rfl)

theorem same_mask (he : det_map P Q id) :
    planes P = planes Q ∧ ∀ i, valence P i = valence Q i := by
  have h : (fun r => zeroRow P (row r)) = (fun r => zeroRow Q (row r)) :=
    funext fun _ => propext (he _ _ _ _)
  unfold planes valence
  rw [h]
  exact ⟨rfl,fun _ => rfl⟩

#print axioms permute_only
#print axioms same_mask
end Circles.Space

