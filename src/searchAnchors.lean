/- SPDX-License-Identifier: MIT -/
import searchRemain
import searchAligned
import orchardNormalizeBase
import sourcesBuckets

namespace Circles.Space
open Lean.Grind Classify.Twelve

private theorem bit_union {A B L R : Prop} (h : ¬A → ¬B → L → R) :
    bit L + bit (A ∧ B ∧ L) ≤ bit (A ∧ L) + bit (B ∧ L) + bit (R ∧ L) := by
  unfold bit
  grind

variable {K : Type} [Field K] {P Q : Idx → Vec K} {i j : Idx}

theorem union_count (h : noLines Q) (i j : Idx)
    (R : Block Idx → Prop) (n : Nat)
    (hr : ∀ q, ordered q → ¬member i q → ¬member j q → exactRow Q q → R q)
    (right : count (fun r => R (row r) ∧ Events.single near (fun s => zeroRow Q (row s)) r) ≤ n) :
    planes Q + count (throughTwo Q i j) ≤ valence Q i + valence Q j + n := by
  apply Nat.le_trans _ (Nat.add_le_add_left right (valence Q i + valence Q j))
  unfold planes valence Events.score
  rw [← exact715 Q h]
  unfold count
  rw [← sum_add,← sum_add,← sum_add]
  exact sum_mono (fun r => bit_union (hr _ (row_ordered r)))

theorem union_bound (h : noLines Q) (i j : Idx)
    (R : Block Idx → Prop) (B : List (List (Block Idx)))
    (hr : ∀ q, ordered q → ¬member i q → ¬member j q → exactRow Q q → R q)
    (cover : ∀ q, ordered q → R q → zeroRow Q q → ∃ L ∈ B, q ∈ L)
    (sep : ∀ L ∈ B, L.Pairwise (Buckets.apart Q)) :
    planes Q + count (throughTwo Q i j) ≤ valence Q i + valence Q j + B.length := by
  exact union_count h i j R _ hr (Buckets.bound Q R B cover sep)

theorem through_map {f : Idx → Idx} (hf : LabelMap f) (hp : noLines P) (hq : noLines Q)
    (hd : det_map Q P f) (u v : Idx) :
    count (throughTwo Q u v) = count (throughTwo P (f u) (f v)) := by
  exact match_count _ _ (mapsRow f) (fun r _ => hf.row_to r) (fun s _ => hf.row_from s)
    mapsRow.unique_from hf.unique_to (fun _ _ e =>
      and_congr (e u) (and_congr (e v) (hf.exact hq hp hd e)))

namespace Retained
open Orientation

theorem hits_true (r : V) (q : Tri) : hits r q = true ↔ marked q r := by
  simp only [hits,Bool.or_eq_true,beq_iff_eq,marked,_root_.or_assoc]

theorem hit_count (r : V) (S : V → Triple K) :
    ((allLines S).filter (hits r)).length =
    count (fun t => marked (tri t) r ∧ exactLine S t) := by
  rw [allLines,List.filter_map,List.length_map,← indices_count]
  congr 1
  unfold indices
  rw [List.filter_filter]
  apply List.filter_congr
  intro t _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,Bool.and_eq_true_iff,test_iff,hits_true,and_comm]

theorem count_joint (h : noLines P) {e : Others i} {S : V → Triple K}
    (proj : projects P e S) (u : V) :
    count (throughTwo P i (e.index u)) = ((allLines S).filter (hits u)).length := by
  rw [hit_count]
  apply match_count _ _ (around e)
  · exact fun r hr => around_onto e r hr.1
  · exact fun t _ => around_from e t
  · exact around_unique e
  · exact around_single e
  · intro r t m
    exact (and_iff_right m.1).trans (and_congr (m.2 u) (projected_iff h proj m))

theorem Model.no_overlap (m : Model) :
    ∀ t ∈ m.table, ¬(t.1 ∈ m.extra ∧ t.2.1 ∈ m.extra) := by
  by_cases h : m = .c18_8302
  · subst m
    decide +kernel
  · rw [m.no_other h]
    simp

theorem Model.in_all {m : Model} {S : V → Triple K} (h : m.fits S) :
    m.table ⊆ allLines S := by
  rintro ⟨a,b,c⟩ ht
  have ho := (mem_blocks a b c).mp (m.valid.1.1 ht)
  have hne := Fin.ne_of_lt ho.1
  have h₁ : _root_.Orchard.Appears m.table a b c := Or.inl ht
  apply sorted_member ho.1 ho.2
  intro z
  by_cases ha : a=z
  · subst z
    exact ⟨fun _ => Or.inl rfl,fun _ => by simp only [d3,d2]; grind⟩
  by_cases hb : b=z
  · subst z
    exact ⟨fun _ => Or.inr (Or.inl rfl),fun _ => by simp only [d3,d2]; grind⟩
  rw [h a b z ⟨hne,ha,hb⟩]
  constructor
  · rintro (g|⟨u,v,_⟩)
    · exact Or.inr (Or.inr (_root_.Orchard.appe_unique m.valid.1 g h₁))
    · exact False.elim (m.no_overlap _ ht ⟨u,v⟩)
  · rintro (e|e|e)
    · exact False.elim (ha e.symm)
    · exact False.elim (hb e.symm)
    · exact Or.inl (e.symm ▸ h₁)

theorem Marked.joint (A : Marked P i j dropA) (h : NormalizedPair P i j) :
    count (throughTwo P i j) = A.m.joint A.root := by
  let S := firstChart P A.labels
  have c : change S A.pt A.mat :=
    ⟨A.mat_ne,fun x => ⟨_,A.scale_ne x,A.image x⟩⟩
  have fits : A.m.fits S := fun u v w e => (c.same_lines u v w).symm.trans (A.allowed.2 _ _ _ e)
  have chart := h.chartA A.labels
  have len : A.m.table.length = (allLines S).length :=
    A.m.valid.2.1.trans (A.level.symm.trans chart.length.symm)
  have hp := same_length_subset (packing_nodup A.m.valid.1) (Model.in_all fits) len
  have q := count_joint h.lines chart.projection A.root
  rw [A.opposite] at q
  exact q.trans (hp.filter (hits A.root)).length_eq.symm

#print axioms Marked.joint
#print axioms union_bound
#print axioms through_map
end Retained
end Circles.Space

