/- SPDX-License-Identifier: MIT -/
import searchJProof
namespace Circles.Space.Retained.Signature
open Classify.Twelve

abbrev Mark := Model × V
def coords (q : JRow) := [q.1,q.2.1,q.2.2.1,q.2.2.2.1]
def value (q : JRow) := q.2.2.2.2
def rows (n : Nat) : List (List Nat) :=
  (List.range n).flatMap fun a =>
    ((List.range n).filter (a < ·)).flatMap fun b =>
      ((List.range n).filter (b < ·)).flatMap fun c =>
        ((List.range n).filter (c < ·)).map fun d => [a,b,c,d]

def covers (m : Mark) := (m.1.ids m.2).map coords = rows (m.1.blocks m.2).length
def covered (m : Mark) : Bool := decide ((m.1.ids m.2).map coords =
    rows (m.1.blocks m.2).length ∧ (m.1.blocks m.2).length ≤ 9)

theorem row_full (a b c d n : Nat) (ha : a < b) (hb : b < c) (hc : c < d) (hd : d < n) :
    [a,b,c,d] ∈ rows n := by
  unfold rows
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ?_⟩
  refine ⟨b,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simpa⟩,List.mem_flatMap.mpr ?_⟩
  refine ⟨c,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simpa⟩,List.mem_map.mpr ?_⟩
  exact ⟨d,List.mem_filter.mpr ⟨List.mem_range.mpr hd, by simpa⟩,rfl⟩

def norm (x : List Nat) := x.mergeSort (fun a b => decide (a ≤ b))

theorem norm_perm (x : List Nat) : (norm x).Perm x := List.mergeSort_perm x _

theorem norm_order (x : List Nat) : (norm x).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le:=fun a b : Nat => decide (a ≤ b))
    (by simp; omega) (by simp; omega) x
  simpa [norm] using h

theorem norm_gives {s : List Nat} {n : Nat} (h : s.length = 4)
    (hn : s.Nodup) (hi : ∀ k ∈ s, k < n) : norm s ∈ rows n := by
  have hlen := (norm_perm s).length_eq.trans h
  have hd := (norm_perm s).symm.nodup hn
  have ho := norm_order s
  have bound : ∀ k ∈ norm s, k < n := fun k hk => hi k ((norm_perm s).mem_iff.mp hk)
  generalize norm s = q at hlen hd ho bound ⊢
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, q = [a,b,c,d] := by
    cases q with
    | nil => simp at hlen
    | cons a l =>
      cases l with
      | nil => simp at hlen
      | cons b l =>
        cases l with
        | nil => simp at hlen
        | cons c l =>
          cases l with
          | nil => simp at hlen
          | cons d l =>
            have el : l = [] := by simpa using hlen
            exact ⟨a,b,c,d,by rw [el]⟩
  have he := bound d (by simp)
  simp at hd ho
  apply row_full <;> omega

def paired (q : JRow) := (coords q,value q)
def moved (f : Nat → Nat) (q : JRow) := (norm ((coords q).map f),value q)

theorem coord_length (q : JRow) : (coords q).length = 4 := rfl


theorem cover_nodup (n : Nat) : (rows n).Nodup := by
  have hf (a : Nat) : ((List.range n).filter (a < ·)).Nodup :=
    List.Nodup.sublist (List.filter_sublist) List.nodup_range
  unfold rows
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => List.pairwise_flatMap.mpr ?_,?_⟩
  · refine ⟨fun b _ => List.pairwise_flatMap.mpr ?_,?_⟩
    · refine ⟨fun c _ => List.pairwise_map.mpr ?_,?_⟩
      · exact List.Pairwise.imp (fun h e => h (by simpa using e)) (hf c)
      · apply List.Pairwise.imp _ (hf b)
        simp only [List.mem_map,Ne]
        grind
    · apply List.Pairwise.imp _ (hf a)
      simp only [List.mem_flatMap,List.mem_map,Ne]
      grind
  · apply List.Pairwise.imp _ List.nodup_range
    simp only [List.mem_flatMap,List.mem_map,Ne]
    grind


def per (m : Model) := (m.roots.map fun r => (m,r)).all covered
theorem ok0 : per .c18_1673 = true := by decide +kernel
theorem ok1 : per .c18_2498 = true := by decide +kernel
theorem ok2 : per .c18_2527 = true := by decide +kernel
theorem ok3 : per .c18_2528 = true := by decide +kernel
theorem ok4 : per .c18_2587 = true := by decide +kernel
theorem ok5 : per .c18_2588 = true := by decide +kernel
theorem ok6 : per .c18_5241 = true := by decide +kernel
theorem ok7 : per .c18_5243 = true := by decide +kernel
theorem ok8 : per .c18_5253 = true := by decide +kernel
theorem ok9 : per .c18_6056 = true := by decide +kernel
theorem ok10 : per .c18_8302 = true := by decide +kernel
theorem ok11 : per .c18_9099 = true := by decide +kernel
theorem ok12 : per .c19_238 = true := by decide +kernel
theorem all_covered : (marks false).all covered = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨m,hm,hmx⟩ := List.mem_flatMap.mp hx
  have h : per m = true := by
    simp only [ranked,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ok0
    · exact ok1
    · exact ok2
    · exact ok3
    · exact ok4
    · exact ok5
    · exact ok6
    · exact ok7
    · exact ok8
    · exact ok9
    · exact ok10
    · exact ok11
    · exact ok12
  exact List.all_eq_true.mp h x hmx

theorem cover {m : Mark} (h : m ∈ marks false) : covers m := by
  have hz := List.all_eq_true.mp all_covered m h
  exact (of_decide_eq_true hz).1

#print axioms all_covered
#print axioms cover_nodup
end Circles.Space.Retained.Signature

