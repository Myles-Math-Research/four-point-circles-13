/- SPDX-License-Identifier: MIT
Greedy grouping with an arbitrary sound incompatibility test. -/
import sourcesBuckets

namespace Circles.Space.Buckets
open Lean.Grind

variable {α : Type} (test : α → α → Bool)

def put (q : α) : List (List α) → List (List α)
  | [] => [[q]]
  | L::B => if L.all (test q) then (q::L)::B else L :: put q B

def greedy : List α → List (List α)
  | [] => []
  | q::qs => put test q (greedy qs)

def has (B : List (List α)) (q : α) : Prop := ∃ L ∈ B, q ∈ L

theorem has_put (q r : α) (B : List (List α)) :
    has (put test q B) r ↔ r = q ∨ has B r := by
  induction B with
  | nil => simp [put,has]
  | cons L B ih =>
    rw [put]
    split
    · simp [has,_root_.or_assoc]
    · have hc (D : List (List α)) : has (L::D) r ↔ r ∈ L ∨ has D r := by
        simp [has]
      rw [hc,hc,ih]
      exact or_left_comm

theorem has_greedy (q : α) (L : List α) : has (greedy test L) q ↔ q ∈ L := by
  induction L with
  | nil => simp [greedy,has]
  | cons r L ih => rw [greedy,has_put,ih,List.mem_cons]

theorem put_ok (q : α) (B : List (List α))
    (h : ∀ L ∈ B, L.Pairwise (fun u v => test u v = true)) :
    ∀ L ∈ put test q B, L.Pairwise (fun u v => test u v = true) := by
  induction B with
  | nil => simp [put]
  | cons L B ih =>
    have hh := h L (List.mem_cons_self)
    have ht : ∀ M ∈ B, M.Pairwise (fun u v => test u v = true) :=
      fun M hM => h M (List.mem_cons_of_mem _ hM)
    rw [put]
    split
    · rename_i he
      intro M hM
      rcases List.mem_cons.mp hM with rfl|hm
      · exact List.pairwise_cons.mpr ⟨List.all_eq_true.mp he,hh⟩
      · exact ht _ hm
    · intro M hM
      rcases List.mem_cons.mp hM with rfl|hm
      · exact hh
      · exact ih ht M hm

theorem greedy_ok (L : List α) :
    ∀ B ∈ greedy test L, B.Pairwise (fun u v => test u v = true) := by
  induction L with
  | nil => simp [greedy]
  | cons r L ih => exact put_ok test r _ ih

def mem (i : Idx) (q : Block Idx) : Bool :=
  i == q.1 || i == q.2.1 || i == q.2.2.1 || i == q.2.2.2

def touch (q r : Block Idx) : Bool :=
  let i := q.1
  let j := q.2.1
  let k := q.2.2.1
  let l := q.2.2.2
  (i < j && j < k && k < l) &&
    ((mem i r && mem j r && (mem k r || mem l r)) ||
     (mem k r && mem l r && (mem i r || mem j r)))

theorem touch_sound {q r : Block Idx} (h : touch q r = true) : neighboring q r := by
  rcases q with ⟨i,j,k,l⟩
  have fact (x : Idx) : mem x r = true ↔ member x r := by
    simp [mem,member,_root_.or_assoc]
  simp only [touch,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,fact] at h
  rcases h with ⟨⟨⟨ij,jk⟩,kl⟩,⟨⟨hi,hj⟩,hk | hl⟩|⟨⟨hk,hl⟩,hi | hj⟩⟩
  · exact ⟨i,j,k,by unfold distinct3; simp only [Idx] at *; omega,.inl rfl,.inr (.inl rfl),
      .inr (.inr (.inl rfl)),hi,hj,hk⟩
  · exact ⟨i,j,l,by unfold distinct3; simp only [Idx] at *; omega,.inl rfl,.inr (.inl rfl),
      .inr (.inr (.inr rfl)),hi,hj,hl⟩
  · exact ⟨i,k,l,by unfold distinct3; simp only [Idx] at *; omega,.inl rfl,.inr (.inr (.inl rfl)),
      .inr (.inr (.inr rfl)),hi,hk,hl⟩
  · exact ⟨j,k,l,by unfold distinct3; simp only [Idx] at *; omega,.inr (.inl rfl),.inr (.inr (.inl rfl)),
      .inr (.inr (.inr rfl)),hj,hk,hl⟩

variable {K : Type} [Field K] (P : Idx → Vec K)

theorem greedy_bound (R : Block Idx → Prop) (L : List α)
    (block : α → Block Idx)
    (cover : ∀ q, ordered q → R q → zeroRow P q → ∃ u ∈ L, block u = q)
    (sep : ∀ u ∈ L, ∀ v ∈ L, test u v = true → apart P (block u) (block v)) :
    count (fun r => R (row r) ∧ Events.single near (fun s => zeroRow P (row s)) r)
      ≤ (greedy test L).length := by
  have h := bound P R ((greedy test L).map (List.map block))
  rw [List.length_map] at h
  apply h
  · intro q ho hr hz
    obtain ⟨u,hu,eq⟩ := cover q ho hr hz
    obtain ⟨M,hM,hm⟩ := (has_greedy test u L).mpr hu
    exact ⟨M.map block,List.mem_map_of_mem hM,List.mem_map.mpr ⟨u,hm,eq⟩⟩
  · intro M hM
    obtain ⟨N,hN,rfl⟩ := List.mem_map.mp hM
    have all (u : α) (hu : u ∈ N) : u ∈ L := (has_greedy test u L).mp ⟨N,hN,hu⟩
    rw [List.pairwise_map]
    exact (greedy_ok test L N hN).imp_of_mem fun hu hv htest =>
      sep _ (all _ hu) _ (all _ hv) htest

#print axioms greedy_bound
#print axioms touch_sound
end Circles.Space.Buckets
