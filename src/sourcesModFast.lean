/- SPDX-License-Identifier: MIT
An equivalent incidence lookup and helpers for segmented kernel replay. -/
import sourcesModTable
import searchFastRemain
namespace Circles.Space.Coarse
open Retained Classify.Twelve TwoCenters Buckets

def fastCheck (b : Nat) (u : Nat × MatchRow × List V) : Bool :=
  let (i,e,s) := u
  let D := atIndex i
  let c := splitAt i
  let f := Sync.value s
  let R := fastRemain e.a.1 e.b.1 e.a.2 f
  !D.fixed || (c.ok D && decide (e.a.1.level + e.b.1.level +
    budget c D f R ≤ b + e.a.1.joint e.a.2))

theorem fastCheck_eq (b : Nat) : fastCheck b = check b := by
  funext u
  obtain ⟨i,e,s⟩ := u
  simp only [fastCheck,check,fastRemain_eq,eligible]
  rfl

abbrev Batch := List (Nat × MatchRow × List V)

def batches (G : List Sync.Group) : Batch := G.flatMap Sync.Group.rows
def tail (L : Batch) (a : Nat) := (L.drop a).all (fastCheck 51)
def part (L : Batch) (a k : Nat) := ((L.drop a).take k).all (fastCheck 51)

theorem glue {L : Batch} {a k : Nat}
    (h : part L a k = true) (hr : tail L (a+k) = true) : tail L a = true := by
  unfold part at h
  unfold tail at hr ⊢
  rw [← List.drop_drop] at hr
  have hh : (((L.drop a).take k) ++ (L.drop a).drop k).all (fastCheck 51) = true := by
    rw [List.all_append,h,hr]
    rfl
  rwa [List.take_append_drop] at hh

theorem tail_zero {L : Batch} (h : tail L 0 = true) : L.all (fastCheck 51) = true := by
  simpa only [tail,List.drop_zero] using h

theorem combine {G : List Sync.Group} {L : List (List Sync.Group)}
    (h : (batches G).all (fastCheck 51) = true)
    (hr : (batches L.flatten).all (fastCheck 51) = true) :
    (batches (G::L).flatten).all (fastCheck 51) = true := by
  unfold batches at *
  rw [List.flatten_cons,List.flatMap_append,List.all_append,h,hr]
  rfl

#print axioms fastCheck_eq
#print axioms glue
#print axioms combine
end Circles.Space.Coarse
