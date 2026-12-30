/- SPDX-License-Identifier: MIT -/
import CirclesMapData
import TwoCentersIndex

namespace Circles.Space.Retained.Sync
open Lean.Grind Classify.Twelve
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private def indexed (g : Group) :=
  decide (g.idx < 356 ∧ TwoCenters.positions[g.idx]?.getD 0 = g.pos)

theorem indices : groups.all indexed = true := by decide +kernel

theorem row_eq {g : Group} (hg : g ∈ groups) :
    g.idx < 356 ∧ g.row = TwoCenters.atPair g.idx := by
  have ck : g.idx < 356 ∧ TwoCenters.positions[g.idx]?.getD 0 = g.pos :=
    of_decide_eq_true (List.all_eq_true.mp indices g hg)
  refine ⟨ck.1,?_⟩
  unfold Group.row TwoCenters.atPair
  rw [ck.2]

theorem retained_eq {n : Nat} {e : MatchRow} {ys : List V} (h : (n,e,ys) ∈ retained) :
    n < 356 ∧ e = TwoCenters.atPair n := by
  obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp h
  obtain ⟨l,hl,e'⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at e'
  obtain ⟨rfl,rfl,rfl⟩ := e'
  exact row_eq hg


private theorem full : ∀ x ∈ List.range allMatches.length, x ∈ groups.map Group.pos := by
  decide +kernel

theorem positions : (groups.map Group.pos).mergeSort = List.range allMatches.length := by
  have same : (List.range allMatches.length).Perm (groups.map Group.pos) :=
    same_length_subset List.nodup_range (fun x h => full x h) (by decide +kernel)
  have p := (List.mergeSort_perm (groups.map Group.pos)
    (fun x y => decide (x ≤ y))).trans same.symm
  have hs : ((groups.map Group.pos).mergeSort).Pairwise (fun a b => a ≤ b) := by
    have k := List.pairwise_mergeSort (le:=fun x y : Nat => decide (x ≤ y))
      (by intros; simp_all; omega) (by intros; simp; omega) (groups.map Group.pos)
    simpa using k
  exact p.eq_of_pairwise (fun a b _ _ => Nat.le_antisymm) hs
    (List.pairwise_lt_range.imp Nat.le_of_lt)

#print axioms positions
#print axioms indices
#print axioms row_eq
#print axioms retained_eq
end Circles.Space.Retained.Sync
