/- SPDX-License-Identifier: MIT
   The free-parameter cases for the two-center upper bound. -/
import searchFreeBuckets
import sourcesFixedTable

namespace Circles.Space.Buckets
open Lean.Grind Classify.Twelve Retained TwoCenters
attribute [local instance] Lean.Grind.Ring.intCast

def checkFree (b : Nat) (u : Nat × MatchRow × List V) : Bool :=
  let (i,e,s) := u
  let D := atIndex i
  D.fixed || (D.k == 1 && e.b.1.free &&
    decide (e.a.1.level + e.b.1.level +
      Free.budget D (Sync.value s) e.b.1.bad (eligible e s) ≤ b + e.a.1.joint e.a.2))

def censusFree (b : Nat) : Bool :=
  (Sync.retained.filter (fun u => !(atIndex u.1).fixed)).length == 100 &&
    Sync.retained.all (checkFree b)

theorem numericalFree {b i : Nat} {e : MatchRow} {s : List V}
    (verified : censusFree b = true)
    (h : (i,e,s) ∈ Sync.retained) (hf : (atIndex i).fixed = false) :
    ((atIndex i).k = 1 ∧ e.b.1.free = true) ∧
    e.a.1.level + e.b.1.level +
      Free.budget (atIndex i) (Sync.value s) e.b.1.bad (eligible e s)
        ≤ b + e.a.1.joint e.a.2 := by
  have he := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp verified).2 _ h
  simp only [checkFree,hf,Bool.false_or,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at he
  exact he

variable {K : Type} [Field K] [IsCharP K 0]

theorem checkedFree {b i : Nat} {e : MatchRow} {s : List V} {P : Idx → Vec K} {y : K}
    (verified : censusFree b = true) (h : (i,e,s) ∈ Sync.retained)
    (hf : (atIndex i).fixed = false)
    (ha : e.b.1.admissible y)
    (hz : ∀ q, eligible e s q = true → zeroRow P q →
      zeroRow ((atIndex i).out y (Sync.value s)) q) :
    e.a.1.level + e.b.1.level +
      count (fun r => eligible e s (row r) = true ∧
        Events.single near (fun j => zeroRow P (row j)) r) ≤ b + e.a.1.joint e.a.2 := by
  obtain ⟨⟨hk,he⟩,hN⟩ := numericalFree verified h hf
  have hb : ev e.b.1.bad ((atIndex i).arg y) ≠ 0 := by
    have hy : (atIndex i).arg y = y := by
      rw [Reduced.arg,hk]
      grind
    rw [hy]
    exact Model.free_bad_ne he ha
  exact Nat.le_trans (Nat.add_le_add_left (Free.free_bound (eligible e s) hb hz) _) hN

#print axioms checkedFree
end Circles.Space.Buckets

