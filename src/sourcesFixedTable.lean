/- SPDX-License-Identifier: MIT
The fixed-parameter cases for the two-center upper bound. -/
import sourcesFixed
import CirclesMapData
import TwoCentersIndex

namespace Circles.Space.Buckets
open Lean.Grind Classify.Twelve Retained TwoCenters

def eligible (e : MatchRow) (s : List V) :=
  remain e.a.1 e.b.1 e.a.2 (Sync.value s)

def check5 (b : Nat) (u : Nat × MatchRow × List V) : Bool :=
  let (i,e,s) := u
  let D := atIndex i
  !D.fixed || decide (e.a.1.level + e.b.1.level +
    budget5 D (Sync.value s) (eligible e s) ≤ b + e.a.1.joint e.a.2)

def census5 (b : Nat) : Bool :=
  (Sync.retained.filter (fun u => (atIndex u.1).fixed)).length == 2285 &&
    Sync.retained.all (check5 b)

theorem numerical5 {b i : Nat} {e : MatchRow} {s : List V}
    (verified : census5 b = true)
    (h : (i,e,s) ∈ Sync.retained) (hf : (atIndex i).fixed = true) :
    e.a.1.level + e.b.1.level +
      budget5 (atIndex i) (Sync.value s) (eligible e s) ≤ b + e.a.1.joint e.a.2 := by
  have he := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp verified).2 _ h
  simp only [check5,hf,Bool.not_true,Bool.false_or,decide_eq_true_eq] at he
  exact he

variable {K : Type} [Field K] [IsCharP K 0]

theorem checked5 {b i : Nat} {e : MatchRow} {s : List V} {P : Idx → Vec K} {y : K}
    (verified : census5 b = true) (h : (i,e,s) ∈ Sync.retained)
    (hf : (atIndex i).fixed = true)
    (hc : P5.Valid (atIndex i).red ((atIndex i).arg y))
    (ht : (atIndex i).arg y ≠ 0)
    (hfive : ∀ u, (atIndex i).out y (Sync.value s) u =
      Reduced.vect (P5.eval ((atIndex i).arg y)) ((atIndex i).five (Sync.value s) u))
    (hz : ∀ q, eligible e s q = true → zeroRow P q →
      zeroRow ((atIndex i).out y (Sync.value s)) q) :
    e.a.1.level + e.b.1.level +
      count (fun r => eligible e s (row r) = true ∧
        Events.single near (fun j => zeroRow P (row j)) r) ≤ b + e.a.1.joint e.a.2 :=
  Nat.le_trans (Nat.add_le_add_left (fixed_bound (eligible e s) hc ht hfive hz) _)
    (numerical5 verified h hf)

#print axioms checked5
end Circles.Space.Buckets
