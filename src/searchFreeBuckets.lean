/- SPDX-License-Identifier: MIT
   Greedy grouping for residual rows in a free one-parameter family. -/
import sourcesFixed
import searchFreePoly
import exactFFBad

namespace Circles.Space.Buckets.Free
open Lean.Grind Classify.Twelve Retained TwoCenters FreeFree
attribute [local instance] Lean.Grind.Ring.intCast

abbrev Item := Block Idx × Z

def test (u v : Item) : Bool :=
  touch u.1 v.1 || cop (u.2.length + v.2.length + 1) u.2 v.2

def event (D : Reduced) (f : V → V) (ds : List Z) (q : Block Idx) :=
  clean ds (norm (detAt add sub mul (D.rows f) q))

def possible (D : Reduced) (f : V → V) (bad : Z) (R : Block Idx → Bool) : List Item :=
  let ds := known bad
  (((rows 13).filter R).map fun q => (q,event D f ds q)).filter fun u => !(constNz u.2)

def budget (D : Reduced) (f : V → V) (bad : Z) (R : Block Idx → Bool) : Nat :=
  (greedy test (possible D f bad R)).length

variable {K : Type} [Field K] {D : Reduced} {f : V → V} {bad : Z} {y : K}
    {R : Block Idx → Bool} {P : Idx → Vec K}

theorem event_zero (hb : ev bad (D.arg y) ≠ 0) {q : Block Idx}
    (hz : zeroRow (D.out y f) q) : ev (event D f (known bad) q) (D.arg y) = 0 := by
  apply residual_zero hb
  exact (detAt_eval add sub mul (fun p => ev p (D.arg y)) (D.rows f)
    (fun a b => eval_add a b _) (fun a b => eval_sub a b _) (fun a b => eval_mul a b _) q).mp hz

theorem item_zero (hb : ev bad (D.arg y) ≠ 0)
    (hz : ∀ q, R q = true → zeroRow P q → zeroRow (D.out y f) q)
    {u : Item} (hu : u ∈ possible D f bad R) (h : zeroRow P u.1) :
    ev u.2 (D.arg y) = 0 := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hu).1
  exact event_zero hb (hz q (List.mem_filter.mp hq).2 h)

variable [IsCharP K 0]

theorem free_bound (R : Block Idx → Bool) (hb : ev bad (D.arg y) ≠ 0)
    (hz : ∀ q, R q = true → zeroRow P q → zeroRow (D.out y f) q) :
    count (fun i => R (row i) = true ∧ Events.single near (fun j => zeroRow P (row j)) i)
      ≤ budget D f bad R := by
  apply greedy_bound test P (fun q => R q = true) (possible D f bad R) Prod.fst
  · intro q ho hr hq
    refine ⟨(q,event D f (known bad) q),?_,rfl⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨(rows_mem _).mpr ho,hr⟩,rfl⟩,?_⟩
    change (!constNz (event D f (known bad) q)) = true
    rw [const_false (event_zero hb (hz q hr hq))]
    rfl
  · intro u hu v hv hh
    cases Bool.or_eq_true_iff.mp hh with
    | inl ht => exact Or.inl (touch_sound ht)
    | inr hc =>
      right
      intro h
      rw [cop_sound (item_zero hb hz hu h.1) (item_zero hb hz hv h.2)] at hc
      contradiction

#print axioms free_bound
end Circles.Space.Buckets.Free

