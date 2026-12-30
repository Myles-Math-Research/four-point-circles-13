/- SPDX-License-Identifier: MIT
Fast specialization of a residual 4-by-4 determinant at small integer arguments. -/
import sourcesSplit

namespace Circles.Space.Coarse
open Lean.Grind Retained Classify.Twelve TwoCenters Buckets
attribute [local instance] Lean.Grind.Ring.intCast

variable {K : Type} [Field K] {D : Reduced} {f : V → V} {y : K}

def evalAt (D : Reduced) (f : V → V) (a : Int) (u : Idx) : Vec Int :=
  Reduced.vect (integer a) (D.rows f u)

def sample (D : Reduced) (f : V → V) (q : Block Idx) (a : Int) : Int :=
  detAt (·+·) (·-·) (·*·) (evalAt D f a) q

theorem sample_gap (hc : P5.Valid D.red (D.arg y))
    {q : Block Idx} (hz : zeroRow (D.out y f) q) (a : Int) :
    gap (D.arg y) a 0 (sample D f q a) := by
  have h : detAt (·+·) (·-·) (·*·) (D.out y f) q = 0 := by
    simp only [zeroRow,d4,dot4,normal,d3,d2,dropA,dropB,dropX,dropY] at hz
    simp only [detAt,bracket,minor]
    grind
  rw [← h]
  simp only [detAt,sample,evalAt,bracket,minor,Reduced.out,Reduced.vect]
  repeat' first | apply gap_ev a (stable.gen hc) | apply gap.add | apply gap.sub | apply gap.mul

def relation (D : Reduced) : Bool :=
  let c := D.red
  let G := [-c.1,-c.2.1,-c.2.2.1,-c.2.2.2.1,-c.2.2.2.2,1]
  FreeFree.same (FreeFree.mul (FreeFree.pow [0,1] (6-D.modulus.length)) D.modulus) G

theorem root (hr : relation D = true) (hc : P5.Valid D.red (D.arg y)) (ht : D.arg y ≠ 0) :
    ev D.modulus (D.arg y) = 0 := by
  unfold relation at hr
  have h := FreeFree.eval_same hr (D.arg y)
  rw [FreeFree.eval_mul,FreeFree.eval_pow] at h
  have e : ev [0,1] (D.arg y) = D.arg y := by simp only [ev]; grind
  rw [e] at h
  have hn := FreeFree.pow_ne ht (6-D.modulus.length)
  unfold P5.Valid at hc
  simp only [P5.eval] at hc
  simp only [ev] at h
  grind

structure Split where
  modulus : Int
  roots : List Int

def Split.ok (c : Split) (D : Reduced) : Bool :=
  decide (1 < c.modulus) && relation D && splitOK D.modulus c.modulus c.roots

def event (c : Split) (D : Reduced) (f : V → V) (q : Block Idx) : Bool :=
  Nat.gcd c.modulus.natAbs (prod (sample D f q) c.roots).natAbs != 1

def candidates (c : Split) (D : Reduced) (f : V → V) (R : Block Idx → Bool) :=
  (rows 13).filter fun q => R q && event c D f q

def budget (c : Split) (D : Reduced) (f : V → V) (R : Block Idx → Bool) : Nat :=
  (greedy touch (candidates c D f R)).length

variable [IsCharP K 0] {c : Split}

theorem hit (hok : c.ok D = true)
    (hc : P5.Valid D.red (D.arg y)) (ht : D.arg y ≠ 0)
    {q : Block Idx} (hz : zeroRow (D.out y f) q) : event c D f q = true := by
  simp only [Split.ok,Bool.and_eq_true,decide_eq_true_eq] at hok
  exact bne_iff_ne.mpr (criterion (stable.gen hc) hok.1.1 (root hok.1.2 hc ht) hok.2
    (sample_gap hc hz))

theorem bound {P : Idx → Vec K} (R : Block Idx → Bool) (hok : c.ok D = true)
    (hc : P5.Valid D.red (D.arg y)) (ht : D.arg y ≠ 0)
    (hz : ∀ q, R q = true → zeroRow P q → zeroRow (D.out y f) q) :
    count (fun i => R (row i) = true ∧ Events.single near (fun j => zeroRow P (row j)) i)
      ≤ budget c D f R := by
  apply greedy_bound touch P (fun q => R q = true) (candidates c D f R) id
  · intro q ho hr hq
    exact ⟨q,List.mem_filter.mpr ⟨(rows_mem _).mpr ho,
      Bool.and_eq_true _ _ |>.mpr ⟨hr,hit hok hc ht (hz q hr hq)⟩⟩,rfl⟩
  · exact fun _ _ _ _ h => Or.inl (touch_sound h)

#print axioms bound
end Circles.Space.Coarse
