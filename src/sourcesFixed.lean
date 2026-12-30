/- SPDX-License-Identifier: MIT
A one-sided upper certificate for the residual rows at a fixed parameter.
No exact factorization or positive vanishing witness is required. -/
import sourcesGreedy
import searchRemain
import TwoCentersData
import globalEuclid
namespace Circles.Space.Buckets
open Lean.Grind Classify.Twelve Retained TwoCenters

variable {α : Type} (plus minus times : α → α → α)

def minor (a b c d : α) : α := minus (times a d) (times b c)

def bracket (p q r s : Vec α) : α :=
  let l (u v : Vec α) := minor minus times u.1 u.2.1 v.1 v.2.1
  let w (u v : Vec α) := minor minus times u.2.2.1 u.2.2.2 v.2.2.1 v.2.2.2
  let cross (i j k l' : Vec α) :=
    plus (times (l i j) (w k l')) (times (l k l') (w i j))
  plus (minus (cross p q r s) (cross p r q s)) (cross p s q r)

def detAt (Q : Idx → Vec α) (q : Block Idx) : α :=
  bracket plus minus times (Q q.1) (Q q.2.1) (Q q.2.2.1) (Q q.2.2.2)

variable {K : Type} [Field K]

theorem detAt_eval (ϕ : α → K) (Q : Idx → Vec α)
    (ha : ∀ x y, ϕ (plus x y) = ϕ x + ϕ y)
    (hs : ∀ x y, ϕ (minus x y) = ϕ x - ϕ y)
    (hm : ∀ x y, ϕ (times x y) = ϕ x * ϕ y)
    (q : Block Idx) :
    zeroRow (fun u => Reduced.vect ϕ (Q u)) q ↔
      ϕ (detAt plus minus times Q q) = 0 := by
  simp only [zeroRow,Reduced.vect,d4,dot4,normal,d3,d2,
    dropA,dropB,dropX,dropY,detAt,bracket,minor,ha,hs,hm]
  grind

def event5 (D : Reduced) (f : V → V) (q : Block Idx) : Bool :=
  !P5.nonzero D.red (detAt P5.add P5.sub (P5.mul D.red) (D.five f) q)

def possible5 (D : Reduced) (f : V → V) (R : Block Idx → Bool) :=
  (rows 13).filter fun q => R q && event5 D f q

def budget5 (D : Reduced) (f : V → V) (R : Block Idx → Bool) : Nat :=
  (greedy touch (possible5 D f R)).length

variable [IsCharP K 0] {D : Reduced} {f : V → V} {y : K}

theorem event5_sound
    (hc : P5.Valid D.red (D.arg y)) (ht : D.arg y ≠ 0)
    (hfive : ∀ u, D.out y f u = Reduced.vect (P5.eval (D.arg y)) (D.five f u))
    {q : Block Idx} (hz : zeroRow (D.out y f) q) : event5 D f q = true := by
  rw [funext hfive] at hz
  have h := (detAt_eval P5.add P5.sub (P5.mul D.red) (P5.eval (D.arg y)) (D.five f)
    (P5.eval_add _) (P5.eval_sub _) (P5.eval_mul hc) q).mp hz
  unfold event5
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact fun hn => P5.nonzero_sound hc ht hn h

theorem fixed_bound {P : Idx → Vec K} (R : Block Idx → Bool)
    (hc : P5.Valid D.red (D.arg y)) (ht : D.arg y ≠ 0)
    (hfive : ∀ u, D.out y f u = Reduced.vect (P5.eval (D.arg y)) (D.five f u))
    (hz : ∀ q, R q = true → zeroRow P q → zeroRow (D.out y f) q) :
    count (fun i => R (row i) = true ∧ Events.single near (fun j => zeroRow P (row j)) i)
      ≤ budget5 D f R := by
  apply greedy_bound touch P (fun q => R q = true) (possible5 D f R) id
  · intro q ho hr hq
    exact ⟨q,List.mem_filter.mpr ⟨(rows_mem _).mpr ho,
      Bool.and_eq_true _ _ |>.mpr ⟨hr,event5_sound hc ht hfive (hz q hr hq)⟩⟩,rfl⟩
  · exact fun _ _ _ _ h => Or.inl (touch_sound h)

#print axioms fixed_bound
end Circles.Space.Buckets
