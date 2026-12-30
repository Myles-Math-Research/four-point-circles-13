/- SPDX-License-Identifier: MIT -/
import compatPolys

namespace Circles.P5
open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

def vanish (c p : Z) : Bool :=
  decide (shift c (shift c (shift c p)) = zero)

def det2 (c x y z w : Z) := sub (mul c x w) (mul c y z)

def det3 (c : Z) (p q r : Z × Z × Z) :=
  add (sub (mul c p.1 (det2 c q.2.1 q.2.2 r.2.1 r.2.2))
           (mul c q.1 (det2 c p.2.1 p.2.2 r.2.1 r.2.2)))
      (mul c r.1 (det2 c p.2.1 p.2.2 q.2.1 q.2.2))

def eval3 {K : Type} [Field K] (t : K) (v : Z × Z × Z) :=
  (eval t v.1,eval t v.2.1,eval t v.2.2)

variable {K : Type} [Field K] {c : Z} {t : K}

theorem vanish_sound (h : Valid c t) (ht : t ≠ 0) {p : Z} (hp : vanish c p = true) :
    eval t p = 0 := by
  have eq := congrArg (eval t) (of_decide_eq_true hp)
  rw [eval_shift h,eval_shift h,eval_shift h,eval_zero] at eq
  grind

theorem eval_det3 (h : Valid c t) (p q r : Z × Z × Z) :
    eval t (det3 c p q r) = Space.d3 (eval3 t p) (eval3 t q) (eval3 t r) := by
  simp only [det3,det2,eval_add,eval_sub,eval_mul h,Space.d3,Space.d2,eval3]
end Circles.P5

namespace Circles.Space.Retained
open Lean.Grind Circles.P5 Classify.Twelve

def Model.polyBr (m : Model) (r : V) (i j : Nat) :=
  P5.det3 m.modulus (m.polys r) (m.polys (m.pivot r i)) (m.polys (m.pivot r j))

variable {K : Type} [Field K] [IsCharP K 0] {m : Model} {t : K}

theorem Model.eval_br (h : m.condition t) (hf : m.free = false) (r : V) (i j : Nat) :
    eval (m.arg t) (m.polyBr r i j) = m.factor^3 * m.br r t i j := by
  have hv := (Model.valid_arg h hf).1
  have link (k : V) :
      eval3 (m.arg t) (m.polys k) =
        (m.factor*(m.points t k).1,m.factor*(m.points t k).2.1,m.factor*(m.points t k).2.2) :=
    m.poly_rep t k
  rw [Model.polyBr,eval_det3 hv,link,link,link]
  simp only [Model.br,d3,d2]
  grind

#print axioms Model.eval_br
end Circles.Space.Retained

