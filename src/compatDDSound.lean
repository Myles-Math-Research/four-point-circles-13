/- SPDX-License-Identifier: MIT -/
import compatDDChecks

namespace Circles.Space.Retained.DD
open Lean.Grind Classify.Twelve P5
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def rel {K : Type} [Field K] (t u : K) (p q : Z × Z) :=
  ∃ k : K, k ≠ 0 ∧ eval t p.1 = k * eval u q.1 ∧ eval t p.2 = k * eval u q.2

variable {K : Type} [Field K] {t u : K} {A B : Mark} {s : List Nat}

structure Inputs (K : Type) [Field K] (A B : Mark) (s : List Nat) (t u : K) : Prop where
  vA : P5.Valid A.1.modulus (A.1.arg t)
  vB : P5.Valid B.1.modulus (B.1.arg u)
  a : A.1.arg t ≠ 0
  b : B.1.arg u ≠ 0
  agrees : ∀ a b c d, a < b → b < c → c < d → d < (A.1.blocks A.2).length →
    rel (A.1.arg t) (B.1.arg u) (atFour A a b c d) (permFour B s a b c d)

def homogeneous (p : Tag) (v w : K) : K :=
  let a := (Int.cast p.2 : K) * v
  a^5 - ((Int.cast p.1.1 : K)*w^5 + (Int.cast p.1.2.1 : K)*a*w^4 +
    (Int.cast p.1.2.2.1 : K)*a^2*w^3 + (Int.cast p.1.2.2.2.1 : K)*a^3*w^2 +
    (Int.cast p.1.2.2.2.2 : K)*a^4*w)

theorem homogeneous_scale (p : Tag) (k v w : K) :
    homogeneous p (k*v) (k*w) = k^5 * homogeneous p v w := by
  unfold homogeneous
  grind

theorem eval_ordered (hv : P5.Valid A.1.modulus t) (u : Z × Z) (p : Tag) :
    eval t (ordered A u p) = homogeneous p (eval t u.1) (eval t u.2) := by
  simp only [ordered,testRoot,eval_sub,eval_mul hv,eval_scale,homogeneous]
  grind

theorem eval_rewrite (hv : P5.Valid B.1.modulus (B.1.arg u)) (l : List Int) :
    eval (B.1.arg u) (rewritePoly B l) = (Int.cast (weight B.1.unit l) : K) * ev l u := by
  induction l with
  | nil => rw [rewritePoly,eval_zero,ev]; grind
  | cons a l ih =>
    rw [rewritePoly,eval_add,eval_scale,eval_one,eval_shift hv,ih,ev,weight]
    unfold Model.arg
    grind

theorem weight_ne (k : Int) (hk : (Int.cast k : K) ≠ 0) (l : List Int) :
    (Int.cast (weight k l) : K) ≠ 0 := by
  induction l with
  | nil => rw [weight]; grind
  | cons a l ih => rw [weight]; grind

theorem eval_relation {p q : Z × Z} (h : rel (A.1.arg t) (B.1.arg u) p q)
    (ab : Z × Z) (hA : P5.Valid A.1.modulus (A.1.arg t))
    (hB : P5.Valid B.1.modulus (B.1.arg u)) :
    rel (A.1.arg t) (B.1.arg u) (evaluate A p ab) (evaluate B q ab) := by
  obtain ⟨k,hk,f,g⟩ := h
  refine ⟨k^4,by grind,?_⟩
  simp only [evaluate,FD.eval_combine hA,FD.eval_combine hB,f,g,FD.hor_scale,and_self]

theorem get_param {p q : Z × Z} (h : rel (A.1.arg t) (B.1.arg u) p q)
    (hA : P5.Valid A.1.modulus (A.1.arg t)) (ha : A.1.arg t ≠ 0)
    (chk : leftOK A p = true) :
    eval (B.1.arg u) q.1 = t * eval (B.1.arg u) q.2 := by
  have z := vanish_sound hA ha chk
  obtain ⟨k,hk,f,g⟩ := h
  rw [eval_sub,eval_scale,eval_shift hA,f,g] at z
  unfold Model.arg at z ha ⊢
  grind

variable [IsCharP K 0]

theorem Inputs.pass (h : Inputs K A B s t u) (p : Z × Z) (e : MatchRow)
    (he : eval (B.1.arg u) p.1 = t * eval (B.1.arg u) p.2)
    (chk : rightOK B p e = true) :
    ev e.V u ≠ 0 ∧ t * ev e.V u = ev e.U u ∧ ev e.g u = 0 := by
  simp only [rightOK,Bool.and_eq_true] at chk
  obtain ⟨⟨⟨hn,hv⟩,hg⟩,hz⟩ := chk
  have n := nonzero_sound h.vB h.b hn
  have v := nonzero_sound h.vB h.b hv
  have g := vanish_sound h.vB h.b hg
  have z := vanish_sound h.vB h.b hz
  simp only [P5.det2,eval_sub,eval_mul h.vB,eval_scale,eval_rewrite h.vB,he] at v g z
  have hb : (Int.cast B.1.unit : K) ≠ 0 := by
    have h0 := h.b
    unfold Model.arg at h0
    grind
  have ha := weight_ne _ hb e.g
  grind

theorem Inputs.none (h : Inputs K A B s t u)
    {a b c d : Nat} {p : Tag} (chk : reject A B s a b c d p = true) : False := by
  simp only [reject,Bool.and_eq_true,decide_eq_true_eq] at chk
  obtain ⟨⟨⟨ha,hb,hc,hd⟩,hl⟩,hr⟩ := chk
  have L := vanish_sound h.vA h.a hl
  have R := nonzero_sound h.vB h.b hr
  obtain ⟨k,hk,e,f⟩ := h.agrees a b c d ha hb hc hd
  rw [eval_ordered h.vA,e,f,homogeneous_scale] at L
  rw [eval_ordered h.vB] at R
  grind

theorem Inputs.some (h : Inputs K A B s t u)
    {ab : Z × Z} (chk : accept A B s ab = true) :
    ∃ e ∈ dd, e.a = A ∧ e.b = B ∧ e.sigma = s ∧
    ev e.V u ≠ 0 ∧ t * ev e.V u = ev e.U u ∧ ev e.g u = 0 := by
  simp only [accept,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at chk
  obtain ⟨hl,e,he,⟨ha,hb,hs⟩,hr⟩ := chk
  have pair := h.agrees 0 1 2 3 (by decide) (by decide) (by decide) (A.1.four A.2)
  have eq := get_param (A:=A) (B:=B) (eval_relation (A:=A) (B:=B) pair ab h.vA h.vB) h.vA h.a hl
  exact ⟨e,he,ha,hb,hs,h.pass _ _ eq hr⟩
end Circles.Space.Retained.DD

