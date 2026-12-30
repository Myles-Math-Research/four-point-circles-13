/- SPDX-License-Identifier: MIT
  Univariate arithmetic for verifying the pairs of free models. -/
import CirclesTable
import exactFFDefs
namespace Circles.FreeFree
open Lean.Grind Space Space.Retained
attribute [local instance] Lean.Grind.Ring.intCast

variable {K : Type} [Field K]

theorem eval_add (p q : Z) (t : K) :
    ev (add p q) t = ev p t + ev q t := by
  induction p generalizing q with
  | nil => rw [add,ev]; grind
  | cons a p ih =>
    cases q with
    | nil => simp only [add,ev]; grind
    | cons b q =>
      rw [add,ev,ev,ev,ih]
      grind

theorem eval_scale (a : Int) (q : Z) (t : K) :
    ev (scale a q) t = (a:K) * ev q t := by
  induction q with
  | nil => simp only [scale,List.map_nil,ev]; grind
  | cons b q ih =>
    change ev ((a*b)::scale a q) t = _
    rw [ev,ev,ih]
    grind

theorem eval_sub (p q : Z) (t : K) : ev (sub p q) t = ev p t - ev q t := by
  rw [sub,eval_add,eval_scale]
  grind

theorem eval_mul (p q : Z) (t : K) : ev (mul p q) t = ev p t * ev q t := by
  induction p with
  | nil => rw [mul,ev]; grind
  | cons a p ih =>
    rw [mul,eval_add,eval_scale,ev,ev,ih]
    grind

theorem eval_pow (p : Z) (n : Nat) (t : K) : ev (pow p n) t = (ev p t)^n := by
  induction n with
  | zero => simp only [pow,ev]; grind
  | succ n ih => rw [pow,eval_mul,ih,Semiring.pow_succ]

theorem eval_hom {u v : Z} {x y : K} (h : x * ev v y = ev u y) (p : Z) :
    ev v y * ev (hom u v p) y = (ev v y)^p.length * ev p x := by
  induction p with
  | nil => rw [hom,ev,ev]; grind
  | cons a p ih =>
    rw [hom,eval_add,eval_scale,eval_mul,eval_pow,List.length_cons,Semiring.pow_succ, ev]
    grind

theorem eval_zero {p : Z} (h : p.all (· == 0) = true) (t : K) : ev p t = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true_iff,beq_iff_eq] at h
    rw [ev,h.1,ih h.2]; grind

theorem eval_same {p q : Z} (h : same p q = true) (t : K) : ev p t = ev q t := by
  have e := eval_zero (p:=sub p q) h t
  rw [eval_sub] at e
  grind

theorem pow_ne {x : K} (h : x ≠ 0) (k : Nat) : x^k ≠ 0 := by
  induction k with
  | zero => rw [Semiring.pow_zero]; grind
  | succ k ih => rw [Semiring.pow_succ]; grind

end Circles.FreeFree
