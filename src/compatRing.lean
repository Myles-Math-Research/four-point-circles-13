/- SPDX-License-Identifier: MIT
   Arithmetic on polynomials of degree at most four.
   Multiplication uses the relation T^5 = c(T). -/
namespace Circles.P5
open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

abbrev Z := Int × Int × Int × Int × Int

def zero : Z := (0,0,0,0,0)
def one : Z := (1,0,0,0,0)
def x : Z := (0,1,0,0,0)
def add (p q : Z) : Z :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2.1 + q.2.2.1,
   p.2.2.2.1 + q.2.2.2.1, p.2.2.2.2 + q.2.2.2.2)
def sub (p q : Z) : Z :=
  (p.1 - q.1, p.2.1 - q.2.1, p.2.2.1 - q.2.2.1,
   p.2.2.2.1 - q.2.2.2.1, p.2.2.2.2 - q.2.2.2.2)
def scale (a : Int) (q : Z) : Z :=
  (a*q.1, a*q.2.1, a*q.2.2.1, a*q.2.2.2.1, a*q.2.2.2.2)
def shift (c p : Z) : Z :=
  add (scale p.2.2.2.2 c) (0,p.1,p.2.1,p.2.2.1,p.2.2.2.1)
def mul (c p q : Z) : Z :=
  add (scale p.1 q) (shift c (
  add (scale p.2.1 q) (shift c (
  add (scale p.2.2.1 q) (shift c (
  add (scale p.2.2.2.1 q) (shift c (scale p.2.2.2.2 q))))))))

def pow (c p : Z) : Nat → Z
  | 0 => one
  | n+1 => mul c (pow c p n) p

variable {K : Type} [Field K]

def eval (t : K) (p : Z) : K :=
  (Int.cast p.1 : K) + t * ((Int.cast p.2.1 : K) + t * ((Int.cast p.2.2.1 : K) +
    t * ((Int.cast p.2.2.2.1 : K) + t * (Int.cast p.2.2.2.2 : K))))

def Valid (c : Z) (t : K) : Prop := t^5 = eval t c

theorem eval_zero (t : K) : eval t zero = 0 := by
  simp only [eval,zero]; grind
theorem eval_one (t : K) : eval t one = 1 := by
  simp only [eval,one]; grind
theorem eval_x (t : K) : eval t x = t := by
  simp only [eval,x]; grind
theorem eval_add (t : K) (p q : Z) : eval t (add p q) = eval t p + eval t q := by
  simp only [eval,add]; grind
theorem eval_sub (t : K) (p q : Z) : eval t (sub p q) = eval t p - eval t q := by
  simp only [eval,sub]; grind
theorem eval_scale (t : K) (a : Int) (p : Z) : eval t (scale a p) = (Int.cast a : K)*eval t p := by
  simp only [eval,scale]; grind

variable {c : Z} {t : K}
theorem eval_shift (h : Valid c t) (p : Z) :
    eval t (shift c p) = t * eval t p := by
  rw [shift,eval_add,eval_scale,← h]
  simp only [eval]
  grind

theorem eval_mul (h : Valid c t) (p q : Z) :
    eval t (mul c p q) = eval t p * eval t q := by
  simp only [mul,eval_add,eval_scale,eval_shift h]
  simp only [eval]
  grind

theorem eval_pow (h : Valid c t) (p : Z) (n : Nat) :
    eval t (pow c p n) = (eval t p)^n := by
  induction n with
  | zero => rw [pow,eval_one]; grind
  | succ n ih => rw [pow,eval_mul h,ih]; grind

#print axioms eval_mul
#print axioms eval_pow
end Circles.P5

