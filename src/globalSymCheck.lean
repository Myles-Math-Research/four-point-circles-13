/- SPDX-License-Identifier: MIT
The optional frame check, reduced to quintic remainders.
-/
import globalSymProfiles
import globalValidation
namespace Circles.Space.Retained.FD.Sym
open Lean.Grind Classify.Twelve P5 Circles.Symmetric
attribute [local instance] Lean.Grind.Ring.intCast

abbrev Frame := Nat × Nat × Nat × List Nat

def weights (r : Row) : List Term := r.2.2.2.2.2

def frame (r : Row) : Frame :=
  (r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1)

def route (s : List Nat) (k : Nat) : Nat := s[k]?.getD 0

def bucket (f : Frame) (s : List Nat) : Frame :=
  let a := route s
  (a f.1,a f.2.1,a f.2.2.1,(f.2.2.2.map a).mergeSort)

def coeffZ (m : Z) : List (Z × Z) → Nat → Z
  | [], j => if j=0 then one else zero
  | p::l,0 => mul m p.2 (coeffZ m l 0)
  | p::l,j+1 => add (mul m p.2 (coeffZ m l (j+1))) (mul m p.1 (coeffZ m l j))

def formZ (m : Z) (e : Nat → Z) : List Term → Z
  | [] => zero
  | (z,a,b,c)::w => add (scale z (mul m (mul m (e a) (e b)) (e c))) (formZ m e w)

def readMat (M : Mat) (x y : Nat) : Z := (((M[x]?).getD [])[y]?).getD zero

def coordsZ (m : Z) (D : Nat → Nat → Z) (a b c i : Nat) : Z × Z :=
  (mul m (D i b) (D c a),mul m (D i a) (D c b))

def signature (m : Z) (M : Mat) (f : Frame) : Nat → Z :=
  let (a,b,c,l) := f
  coeffZ m (l.map (coordsZ m (readMat M) a b c))

def reject (m : Z) (M : Mat) (f : Frame) (w : List Term) : Bool :=
  nonzero m (formZ m (signature m M f) w)

variable {K : Type} [Field K] {t : K} {m : Z}
def ev2 (t : K) (p : Z × Z) := (eval t p.1,eval t p.2)

theorem coeff_eval (h : P5.Valid m t) (l : List (Z × Z)) (j : Nat) :
    eval t (coeffZ m l j) = coeff (l.map (ev2 t)) j := by
  induction l generalizing j with
  | nil =>
    rw [coeffZ,List.map,coeff]
    split <;> simp only [eval_one,eval_zero]
  | cons p l ih =>
    cases j <;> simp only [coeffZ,eval_add,eval_mul h,ih,List.map,coeff,ev2]

theorem form_eval (h : P5.Valid m t) (e : Nat → Z) (w : List Term) :
    eval t (formZ m e w) = form (fun i => eval t (e i)) w := by
  induction w with
  | nil => simp only [formZ,form,eval_zero]
  | cons p w ih =>
    obtain ⟨z,a,b,c⟩ := p
    simp only [formZ,eval_add,eval_scale,eval_mul h,ih,form]
    grind

def realMat (t : K) (M : Mat) (x y : Nat) := eval t (readMat M x y)

theorem sig_eval (h : P5.Valid m t) (M : Mat) (a b c : Nat) (l : List Nat) :
    (fun i => eval t (signature m M (a,b,c,l) i)) =
    coeff (l.map (coords (realMat t M) a b c)) := by
  funext i
  simp only [signature,coeff_eval h,List.map_map]
  congr 2
  funext j
  simp only [Function.comp_apply,ev2,coordsZ,eval_mul h,coords,Ratios.xCoord,
    Ratios.yCoord,realMat]

theorem rule_reject [IsCharP K 0] (h : P5.Valid m t) (hn : t ≠ 0) (M : Mat)
    (a b c : Nat) (l : List Nat) (w : List Term)
    (ht : Symmetric.test (realMat t M) a b c l w = 0) :
    reject m M (a,b,c,l) w = false := by
  apply Bool.eq_false_iff.mpr
  intro q
  apply nonzero_sound h hn q
  rw [form_eval h,sig_eval h]
  exact ht

#print axioms rule_reject
end Circles.Space.Retained.FD.Sym

