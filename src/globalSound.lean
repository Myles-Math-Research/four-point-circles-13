/- SPDX-License-Identifier: MIT
Correctness of the mixed free-discrete direction checker, independently
of the method used to evaluate the finite Boolean computation.
-/
import globalMixed

namespace Circles.Space.Retained.FD
open Lean.Grind Classify.Twelve P5
attribute [local instance] Lean.Grind.Ring.intCast

variable {K : Type} [Field K] {t : K} {c : Z}

theorem eval_combine (hv : P5.Valid c t) (f n d : Z) :
    eval t (combine f (quartic c n d)) = hor f (eval t n) (eval t d) := by
  simp only [combine,quartic,eval_add,eval_scale,eval_mul hv,hor]
  grind

theorem eval_obstruction (hv : P5.Valid c t) (p q : Z × Z) (r : Rule)
    (h : Fit r (eval t p.1) (eval t p.2) (eval t q.1) (eval t q.2)) :
    eval t (obstruction c p q r) = 0 := by
  simp only [obstruction,P5.det2,eval_sub,eval_mul hv,eval_combine hv]
  unfold Fit at h
  grind

theorem eval_poly (hv : P5.Valid c t) (l : List Int) :
    eval t (poly c l) = ev l t := by
  induction l with
  | nil => rw [ev,poly,eval_zero]
  | cons a l ih =>
    rw [poly,eval_add,eval_scale,eval_one,eval_shift hv,ev,ih]
    grind

theorem matrix_at (B : Mark) (u v : B.1.Dir B.2) :
    (((matrix B)[u.val]?).getD [])[v.val]? = some (B.1.polyBr B.2 u.val v.val) := by
  have hu : u.val < (List.range (B.1.blocks B.2).length).length := by simp
  have hv : v.val < (List.range (B.1.blocks B.2).length).length := by simp
  simp only [matrix,List.getElem?_map,List.getElem?_eq_getElem hu,List.getElem?_eq_getElem hv,
    Option.map_some,List.getElem_range,Option.getD_some]

variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing}

abbrev left (T : Twins P i j) : Mark := (T.left.m,T.left.root)
abbrev right (T : Twins P i j) : Mark := (T.right.m,T.right.root)

theorem entry_at (H : T.Pairing) (u v : T.left.Slot) :
    entry (matrix (right T)) H.sigma u.val v.val =
    T.right.m.polyBr T.right.root (H.perm u).val (H.perm v).val := by
  simp only [entry,H.sigma_at,Option.getD_some]
  rw [matrix_at (right T) (H.perm u) (H.perm v)]
  simp only [right,Option.getD_some]

variable [IsCharP K 0]

theorem eval_pair (H : T.Pairing) (hf : T.right.m.free = false) (u : T.left.Slot) :
    let q := pair (matrix (right T)) T.right.m.modulus H.sigma u.val
    let x := T.right.m.arg T.right.param
    let p := rightPair H u
    let a : K := T.right.m.factor ^ 6
    (eval x q.1,eval x q.2) = (a*p.1,a*p.2) := by
  have hv := (Model.valid_arg T.right.allowed.1 hf).1
  have f (u v : T.left.Slot) :
      eval (T.right.m.arg T.right.param) (entry (matrix (right T)) H.sigma u.val v.val) =
      T.right.m.factor ^ 3 * H.rightTable u v := by
    rw [entry_at]
    exact Model.eval_br T.right.allowed.1 hf _ _ _
  let h := T.left.m.idx T.left.root
  have f0 := f u (h 0)
  have f1 := f u (h 1)
  have f20 := f (h 2) (h 0)
  have f21 := f (h 2) (h 1)
  change eval _ (entry _ _ u.val 0) = _ at f0
  change eval _ (entry _ _ u.val 1) = _ at f1
  change eval _ (entry _ _ 2 0) = _ at f20
  change eval _ (entry _ _ 2 1) = _ at f21
  simp only [pair,eval_mul hv,f0,f1,f20,f21,rightPair,Model.pair,Ratios.xCoord,Ratios.yCoord]
  dsimp only [h]
  have mulPair (a b d : K) : a^3*b*(a^3*d) = a^6*(b*d) := by grind
  rw [mulPair,mulPair]

theorem blocked_false (hc : Reduction.Compatible H) (hf : T.right.m.free = false)
    {rs : List Rule} (hr : ∀ z ∈ rs, Identity K (left T) z) :
    blocked (matrix (right T)) T.right.m.modulus H.sigma rs = false := by
  obtain ⟨hv,hn⟩ := Model.valid_arg T.right.allowed.1 hf
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨z,hz,he⟩ := List.any_eq_true.mp h
  obtain ⟨s,hs,fit⟩ := transfer hc (hr z hz)
  rw [← hs] at he
  apply nonzero_sound hv hn he
  apply eval_obstruction hv
  have h₁ := eval_pair H hf (T.left.m.idx T.left.root 3)
  have h₂ := eval_pair H hf s
  have ea := congrArg Prod.fst h₁
  have eb := congrArg Prod.snd h₁
  have ec := congrArg Prod.fst h₂
  have ed := congrArg Prod.snd h₂
  dsimp only at ea eb
  rw [show (T.left.m.idx T.left.root 3).val = 3 by rfl] at ea eb
  dsimp only at ec ed
  rw [ea,eb,ec,ed]
  exact Fit.rescale fit _ _

#print axioms blocked_false
end Circles.Space.Retained.FD

