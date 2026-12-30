/- SPDX-License-Identifier: MIT
Every actual mixed pair rejected by no necessary test is present
in the table with the correct parameter relation.
-/
import globalSound

namespace Circles.Space.Retained.FD
open Lean.Grind Classify.Twelve P5
attribute [local instance] Lean.Grind.Ring.intCast

theorem same_iff {a b : Mark} (h : sameMark a b = true) : a = b := by
  have inv (m : Model) : (ranked true ++ ranked false)[m.rank]? = some m := by
    cases m <;> rfl
  simp only [sameMark,Bool.and_eq_true,beq_iff_eq] at h
  have e := inv a.1
  rw [h.1,inv] at e
  exact Prod.ext (Option.some.inj e.symm) h.2

variable {K : Type} [Field K]

def relation (a : Four) (n d u v : K) :=
  (Int.cast a.1 * d + Int.cast a.2.1 * n) * v =
    (Int.cast a.2.2.1 * d + Int.cast a.2.2.2 * n) * u

theorem solve {f : Four} {n d s u v : K} (hd : d ≠ 0)
    (hb : (lin f).bottom (n/d) ≠ 0)
    (hs : (lin f).get (n/d) = s) (h : relation f n d u v) :
    s*v = u := by
  have ee : n/d*d = n := Field.div_mul_cancel hd
  have ht : s * (lin f).bottom (n/d) = (lin f).top (n/d) := by
    rw [← hs]
    exact Field.div_mul_cancel hb
  have ex : (lin f).top (n/d)*d = Int.cast f.1 * d + Int.cast f.2.1 * n := by
    simp only [lin,Formula.top]
    grind
  have ey : (lin f).bottom (n/d)*d = Int.cast f.2.2.1 * d + Int.cast f.2.2.2 * n := by
    simp only [lin,Formula.bottom]
    grind
  unfold relation at h
  rw [← ex,← ey,← ht] at h
  grind

variable [IsCharP K 0]

theorem inverse_sound {c : Z} {p : Z × Z} {t : K} {f : Four} {e : MatchRow}
    (hv : P5.Valid c t) (hn : t ≠ 0)
    (h : inverseOK c f p e = true) :
    ev e.V t ≠ 0 ∧ ev e.g t = 0 ∧
      relation f (eval t p.1) (eval t p.2) (ev e.U t) (ev e.V t) := by
  simp only [inverseOK,Bool.and_eq_true] at h
  have hc := nonzero_sound hv hn h.1.1
  have hg := vanish_sound hv hn h.1.2
  have he := vanish_sound hv hn h.2
  rw [eval_poly hv] at hc hg
  refine ⟨hc,hg,?_⟩
  simp only [P5.det2,eval_sub,eval_mul hv,eval_add,eval_scale,eval_poly hv] at he
  unfold relation
  grind

variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing}

theorem approved (hc : Reduction.Compatible H)
    (hf : T.left.m.free = true) (hd : T.right.m.free = false) {e : MatchRow}
    (h : approve (left T) (right T) H.sigma
      (pair (matrix (right T)) T.right.m.modulus H.sigma 3) e = true) :
    e.Valid H := by
  simp only [approve,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hs⟩,unit⟩,hi⟩ := h
  change T.right.m.unit = 1 at unit
  have he : T.right.m.arg T.right.param = T.right.param := by
    rw [Model.arg,unit]
    grind
  have hx : T.right.m.factor (K:=K) = 1 := by
    rw [Model.factor,unit]
    grind
  obtain ⟨hv,hn⟩ := Model.valid_arg T.right.allowed.1 hd
  rw [he] at hv hn
  obtain ⟨hV,hg,hr⟩ := inverse_sound hv hn hi
  refine ⟨same_iff ha,same_iff hb,fun s => by rw [hs,H.sigma_at s],hV,?_,hg⟩
  have hp := eval_pair H hd (T.left.m.idx T.left.root 3)
  have ea := congrArg Prod.fst hp
  have eb := congrArg Prod.snd hp
  dsimp only at ea eb
  rw [show (T.left.m.idx T.left.root 3).val = 3 by rfl,he,hx] at ea eb
  have h1 : (1:K)^6 = 1 := by grind
  rw [h1] at ea eb
  have mul_one (x : K) : 1*x = x := by grind
  rw [ea,eb,mul_one,mul_one] at hr
  obtain ⟨_,hdn,_⟩ := cross hc (T.left.m.idx T.left.root 3) (Nat.le_refl 3)
  have ht := hc.left.1
  have hw := hc.left.2.1
  have hform := formulas (K:=K) (left T) (mark_mem hf T.left.mem)
  change T.left.m.formula T.left.root = _ at hform
  rw [hform] at ht hw
  exact solve hdn hw ht hr

theorem checker_sound (checked : mixedCheck = true) : Branch fd K true false := by
  intro P i j T H hc _ hf hd
  have ha : left T ∈ profiles.map Prod.fst := by
    rw [profiles_exact]
    exact mark_mem hf T.left.mem
  obtain ⟨⟨A,rs⟩,hm,he⟩ := List.mem_map.mp ha
  change A = left T at he
  subst A
  have hpair := List.all_eq_true.mp (List.all_eq_true.mp checked _ hm)
    (right T) (mark_mem hd T.right.mem)
  have h := List.all_eq_true.mp hpair _ H.order_mem
  have hn := blocked_false hc hd (rs:=rs) (rules _ hm)
  have ok := (Bool.or_eq_true_iff.mp h).resolve_left (by rw [hn]; decide)
  obtain ⟨e,he,ht⟩ := List.any_eq_true.mp ok
  exact ⟨e,he,approved hc hf hd ht⟩

#print axioms inverse_sound
#print axioms approved
#print axioms checker_sound
end Circles.Space.Retained.FD

