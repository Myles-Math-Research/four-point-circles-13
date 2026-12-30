/- SPDX-License-Identifier: MIT -/
import compatDDSound
import compatJProof

namespace Circles.Space.Retained.DD
open Lean.Grind Classify.Twelve P5

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {K : Type} [Field K] [IsCharP K 0] {m : Model} {r : V} {t : K}

theorem numeric (ht : m.admissible t) (hf : m.free = false) (r : V) (a b c d : Nat) :
    let p := atFour (m,r) a b c d
    let v := m.arg t
    let g := m.br r t
    (eval v p.1,eval v p.2) =
      (m.factor^6 * (g d a * g c b),m.factor^6 * (g d b * g c a)) := by
  have hv := (Model.valid_arg ht.1 hf).1
  simp only [atFour,eval_mul hv,Model.eval_br ht.1 hf,Prod.mk.injEq]
  grind

theorem ratioScale {x y p q l r k : K} (hl : l ≠ 0) (hr : r ≠ 0) (hk : k ≠ 0)
    (hx : x = k*p) (hy : y = k*q) :
    ∃ f : K, f ≠ 0 ∧ l^6*x = f*(r^6*p) ∧ l^6*y = f*(r^6*q) := by
  have a : r^6 ≠ 0 := by grind
  have e : (l^6*k/r^6)*r^6 = l^6*k := Field.div_mul_cancel a
  exact ⟨l^6*k/r^6, by grind, by grind, by grind⟩

variable {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing}

theorem inputs (hc : Reduction.Compatible H) (hl : T.left.m.free = false)
    (hr : T.right.m.free = false) :
    Inputs K (FD.left T) (FD.right T) H.sigma T.left.param T.right.param := by
  obtain ⟨vA,ha⟩ := Model.valid_arg T.left.allowed.1 hl
  obtain ⟨vB,hb⟩ := Model.valid_arg T.right.allowed.1 hr
  refine ⟨vA,vB,ha,hb,?_⟩
  intro a b c d ab bc cd hd
  let A : T.left.Slot := ⟨a,by unfold FD.left at hd; dsimp at hd; omega⟩
  let B : T.left.Slot := ⟨b,by unfold FD.left at hd; dsimp at hd; omega⟩
  let C : T.left.Slot := ⟨c,by unfold FD.left at hd; dsimp at hd; omega⟩
  let D : T.left.Slot := ⟨d,hd⟩
  obtain ⟨k,hk,hx,hy⟩ := hc.projective.sameXY B A C D
  have el := numeric T.left.allowed hl T.left.root a b c d
  have er := numeric T.right.allowed hr T.right.root
    (H.perm A).val (H.perm B).val (H.perm C).val (H.perm D).val
  have idx (p : T.left.Slot) : ix H.sigma p.val = (H.perm p).val := by
    rw [ix,H.sigma_at]; rfl
  simp only [Prod.mk.injEq] at el er
  unfold permFour rel
  rw [show ix H.sigma a = _ from idx A, show ix H.sigma b = _ from idx B,
      show ix H.sigma c = _ from idx C, show ix H.sigma d = _ from idx D]
  unfold FD.left FD.right
  dsimp only
  rw [el.1,el.2,er.1,er.2]
  exact ratioScale (T.left.m.factor_ne (K:=K)) (T.right.m.factor_ne (K:=K)) hk hx hy

theorem certify (hc : Reduction.Compatible H) (hl : T.left.m.free = false)
    (hr : T.right.m.free = false)
    (cand : ((T.left.m,T.left.root),(T.right.m,T.right.root),H.sigma) ∈ candidates) :
    Validated dd H := by
  have h := inputs hc hl hr
  obtain ⟨w,hw⟩ := obtain_witness replay cand
  rcases w with ⟨a,b,c,d,p⟩|ab
  · exact (h.none hw).elim
  · obtain ⟨row,mem,hA,hB,eq,u⟩ := h.some hw
    refine ⟨row,mem,hA,hB,?_,u⟩
    intro k
    rw [eq,H.sigma_at]

theorem branch : Branch dd K false false := by
  intro P i j T H hc ord hl hr
  exact certify hc hl hr (H.in_candidates hc ord hl hr
    (@Model.id_valid) (@Model.same_id K _ _))

#print axioms inputs
#print axioms certify
#print axioms branch
end Circles.Space.Retained.DD

