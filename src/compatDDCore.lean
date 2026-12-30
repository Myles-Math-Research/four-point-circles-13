/- SPDX-License-Identifier: MIT -/
import compatRouteKernel
import compatDDKernel
namespace Circles.Space.Retained.KDD
open Lean.Grind Classify.Twelve Circles.P5
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {m n : Model} {r s : V} {a b c d e f g h i j : Nat}

theorem tagged (ok : idChecks = true) (hq : (a,b,c,d,i) ∈ m.ids r) :
    (a < b ∧ b < c ∧ c < d ∧ d < (m.blocks r).length ∧ m.free = false ∧ i < labels.length) ∧
    m.tagCheck r a b c d i = true := by
  unfold idChecks at ok
  have k := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok m m.inTables)
    r (List.mem_finRange r)) _ hq
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp k
  exact ⟨of_decide_eq_true p,q⟩

theorem valid (ok : idChecks = true) : IdBounds := by
  intro m r a b c d i hq
  obtain ⟨⟨ha,hb,hc,hd,_,_⟩,_⟩ := tagged ok hq
  exact ⟨ha,hb,hc,hd⟩

variable {K : Type} [Field K] [IsCharP K 0] {t u : K}

def Unique (K : Type) [Field K] : Prop :=
  ∀ {i j : Nat} {z : K}, i < labels.length → j < labels.length →
    hasTag (label i) z → hasTag (label j) z → i = j

theorem tag_sound (ok : idChecks = true)
    (ht : m.admissible t) (hq : (a,b,c,d,i) ∈ m.ids r) :
    i < labels.length ∧ hasTag (label i) (m.jval r t a b c d) := by
  obtain ⟨⟨ha,hb,hc,hd,hf,hi⟩,ck⟩ := tagged ok hq
  let A : m.Dir r := ⟨a,by omega⟩
  let B : m.Dir r := ⟨b,by omega⟩
  let C : m.Dir r := ⟨c,by omega⟩
  let D : m.Dir r := ⟨d,hd⟩
  have distinct : [A,B,C,D].Nodup := by
    simp [A,B,C,D]; omega
  have hne := Model.jden m r t ht A B C D distinct
  obtain ⟨hv,hx⟩ := Model.valid_arg ht.1 hf
  have nf := Model.factor_ne (K:=K) m
  refine ⟨hi, Jcheck_sound (L:=(m.factor (K:=K))^6) hv hx (by grind) ?_ ?_ hne ck⟩
  all_goals
    rw [eval_mul hv, Model.eval_br ht.1 hf, Model.eval_br ht.1 hf]
    try dsimp only [A,B,C,D]
    grind

theorem sound (ok : idChecks = true) (apart : Unique K) : IdSound K := by
  intro m n r s t u a b c d e f g h i j hm hn ha hb eq
  obtain ⟨hi,h1⟩ := tag_sound ok hm ha
  obtain ⟨hj,h2⟩ := tag_sound ok hn hb
  rw [eq] at h1
  exact apart hi hj h1 h2

theorem branch_of (ok : idChecks = true) (apart : Unique K) : Branch dd K false false := by
  intro P i j T H hc ord hl hr
  have cand := Signature.search_result H hc ord hl hr (valid ok) (sound ok apart)
  rw [Signature.result] at cand
  have h := DD.inputs hc hl hr
  obtain ⟨w,hw⟩ := DD.obtain_witness DD.rechecked cand
  rcases w with ⟨a,b,c,d,p⟩|ab
  · exact (h.none hw).elim
  · obtain ⟨row,mem,hA,hB,eq,u⟩ := h.some hw
    refine ⟨row,mem,hA,hB,?_,u⟩
    intro k
    rw [eq,H.sigma_at]

#print axioms branch_of
end Circles.Space.Retained.KDD

