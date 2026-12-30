/- SPDX-License-Identifier: MIT -/
import CirclesJ
import searchJFilter

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

def IdBounds : Prop :=
  ∀ {m : Model} {r : V} {a b c d i : Nat},
    (a,b,c,d,i) ∈ m.ids r → a < b ∧ b < c ∧ c < d ∧ d < (m.blocks r).length

def IdSound (K : Type) [Field K] : Prop :=
  ∀ {m n : Model} {r s : V} {t u : K} {a b c d e f g h i j : Nat},
    m.admissible t → n.admissible u →
    (a,b,c,d,i) ∈ m.ids r → (e,f,g,h,j) ∈ n.ids s →
    m.jval r t a b c d = n.jval s u e f g h → i = j

variable {K : Type} [Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}

theorem Twins.Pairing.agree_of_ids (H : T.Pairing) (hc : Reduction.Compatible H)
    (hb : IdBounds) (hs : IdSound K) :
    JAgree (T.left.m,T.left.root) (T.right.m,T.right.root) H.sigma := by
  rintro ⟨a,b,c,d,q⟩ hq ⟨e,f,g,h,p⟩ hp perm
  change (a,b,c,d,q) ∈ T.left.m.ids T.left.root at hq
  change (e,f,g,h,p) ∈ T.right.m.ids T.right.root at hp
  obtain ⟨ha,hb',hc',hd⟩ := hb hq
  let A : T.left.Slot := ⟨a,by omega⟩
  let B : T.left.Slot := ⟨b,by omega⟩
  let C : T.left.Slot := ⟨c,by omega⟩
  let D : T.left.Slot := ⟨d,hd⟩
  change List.Perm [H.sigma[A.val]?.getD 0,H.sigma[B.val]?.getD 0,
    H.sigma[C.val]?.getD 0,H.sigma[D.val]?.getD 0] [e,f,g,h] at perm
  rw [H.sigma_at,H.sigma_at,H.sigma_at,H.sigma_at] at perm
  have eq := T.left.m.jval_pair T.left.root T.left.param T.right.m T.right.root
    T.right.param H.perm hc.projective A B C D
  exact hs T.left.allowed T.right.allowed hq hp
    (eq.trans (T.right.m.jval_perm T.right.root T.right.param perm))

#print axioms Twins.Pairing.agree_of_ids
end Circles.Space.Retained
