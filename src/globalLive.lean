/- SPDX-License-Identifier: MIT
The residual orders use the original homogeneous and inverse tests.
-/
import globalSymBridge
namespace Circles.Space.Retained.FD.Sym
open Lean.Grind

abbrev Bundle := Mark × Nat × List (List Nat)

def markOf (k : Nat) : Mark :=
  ((rows[k]?).map Prod.fst).getD (.c18_4701,0)

def rulesOf (k : Nat) : List Rule :=
  ((profiles[k]?).map Prod.snd).getD []

def accepted (B : Mark) (k : Nat) (s : List Nat) :=
  let M := matrix B
  let c := B.1.modulus
  blocked M c s (rulesOf k) || fd.any (approve (markOf k) B s (pair M c s 3))

def bundleOK (d : Bundle) : Bool := d.2.2.all (accepted d.1 d.2.1)

def ValidBundles (d : List Bundle) := ∀ e ∈ d, bundleOK e = true

theorem same_marks : profiles.map Prod.fst = rows.map Prod.fst :=
  profiles_exact.trans first_marks.symm

theorem rule_mem (k : Nat) (hk : k < rows.length) : (markOf k, rulesOf k) ∈ profiles := by
  have h := congrArg (fun l => l[k]?) same_marks
  simp only [List.getElem?_map,List.getElem?_eq_getElem hk] at h
  have hp : k < profiles.length := by
    have h₁ := congrArg List.length same_marks
    simp only [List.length_map] at h₁
    exact h₁.symm ▸ hk
  rw [List.getElem?_eq_getElem hp] at h
  have eq := Option.some.inj h
  simp only [markOf,rulesOf,List.getElem?_eq_getElem hk,List.getElem?_eq_getElem hp,
    Option.map_some,Option.getD_some,← eq]
  exact List.getElem_mem hp

variable {K : Type} [Field K] [IsCharP K 0] {P : Idx → Vec K} {i j : Idx}
    {T : Twins P i j} {H : T.Pairing}

theorem accepted_sound (hc : Reduction.Compatible H)
    (hf : T.left.m.free = true) (hd : T.right.m.free = false) {k : Nat}
    (hk : k < rows.length) (he : markOf k = left T)
    (h : accepted (right T) k H.sigma = true) :
    ∃ e ∈ fd, e.Valid H := by
  have hm := rule_mem k hk
  unfold accepted at h
  rw [he] at h hm
  have hn := blocked_false hc hd (rs:=rulesOf k) (rules _ hm)
  have ok := (Bool.or_eq_true_iff.mp h).resolve_left (by rw [hn]; decide)
  obtain ⟨e,he,ht⟩ := List.any_eq_true.mp ok
  exact ⟨e,he,approved hc hf hd ht⟩

#print axioms accepted_sound
end Circles.Space.Retained.FD.Sym

