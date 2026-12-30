/- SPDX-License-Identifier: MIT -/
import CirclesMapChecks

namespace Circles.Space.Retained.Sync
open Lean.Grind Classify.Twelve

private theorem length_ok {e : MatchRow} {xs : List (List V)} {cs : List Nat}
    {ys : List (List V)} (h : verify e xs cs ys = true) : xs.length = cs.length := by
  induction xs generalizing cs ys with
  | nil => cases cs <;> cases ys <;> simp [verify] at *
  | cons x xs ih =>
    cases cs with
    | nil => cases ys <;> simp [verify] at h
    | cons c cs =>
      cases c with
      | zero =>
        cases ys with
        | nil => simp [verify] at h
        | cons y ys =>
          rw [verify,Bool.and_eq_true] at h
          exact congrArg Nat.succ (ih h.2)
      | succ n =>
        rw [verify,Bool.and_eq_true] at h
        exact congrArg Nat.succ (ih h.2)

private theorem lengths_eq {gs : List Group} (hc : gs.all Group.check = true) :
    (gs.flatMap (fun g => all g.row)).length = (gs.map (fun g => g.codes.length)).sum := by
  rw [List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  exact length_ok (List.all_eq_true.mp hc g hg)

theorem enumeration_size : (groups.flatMap (fun g => all g.row)).length = 10468 :=
  (lengths_eq all_ok).trans full_size

theorem removed_size :
    (groups.flatMap (fun g => all g.row)).length - retained.length = 8083 := by
  rw [enumeration_size,retained_size]

variable {K : Type} [Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}
    {H : T.Pairing} {e : MatchRow}

theorem evidence (q : NormalizedPair P i j) (he : e ∈ allMatches) (hv : e.Valid H) :
    ∃ n, n < 356 ∧ e = TwoCenters.atPair n ∧
      (n,e,(List.finRange 12).map T.sync) ∈ retained := by
  obtain ⟨n,h⟩ := inclusion q he hv
  exact ⟨n,(retained_eq h).1,(retained_eq h).2,h⟩

def Remaining (K : Type) [Field K] (n : Nat) : Prop :=
  ∀ {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} {H : T.Pairing}
    {e : MatchRow} {index : Nat}, NormalizedPair P i j → e.Valid H →
    (index,e,(List.finRange 12).map T.sync) ∈ retained → planes P ≤ n

theorem finish {n : Nat} (h : Remaining K n) : Finished K n := by
  rintro Q x y q t F _ _ ⟨z,hz,hv⟩
  obtain ⟨u,hu⟩ := inclusion q hz hv
  exact h q hv hu

#print axioms enumeration_size
#print axioms removed_size
#print axioms evidence
#print axioms finish
end Circles.Space.Retained.Sync
