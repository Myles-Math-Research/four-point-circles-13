/- SPDX-License-Identifier: MIT -/
import compatRawDD
namespace Circles.Space.Retained.DD
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def portion (a k : Nat) : Bool :=
  allChecked ((candidates.drop a).take k) ((instructions.drop a).take k)

theorem chain {A B : List Case} {C D : List Witness}
    (h : allChecked A C = true) (h' : allChecked B D = true) :
    allChecked (A++B) (C++D) = true := by
  induction A generalizing C with
  | nil =>
    cases C with
    | nil => exact h'
    | cons x xs => contradiction
  | cons x xs ih =>
    cases C with
    | nil => contradiction
    | cons y ys =>
      rw [allChecked,Bool.and_eq_true] at h
      rw [List.cons_append,List.cons_append,allChecked,Bool.and_eq_true]
      exact ⟨h.1,ih h.2⟩

theorem join {a k n : Nat} (h : portion a k = true) (h' : portion (a+k) n = true) :
    portion a (k+n) = true := by
  unfold portion at *
  rw [List.take_add,List.take_add,List.drop_drop,List.drop_drop]
  exact chain h h'

end Circles.Space.Retained.DD

