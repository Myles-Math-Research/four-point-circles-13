-- SPDX-License-Identifier: MIT
import classifyRows
import classify

namespace Classify.Keys
open Classify.Twelve

theorem row_length (m k : Nat) : (row m k).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ n ih =>
    change (triple k :: row n (k >>> 12)).length = _
    rw [List.length_cons,ih]

def valid (xs : List Triple) : Bool :=
  (xs.all fun (i,j,k) => decide (i<j ∧ j<k)) && decide (used xs).Nodup

theorem valid_sound {xs : List Triple} (h : valid xs = true) : Packing xs := by
  obtain ⟨hm,hn⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_, of_decide_eq_true hn⟩
  rintro ⟨i,j,k⟩ ht
  exact (mem_blocks _ _ _).mpr (of_decide_eq_true (List.all_eq_true.mp hm (i,j,k) ht))

theorem all_sound {m : Nat} {keys : List Nat} (h : keys.all (fun k => valid (row m k)) = true) :
    ∀ k ∈ keys, Packing (row m k) :=
  fun k hk => valid_sound (List.all_eq_true.mp h k hk)

set_option Elab.async false
theorem valid18 : ∀ k ∈ keys18, Packing (row 18 k) := all_sound (by native_decide)
theorem valid19 : ∀ k ∈ keys19, Packing (row 19 k) := all_sound (by native_decide)

#print axioms valid18
#print axioms valid19
end Classify.Keys
