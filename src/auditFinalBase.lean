-- SPDX-License-Identifier: MIT
import auditRetained
import auditScreen
import classifyRows
import exactIVT
import exactPositive
import exactProducts
import searchForcedCases

namespace Audit.Screen
open Lean.Grind Audit.Bridge

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

-- Negative-sign bit, matching Circles.Main.negBit in Circles.lean.
noncomputable def bit (x : K) : Bool := Circles.Orientation.test (x < 0)
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
private theorem neg (x : K) : bit x = true ↔ x < 0 := Circles.Orientation.test_iff _

private theorem pos (x : K) (h : 0 < x) : bit x = false := by
  have e := neg x
  grind

private theorem mult (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    bit (x*y) = xor (bit x) (bit y) := by
  by_cases hx' : 0 < x
  · rw [pos _ hx']
    by_cases hy' : 0 < y
    · rw [pos _ hy',pos _ (OrderedRing.mul_pos hx' hy')]; rfl
    · have h := OrderedRing.mul_pos hx' (show 0 < -y by grind)
      rw [(neg _).mpr (show y < 0 by grind),(neg _).mpr (show x*y < 0 by grind)]
      rfl
  · rw [(neg _).mpr (show x < 0 by grind)]
    by_cases hy' : 0 < y
    · have h := OrderedRing.mul_pos (show 0 < -x by grind) hy'
      rw [pos _ hy',(neg _).mpr (show x*y < 0 by grind)]
      rfl
    · have h := OrderedRing.mul_pos (show 0 < -x by grind) (show 0 < -y by grind)
      rw [(neg _).mpr (show y < 0 by grind),pos _ (show 0 < x*y by grind)]
      rfl

noncomputable def orderedSign : Sign K :=
  ⟨bit,by
    intro x y hx he
    have h₁ := neg x
    have h₂ := neg y
    grind,mult⟩

def conclusion (K : Type) [Field K] (n : Nat) (allKeys retained : List Nat) : Prop :=
  ∀ k ∈ allKeys, ∀ p : I → V K, Forced.Full p (Classify.Keys.row n k) → k ∈ retained

theorem finish18 (R : List Nat) (h : Eliminate 18 Classify.Keys.keys18 R)
    (cov : R.all (fun k => (retained18 ++ Positive.keys ++ Products.keys18 ++ Forced.keys).contains k) = true)
    (K : Type) [Field K] [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] :
    conclusion K 18 Classify.Keys.keys18 retained18 := by
  intro k hk p hp
  have h₀ := h k hk K orderedSign p hp.1
  have hh := List.contains_iff_mem.mp (List.all_eq_true.mp cov k h₀)
  simp only [List.mem_append] at hh
  rcases hh with ((ht|ht)|ht)|ht
  · exact ht
  · exact False.elim (Positive.banned k ht K p hp.1)
  · exact False.elim (Products.banned18 k ht K p hp.1)
  · exact False.elim (Forced.rejected Circles.Ellipse.aniso k ht p hp)

theorem finish19 (R : List Nat) (h : Eliminate 19 Classify.Keys.keys19 R)
    (cov : R.all (fun k => (retained19 ++ Products.keys19).contains k) = true)
    (K : Type) [Field K] [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] :
    conclusion K 19 Classify.Keys.keys19 retained19 := by
  intro k hk p hp
  have h₀ := h k hk K orderedSign p hp.1
  have hh := List.contains_iff_mem.mp (List.all_eq_true.mp cov k h₀)
  rcases List.mem_append.mp hh with ht|ht
  · exact ht
  · exact False.elim (Products.banned19 k ht K p hp.1)

#print axioms finish18
#print axioms finish19
end Audit.Screen
