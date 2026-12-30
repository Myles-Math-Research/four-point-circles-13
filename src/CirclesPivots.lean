/- SPDX-License-Identifier: MIT -/
import searchRealized
import compatFrame

/- The 17 retained labelled configurations, rooted in all 12 ways. -/
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Model.different (m : Model) (r a b : V) :=
  distinct3 r a b ∧ ¬(_root_.Orchard.Appears m.table r a b ∨
                       (r ∈ m.extra ∧ a ∈ m.extra ∧ b ∈ m.extra))

local instance decDifferent (m : Model) (r a b : V) : Decidable (m.different r a b) := by
  unfold Model.different distinct3 _root_.Orchard.Appears
  infer_instance

def Model.test (m : Model) (r : V) :=
  4 ≤ (m.blocks r).length ∧
    ((m.blocks r).map (fun B => B.headD 0)).Pairwise (m.different r)

local instance decTest (m : Model) (r : V) : Decidable (m.test r) := by
  unfold Model.test
  infer_instance

private theorem test_c18_1673 : ∀ r, Model.c18_1673.test r := by decide +kernel
private theorem test_c18_2498 : ∀ r, Model.c18_2498.test r := by decide +kernel
private theorem test_c18_2527 : ∀ r, Model.c18_2527.test r := by decide +kernel
private theorem test_c18_2528 : ∀ r, Model.c18_2528.test r := by decide +kernel
private theorem test_c18_2587 : ∀ r, Model.c18_2587.test r := by decide +kernel
private theorem test_c18_2588 : ∀ r, Model.c18_2588.test r := by decide +kernel
private theorem test_c18_4701 : ∀ r, Model.c18_4701.test r := by decide +kernel
private theorem test_c18_5241 : ∀ r, Model.c18_5241.test r := by decide +kernel
private theorem test_c18_5243 : ∀ r, Model.c18_5243.test r := by decide +kernel
private theorem test_c18_5253 : ∀ r, Model.c18_5253.test r := by decide +kernel
private theorem test_c18_6056 : ∀ r, Model.c18_6056.test r := by decide +kernel
private theorem test_c18_8302 : ∀ r, Model.c18_8302.test r := by decide +kernel
private theorem test_c18_9099 : ∀ r, Model.c18_9099.test r := by decide +kernel
private theorem test_c18_9772 : ∀ r, Model.c18_9772.test r := by decide +kernel
private theorem test_c19_238 : ∀ r, Model.c19_238.test r := by decide +kernel
private theorem test_c19_488 : ∀ r, Model.c19_488.test r := by decide +kernel
private theorem test_c19_491 : ∀ r, Model.c19_491.test r := by decide +kernel

theorem Model.tested (m : Model) : ∀ r, m.test r := by
  cases m
  · exact test_c18_1673
  · exact test_c18_2498
  · exact test_c18_2527
  · exact test_c18_2528
  · exact test_c18_2587
  · exact test_c18_2588
  · exact test_c18_4701
  · exact test_c18_5241
  · exact test_c18_5243
  · exact test_c18_5253
  · exact test_c18_6056
  · exact test_c18_8302
  · exact test_c18_9099
  · exact test_c18_9772
  · exact test_c19_238
  · exact test_c19_488
  · exact test_c19_491

theorem Model.four (m : Model) (r : V) : 4 ≤ (m.blocks r).length := (m.tested r).1

theorem Model.ordered {m : Model} {r : V} {a b : Nat}
    (ha : a < (m.blocks r).length) (hb : b < (m.blocks r).length) (hab : a < b) :
    m.different r (m.pivot r a) (m.pivot r b) := by
  have hp := List.pairwise_map.mp (m.tested r).2
  have h := List.pairwise_iff_getElem.mp hp a b ha hb hab
  unfold Model.pivot
  rw [List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
  exact h

variable {K : Type} [Field K] {m : Model} {S : V → Space.Triple K}

theorem Model.pivot_ne (h : m.fits S) (r : V) (a b : Nat)
    (ha : a < (m.blocks r).length) (hb : b < (m.blocks r).length) (hab : a ≠ b) :
    d3 (S r) (S (m.pivot r a)) (S (m.pivot r b)) ≠ 0 := by
  have aux {u v : V} (e : m.different r u v) :
      d3 (S r) (S u) (S v) ≠ 0 := fun eq => e.2 ((h _ _ _ e.1).mp eq)
  rcases Nat.lt_or_gt_of_ne hab with t|t
  · exact aux (Model.ordered ha hb t)
  · have hh := aux (Model.ordered hb ha t)
    simp only [d3,d2] at hh ⊢
    grind

theorem Model.frame_ne (h : m.fits S) (r : V) :
    d3 (S r) (S (m.pivot r 3)) (S (m.pivot r 1)) ≠ 0 ∧
    d3 (S r) (S (m.pivot r 2)) (S (m.pivot r 0)) ≠ 0 := by
  have := m.four r
  exact ⟨Model.pivot_ne h r 3 1 (by omega) (by omega) (by decide),
    Model.pivot_ne h r 2 0 (by omega) (by omega) (by decide)⟩

#print axioms Model.tested
#print axioms Model.pivot_ne
#print axioms Model.frame_ne
end Circles.Space.Retained
