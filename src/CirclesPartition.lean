/- SPDX-License-Identifier: MIT -/
import CirclesPivots

/- Check the entire rooted partition, including the nonrepresentative
   labels on every shared direction. -/
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Model.link (m : Model) (r a x : V) :=
  r ≠ x ∧ (a = x ∨ (distinct3 r a x ∧
    (_root_.Orchard.Appears m.table r a x ∨ r ∈ m.extra ∧ a ∈ m.extra ∧ x ∈ m.extra)))

local instance decLink (m : Model) (r a x : V) : Decidable (m.link r a x) := by
  unfold Model.link distinct3 _root_.Orchard.Appears
  infer_instance
local instance decDiff (m : Model) (r a b : V) : Decidable (m.different r a b) := by
  unfold Model.different distinct3 _root_.Orchard.Appears
  infer_instance

def Model.enum (m : Model) (r : V) :=
  (m.blocks r).flatten.Nodup ∧
  (∀ x : V, r ≠ x → x ∈ (m.blocks r).flatten) ∧
  (∀ B ∈ m.blocks r, B ≠ [] ∧ ∀ x ∈ B,
    m.link r (B.headD 0) x ∧
    (m.different r x (m.pivot r 0) ∨ m.different r x (m.pivot r 1)))

local instance decEnum (m : Model) (r : V) : Decidable (m.enum r) := by
  unfold Model.enum
  infer_instance

private theorem enum_c18_1673 : ∀ r, Model.c18_1673.enum r := by decide +kernel
private theorem enum_c18_2498 : ∀ r, Model.c18_2498.enum r := by decide +kernel
private theorem enum_c18_2527 : ∀ r, Model.c18_2527.enum r := by decide +kernel
private theorem enum_c18_2528 : ∀ r, Model.c18_2528.enum r := by decide +kernel
private theorem enum_c18_2587 : ∀ r, Model.c18_2587.enum r := by decide +kernel
private theorem enum_c18_2588 : ∀ r, Model.c18_2588.enum r := by decide +kernel
private theorem enum_c18_4701 : ∀ r, Model.c18_4701.enum r := by decide +kernel
private theorem enum_c18_5241 : ∀ r, Model.c18_5241.enum r := by decide +kernel
private theorem enum_c18_5243 : ∀ r, Model.c18_5243.enum r := by decide +kernel
private theorem enum_c18_5253 : ∀ r, Model.c18_5253.enum r := by decide +kernel
private theorem enum_c18_6056 : ∀ r, Model.c18_6056.enum r := by decide +kernel
private theorem enum_c18_8302 : ∀ r, Model.c18_8302.enum r := by decide +kernel
private theorem enum_c18_9099 : ∀ r, Model.c18_9099.enum r := by decide +kernel
private theorem enum_c18_9772 : ∀ r, Model.c18_9772.enum r := by decide +kernel
private theorem enum_c19_238 : ∀ r, Model.c19_238.enum r := by decide +kernel
private theorem enum_c19_488 : ∀ r, Model.c19_488.enum r := by decide +kernel
private theorem enum_c19_491 : ∀ r, Model.c19_491.enum r := by decide +kernel

theorem Model.enumerated (m : Model) : ∀ r, m.enum r := by
  cases m
  · exact enum_c18_1673
  · exact enum_c18_2498
  · exact enum_c18_2527
  · exact enum_c18_2528
  · exact enum_c18_2587
  · exact enum_c18_2588
  · exact enum_c18_4701
  · exact enum_c18_5241
  · exact enum_c18_5243
  · exact enum_c18_5253
  · exact enum_c18_6056
  · exact enum_c18_8302
  · exact enum_c18_9099
  · exact enum_c18_9772
  · exact enum_c19_238
  · exact enum_c19_488
  · exact enum_c19_491

#print axioms Model.enumerated
end Circles.Space.Retained
