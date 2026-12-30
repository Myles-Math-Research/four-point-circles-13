/- SPDX-License-Identifier: MIT -/
import compatOps
import globalEuclid

namespace Circles.P5
open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

/-- A tag requires the scaled value to be a nonzero root of a monic quintic.
    Multiplication by a power of the variable pads lower degrees. -/
abbrev Tag := Z × Int

def hasTag {K : Type} [Field K] (C : Tag) (z : K) : Prop :=
  Valid C.1 (Int.cast C.2 * z) ∧ Int.cast C.2 * z ≠ 0

/-- Clear the denominators of a monic quintic evaluated at u/v. -/
def testRoot (m c u v : Z) : Z :=
  let p := mul m
  let a := sub u (scale c.2.2.2.2 v)
  let v₂ := p v v
  let b := sub (p u a) (scale c.2.2.2.1 v₂)
  let v₃ := p v₂ v
  let d := sub (p u b) (scale c.2.2.1 v₃)
  let v₄ := p v₃ v
  let e := sub (p u d) (scale c.2.1 v₄)
  sub (p u e) (scale c.1 (p v₄ v))

variable {K : Type} [Field K] {m : Z} {t z : K}

theorem testRoot_eval (ht : Valid m t) (c u v : Z) (hz : eval t u = z * eval t v) :
    eval t (testRoot m c u v) = (z^5 - eval z c) * (eval t v)^5 := by
  simp only [testRoot,eval_sub,eval_mul ht,eval_scale,hz]
  generalize eval t v = y
  simp only [eval]
  grind

def separate (a b : Tag) : Bool :=
  nonzero a.1 (testRoot a.1 b.1 (scale b.2 x) (scale a.2 one))

variable [IsCharP K 0]

theorem separate_sound {a b : Tag} (h : separate a b = true)
    (ha : hasTag a z) (hb : hasTag b z) : False := by
  have e : eval (Int.cast a.2 * z) (scale b.2 x) =
      (Int.cast b.2 * z) * eval (Int.cast a.2 * z) (scale a.2 one) := by
    rw [eval_scale,eval_scale,eval_x,eval_one]
    grind
  apply nonzero_sound ha.1 ha.2 h
  rw [testRoot_eval ha.1 _ _ _ e,hb.1]
  grind

def checkTag (m u v : Z) (a : Tag) :=
  let y := scale a.2 u
  nonzero m y && vanish m (testRoot m a.1 y v)

theorem checkTag_sound {a : Tag} {u v : Z}
    (ht : Valid m t) (hne : t ≠ 0) (hv : eval t v ≠ 0)
    (hz : eval t u = z * eval t v) (h : checkTag m u v a = true) :
    hasTag a z := by
  obtain ⟨hne',h0⟩ := Bool.and_eq_true_iff.mp h
  have e : eval t (scale a.2 u) = Int.cast a.2 * z * eval t v := by
    rw [eval_scale,hz]; grind
  have e' := vanish_sound ht hne h0
  rw [testRoot_eval ht _ _ _ e] at e'
  have hn := nonzero_sound ht hne hne'
  rw [e] at hn
  unfold hasTag Valid
  grind

#print axioms separate_sound
#print axioms checkTag_sound
end Circles.P5

