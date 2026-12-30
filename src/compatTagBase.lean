/- SPDX-License-Identifier: MIT -/
import compatRawTags
namespace Circles.P5.KTag
open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-- At t = A z this evaluates to A^5 times q(B z). -/
def translated (A B : Int) (q : Z) : Z :=
  (A^5*q.1,A^4*B*q.2.1,A^3*B^2*q.2.2.1,
   A^2*B^3*q.2.2.2.1,A*B^4*q.2.2.2.2)

def delta (a b : Tag) : Z :=
  sub (scale (b.2^5) a.1) (translated a.2 b.2 b.1)

def clear (a b : Tag) := nonzero a.1 (delta a b)
def part (i j n : Nat) :=
  ((List.range i).drop j |>.take n).all fun k => clear (label i) (label k)
def across (i : Nat) :=
  (List.range i).all fun k => clear (label i) (label k)
def portion (a n : Nat) := ((indices.drop a).take n).all across

theorem cat {i j k l : Nat} (h : part i j k = true) (h' : part i (j+k) l = true) :
    part i j (k+l) = true := by
  unfold part at *
  rw [List.take_add,List.drop_drop,List.all_append,h,h']
  rfl

theorem row {i : Nat} (h : part i 0 i = true) : across i = true := by
  unfold part at h
  rw [List.drop_zero,List.take_of_length_le (by simp)] at h
  exact h

theorem single {i : Nat} (h : across i = true) : portion i 1 = true := by
  unfold portion
  rw [List.all_eq_true]
  intro j hj
  have hm : j = i := by
    unfold indices at hj
    have he := List.mem_iff_getElem.mp hj
    obtain ⟨k,hk,rfl⟩ := he
    have z : k = 0 := by simp at hk; omega
    simp [List.getElem_take,List.getElem_drop,List.getElem_range,z]
  exact hm ▸ h

theorem join {i k l : Nat} (h : portion i k = true) (h' : portion (i+k) l = true) :
    portion i (k+l) = true := by
  unfold portion at *
  rw [List.take_add,List.drop_drop,List.all_append,h,h']
  rfl

variable {K : Type} [Field K] [IsCharP K 0] {z : K}

omit [IsCharP K 0] in
theorem evaluation (A B : Int) (q : Z) (z : K) :
    eval ((Int.cast A : K)*z) (translated A B q) =
      (Int.cast A : K)^5 * eval ((Int.cast B : K)*z) q := by
  simp only [eval,translated]
  grind

theorem impossible {a b : Tag} (h : clear a b = true)
    (ha : hasTag a z) (hb : hasTag b z) : False := by
  apply nonzero_sound ha.1 ha.2 h
  rw [delta,eval_sub,eval_scale,evaluation,← ha.1,← hb.1]
  grind

theorem different (h : indices.all across = true) {i j : Nat} (hi : i < labels.length)
    (hj : j < i) (ha : hasTag (label i) z) (hb : hasTag (label j) z) : False := by
  have hi' := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  exact impossible (List.all_eq_true.mp hi' j (List.mem_range.mpr hj)) ha hb

theorem unique (h : indices.all across = true) {i j : Nat}
    (hi : i < labels.length) (hj : j < labels.length)
    (ha : hasTag (label i) z) (hb : hasTag (label j) z) : i = j := by
  rcases Nat.lt_trichotomy i j with hlt|eq|hgt
  · exact (different h hj hlt hb ha).elim
  · exact eq
  · exact (different h hi hgt ha hb).elim

#print axioms unique
end Circles.P5.KTag
