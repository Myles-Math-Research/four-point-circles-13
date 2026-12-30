/- SPDX-License-Identifier: MIT -/
import classify
import orchard20

namespace Orchard
open Circles Circles.Coord Circles.Inversion

/-- Unordered membership, without an assumed ordering of the new labels. -/
def Appears (xs : List Triple) (a b c : V) : Prop :=
  (a,b,c) ∈ xs ∨ (b,a,c) ∈ xs ∨ (a,c,b) ∈ xs ∨
  (c,a,b) ∈ xs ∨ (b,c,a) ∈ xs ∨ (c,b,a) ∈ xs

def reps20 := [t1,t2,t3,t4,t5]

/-- The finite, purely combinatorial coverage statement. -/
def Covers20 : Prop :=
  ∀ xs : List Triple, Classify.Twelve.Packing xs → xs.length = 20 →
    ∃ T ∈ reps20, ∃ f : V → V, Function.Injective f ∧
      ∀ a b c, (a,b,c) ∈ T → Appears xs (f a) (f b) (f c)

variable {K : Type} [Coord K]

/-- Two distinct points suffice to choose the direction of a line. -/
theorem change_base {a b c x : Point K} (hne : c ≠ a)
    (hc : det a b c = 0) (hx : det a c x = 0) : det a b x = 0 := by
  have rev : det a c b = 0 := by
    have r := det_rev2 a b c
    rw [hc, zero_add] at r
    exact r
  have fac := cross_factor (diff c a) (diff b a) rev (diff x a)
  unfold det at hx ⊢
  rw [hx, mul_zero, mul_zero] at fac
  by_cases h : cross (diff b a) (diff x a) = 0
  · exact h
  have hx1 := cancel_right h (fac.1.trans (zero_mul _).symm)
  have hx2 := cancel_right h (fac.2.trans (zero_mul _).symm)
  exact (hne (Prod.ext ((sub_eq_zero_iff _ _).mp hx1) ((sub_eq_zero_iff _ _).mp hx2))).elim

def Listed (p : V → Point K) (a b c : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  ∀ i, det (p a) (p b) (p i) = 0 ↔ i = a ∨ i = b ∨ i = c

theorem Listed.rev {p : V → Point K} {a b c : V} (h : Listed p a b c) :
    Listed p b a c := by
  refine ⟨h.1.symm, h.2.2.1, h.2.1, ?_⟩
  intro i
  have r := det_rev (p a) (p b) (p i)
  have e : det (p b) (p a) (p i) = 0 ↔ det (p a) (p b) (p i) = 0 := by
    constructor
    · intro t; rw [t, add_zero] at r; exact r
    · intro t; rw [t, zero_add] at r; exact r
  rw [e,h.2.2.2]
  grind

theorem Listed.turn {p : V → Point K} {a b c : V}
    (h : Listed p a b c) (hd : Distinct p) : Listed p a c b := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, ?_⟩
  have hc := (h.2.2.2 c).mpr (Or.inr (Or.inr rfl))
  have hb := det_rev2 (p a) (p b) (p c)
  rw [hc, zero_add] at hb
  have nb : p b ≠ p a := fun e => h.1 (hd _ _ e).symm
  have nc : p c ≠ p a := fun e => h.2.1 (hd _ _ e).symm
  intro i
  have e : det (p a) (p c) (p i) = 0 ↔ det (p a) (p b) (p i) = 0 :=
    ⟨change_base nc hc, change_base nb hb⟩
  rw [e,h.2.2.2]
  grind

theorem from_membership {xs : List Triple} {p : V → Point K} {a b c : V}
    (pack : Classify.Twelve.Packing xs) (r : Realizes p xs)
    (h : (a,b,c) ∈ xs) : Listed p a b c := by
  obtain ⟨ha,hb⟩ := (Classify.Twelve.mem_blocks _ _ _).mp (pack.1 h)
  exact ⟨Fin.ne_of_lt ha, Fin.ne_of_lt (Fin.lt_trans ha hb), Fin.ne_of_lt hb,
    r _ _ _ (Or.inl h)⟩

theorem from_appears {xs : List Triple} {p : V → Point K} {a b c : V}
    (pack : Classify.Twelve.Packing xs) (hd : Distinct p) (r : Realizes p xs)
    (h : Appears xs a b c) : Listed p a b c := by
  rcases h with h|h|h|h|h|h
  · exact from_membership pack r h
  · exact (from_membership pack r h).rev
  · exact (from_membership pack r h).turn hd
  · exact (from_membership pack r h).rev.turn hd
  · exact ((from_membership pack r h).turn hd).rev
  · exact ((from_membership pack r h).rev.turn hd).rev

theorem pullback {xs T : List Triple} {p : V → Point K} {f : V → V}
    (pack : Classify.Twelve.Packing xs) (hd : Distinct p) (r : Realizes p xs)
    (hf : Function.Injective f)
    (hm : ∀ a b c, (a,b,c) ∈ T → Appears xs (f a) (f b) (f c)) :
    Realizes (p ∘ f) T := by
  intro a b c h i
  have l : Listed p (f a) (f b) (f c) := by
    rcases h with h|h
    · exact from_appears pack hd r (hm _ _ _ h)
    · exact (from_appears pack hd r (hm _ _ _ h)).rev
  simp only [Function.comp_apply,l.2.2.2,hf.eq_iff]

theorem forbidden_reps (T : List Triple) (h : T ∈ reps20) : Claim T := by
  simp only [reps20,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact forbid1
  · exact forbid2
  · exact forbid3
  · exact forbid4
  · exact forbid5

theorem classified (h : Covers20) :
    ∀ xs : List Triple, Classify.Twelve.Packing xs → xs.length = 20 → Claim xs := by
  intro xs pack n K _ s p hd r
  obtain ⟨T,hT,f,hf,hm⟩ := h xs pack n
  exact forbidden_reps T hT K s (p ∘ f)
    (fun i j e => hf (hd _ _ e)) (pullback pack hd r hf hm)

#print axioms classified
end Orchard

