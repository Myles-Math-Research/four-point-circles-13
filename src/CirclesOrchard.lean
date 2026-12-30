import CirclesUpper

namespace Circles
open Coord Inversion
variable {K : Type} [Coord K]

namespace Inversion

theorem cross_mul {a b c d s t : K}
    (h : a * s + b * t = 1) (g : c * s + d * t = 1) :
    (a * d - c * b) * t = a - c := by
  have h₁ : a * c * s + a * d * t = a := by
    rw [mul_assoc, mul_assoc a d, ← mul_add, g, mul_one]
  have h₂ : a * c * s + c * b * t = c := by
    rw [mul_comm a c, mul_assoc, mul_assoc c b, ← mul_add, h, mul_one]
  apply add_cancel_right (c := c)
  rw [sub_add_cancel, sub_mul]
  calc
    _ = (a * d * t - c * b * t) + (a * c * s + c * b * t) :=
      congrArg (fun x => (a * d * t - c * b * t) + x) h₂.symm
    _ = a := by
      rw [add_comm (a * c * s), ← add_assoc, sub_add_cancel, add_comm]
      exact h₁

theorem unique_coords {a b c d s t r w : K} (hne : a ≠ c)
    (hs : a * s + b * t = 1) (ht : c * s + d * t = 1)
    (hr : a * r + b * w = 1) (hw : c * r + d * w = 1) : s = r ∧ t = w := by
  have h₁ := cross_mul hs ht
  have h₂ := cross_mul hr hw
  have hd : a * d - c * b ≠ 0 := by
    intro e
    rw [e, zero_mul] at h₁
    exact hne ((sub_eq_zero_iff _ _).mp h₁.symm)
  have he := cancel_left hd (h₁.trans h₂.symm)
  subst w
  refine ⟨?_,rfl⟩
  by_cases ha : a = 0
  · have hc : c ≠ 0 := fun e => hne (ha.trans e.symm)
    exact cancel_left hc (add_cancel_right (ht.trans hw.symm))
  · exact cancel_left ha (add_cancel_right (hs.trans hr.symm))

/-- Different normalized lines cannot have two distinct common points.
    The formula includes vertical lines. -/
theorem line_unique {p q u v : Point K} (hne : p ≠ q)
    (hp : dot p u = 1) (hq : dot q u = 1) (hr : dot p v = 1) (hs : dot q v = 1) :
    u = v := by
  unfold dot at *
  by_cases h : p.1 = q.1
  · have h' : p.2 ≠ q.2 := fun e => hne (Prod.ext h e)
    rw [add_comm] at hp hq hr hs
    have e := unique_coords h' hp hq hr hs
    exact Prod.ext e.2 e.1
  · have e := unique_coords h hp hq hr hs
    exact Prod.ext e.1 e.2

end Inversion

variable {n m : Nat}

/-- Combinatorial line arrangement on a selected point set.
    Only the selected lines are constrained. -/
structure TripleSystem (p : Fin n → Prop) (s : Fin m → Prop)
    (r : Fin n → Fin m → Prop) : Prop where
  size : count p = 12
  three : ∀ j, s j → count (fun i => p i ∧ r i j) = 3
  linear : ∀ i k j l, p i → p k → i ≠ k → s j → s l →
    r i j → r k j → r i l → r k l → j = l

theorem TripleSystem.of_lines {x : Fin n → Point K} {N : Fin m → Point K}
    {p : Fin n → Prop} {s : Fin m → Prop}
    (h : count p = 12) (hx : UniqueOn x p) (hn : UniqueOn N s)
    (ht : ∀ j, s j → count (fun i => p i ∧ dot (x i) (N j) = 1) = 3) :
    TripleSystem p s (fun i j => dot (x i) (N j) = 1) := by
  refine ⟨h,ht,?_⟩
  intro i k j l hi hk he hj hl hij hkj hil hkl
  exact hn j l hj hl (line_unique (fun e => he (hx i k hi hk e)) hij hkj hil hkl)

namespace TripleSystem
variable {p : Fin n → Prop} {s : Fin m → Prop} {r : Fin n → Fin m → Prop}

noncomputable def valency (s : Fin m → Prop) (r : Fin n → Fin m → Prop) (i : Fin n) : Nat :=
  count (fun j => s j ∧ r i j)

theorem incident_le_five (h : TripleSystem p s r) (a : Fin n) (ha : p a) :
    valency s r a ≤ 5 := by
  let T (i : Fin n) (j : Fin m) := i ≠ a ∧ p i ∧ (s j ∧ r a j) ∧ r i j
  have upper : sum (fun i => count (fun j => T i j)) ≤
      1 * count (fun i => i ≠ a ∧ p i) := by
    apply sum_le_on
    · intro i hi
      apply count_at_most_one
      intro j l hj hl
      exact h.linear a i j l ha hi.2 (Ne.symm hi.1) hj.2.2.1.1 hl.2.2.1.1
        hj.2.2.1.2 hj.2.2.2 hl.2.2.1.2 hl.2.2.2
    · intro i hi
      exact count_empty _ (fun j hj => hi ⟨hj.1,hj.2.1⟩)
  have lower : sum (fun j => count (fun i => T i j)) =
      2 * count (fun j => s j ∧ r a j) := by
    apply sum_on
    · intro j hj
      have he : count (fun i => T i j) = count (fun i => i ≠ a ∧ (p i ∧ r i j)) :=
        count_eq (fun _ => ⟨fun u => ⟨u.1,u.2.1,u.2.2.2⟩, fun u => ⟨u.1,u.2.1,hj,u.2.2⟩⟩)
      have e := count_erase (fun i => p i ∧ r i j) a ⟨ha,hj.2⟩
      rw [h.three j hj.1] at e
      exact he.trans (Nat.add_right_cancel (m := 1) e)
    · intro j hj
      exact count_empty _ (fun i hi => hj hi.2.2.1)
  rw [sum_count_swap T, lower, Nat.one_mul] at upper
  have hsize := count_erase p a ha
  rw [h.size] at hsize
  unfold valency
  omega

theorem handshake (h : TripleSystem p s r) :
    sum (fun i => count (fun j => p i ∧ s j ∧ r i j)) = 3 * count s := by
  rw [sum_count_swap (fun i j => p i ∧ s j ∧ r i j)]
  apply sum_on
  · intro j hj
    exact (count_eq (q := fun i => p i ∧ r i j)
      (fun _ => ⟨fun u => ⟨u.1,u.2.2⟩,fun u => ⟨u.1,hj,u.2⟩⟩)).trans (h.three j hj)
  · intro j hj
    exact count_empty _ (fun _ hi => hj hi.2.1)

theorem lines_le_twenty (h : TripleSystem p s r) : count s ≤ 20 := by
  have hu : sum (fun i => count (fun j => p i ∧ s j ∧ r i j)) ≤ 5 * count p := by
    apply sum_le_on
    · intro i hi
      exact Nat.le_trans (count_mono (fun _ e => e.2)) (h.incident_le_five i hi)
    · intro i hi
      exact count_empty _ (fun _ hj => hi hj.1)
  rw [h.handshake, h.size] at hu
  omega

end TripleSystem

theorem orchard20 : Orchard K 20 := by
  intro n m x p N s h hx hn ht
  exact (TripleSystem.of_lines h hx hn ht).lines_le_twenty

theorem upper65 : Upper K 65 := by
  intro m x c h
  have e := four_mul_le orchard20 h
  omega

#print axioms Inversion.line_unique
#print axioms orchard20
#print axioms upper65
end Circles
