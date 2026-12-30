import CirclesGeometry
import CirclesCount

namespace Circles
open Inversion

variable {K : Type} [Coord K] {n m : Nat}

/-- Removing the inversion center leaves exactly the three other incident points. -/
theorem anchor_inversion {x : Fin n → Point K} {c : Fin m → Circle K}
    (h : Valid x c) (a : Fin n) :
    UniqueOn (fun i => image (x a) (x i)) (fun i => i ≠ a) ∧
    UniqueOn (fun j => normal (x a) (c j)) (fun j => On (x a) (c j)) ∧
    ∀ j, On (x a) (c j) →
      count (fun i => i ≠ a ∧ dot (image (x a) (x i)) (normal (x a) (c j)) = 1) = 3 := by
  have ne (i : Fin n) (hi : i ≠ a) : x i ≠ x a := fun e => hi (h.1 i a e)
  refine ⟨?_, ?_, ?_⟩
  · intro i k hi hk e
    exact h.1 i k (image_inj (ne i hi) (ne k hk) e)
  · intro j k hj hk e
    exact h.2.1 j k (normal_inj hj hk e)
  · intro j hj
    have he (i : Fin n) :
        (i ≠ a ∧ dot (image (x a) (x i)) (normal (x a) (c j)) = 1) ↔
        (i ≠ a ∧ On (x i) (c j)) :=
      ⟨fun t => ⟨t.1, (circle_to_line (ne i t.1) hj).mpr t.2⟩,
       fun t => ⟨t.1, (circle_to_line (ne i t.1) hj).mp t.2⟩⟩
    rw [count_eq he]
    have ht := count_erase (fun i => On (x i) (c j)) a hj
    rw [(h.2.2 j).2] at ht
    exact Nat.add_right_cancel (m := 1) ht

theorem degree_le {b : Nat} (orchard : Orchard K b)
    {x : Fin 13 → Point K} {c : Fin m → Circle K} (h : Valid x c) (a : Fin 13) :
    degree x c a ≤ b := by
  obtain ⟨hx, hn, ht⟩ := anchor_inversion h a
  have hs : count (fun i => i ≠ a) = 12 := by
    have hu := count_except a
    omega
  exact orchard _ _ _ _ hs hx hn ht

theorem four_mul_le {b : Nat} (orchard : Orchard K b)
    {x : Fin 13 → Point K} {c : Fin m → Circle K} (h : Valid x c) : 4 * m ≤ b * 13 := by
  have ht := sum_mono (g := fun _ => b) (degree_le orchard h)
  rw [double_count h, sum_const] at ht
  exact ht

theorem upper61 (orchard : Orchard K 19) : Upper K 61 := by
  intro m x c h
  have t := four_mul_le orchard h
  omega

/-- If the orchard bound 19 holds, a putative improvement over 55
    has at least two anchors of degree 18 or 19. -/
theorem two_high_anchors (orchard : Orchard K 19)
    {x : Fin 13 → Point K} {c : Fin m → Circle K} (h : Valid x c) (hm : 56 ≤ m) :
    2 ≤ count (fun i => 18 ≤ degree x c i) := by
  have hi (i : Fin 13) : degree x c i ≤ 17 + 2 * bit (18 ≤ degree x c i) := by
    have hs := degree_le orchard h i
    by_cases e : 18 ≤ degree x c i
    · rw [bit_yes e]; omega
    · rw [bit_no e]; omega
  have ht := sum_mono (g := fun i => 17 + 2 * bit (18 ≤ degree x c i)) hi
  rw [double_count h, sum_add (fun _ => 17) (fun i => 2 * bit (18 ≤ degree x c i)),
      sum_const, sum_mul] at ht
  change 2 ≤ sum (fun i => bit (18 ≤ degree x c i))
  omega

#print axioms anchor_inversion
#print axioms degree_le
#print axioms upper61
#print axioms two_high_anchors
end Circles
