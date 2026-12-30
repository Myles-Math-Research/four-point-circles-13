import CirclesOrchard

/- Equality structure for the elementary twelve-point bound. -/
namespace Circles.TripleSystem
variable {n m : Nat} {p : Fin n → Prop} {s : Fin m → Prop}
variable {r : Fin n → Fin m → Prop}

theorem saturation (h : TripleSystem p s r) (hs : count s = 20) (a : Fin n) (ha : p a) :
    valency s r a = 5 := by
  have hv := h.incident_le_five a ha
  have he (i : Fin n) (hi : p i) :
      count (fun j => p i ∧ s j ∧ r i j) = valency s r i :=
    count_eq (fun _ => ⟨And.right,fun hj => ⟨hi,hj⟩⟩)
  apply Classical.byContradiction
  intro hn
  have hb : sum (fun i => count (fun j => p i ∧ s j ∧ r i j) + bit (i = a)) ≤ 5 * count p := by
    apply sum_le_on
    · intro i hi
      rw [he i hi]
      by_cases hi' : i = a
      · subst i; rw [bit_yes (Eq.refl a)]; omega
      · rw [bit_no hi', Nat.add_zero]
        exact h.incident_le_five i hi
    · intro i hi
      have hne : i ≠ a := fun e => hi (e.symm ▸ ha)
      rw [bit_no hne, count_empty _ (fun _ hj => hi hj.1)]
  rw [sum_add (fun i => count (fun j => p i ∧ s j ∧ r i j)) (fun i => bit (i = a)),
      h.handshake, hs, h.size] at hb
  have ht : sum (fun i => bit (i = a)) = 1 := count_one a
  rw [ht] at hb
  omega

def Missing (p : Fin n → Prop) (s : Fin m → Prop)
    (r : Fin n → Fin m → Prop) (a b : Fin n) : Prop :=
  b ≠ a ∧ p b ∧ ¬ ∃ j, s j ∧ r a j ∧ r b j

theorem residual_size (h : TripleSystem p s r) (a : Fin n) (ha : p a) :
    count (Missing p s r a) + 2 * valency s r a = 11 := by
  let R (i : Fin n) (j : Fin m) := i ≠ a ∧ p i ∧ (s j ∧ r a j) ∧ r i j
  have ht : sum (fun j => count (fun i => R i j)) = 2 * valency s r a := by
    apply sum_on
    · intro j hj
      have he : count (fun i => R i j) = count (fun i => i ≠ a ∧ (p i ∧ r i j)) :=
        count_eq (fun _ => ⟨fun u => ⟨u.1,u.2.1,u.2.2.2⟩, fun u => ⟨u.1,u.2.1,hj,u.2.2⟩⟩)
      have e := count_erase (fun i => p i ∧ r i j) a ⟨ha,hj.2⟩
      rw [h.three j hj.1] at e
      exact he.trans (Nat.add_right_cancel (m := 1) e)
    · intro j hj
      exact count_empty _ (fun _ hi => hj hi.2.2.1)
  have hbit (i : Fin n) : bit (Missing p s r a i) + count (R i) = bit (i ≠ a ∧ p i) := by
    by_cases hi : i ≠ a ∧ p i
    · rw [bit_yes hi]
      by_cases hu : ∃ j, s j ∧ r a j ∧ r i j
      · rw [bit_no (p := Missing p s r a i) (fun e => e.2.2 hu), Nat.zero_add]
        obtain ⟨j,sj,haj,hij⟩ := hu
        apply Eq.trans _ (count_one j)
        apply count_eq
        intro k
        constructor
        · intro hk
          exact h.linear a i k j ha hi.2 (Ne.symm hi.1) hk.2.2.1.1 sj
            hk.2.2.1.2 hk.2.2.2 haj hij
        · intro e
          subst k
          exact ⟨hi.1,hi.2,⟨sj,haj⟩,hij⟩
      · rw [bit_yes (p := Missing p s r a i) ⟨hi.1,hi.2,hu⟩,
          count_empty _ (fun j hj => hu ⟨j,hj.2.2.1.1,hj.2.2.1.2,hj.2.2.2⟩)]
    · rw [bit_no hi, bit_no (p := Missing p s r a i) (fun e => hi ⟨e.1,e.2.1⟩),
        count_empty _ (fun _ hj => hi ⟨hj.1,hj.2.1⟩)]
  have ee := sum_eq hbit
  rw [sum_add (fun i => bit (Missing p s r a i)) (fun i => count (R i)),
      sum_count_swap R, ht] at ee
  have hp := count_erase p a ha
  rw [h.size] at hp
  exact ee.trans (Nat.add_right_cancel (m := 1) hp)

theorem perfect_matching (h : TripleSystem p s r) (hs : count s = 20) (a : Fin n) (ha : p a) :
    count (Missing p s r a) = 1 := by
  have ht := h.residual_size a ha
  rw [h.saturation hs a ha] at ht
  omega

#print axioms saturation
#print axioms residual_size
#print axioms perfect_matching
end Circles.TripleSystem
