/- SPDX-License-Identifier: MIT -/
namespace Circles

def sum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + sum (fun i => f i.succ)

noncomputable def bit (p : Prop) : Nat :=
  @ite Nat p (Classical.propDecidable p) 1 0

noncomputable def count {n : Nat} (p : Fin n → Prop) : Nat :=
  sum (fun i => bit (p i))

variable {n m : Nat}

theorem bit_yes {p : Prop} (h : p) : bit p = 1 := by
  unfold bit
  exact if_pos h

theorem bit_no {p : Prop} (h : ¬p) : bit p = 0 := by
  unfold bit
  exact if_neg h

theorem bit_le_one (p : Prop) : bit p ≤ 1 := by
  by_cases h : p
  · rw [bit_yes h]; decide
  · rw [bit_no h]; decide

theorem sum_succ (f : Fin (n + 1) → Nat) : sum f = f 0 + sum (fun i => f i.succ) := rfl

theorem sum_const (n k : Nat) : sum (n := n) (fun _ => k) = k * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, ih, Nat.mul_succ, Nat.add_comm]

theorem sum_add (f g : Fin n → Nat) :
    sum (fun i => f i + g i) = sum f + sum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum_succ f, sum_succ g,
        ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem sum_mono {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sum f ≤ sum g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sum, sum_succ g]
    exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

theorem sum_eq {f g : Fin n → Nat} (h : ∀ i, f i = g i) : sum f = sum g :=
  congrArg sum (funext h)

theorem sum_mul (k : Nat) (f : Fin n → Nat) : sum (fun i => k * f i) = k * sum f := by
  induction n with
  | zero => exact (Nat.mul_zero _).symm
  | succ n ih =>
    rw [sum, sum_succ f, Nat.mul_add, ih (fun i => f i.succ)]

theorem sum_swap (f : Fin n → Fin m → Nat) :
    sum (fun i => sum (fun j => f i j)) = sum (fun j => sum (fun i => f i j)) := by
  induction n with
  | zero => exact (sum_const m 0).trans (Nat.zero_mul _) |>.symm
  | succ n ih =>
    rw [sum, ih (fun i => f i.succ)]
    exact (sum_add (fun j => f 0 j) (fun j => sum (fun i => f i.succ j))).symm

theorem count_eq {p q : Fin n → Prop} (h : ∀ i, p i ↔ q i) : count p = count q :=
  congrArg count (funext fun i => propext (h i))

theorem count_mono {p q : Fin n → Prop} (h : ∀ i, p i → q i) :
    count p ≤ count q := by
  apply sum_mono
  intro i
  change bit (p i) ≤ bit (q i)
  by_cases hi : p i
  · rw [bit_yes hi, bit_yes (h i hi)]; decide
  · rw [bit_no hi]; exact Nat.zero_le _

theorem count_all (p : Fin n → Prop) (h : ∀ i, p i) : count p = n := by
  unfold count
  rw [sum_eq (g := fun _ => 1) (fun i => bit_yes (h i)), sum_const, Nat.one_mul]

theorem count_empty (p : Fin n → Prop) (h : ∀ i, ¬ p i) : count p = 0 := by
  unfold count
  rw [sum_eq (g := fun _ => 0) (fun i => bit_no (h i)), sum_const, Nat.zero_mul]

theorem count_one (a : Fin n) : count (fun i => i = a) = 1 := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    refine Fin.cases ?_ ?_ a
    · unfold count
      rw [sum, bit_yes (Eq.refl (0 : Fin (n+1)))]
      change 1 + count (fun i : Fin n => i.succ = 0) = 1
      rw [count_empty _ Fin.succ_ne_zero]
    · intro b
      unfold count
      rw [sum, bit_no (Ne.symm (Fin.succ_ne_zero b)), Nat.zero_add]
      exact (count_eq (p := fun i : Fin n => i.succ = b.succ)
        (q := fun i => i = b) (fun _ => Fin.succ_inj)).trans (ih b)

end Circles

namespace Circles.Profiles

noncomputable def freq {n : Nat} (d : Fin n → Nat) (j : Nat) :=
  count (fun i => d i = j)

noncomputable def highCount {n : Nat} (d : Fin n → Nat) :=
  count (fun i => 18 ≤ d i)

/-- Multiplicities in ascending degree order, from 14 to 19.
    These alternatives are necessary. Realizability is a separate question. -/
def Six (a b c d e f : Nat) : Prop :=
  (a,b,c,d,e,f) = (0,0,1,12,0,0) ∨
  (a,b,c,d,e,f) = (0,1,0,11,1,0) ∨
  (a,b,c,d,e,f) = (0,0,2,10,1,0) ∨
  (a,b,c,d,e,f) = (1,0,0,11,0,1) ∨
  (a,b,c,d,e,f) = (0,1,1,10,0,1) ∨
  (a,b,c,d,e,f) = (0,0,3,9,0,1)

structure Necessary (d : Fin 13 → Nat) : Prop where
  total : sum d = 220
  range : ∀ i, 14 ≤ d i ∧ d i ≤ 19
  high : highCount d ≤ 1
  many : 9 ≤ freq d 17
  alternatives : Six (freq d 14) (freq d 15) (freq d 16) (freq d 17) (freq d 18) (freq d 19)
  ordinary : (∀ i, d i ≤ 17) → freq d 17 = 12 ∧ freq d 16 = 1

private theorem freq_step {n : Nat} (d : Fin (n+1) → Nat) (j : Nat) :
    freq d j = bit (d 0 = j) + freq (fun i => d i.succ) j := rfl

private theorem high_step {n : Nat} (d : Fin (n+1) → Nat) :
    highCount d = bit (18 ≤ d 0) + highCount (fun i => d i.succ) := rfl

/-- Count each label once and measure its deficit from degree 17. -/
private theorem histogram {n : Nat} (d : Fin n → Nat) (h : ∀ i, 14 ≤ d i ∧ d i ≤ 19) :
    freq d 14 + freq d 15 + freq d 16 + freq d 17 + freq d 18 + freq d 19 = n ∧
    sum d + (3 * freq d 14 + 2 * freq d 15 + freq d 16) =
      17 * n + freq d 18 + 2 * freq d 19 ∧
    highCount d = freq d 18 + freq d 19 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨ha,hb,hc⟩ := ih (fun i => d i.succ) (fun i => h i.succ)
    have hv : d 0 = 14 ∨ d 0 = 15 ∨ d 0 = 16 ∨ d 0 = 17 ∨ d 0 = 18 ∨ d 0 = 19 := by
      have := h 0
      omega
    simp only [freq_step, high_step, sum_succ d]
    rcases hv with e|e|e|e|e|e <;> simp [e, bit] <;> omega

private theorem six_cases {a b c d e f : Nat}
    (size : a+b+c+d+e+f = 13)
    (deficit : 3*a+2*b+c = 1+e+2*f) (high : e+f ≤ 1) : Six a b c d e f := by
  simp only [Six, Prod.mk.injEq]
  have t : (e = 0 ∧ f = 0) ∨ (e = 1 ∧ f = 0) ∨ (e = 0 ∧ f = 1) := by omega
  rcases t with t|t|t
  · left; omega
  · right
    by_cases hb : b = 1
    · left; omega
    · right; left; omega
  · right; right; right
    by_cases ha : a = 1
    · left; omega
    · right
      by_cases hb : b = 1
      · left; omega
      · right; omega

theorem arithmetic (d : Fin 13 → Nat) (total : sum d = 220)
    (top : ∀ i, d i ≤ 19) (high : highCount d ≤ 1) : Necessary d := by
  have bounds (a : Fin 13) : 14 ≤ d a ∧ d a ≤ 19 := by
    refine ⟨?_,top a⟩
    apply Classical.byContradiction
    intro small
    have cap (i : Fin 13) : d i + 4 * bit (i = a) ≤ 17 + 2 * bit (18 ≤ d i) := by
      have := top i
      by_cases eq : i = a
      · subst i
        rw [bit_yes (Eq.refl a)]
        omega
      rw [bit_no eq]
      by_cases large : 18 ≤ d i
      · rw [bit_yes large]; omega
      · rw [bit_no large]; omega
    have t := sum_mono cap
    rw [sum_add d (fun i => 4 * bit (i = a)), sum_mul,
      sum_add (fun _ => 17) (fun i => 2 * bit (18 ≤ d i)), sum_const, sum_mul] at t
    change sum d + 4 * count (fun i => i = a) ≤ 17 * 13 + 2 * highCount d at t
    rw [count_one] at t
    omega
  obtain ⟨size,deficit,num⟩ := histogram d bounds
  refine ⟨total,bounds,high,by omega,six_cases size (by omega) (by omega),?_⟩
  intro ordinary
  have hz : highCount d = 0 :=
    count_empty (fun i => 18 ≤ d i) (fun i => by have := ordinary i; omega)
  omega

#print axioms arithmetic
end Circles.Profiles
