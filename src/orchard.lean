/- SPDX-License-Identifier: MIT
   A kernel check for orientation obstructions to real orchard configurations. -/
import CirclesGeometry
namespace Orchard
open Circles Circles.Coord Circles.Inversion

abbrev V := Fin 12
abbrev Triple := V × V × V
abbrev Row := V × V × V × V × V

variable {K : Type} [Coord K]

/-- This is the usual negative-sign bit over the real field. -/
structure Sign (K : Type) [Coord K] where
  bit : K → Bool
  neg : ∀ x y, x ≠ 0 → x + y = 0 → bit y = !(bit x)
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → bit (x*y) = xor (bit x) (bit y)

def cross (p q : Point K) := p.1 * q.2 - p.2 * q.1

def det (a b c : Point K) := cross (diff b a) (diff c a)

/-- A triple is listed in increasing order. For every listed line and every
    ordering of its points used in the proof, precisely those points lie on it. -/
def Realizes (p : V → Point K) (T : List Triple) : Prop :=
  ∀ a b c, ((a,b,c) ∈ T ∨ (b,a,c) ∈ T) → ∀ i,
    det (p a) (p b) (p i) = 0 ↔ i = a ∨ i = b ∨ i = c

def Claim (T : List Triple) : Prop :=
  ∀ (K : Type) [Coord K], Sign K → ∀ p : V → Point K, Distinct p → ¬ Realizes p T

theorem cross_self (p : Point K) : cross p p = 0 := by
  unfold cross
  rw [mul_comm, sub_self]

theorem cross_reverse (p q : Point K) : cross p q + cross q p = 0 := by
  unfold cross
  rw [mul_comm q.1, mul_comm q.2, sub_sub_chain, sub_self]

theorem sub_plus_sub (a b c d : K) : (a-b)+(c-d) = (a+c)-(b+d) := by
  apply add_cancel_right (c := b+d)
  rw [sub_add_cancel, add_assoc, add_comm b d, ← add_assoc (c-d), sub_add_cancel,
      add_comm c b, ← add_assoc, sub_add_cancel]

theorem cross_plus (p q r : Point K) : cross (plus p q) r = cross p r + cross q r := by
  unfold cross plus
  simp only [add_mul, sub_plus_sub]

theorem cross_plus_right (p q r : Point K) : cross p (plus q r) = cross p q + cross p r := by
  unfold cross plus
  simp only [mul_add, sub_plus_sub]

theorem cross_zero (p : Point K) : cross (zero : Point K) p = 0 := by
  unfold cross zero
  simp only [zero_mul, sub_self]

theorem det_rev (a b c : Point K) : det a b c + det b a c = 0 := by
  unfold det
  rw [← diff_chain c a b, cross_plus_right, cross_self, add_zero,
      ← cross_plus, diff_chain]
  have h : diff b b = zero := Prod.ext (sub_self _) (sub_self _)
  rw [h, cross_zero]

theorem det_rev2 (a b c : Point K) : det a b c + det a c b = 0 :=
  cross_reverse _ _

theorem cross_factor (p q : Point K) (h : cross p q = 0) :
    ∀ r : Point K, p.1 * cross q r = q.1 * cross p r ∧
                   p.2 * cross q r = q.2 * cross p r := by
  intro r
  have e := (sub_eq_zero_iff _ _).mp h
  unfold cross
  rw [mul_sub, mul_sub q.1, mul_sub p.2, mul_sub q.2]
  simp only [← mul_assoc]
  rw [e, mul_comm p.2 q.1, mul_comm p.1 q.1, mul_comm p.2 q.2, mul_comm q.2 p.1, e]
  rw [mul_comm p.2 q.1]
  exact ⟨rfl,rfl⟩

theorem products (u v x y a b : K)
    (ha : a ≠ 0) (c : a * x = b * u) (d : a * y = b * v) :
    u * y = v * x := by
  apply cancel_left ha
  rw [mul_comm u, mul_comm v, ← mul_assoc, ← mul_assoc, c, d, mul_assoc, mul_assoc,
      mul_comm v u]

theorem det_product (a b c i j : Point K)
    (h : det a b c = 0) (hn : det a b i ≠ 0) :
    det a b i * det a c j = det a b j * det a c i := by
  unfold det at *
  have u := cross_factor _ _ h (diff i a)
  have v := cross_factor _ _ h (diff j a)
  by_cases e : (diff b a).1 = 0
  · have f : (diff b a).2 ≠ 0 := by
      intro z
      apply hn
      rw [show diff b a = zero from Prod.ext e z, cross_zero]
    exact products _ _ _ _ _ _ f u.2 v.2
  · exact products _ _ _ _ _ _ e u.1 v.1

/- Linear forms over comparison bits. The constant bit is at index zero. -/
def basis (n : Nat) := (1 : Nat) <<< n

def parity (s : Nat → Bool) (m : Nat) : Nat → Bool
  | 0 => false
  | n+1 => xor (parity s m n) (m.testBit n && s n)

theorem basis_bit (n i : Nat) : (basis n).testBit i = decide (n=i) := by
  unfold basis
  rw [Nat.testBit_shiftLeft]
  by_cases q : n=i
  · subst i
    rw [Nat.sub_self, decide_eq_true (Nat.le_refl n), decide_eq_true (Eq.refl n)]
    rfl
  · by_cases h : n ≤ i
    · obtain ⟨j,hj⟩ : ∃ j, i-n=j+1 := ⟨i-n-1, by omega⟩
      rw [hj, Nat.testBit_succ, show 1 / 2 = 0 by rfl, Nat.zero_testBit]
      simp [q]
    · simp [h,q]

theorem parity_basis (s : Nat → Bool) (n k : Nat) :
    parity s (basis n) k = if n < k then s n else false := by
  induction k with
  | zero => rw [parity, if_neg (Nat.not_lt_zero n)]
  | succ k ih =>
    rw [parity, ih, basis_bit]
    by_cases h : n=k
    · subst n; simp
    · have e : n<k+1 ↔ n<k := by omega
      simp [h,e]

theorem parity_xor (s : Nat → Bool) (a b k : Nat) :
    parity s (a ^^^ b) k = xor (parity s a k) (parity s b k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [parity, parity, parity, ih, Nat.testBit_xor]
    cases parity s a k <;> cases parity s b k <;> cases a.testBit k <;>
      cases b.testBit k <;> cases s k <;> rfl

theorem parity_zero (s : Nat → Bool) (k : Nat) : parity s 0 k = false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [parity, ih, Nat.zero_testBit]; rfl

def idx (a b c : V) := 1 + 144*a.val + 12*b.val + c.val

def slot (n : Nat) : V := ⟨n % 12, Nat.mod_lt n (by decide)⟩

def extend (w : V → V → V → Bool) (n : Nat) : Bool :=
  if n = 0 then true else w (slot ((n-1)/144)) (slot ((n-1)/12)) (slot (n-1))

theorem ext_idx (w : V → V → V → Bool) (a b c : V) :
    extend w (idx a b c) = w a b c := by
  unfold extend idx slot
  rw [if_neg (by omega)]
  congr 1 <;> apply Fin.ext <;> simp only <;> omega

def eval (w : V → V → V → Bool) (m : Nat) := parity (extend w) m 1729

theorem eval_basis (w : V → V → V → Bool) (a b c : V) :
    eval w (basis (idx a b c)) = w a b c := by
  unfold eval
  rw [parity_basis, if_pos (show idx a b c < 1729 by unfold idx; omega), ext_idx]

theorem eval_one (w : V → V → V → Bool) : eval w (basis 0) = true := by
  unfold eval
  rw [parity_basis, if_pos (by decide : 0<1729)]
  rfl

theorem eval_xor (w : V → V → V → Bool) (a b : Nat) :
    eval w (a ^^^ b) = xor (eval w a) (eval w b) := parity_xor _ _ _ _

end Orchard
