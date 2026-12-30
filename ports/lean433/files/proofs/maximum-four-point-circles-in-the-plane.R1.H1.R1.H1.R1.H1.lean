import OMAReductions.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H1_R1
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

-- From CirclesModel.lean
section
/-
  Formal specification of the thirteen-point circle problem.
  Only Lean core is needed. K is a parameter. The intended instance is ℝ.
  The field laws and anisotropy below are the exact hypotheses used.
-/
namespace Circles

class Zero (K : Type) where zero : K
class One (K : Type) where one : K
instance {K : Type} [Zero K] : OfNat K 0 := ⟨Zero.zero⟩
instance {K : Type} [One K] : OfNat K 1 := ⟨One.one⟩
class Coord (K : Type) extends Add K, Sub K, Mul K, Zero K, One K where
  inv : K → K
  circle_one_ne_zero : (1 : K) ≠ 0
  circle_add_zero (a : K) : a + 0 = a
  circle_add_comm (a b : K) : a + b = b + a
  circle_add_assoc (a b c : K) : (a + b) + c = a + (b + c)
  circle_sub_add_cancel (a b : K) : (a - b) + b = a
  circle_mul_comm (a b : K) : a * b = b * a
  circle_mul_assoc (a b c : K) : (a * b) * c = a * (b * c)
  circle_mul_one (a : K) : a * 1 = a
  circle_mul_add (a b c : K) : a * (b + c) = a * b + a * c
  circle_mul_inv {a : K} : a ≠ 0 → a * inv a = 1
  anisotropic {a b : K} : a * a + b * b = 0 → a = 0 ∧ b = 0

abbrev Point (K : Type) := K × K

structure Circle (K : Type) where
  center : Point K
  rsq : K

variable {K : Type} [Coord K]

def diff (p q : Point K) : Point K := (p.1 - q.1, p.2 - q.2)
def dot (p q : Point K) : K := p.1 * q.1 + p.2 * q.2

/-- Ordinary Euclidean incidence, with squared radius as parameter. -/
def On (p : Point K) (c : Circle K) : Prop :=
  dot (diff p c.center) (diff p c.center) = c.rsq

def UniqueOn {n : Nat} {A : Type} (x : Fin n → A) (keep : Fin n → Prop) : Prop :=
  ∀ i j, keep i → keep j → x i = x j → i = j

def Distinct {n : Nat} {A : Type} (x : Fin n → A) : Prop :=
  ∀ i j, x i = x j → i = j

def sum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + sum (fun i => f i.succ)

noncomputable def bit (p : Prop) : Nat :=
  @ite Nat p (Classical.propDecidable p) 1 0

noncomputable def count {n : Nat} (p : Fin n → Prop) : Nat :=
  sum (fun i => bit (p i))

def Valid {n m : Nat} (x : Fin n → Point K) (c : Fin m → Circle K) : Prop :=
  Distinct x ∧ Distinct c ∧
  ∀ j, (c j).rsq ≠ 0 ∧ count (fun i => On (x i) (c j)) = 4

/-- A bound applies to every family of distinct qualifying circles. -/
def Upper (K : Type) [Coord K] (b : Nat) : Prop :=
  ∀ (m : Nat) (x : Fin 13 → Point K) (c : Fin m → Circle K), Valid x c → m ≤ b

def Lower (K : Type) [Coord K] (b : Nat) : Prop :=
  ∃ (x : Fin 13 → Point K) (c : Fin b → Circle K), Valid x c

/-- Target for a claimed value b. The lower witness need not enumerate all circles
    because the upper bound rules out any larger family. -/
def Answer (K : Type) [Coord K] (b : Nat) : Prop := Lower K b ∧ Upper K b

/-- Restricted orchard bound. The line equation is u x + v y = 1.
    Both index domains may contain unused entries. -/
def Orchard (K : Type) [Coord K] (b : Nat) : Prop :=
  ∀ {n m : Nat} (x : Fin n → Point K) (p : Fin n → Prop)
    (N : Fin m → Point K) (s : Fin m → Prop),
  count p = 12 → UniqueOn x p → UniqueOn N s →
  (∀ j, s j → count (fun i => p i ∧ dot (x i) (N j) = 1) = 3) →
  count s ≤ b

noncomputable def degree {n m : Nat} (x : Fin n → Point K)
    (c : Fin m → Circle K) (i : Fin n) : Nat :=
  count (fun j => On (x i) (c j))

def AnchorClaim (K : Type) [Coord K] : Prop :=
  ∀ (m : Nat) (x : Fin 13 → Point K) (c : Fin m → Circle K),
    Valid x c → 56 ≤ m → ∃ i, 18 ≤ degree x c i

end Circles
end

-- From CirclesGeometry.lean
section
/- Algebraic circle inversion in coordinates. -/
namespace Circles.Inversion
open Coord
variable {K : Type} [Coord K]

theorem circle_zero_add (a : K) : 0 + a = a := by rw [circle_add_comm, circle_add_zero]

theorem circle_add_cancel_right {a b c : K} (h : a + c = b + c) : a = b := by
  have e := congrArg (fun x => x + (0 - c)) h
  change a + c + (0 - c) = b + c + (0 - c) at e
  rw [circle_add_assoc, circle_add_assoc, circle_add_comm c, circle_sub_add_cancel, circle_add_zero, circle_add_zero] at e
  exact e

theorem circle_add_cancel_left {a b c : K} (h : c + a = c + b) : a = b := by
  rw [circle_add_comm c, circle_add_comm c] at h
  exact circle_add_cancel_right h

theorem circle_add_sub (a b : K) : (a + b) - b = a :=
  circle_add_cancel_right (circle_sub_add_cancel (a + b) b)

theorem circle_sub_self (a : K) : a - a = 0 :=
  circle_add_cancel_right ((circle_sub_add_cancel a a).trans (circle_zero_add a).symm)

theorem circle_sub_eq_zero_iff (a b : K) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have e := circle_sub_add_cancel a b
    rw [h, circle_zero_add] at e
    exact e.symm
  · intro h; rw [h, circle_sub_self]

theorem circle_sub_sub_chain (a b c : K) : (a - b) + (b - c) = a - c := by
  apply circle_add_cancel_right (c := c)
  rw [circle_add_assoc, circle_sub_add_cancel, circle_sub_add_cancel, circle_sub_add_cancel]

theorem circle_one_mul (a : K) : 1 * a = a := by rw [circle_mul_comm, circle_mul_one]

theorem circle_mul_zero (a : K) : a * 0 = 0 := by
  apply circle_add_cancel_right (c := a * 0)
  rw [← circle_mul_add, circle_add_zero, circle_zero_add]

theorem circle_zero_mul (a : K) : 0 * a = 0 := by rw [circle_mul_comm, circle_mul_zero]

theorem circle_add_mul (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [circle_mul_comm, circle_mul_add, circle_mul_comm c, circle_mul_comm c]

theorem circle_mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  apply circle_add_cancel_right (c := a * c)
  rw [← circle_mul_add, circle_sub_add_cancel, circle_sub_add_cancel]

theorem circle_sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [circle_mul_comm, circle_mul_sub, circle_mul_comm c, circle_mul_comm c]

theorem circle_inv_mul {a : K} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [circle_mul_comm, circle_mul_inv ha]

theorem circle_cancel_left {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have e := congrArg (fun x => inv a * x) h
  change inv a * (a * b) = inv a * (a * c) at e
  rw [← circle_mul_assoc, ← circle_mul_assoc, circle_inv_mul ha, circle_one_mul, circle_one_mul] at e
  exact e

theorem circle_cancel_right {a b c : K} (ha : a ≠ 0) (h : b * a = c * a) : b = c := by
  rw [circle_mul_comm, circle_mul_comm c] at h
  exact circle_cancel_left ha h

theorem circle_inv_ne_zero {a : K} (ha : a ≠ 0) : inv a ≠ 0 := by
  intro e
  have h := circle_mul_inv ha
  rw [e, circle_mul_zero] at h
  exact circle_one_ne_zero h.symm

theorem circle_inv_inv {a : K} (ha : a ≠ 0) : inv (inv a) = a :=
  circle_cancel_left (circle_inv_ne_zero ha) ((circle_mul_inv (circle_inv_ne_zero ha)).trans (circle_inv_mul ha).symm)

theorem circle_two_ne_zero : (1 : K) + 1 ≠ 0 := by
  intro e
  have h : (1 : K) * 1 + 1 * 1 = 0 := by rw [circle_mul_one, e]
  exact circle_one_ne_zero (anisotropic h).1

theorem circle_double_cancel {a b : K} (e : a + a = b + b) : a = b := by
  apply circle_cancel_left circle_two_ne_zero
  rw [circle_add_mul, circle_add_mul, circle_one_mul, circle_one_mul, e]

def zero : Point K := (0, 0)
def plus (v w : Point K) : Point K := (v.1 + w.1, v.2 + w.2)
def scale (a : K) (v : Point K) : Point K := (a * v.1, a * v.2)
def invPt (v : Point K) : Point K := scale (inv (dot v v)) v
def image (a p : Point K) : Point K := invPt (diff p a)
def normal (a : Point K) (c : Circle K) : Point K :=
  plus (diff c.center a) (diff c.center a)

theorem dot_comm (p q : Point K) : dot p q = dot q p := by
  unfold dot; rw [circle_mul_comm p.1, circle_mul_comm p.2]

theorem dot_plus (p q r : Point K) : dot (plus p q) r = dot p r + dot q r := by
  change (p.1 + q.1) * r.1 + (p.2 + q.2) * r.2 =
    p.1 * r.1 + p.2 * r.2 + (q.1 * r.1 + q.2 * r.2)
  rw [circle_add_mul, circle_add_mul, circle_add_assoc, circle_add_assoc, ← circle_add_assoc (q.1 * r.1),
      circle_add_comm (q.1 * r.1) (p.2 * r.2), circle_add_assoc]

theorem dot_plus_right (p q r : Point K) : dot p (plus q r) = dot p q + dot p r := by
  rw [dot_comm, dot_plus, dot_comm q, dot_comm r]

theorem dot_scale (a : K) (p q : Point K) : dot (scale a p) q = a * dot p q := by
  change a * p.1 * q.1 + a * p.2 * q.2 = a * (p.1 * q.1 + p.2 * q.2)
  rw [circle_mul_assoc, circle_mul_assoc, circle_mul_add]

theorem dot_scale_right (a : K) (p q : Point K) : dot p (scale a q) = a * dot p q := by
  rw [dot_comm, dot_scale, dot_comm q]

theorem scale_scale (a b : K) (p : Point K) : scale a (scale b p) = scale (a * b) p := by
  exact Prod.ext (circle_mul_assoc a b p.1).symm (circle_mul_assoc a b p.2).symm

theorem scale_one (p : Point K) : scale 1 p = p :=
  Prod.ext (circle_one_mul p.1) (circle_one_mul p.2)

theorem diff_chain (p q r : Point K) : plus (diff p q) (diff q r) = diff p r :=
  Prod.ext (circle_sub_sub_chain p.1 q.1 r.1) (circle_sub_sub_chain p.2 q.2 r.2)

theorem diff_add (p q : Point K) : plus (diff p q) q = p :=
  Prod.ext (circle_sub_add_cancel p.1 q.1) (circle_sub_add_cancel p.2 q.2)

theorem diff_inj {p q a : Point K} (e : diff p a = diff q a) : p = q := by
  rw [← diff_add p a, e, diff_add]

theorem sq_ne {p q : Point K} (e : p ≠ q) : dot (diff p q) (diff p q) ≠ 0 := by
  intro h
  have hs := anisotropic h
  exact e (Prod.ext ((circle_sub_eq_zero_iff _ _).mp hs.1) ((circle_sub_eq_zero_iff _ _).mp hs.2))

theorem invPt_invPt {v : Point K} (h : dot v v ≠ 0) : invPt (invPt v) = v := by
  unfold invPt
  rw [dot_scale, dot_scale_right, circle_inv_mul h, circle_mul_one, circle_inv_inv h,
      scale_scale, circle_mul_inv h, scale_one]

theorem image_inj {a p q : Point K} (hp : p ≠ a) (hq : q ≠ a)
    (e : image a p = image a q) : p = q := by
  have h := congrArg invPt e
  unfold image at h
  rw [invPt_invPt (sq_ne hp), invPt_invPt (sq_ne hq)] at h
  exact diff_inj h

theorem normal_inj {a : Point K} {c d : Circle K}
    (hc : On a c) (hd : On a d) (e : normal a c = normal a d) : c = d := by
  have eu : diff c.center a = diff d.center a :=
    Prod.ext (circle_double_cancel (congrArg Prod.fst e)) (circle_double_cancel (congrArg Prod.snd e))
  have ec := diff_inj eu
  unfold On at hc hd
  rw [ec] at hc
  have er := hc.symm.trans hd
  cases c
  cases d
  cases ec
  cases er
  rfl

theorem sq_rev (p q : Point K) : dot (diff p q) (diff p q) = dot (diff q p) (diff q p) := by
  have sq (a b : K) : (a - b) * (a - b) = (b - a) * (b - a) := by
    have t : (a - b) + (b - a) = 0 := (circle_sub_sub_chain a b a).trans (circle_sub_self a)
    have left := circle_mul_add (a - b) (a - b) (b - a)
    have right := circle_add_mul (a - b) (b - a) (b - a)
    rw [t, circle_mul_zero] at left
    rw [t, circle_zero_mul, circle_add_comm] at right
    exact circle_add_cancel_right (left.symm.trans right)
  unfold dot diff
  rw [sq p.1 q.1, sq p.2 q.2]

theorem polarization (p u : Point K) :
    dot p p = dot u u ↔ dot (plus p u) (plus p u) = dot (plus p u) (plus u u) := by
  rw [dot_plus_right, dot_plus_right, dot_plus p u p, dot_plus p u u,
      dot_comm u p]
  constructor
  · intro e; rw [e, circle_add_comm (dot u u) (dot p u)]
  · intro e
    have t := circle_add_cancel_right e
    rw [circle_add_comm (dot p u)] at t
    exact circle_add_cancel_right t

/-- Exact incidence in both directions, away from the inverted point.
    No assumption on collinearities or on other points of the circle is used. -/
theorem circle_to_line {p a : Point K} {c : Circle K} (hp : p ≠ a) (hc : On a c) :
    On p c ↔ dot (image a p) (normal a c) = 1 := by
  have h : dot (diff p a) (diff p a) ≠ 0 := sq_ne hp
  unfold On at hc ⊢
  unfold normal image invPt
  rw [← hc, sq_rev a, polarization, diff_chain, dot_scale]
  constructor
  · intro e; rw [← e, circle_inv_mul h]
  · intro e
    exact circle_cancel_left (circle_inv_ne_zero h) ((circle_inv_mul h).trans e.symm)

end Circles.Inversion
end

-- From CirclesCount.lean
section
namespace Circles

variable {n m : Nat}

theorem bit_yes {p : Prop} (h : p) : bit p = 1 := by
  unfold bit
  exact if_pos h

theorem bit_no {p : Prop} (h : ¬p) : bit p = 0 := by
  unfold bit
  exact if_neg h

theorem bit_le_one (p : Prop) : bit p ≤ 1 := by
  by_cases h : p
  · rw [bit_yes h]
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
  · rw [bit_yes hi, bit_yes (h i hi)]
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

theorem count_at_most_one {p : Fin n → Prop}
    (h : ∀ i j, p i → p j → i = j) : count p ≤ 1 := by
  by_cases he : ∃ i, p i
  · obtain ⟨i, hi⟩ := he
    exact Nat.le_trans (count_mono (q := fun j => j = i) fun j hj => h j i hj hi)
      (Nat.le_of_eq (count_one i))
  · rw [count_empty p (fun i hi => he ⟨i, hi⟩)]
    decide

theorem count_erase (p : Fin n → Prop) (a : Fin n) (ha : p a) :
    count (fun i => i ≠ a ∧ p i) + 1 = count p := by
  rw [← count_one a]
  unfold count
  rw [← sum_add]
  apply sum_eq
  intro i
  by_cases e : i = a
  · subst i
    rw [bit_no (p := a ≠ a ∧ p a) (fun h => h.1 rfl),
        bit_yes (Eq.refl a), bit_yes ha]
  · rw [bit_no e, Nat.add_zero]
    exact congrArg bit (propext ⟨And.right, fun h => ⟨e,h⟩⟩)

theorem count_except (a : Fin n) : count (fun i => i ≠ a) + 1 = n := by
  have h := count_erase (fun _ => True) a trivial
  rw [count_all _ (fun _ => trivial)] at h
  rw [count_eq (q := fun i => i ≠ a ∧ True) (fun _ => ⟨fun e => ⟨e,trivial⟩, And.left⟩)]
  exact h

theorem sum_on {p : Fin n → Prop} {f : Fin n → Nat} (k : Nat)
    (h : ∀ i, p i → f i = k) (z : ∀ i, ¬ p i → f i = 0) :
    sum f = k * count p := by
  unfold count
  rw [← sum_mul]
  apply sum_eq
  intro i
  by_cases hi : p i
  · rw [h i hi, bit_yes hi, Nat.mul_one]
  · rw [z i hi, bit_no hi, Nat.mul_zero]

theorem sum_le_on {p : Fin n → Prop} {f : Fin n → Nat} (k : Nat)
    (h : ∀ i, p i → f i ≤ k) (z : ∀ i, ¬ p i → f i = 0) :
    sum f ≤ k * count p := by
  unfold count
  rw [← sum_mul]
  apply sum_mono
  intro i
  by_cases hi : p i
  · rw [bit_yes hi, Nat.mul_one]; exact h i hi
  · rw [z i hi, bit_no hi, Nat.mul_zero]

theorem sum_count_swap (r : Fin n → Fin m → Prop) :
    sum (fun i => count (fun j => r i j)) = sum (fun j => count (fun i => r i j)) :=
  sum_swap (fun i j => bit (r i j))

variable {K : Type} [Coord K]

theorem double_count {x : Fin n → Point K} {c : Fin m → Circle K} (h : Valid x c) :
    sum (degree x c) = 4 * m := by
  unfold degree
  rw [sum_count_swap (fun i j => On (x i) (c j))]
  exact (sum_eq (g := fun _ => 4) (fun j => (h.2.2 j).2)).trans (sum_const m 4)

theorem high_anchor : AnchorClaim K := by
  intro m x c h hm
  exact Classical.byContradiction fun hn => by
    have low : ∀ i, degree x c i ≤ 17 := by
      intro i
      have : ¬ 18 ≤ degree x c i := fun he => hn ⟨i, he⟩
      omega
    have t := sum_mono (g := fun _ => 17) low
    rw [double_count h, sum_const] at t
    omega

end Circles
end

-- From CirclesUpper.lean
section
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

end Circles
end

-- From CirclesOrchard.lean
section
namespace Circles
open Coord Inversion
variable {K : Type} [Coord K]

namespace Inversion

theorem cross_mul {a b c d s t : K}
    (h : a * s + b * t = 1) (g : c * s + d * t = 1) :
    (a * d - c * b) * t = a - c := by
  have h₁ : a * c * s + a * d * t = a := by
    rw [circle_mul_assoc, circle_mul_assoc a d, ← circle_mul_add, g, circle_mul_one]
  have h₂ : a * c * s + c * b * t = c := by
    rw [circle_mul_comm a c, circle_mul_assoc, circle_mul_assoc c b, ← circle_mul_add, h, circle_mul_one]
  apply circle_add_cancel_right (c := c)
  rw [circle_sub_add_cancel, circle_sub_mul]
  calc
    _ = (a * d * t - c * b * t) + (a * c * s + c * b * t) :=
      congrArg (fun x => (a * d * t - c * b * t) + x) h₂.symm
    _ = a := by
      rw [circle_add_comm (a * c * s), ← circle_add_assoc, circle_sub_add_cancel, circle_add_comm]
      exact h₁

theorem unique_coords {a b c d s t r w : K} (hne : a ≠ c)
    (hs : a * s + b * t = 1) (ht : c * s + d * t = 1)
    (hr : a * r + b * w = 1) (hw : c * r + d * w = 1) : s = r ∧ t = w := by
  have h₁ := cross_mul hs ht
  have h₂ := cross_mul hr hw
  have hd : a * d - c * b ≠ 0 := by
    intro e
    rw [e, circle_zero_mul] at h₁
    exact hne ((circle_sub_eq_zero_iff _ _).mp h₁.symm)
  have he := circle_cancel_left hd (h₁.trans h₂.symm)
  subst w
  refine ⟨?_,rfl⟩
  by_cases ha : a = 0
  · have hc : c ≠ 0 := fun e => hne (ha.trans e.symm)
    exact circle_cancel_left hc (circle_add_cancel_right (ht.trans hw.symm))
  · exact circle_cancel_left ha (circle_add_cancel_right (hs.trans hr.symm))

/-- Different normalized lines cannot have two distinct common points.
    The formula includes vertical lines. -/
theorem line_unique {p q u v : Point K} (hne : p ≠ q)
    (hp : dot p u = 1) (hq : dot q u = 1) (hr : dot p v = 1) (hs : dot q v = 1) :
    u = v := by
  unfold dot at *
  by_cases h : p.1 = q.1
  · have h' : p.2 ≠ q.2 := fun e => hne (Prod.ext h e)
    rw [circle_add_comm] at hp hq hr hs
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

end Circles
end

-- From CirclesLift.lean
section
/- Paraboloid lifting, projection along a lifted anchor,
   and the distinction between proper circles and ordinary lines. -/
namespace Circles.Lift
open Coord Inversion
variable {K : Type} [Coord K]

abbrev Plane3 (K : Type) := Point K × K
abbrev Space4 (K : Type) := Plane3 K × K

def Q (p : Point K) : K := dot p p
def lift (p : Point K) : Space4 K := ((p,Q p),1)
def plane (c : Circle K) : Space4 K :=
  ((plus c.center c.center,1),Q c.center - c.rsq)

def contains (f z : Space4 K) : Prop :=
  z.1.2 * f.1.2 + z.2 * f.2 = dot z.1.1 f.1.1

def inPlane (X : Point K → Prop) : Prop :=
  ∃ f : Space4 K, (f.1.1 ≠ zero ∨ f.1.2 ≠ 0 ∨ f.2 ≠ 0) ∧ ∀ p, X p → contains f (lift p)

def add3 (v w : Plane3 K) : Plane3 K := (plus v.1 w.1, v.2 + w.2)
def mul3 (t : K) (v : Plane3 K) : Plane3 K := (scale t v.1, t * v.2)
def add4 (v w : Space4 K) : Space4 K := (add3 v.1 w.1, v.2 + w.2)
def mul4 (t : K) (v : Space4 K) : Space4 K := (mul3 t v.1, t * v.2)

/-- Homogeneous coordinates for projection from lift a. -/
def project (a : Point K) (z : Space4 K) : Plane3 K :=
  (diff z.1.1 (scale z.2 a), z.1.2 + z.2 * Q a - dot z.1.1 (plus a a))

theorem sub_eq_iff (x y z : K) : x - y = z ↔ x = z + y := by
  constructor
  · intro e; rw [← e, circle_sub_add_cancel]
  · intro e; rw [e, circle_add_sub]

theorem add_sub_pair (a b c d : K) : (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [sub_eq_iff, circle_add_assoc, circle_add_comm c d, ← circle_add_assoc (b-d), circle_sub_add_cancel,
    circle_add_comm b c, ← circle_add_assoc, circle_sub_add_cancel]

theorem add_shuffle (a b c d : K) : a + b + (c + d) = a + c + (b + d) := by
  rw [circle_add_assoc, circle_add_assoc, ← circle_add_assoc b, circle_add_comm b c, circle_add_assoc c]

theorem sum_sub (a b c : K) : a + (b - c) = a + b - c := by
  apply circle_add_cancel_right (c := c)
  rw [circle_add_assoc, circle_sub_add_cancel, circle_sub_add_cancel]

theorem scale_plus (t : K) (p q : Point K) :
    scale t (plus p q) = plus (scale t p) (scale t q) :=
  Prod.ext (circle_mul_add t p.1 q.1) (circle_mul_add t p.2 q.2)

theorem scale_sum (s t : K) (p : Point K) :
    scale (s + t) p = plus (scale s p) (scale t p) :=
  Prod.ext (circle_add_mul s t p.1) (circle_add_mul s t p.2)

theorem scale_diff (t : K) (p q : Point K) :
    scale t (diff p q) = diff (scale t p) (scale t q) :=
  Prod.ext (circle_mul_sub t p.1 q.1) (circle_mul_sub t p.2 q.2)

theorem diff_plus (p q r s : Point K) :
    diff (plus p q) (plus r s) = plus (diff p r) (diff q s) :=
  Prod.ext (add_sub_pair p.1 q.1 r.1 s.1) (add_sub_pair p.2 q.2 r.2 s.2)

theorem diff_eq_zero_iff (p q : Point K) : diff p q = zero ↔ p = q := by
  constructor
  · intro e
    exact Prod.ext ((circle_sub_eq_zero_iff _ _).mp (congrArg Prod.fst e))
      ((circle_sub_eq_zero_iff _ _).mp (congrArg Prod.snd e))
  · intro e; subst q; exact Prod.ext (circle_sub_self p.1) (circle_sub_self p.2)

theorem dot_sub (p q r : Point K) : dot (diff p q) r = dot p r - dot q r := by
  apply Eq.symm
  rw [sub_eq_iff, ← dot_plus, diff_add]

theorem dot_sub_right (p q r : Point K) : dot p (diff q r) = dot p q - dot p r := by
  rw [dot_comm, dot_sub, dot_comm q, dot_comm r]

theorem Q_diff (p a : Point K) : Q (diff p a) = Q p + Q a - dot p (plus a a) := by
  unfold Q
  rw [dot_sub, dot_sub_right, dot_sub_right, dot_comm a p, dot_plus_right]
  apply Eq.symm
  rw [sub_eq_iff]
  have h (x y z : K) : (x - y - (y - z)) + (y + y) = x + z := by
    rw [← circle_add_assoc]
    have e : (x - y - (y - z)) + y = (x - y) + z := by
      apply circle_add_cancel_right (c := y - z)
      rw [circle_add_assoc, circle_add_comm y, ← circle_add_assoc, circle_sub_add_cancel,
          circle_add_assoc, circle_add_comm z, circle_sub_add_cancel, circle_sub_add_cancel, circle_sub_add_cancel]
    rw [e, circle_add_assoc, circle_add_comm z, ← circle_add_assoc, circle_sub_add_cancel]
  exact (h _ _ _).symm

theorem on_iff (p : Point K) (c : Circle K) : On p c ↔ contains (plane c) (lift p) := by
  change Q (diff p c.center) = c.rsq ↔
    Q p * 1 + 1 * (Q c.center - c.rsq) = dot p (plus c.center c.center)
  rw [Q_diff, circle_mul_one, circle_one_mul, sum_sub, sub_eq_iff, sub_eq_iff,
      circle_add_comm c.rsq]

theorem plane_nonzero (c : Circle K) : (plane c).1.2 ≠ 0 := circle_one_ne_zero

/-- Every four-point circle yields a hyperplane with coefficient of Q equal to one. -/
theorem circle_coplanar {c : Circle K} : inPlane (fun p => On p c) :=
  ⟨plane c, Or.inr (Or.inl (plane_nonzero c)), fun p hp => (on_iff p c).mp hp⟩

/-- The affine chart with nonzero quadratic coefficient recovers a unique center. -/
def circleOf (f : Space4 K) : Circle K :=
  let a := scale (inv (1+1)) (scale (inv f.1.2) f.1.1)
  ⟨a, Q a - inv f.1.2 * f.2⟩

theorem double_half (p : Point K) :
    plus (scale (inv (1+1)) p) (scale (inv (1+1)) p) = p := by
  rw [← scale_sum]
  have h : (inv (1+1) : K) + inv (1+1) = 1 := by
    have e := circle_mul_inv (K := K) circle_two_ne_zero
    rw [circle_add_mul, circle_one_mul] at e
    exact e
  rw [h, scale_one]

theorem sub_sub (a b : K) : a - (a - b) = b := by
  rw [sub_eq_iff, circle_add_comm, circle_sub_add_cancel]

theorem contains_iff {f : Space4 K} (h : f.1.2 ≠ 0) (p : Point K) :
    contains f (lift p) ↔ On p (circleOf f) := by
  rw [on_iff]
  unfold circleOf
  change Q p * f.1.2 + 1 * f.2 = dot p f.1.1 ↔
    Q p * 1 + 1 * (_ - (_ - inv f.1.2 * f.2)) =
      dot p (plus (scale (inv (1+1)) (scale (inv f.1.2) f.1.1))
        (scale (inv (1+1)) (scale (inv f.1.2) f.1.1)))
  rw [circle_one_mul, circle_mul_one, circle_one_mul, sub_sub, double_half, dot_scale_right]
  have eq : inv f.1.2 * (Q p * f.1.2 + f.2) = Q p + inv f.1.2 * f.2 := by
    rw [circle_mul_add, circle_mul_comm (Q p), ← circle_mul_assoc, circle_inv_mul h, circle_one_mul]
  rw [← eq]
  exact ⟨congrArg _,circle_cancel_left (circle_inv_ne_zero h)⟩

theorem two_points_positive {c : Circle K} {p q : Point K}
    (hp : On p c) (hq : On q c) (e : p ≠ q) : c.rsq ≠ 0 := by
  intro h
  have eq (u : Point K) (hu : On u c) : u = c.center :=
    Classical.byContradiction (fun hne => sq_ne hne (hu.trans h))
  exact e ((eq p hp).trans (eq q hq).symm)

/-- Vertical planes are exactly the exceptional straight-line case. -/
theorem line_case {f : Space4 K} (h : f.1.2 = 0) (p : Point K) :
    contains f (lift p) ↔ f.2 = dot p f.1.1 := by
  change Q p * f.1.2 + 1 * f.2 = dot p f.1.1 ↔ _
  rw [h, circle_mul_zero, circle_zero_add, circle_one_mul]

theorem project_add (a : Point K) (z w : Space4 K) :
    project a (add4 z w) = add3 (project a z) (project a w) := by
  apply Prod.ext
  · exact (congrArg (diff (plus z.1.1 w.1.1)) (scale_sum z.2 w.2 a)).trans
      (diff_plus _ _ _ _)
  · change z.1.2 + w.1.2 + (z.2 + w.2) * Q a - dot (plus z.1.1 w.1.1) (plus a a) =
      (z.1.2 + z.2 * Q a - dot z.1.1 (plus a a)) + (w.1.2 + w.2 * Q a - dot w.1.1 (plus a a))
    rw [circle_add_mul, dot_plus, add_shuffle, add_sub_pair]

theorem project_scale (a : Point K) (t : K) (z : Space4 K) :
    project a (mul4 t z) = mul3 t (project a z) := by
  apply Prod.ext
  · change diff (scale t z.1.1) (scale (t * z.2) a) =
      scale t (diff z.1.1 (scale z.2 a))
    rw [scale_diff, scale_scale]
  · change t * z.1.2 + t * z.2 * Q a - dot (scale t z.1.1) (plus a a) =
      t * (z.1.2 + z.2 * Q a - dot z.1.1 (plus a a))
    rw [dot_scale, circle_mul_sub, circle_mul_add, circle_mul_assoc]

theorem project_lift (a p : Point K) : project a (lift p) = (diff p a, Q (diff p a)) := by
  change (diff p (scale 1 a), Q p + 1 * Q a - dot p (plus a a)) = _
  rw [scale_one, circle_one_mul, Q_diff]

theorem project_center (a : Point K) : project a (lift a) = (zero,0) := by
  rw [project_lift, (diff_eq_zero_iff _ _).mpr rfl]
  unfold Q dot zero
  simp only [circle_mul_zero, circle_add_zero]

theorem project_kernel (a : Point K) (z : Space4 K) :
    project a z = (zero,0) ↔ z = mul4 z.2 (lift a) := by
  constructor
  · intro h
    have hv : z.1.1 = scale z.2 a :=
      (diff_eq_zero_iff _ _).mp (congrArg Prod.fst h)
    have he : z.1.2 + z.2 * Q a = dot z.1.1 (plus a a) :=
      (circle_sub_eq_zero_iff _ _).mp (congrArg Prod.snd h)
    rw [hv, dot_scale, dot_plus_right, circle_mul_add] at he
    exact Prod.ext (Prod.ext hv (circle_add_cancel_right he)) (circle_mul_one z.2).symm
  · intro h
    calc
      _ = project a (mul4 z.2 (lift a)) := congrArg (project a) h
      _ = (zero,0) := by
        rw [project_scale, project_center]
        unfold mul3 scale zero
        simp only [circle_mul_zero]

theorem project_image {a p : Point K} (h : p ≠ a) :
    project a (lift p) = mul3 (Q (diff p a)) (image a p,1) := by
  rw [project_lift]
  apply Prod.ext
  · change diff p a = scale (dot (diff p a) (diff p a)) (scale _ (diff p a))
    rw [scale_scale, circle_mul_inv (sq_ne h), scale_one]
  · exact (circle_mul_one (Q (diff p a))).symm

end Circles.Lift
end

-- From CirclesPencil.lean
section
/- Direction pencils shared by two projections of the same lifted point set. -/
namespace Circles.Lift
open Coord Inversion
variable {K : Type} [Coord K]

theorem plane_injective {c d : Circle K} {t : K} (h : plane c = mul4 t (plane d)) : c = d := by
  have e : (1 : K) = t * 1 := congrArg (fun z : Space4 K => z.1.2) h
  rw [circle_mul_one] at e
  subst t
  have hc : plus c.center c.center = scale 1 (plus d.center d.center) :=
    congrArg (fun z : Space4 K => z.1.1) h
  rw [scale_one] at hc
  have eq : c.center = d.center :=
    Prod.ext (circle_double_cancel (congrArg Prod.fst hc)) (circle_double_cancel (congrArg Prod.snd hc))
  have er : Q c.center - c.rsq = 1 * (Q d.center - d.rsq) := congrArg Prod.snd h
  rw [circle_one_mul, eq] at er
  have r : c.rsq = d.rsq := by rw [← sub_sub (Q d.center) c.rsq, er, sub_sub]
  cases c; cases d; cases eq; cases r; rfl

theorem scale_zero (t : K) : scale t zero = zero :=
  Prod.ext (circle_mul_zero t) (circle_mul_zero t)

theorem scale_cancel {t : K} (ht : t ≠ 0) {p q : Point K} (h : scale t p = scale t q) : p = q :=
  Prod.ext (circle_cancel_left ht (congrArg Prod.fst h)) (circle_cancel_left ht (congrArg Prod.snd h))

theorem projective_image_inj {p q a : Point K} (hp : p ≠ a) (hq : q ≠ a) {t : K}
    (h : project a (lift p) = mul3 t (project a (lift q))) : p = q := by
  rw [project_image hp, project_image hq] at h
  have e : Q (diff p a) * 1 = t * (Q (diff q a) * 1) := congrArg Prod.snd h
  rw [circle_mul_one, circle_mul_one] at e
  have v : scale (Q (diff p a)) (image a p) =
      scale t (scale (Q (diff q a)) (image a q)) := congrArg Prod.fst h
  rw [scale_scale, ← e] at v
  exact image_inj hp hq (scale_cancel (sq_ne hp) v)

/-- No three distinct lifted points lie on a projective line. -/
theorem no_three {a b p : Point K} (hp : p ≠ a) (hb : b ≠ a) (e : p ≠ b)
    (s t : K) : lift p ≠ add4 (mul4 s (lift a)) (mul4 t (lift b)) := by
  intro h
  have v := congrArg (project a) h
  rw [project_add, project_scale, project_scale, project_center] at v
  have hz (y : Plane3 K) : add3 (mul3 s (zero,0)) y = y := by
    change (plus (scale s zero) y.1,s * 0 + y.2) = y
    rw [scale_zero, circle_mul_zero, circle_zero_add]
    exact Prod.ext (Prod.ext (circle_zero_add _) (circle_zero_add _)) rfl
  rw [hz] at v
  exact e (projective_image_inj hp hb v)

def cross (u v : Point K) : K := u.1 * v.2 - u.2 * v.1
def frame (d z : Point K) : Point K := (cross d z, dot d z)
def reverse (z : Point K) : Point K := (z.1,0 - z.2)
def undo (d v : Point K) : Point K :=
  (d.1 * v.2 - d.2 * v.1, d.2 * v.2 + d.1 * v.1)

theorem cross_self (d : Point K) : cross d d = 0 := by
  unfold cross; rw [circle_mul_comm, circle_sub_self]

theorem cross_plus (d v w : Point K) :
    cross d (plus v w) = cross d v + cross d w := by
  unfold cross plus
  simp only [circle_mul_add, add_sub_pair]

theorem cross_scale (d v : Point K) (t : K) : cross d (scale t v) = t * cross d v := by
  change d.1 * (t * v.2) - d.2 * (t * v.1) = t * (d.1 * v.2 - d.2 * v.1)
  rw [circle_mul_sub, ← circle_mul_assoc, ← circle_mul_assoc d.2, circle_mul_comm d.1 t, circle_mul_comm d.2 t,
    circle_mul_assoc, circle_mul_assoc]

theorem frame_add (d v w : Point K) :
    frame d (plus v w) = plus (frame d v) (frame d w) :=
  Prod.ext (cross_plus d v w) (dot_plus_right d v w)

theorem frame_scale (d v : Point K) (t : K) : frame d (scale t v) = scale t (frame d v) :=
  Prod.ext (cross_scale d v t) (dot_scale_right t d v)

theorem reverse_add (v w : Point K) :
    reverse (plus v w) = plus (reverse v) (reverse w) := by
  apply Prod.ext
  · rfl
  · exact (congrArg (fun x : K => x - (v.2 + w.2)) (circle_add_zero 0).symm).trans
      (add_sub_pair 0 0 v.2 w.2)

theorem reverse_scale (v : Point K) (t : K) : reverse (scale t v) = scale t (reverse v) := by
  apply Prod.ext
  · rfl
  · change 0 - t * v.2 = t * (0 - v.2)
    rw [circle_mul_sub, circle_mul_zero]

theorem reverse_reverse (v : Point K) : reverse (reverse v) = v :=
  Prod.ext rfl (sub_sub 0 v.2)

theorem mul_left_comm (a b c : K) : a * (b * c) = b * (a * c) := by
  rw [← circle_mul_assoc, circle_mul_comm a b, circle_mul_assoc]

theorem mix₁ (a b c : K) : (a + b) - (b - c) = a + c := by
  rw [sub_eq_iff, circle_add_assoc, circle_add_comm c, circle_sub_add_cancel]

theorem mix₂ (a b c : K) : (a + b) + (c - b) = a + c := by
  rw [circle_add_assoc, circle_add_comm b, circle_sub_add_cancel]

theorem undo_frame (d z : Point K) : undo d (frame d z) = scale (Q d) z := by
  apply Prod.ext
  · change d.1 * (d.1 * z.1 + d.2 * z.2) - d.2 * (d.1 * z.2 - d.2 * z.1) =
      (d.1 * d.1 + d.2 * d.2) * z.1
    rw [circle_mul_add, circle_mul_sub, mul_left_comm d.2 d.1, mix₁, circle_add_mul, circle_mul_assoc, circle_mul_assoc]
  · change d.2 * (d.1 * z.1 + d.2 * z.2) + d.1 * (d.1 * z.2 - d.2 * z.1) =
      (d.1 * d.1 + d.2 * d.2) * z.2
    rw [circle_mul_add, circle_mul_sub, mul_left_comm d.2 d.1,
      circle_add_comm (d.1 * (d.2 * z.1)), mix₂, circle_add_comm, circle_add_mul, circle_mul_assoc, circle_mul_assoc]

theorem frame_undo (d z : Point K) : frame d (undo d z) = scale (Q d) z := by
  apply Prod.ext
  · change d.1 * (d.2 * z.2 + d.1 * z.1) - d.2 * (d.1 * z.2 - d.2 * z.1) =
      (d.1 * d.1 + d.2 * d.2) * z.1
    rw [circle_mul_add, circle_mul_sub, circle_add_comm (d.1 * (d.2 * z.2)),
      mul_left_comm d.2 d.1, mix₁, circle_add_mul, circle_mul_assoc, circle_mul_assoc]
  · change d.1 * (d.1 * z.2 - d.2 * z.1) + d.2 * (d.2 * z.2 + d.1 * z.1) =
      (d.1 * d.1 + d.2 * d.2) * z.2
    rw [circle_mul_add, circle_mul_sub, mul_left_comm d.2 d.1, circle_add_comm, mix₂,
      circle_add_comm, circle_add_mul, circle_mul_assoc, circle_mul_assoc]

theorem frame_inj {d v w : Point K} (h : Q d ≠ 0) (e : frame d v = frame d w) : v = w := by
  have hu := congrArg (undo d) e
  rw [undo_frame, undo_frame] at hu
  exact scale_cancel h hu

theorem frame_surj {d : Point K} (h : Q d ≠ 0) (v : Point K) : ∃ z, frame d z = v := by
  refine ⟨scale (inv (Q d)) (undo d v),?_⟩
  rw [frame_scale, frame_undo, scale_scale, circle_inv_mul h, scale_one]

end Circles.Lift

namespace Circles.Lift
open Coord Inversion
variable {K : Type} [Coord K]

/-- A direction in the projected plane based at the image of the other anchor. -/
def ray (a b p : Point K) := diff (image a p) (image a b)

theorem ray_ne_zero {a b p : Point K} (hab : b ≠ a) (ha : p ≠ a) (hb : p ≠ b) :
    ray a b p ≠ zero :=
  fun h => hb (image_inj ha hab ((diff_eq_zero_iff _ _).mp h))

theorem frame_diff (d v w : Point K) : frame d (diff v w) = diff (frame d v) (frame d w) := by
  have h := frame_add d (diff v w) w
  rw [diff_add] at h
  have e (u v w : K) (h : u = v + w) : v = u - w := by rw [h, circle_add_sub]
  exact Prod.ext (e _ _ _ (congrArg Prod.fst h)) (e _ _ _ (congrArg Prod.snd h))

theorem unscale_image {a p : Point K} (h : p ≠ a) :
    scale (Q (diff p a)) (image a p) = diff p a := by
  unfold image invPt Q
  rw [scale_scale, circle_mul_inv (sq_ne h), scale_one]

theorem frame_anchor {a b : Point K} (h : b ≠ a) :
    frame (diff b a) (image a b) = (0,1) := by
  unfold image invPt
  rw [frame_scale]
  apply Prod.ext
  · exact (congrArg (fun x : K => inv (Q (diff b a)) * x) (cross_self _)).trans (circle_mul_zero _)
  · exact circle_inv_mul (sq_ne h)

theorem frame_ray {a b p : Point K} (hab : b ≠ a) (ha : p ≠ a) :
    scale (Q (diff p a)) (frame (diff b a) (ray a b p)) =
    (cross (diff b a) (diff p a), dot (diff b a) (diff p a) - Q (diff p a)) := by
  unfold ray
  rw [frame_diff, scale_diff, ← frame_scale, unscale_image ha, frame_anchor hab]
  apply Prod.ext
  · change cross _ _ - Q (diff p a) * 0 = _
    rw [circle_mul_zero, sub_eq_iff, circle_add_zero]
  · change dot _ _ - Q (diff p a) * 1 = _
    rw [circle_mul_one]

theorem frame_neg (u v w : Point K) (h : plus u v = zero) :
    frame u w = diff zero (frame v w) := by
  have z : frame zero w = zero := by
    unfold frame cross dot zero
    simp only [circle_zero_mul, circle_sub_self, circle_add_zero]
  have ht : plus (frame u w) (frame v w) = zero := by
    rw [← z, ← h]
    apply Prod.ext
    · change (u.1 * w.2 - u.2 * w.1) + (v.1 * w.2 - v.2 * w.1) =
        (u.1 + v.1) * w.2 - (u.2 + v.2) * w.1
      rw [circle_add_mul, circle_add_mul, add_sub_pair]
    · exact (dot_plus u v w).symm
  have hv (x y z : K) (e : x + y = z) : x = z - y := by rw [← e, circle_add_sub]
  exact Prod.ext (hv _ _ _ (congrArg Prod.fst ht)) (hv _ _ _ (congrArg Prod.snd ht))

theorem cross_anchor (a b p : Point K) :
    cross (diff b a) (diff p a) = cross (diff b a) (diff p b) := by
  rw [← diff_chain p b a, cross_plus, cross_self, circle_add_zero]

theorem dot_anchor (a b p : Point K) :
    dot (diff b a) (diff p a) - Q (diff p a) =
      dot (diff a b) (diff p b) - Q (diff p b) := by
  have simple (u v w : Point K) (h : plus u v = w) :
      dot v w - Q w = 0 - dot u w := by
    have he : dot u w + dot v w = Q w := by rw [← dot_plus, h]; rfl
    rw [sub_eq_iff, ← he, ← circle_add_assoc, circle_sub_add_cancel, circle_zero_add]
  rw [simple _ _ _ (diff_chain p b a), simple _ _ _ (diff_chain p a b), dot_comm]

/-- The two lists of eleven direction vectors coincide projectively, after an
    invertible linear change of coordinates and an individual nonzero scaling. -/
theorem common_direction {a b p : Point K} (hab : b ≠ a) (ha : p ≠ a) (hb : p ≠ b) :
    scale (Q (diff p a)) (frame (diff b a) (ray a b p)) =
    scale (Q (diff p b)) (reverse (frame (diff b a) (ray b a p))) := by
  have hn : plus (diff b a) (diff a b) = zero := by
    rw [diff_chain, (diff_eq_zero_iff _ _).mpr rfl]
  rw [frame_ray hab ha, frame_neg _ _ _ hn, ← reverse_scale, scale_diff, scale_zero,
      frame_ray (Ne.symm hab) hb]
  apply Prod.ext
  · have he : cross (diff b a) (diff p b) = 0 - cross (diff a b) (diff p b) :=
      congrArg Prod.fst (frame_neg _ _ (diff p b) hn)
    exact (cross_anchor a b p).trans he
  · exact (dot_anchor a b p).trans (sub_sub 0 _).symm

end Circles.Lift
end

-- From classify.lean
section
-- SPDX-License-Identifier: MIT

/-!
A certificate theorem for the independent enumeration in classify_verify.py.
A block is a triangle, its footprint the three pairs, S the still uncovered
pairs of the complement of the leave. The theorem is generic in the types.
It requires the external verification of each orbit union and its size.
-/
namespace Classify

variable {B E : Type} [DecidableEq B] [DecidableEq E]
variable (U : List B) (f : B → List E)

def Exact (S : List E) (n : Nat) (xs : List B) : Prop :=
  xs ⊆ U ∧ xs.length = n ∧ (xs.flatMap f).Perm S

def options (e : E) (tail : List E) : List B :=
  U.filter fun b => (f b).contains e && (f b).all (e :: tail).contains

def rest (S : List E) (b : B) : List E :=
  S.filter fun e => ! (f b).contains e

def countWays : Nat → List E → Nat
  | 0, [] => 1
  | 0, _ :: _ => 0
  | _+1, [] => 0
  | n+1, e :: tail =>
      ((options U f e tail).map fun b => countWays n (rest f (e :: tail) b)).sum

/-- The fixed target. A list of distinct exact covers of the counted size
accounts for every exact cover, regardless of its order of blocks. -/
def Claim : Prop :=
  ∀ (S : List E) (n : Nat) (rows : List (List B)),
    S.Nodup → (∀ b, b ∈ U → f b ≠ []) →
    (∀ xs, xs ∈ rows → Exact U f S n xs) →
    rows.Pairwise (fun x y => ¬ x.Perm y) →
    countWays U f n S ≤ rows.length →
    ∀ zs, Exact U f S n zs → ∃ xs, xs ∈ rows ∧ zs.Perm xs

def walk : Nat → List E → List (List B)
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | _+1, [] => []
  | n+1, e :: tail =>
      (options U f e tail).flatMap fun b =>
        (walk n (rest f (e :: tail) b)).map (b :: ·)

omit [DecidableEq B] in
theorem walk_length (n : Nat) (S : List E) :
    (walk U f n S).length = countWays U f n S := by
  induction n generalizing S with
  | zero => cases S <;> rfl
  | succ n ih =>
    cases S with
    | nil => rfl
    | cons e t =>
      rw [walk, countWays, List.length_flatMap]
      simp only [List.length_map, ih]

omit [DecidableEq B] in
theorem peel {S : List E} {b : B} {R : List E}
    (hs : S.Nodup) (hp : (f b ++ R).Perm S) :
    R.Perm (rest f S b) := by
  let p := fun e => ! (f b).contains e
  have hd := (List.nodup_append.mp (hp.nodup_iff.mpr hs)).2.2
  have hb : (f b).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simp [p, he]
  have hr : R.filter p = R := by
    apply List.filter_eq_self.mpr
    intro e he
    have hn : e ∉ f b := fun h => hd e h e he rfl
    simp [p, hn]
  have hk := hp.filter p
  rw [List.filter_append, hb, hr, List.nil_append] at hk
  exact hk

theorem walk_complete (nonempty : ∀ b, b ∈ U → f b ≠ [])
    (n : Nat) (S : List E) (hs : S.Nodup) (xs : List B)
    (valid : Exact U f S n xs) :
    ∃ ys, ys ∈ walk U f n S ∧ xs.Perm ys := by
  induction n generalizing S xs with
  | zero =>
    obtain ⟨_, h, p⟩ := valid
    have hz := List.eq_nil_of_length_eq_zero h
    subst xs
    have : S = [] := List.eq_nil_of_length_eq_zero p.length_eq.symm
    subst S
    exact ⟨[], List.mem_cons_self, List.Perm.refl _⟩
  | succ n ih =>
    obtain ⟨hu, hx, hp⟩ := valid
    cases S with
    | nil =>
      obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil xs (by intro h; simp [h] at hx)
      obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil (f b) (nonempty b (hu hb))
      exact False.elim (List.not_mem_nil (hp.subset (List.mem_flatMap.mpr ⟨b,hb,he⟩)))
    | cons e t =>
      obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp (hp.symm.subset List.mem_cons_self)
      have perm := List.perm_cons_erase hb
      have split := (perm.flatMap_right f).symm.trans hp
      rw [List.flatMap_cons] at split
      have option : b ∈ options U f e t := by
        apply List.mem_filter.mpr
        refine ⟨hu hb, Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr he, ?_⟩⟩
        exact List.all_eq_true.mpr fun a ha =>
          List.contains_iff_mem.mpr (split.subset (List.mem_append_left _ ha))
      have sub : Exact U f (rest f (e :: t) b) n (xs.erase b) := by
        refine ⟨fun _ hz => hu (List.mem_of_mem_erase hz), ?_, peel f hs split⟩
        rw [List.length_erase_of_mem hb, hx]
        rfl
      obtain ⟨ys,hy,hperm⟩ := ih _ (hs.filter _) _ sub
      refine ⟨b :: ys, ?_, perm.trans (List.Perm.cons b hperm)⟩
      rw [walk]
      exact List.mem_flatMap.mpr ⟨b,option,List.mem_map.mpr ⟨ys,hy,rfl⟩⟩

theorem distinct_fit (A C : List (List B))
    (d : A.Pairwise fun x y => ¬ x.Perm y)
    (h : ∀ x, x ∈ A → ∃ y, y ∈ C ∧ x.Perm y) :
    A.length ≤ C.length := by
  induction A generalizing C with
  | nil => exact Nat.zero_le _
  | cons a A ih =>
    obtain ⟨y, hy, p⟩ := h a List.mem_cons_self
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp d
    have hh : A.length ≤ (C.erase y).length := by
      apply ih _ h2
      intro x hx
      obtain ⟨z,hz,q⟩ := h x (List.mem_cons_of_mem a hx)
      have ne : z ≠ y := by
        intro eq
        subst z
        exact h1 x hx (p.trans q.symm)
      exact ⟨z, (List.mem_erase_of_ne ne).mpr hz, q⟩
    have hl := List.length_pos_of_mem hy
    rw [List.length_erase_of_mem hy] at hh
    rw [List.length_cons]
    omega

theorem complete : Claim U f := by
  intro S n rows hs hn hr hd hc zs hz
  apply Classical.byContradiction
  intro miss
  have h : (zs :: rows).Pairwise (fun x y => ¬ x.Perm y) :=
    List.pairwise_cons.mpr ⟨fun x hx p => miss ⟨x,hx,p⟩,hd⟩
  have hh := distinct_fit (zs :: rows) (walk U f n S) h (by
    intro x hx
    apply walk_complete U f hn n S hs
    rcases List.mem_cons.mp hx with rfl | mem
    · exact hz
    · exact hr x mem)
  rw [walk_length, List.length_cons] at hh
  omega


end Classify


namespace Classify.Twelve

abbrev V := Fin 12
abbrev Edge := V × V
abbrev Triple := V × V × V

def vs := List.finRange 12
def pairs := vs.flatMap fun i => (vs.filter fun j => i < j).map fun j => (i,j)
def blocks := vs.flatMap fun i =>
  (vs.filter fun j => i < j).flatMap fun j =>
    (vs.filter fun k => j < k).map fun k => (i,j,k)
def sides (b : Triple) : List Edge :=
  [(b.1,b.2.1),(b.1,b.2.2),(b.2.1,b.2.2)]
def touches (v : V) (e : Edge) : Bool := decide (e.1 = v ∨ e.2 = v)
def degree (v : V) (G : List Edge) := (G.filter (touches v)).length
def used (xs : List Triple) := xs.flatMap sides
def Packing (xs : List Triple) := xs ⊆ blocks ∧ (used xs).Nodup
def leave (xs : List Triple) := pairs.filter fun e => ! (used xs).contains e
def complement (G : List Edge) := pairs.filter fun e => ! G.contains e

def LeaveClaim : Prop :=
  ∀ xs : List Triple, Packing xs →
    (leave xs).length + 3*xs.length = 66 ∧
    (∀ v, degree v (leave xs) % 2 = 1) ∧
    xs.length ≤ 20 ∧
    (18 ≤ xs.length → (leave xs).length = 6 ∨
      (leave xs).length = 9 ∨ (leave xs).length = 12) ∧
    Exact blocks sides (complement (leave xs)) xs.length xs

theorem mem_pairs (i j : V) : (i,j) ∈ pairs ↔ i < j := by
  simp [pairs, vs, List.mem_finRange]

theorem mem_blocks (i j k : V) : (i,j,k) ∈ blocks ↔ i < j ∧ j < k := by
  solve
  | simp [blocks, vs, List.mem_finRange]
  | simp [blocks, vs, List.mem_finRange]
    constructor
    · rintro ⟨a,b,hab,c,hbc,rfl,rfl,rfl⟩
      exact ⟨hab,hbc⟩
    · rintro ⟨h1,h2⟩
      exact ⟨i,j,h1,k,h2,rfl,rfl,rfl⟩

set_option maxRecDepth 4096 in
theorem pairs_nodup : pairs.Nodup := by decide +kernel

theorem pairs_length : pairs.length = 66 := by decide +kernel

set_option maxRecDepth 4096 in
theorem pairs_degree : ∀ v : V, degree v pairs = 11 := by decide +kernel

theorem used_subset {xs : List Triple} (h : xs ⊆ blocks) : used xs ⊆ pairs := by
  intro e he
  obtain ⟨⟨i,j,k⟩, ht, ha⟩ := List.mem_flatMap.mp he
  obtain ⟨h1,h2⟩ := (mem_blocks i j k).mp (h ht)
  simp [sides] at ha
  rcases ha with rfl | rfl | rfl
  · exact (mem_pairs _ _).mpr h1
  · exact (mem_pairs _ _).mpr (Fin.lt_trans h1 h2)
  · exact (mem_pairs _ _).mpr h2

theorem used_length (xs : List Triple) : (used xs).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (sides x ++ used xs).length = 3*(xs.length+1)
    rw [List.length_append, ih, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rfl

theorem degree_append (v : V) (G H : List Edge) :
    degree v (G++H) = degree v G + degree v H := by
  simp [degree, List.filter_append]

theorem even_sides (v : V) {b : Triple} (hb : b ∈ blocks) :
    degree v (sides b) % 2 = 0 := by
  obtain ⟨i,j,k⟩ := b
  obtain ⟨h1,h2⟩ := (mem_blocks i j k).mp hb
  have hij := Fin.ne_of_lt h1
  have hjk := Fin.ne_of_lt h2
  have hik := Fin.ne_of_lt (Fin.lt_trans h1 h2)
  by_cases hi : i = v
  · subst v
    simp [sides,degree,touches,hij.symm,hik.symm]
  by_cases hj : j = v
  · subst v
    simp [sides,degree,touches,hij,hjk.symm]
  by_cases hk : k = v
  · subst v
    simp [sides,degree,touches,hik,hjk]
  simp [sides,degree,touches,hi,hj,hk]

theorem even_used (v : V) {xs : List Triple} (h : xs ⊆ blocks) :
    degree v (used xs) % 2 = 0 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change degree v (sides b ++ used xs) % 2 = 0
    rw [degree_append]
    have ha := even_sides v (h List.mem_cons_self)
    have hr := ih (fun _ ht => h (List.mem_cons_of_mem _ ht))
    omega

theorem split {xs : List Triple} (h : Packing xs) :
    (used xs ++ leave xs).Perm pairs := by
  have hp := List.filter_append_perm (used xs).contains pairs
  have hq : (used xs).Perm (pairs.filter (used xs).contains) := by
    apply (List.perm_ext_iff_of_nodup h.2 (pairs_nodup.filter _)).mpr
    intro e
    simp only [List.mem_filter, List.contains_iff_mem]
    exact ⟨fun he => ⟨used_subset h.1 he, he⟩,And.right⟩
  exact (hq.append_right _).trans hp

theorem leave_odd {xs : List Triple} (h : Packing xs) (v : V) :
    degree v (leave xs) % 2 = 1 := by
  have hp : degree v (used xs ++ leave xs) = 11 :=
    ((split h).filter (touches v)).length_eq.trans (pairs_degree v)
  rw [degree_append] at hp
  have hu := even_used v h.1
  omega

theorem exact_for_leave {xs : List Triple} (h : Packing xs) :
    Exact blocks sides (complement (leave xs)) xs.length xs := by
  refine ⟨h.1,rfl,?_⟩
  apply (List.perm_ext_iff_of_nodup h.2 (pairs_nodup.filter _)).mpr
  intro e
  change e ∈ used xs ↔ _
  by_cases he : e ∈ pairs
  · simp [leave,he]
  · have hu : e ∉ used xs := fun hx => he (used_subset h.1 hx)
    simp [he,hu]



def weight (vs' : List V) (G : List Edge) :=
  (vs'.map fun v => degree v G).sum

theorem weight_lb (L : List V) (G : List Edge) (h : ∀ v, degree v G % 2 = 1) :
    L.length ≤ weight L G := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons v L ih =>
    change L.length+1 ≤ degree v G + weight L G
    have := h v
    omega

theorem weight_add (L : List V) (G H : List Edge) :
    weight L (G ++ H) = weight L G + weight L H := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    change degree v (G ++ H) + weight L (G ++ H) =
      (degree v G + weight L G) + (degree v H + weight L H)
    rw [degree_append,ih]
    omega

set_option maxRecDepth 4096 in
theorem weight_single : ∀ a b : V, a < b → weight vs [(a,b)] = 2 := by decide +kernel

theorem weight_eq {G : List Edge} (h : G ⊆ pairs) : weight vs G = 2*G.length := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    obtain ⟨a,b⟩ := e
    have he := (mem_pairs _ _).mp (h List.mem_cons_self)
    change weight vs ([(a,b)] ++ G) = 2*(G.length+1)
    rw [weight_add,weight_single a b he,ih (fun _ hm => h (List.mem_cons_of_mem _ hm))]
    omega

theorem leave_claim : LeaveClaim := by
  intro xs h
  have hc := (split h).length_eq
  rw [List.length_append,used_length,pairs_length] at hc
  have hb := weight_lb vs (leave xs) (leave_odd h)
  have hsub : leave xs ⊆ pairs := fun _ he => (List.mem_filter.mp he).1
  rw [weight_eq hsub] at hb
  have hv : vs.length = 12 := by decide +kernel
  rw [hv] at hb
  refine ⟨?_, leave_odd h, ?_,?_,exact_for_leave h⟩ <;> omega

theorem triangular_certificate (S : List Edge) (n : Nat) (rows : List (List Triple))
    (hs : S.Nodup)
    (hr : ∀ xs, xs ∈ rows → Exact blocks sides S n xs)
    (hd : rows.Pairwise fun x y => ¬ x.Perm y)
    (hc : countWays blocks sides n S ≤ rows.length) :
    ∀ zs, Exact blocks sides S n zs → ∃ xs, xs ∈ rows ∧ zs.Perm xs :=
  complete blocks sides S n rows hs (fun _ _ => by simp [sides]) hr hd hc


end Classify.Twelve

namespace Classify.Twelve

/-- The sole 12-edge odd leave absent from the representative tables,
up to vertex permutations. The star center is placed first for the pivot. -/
def void18 : List Edge :=
  [(0,7), (0,8), (0,9), (0,10), (0,11), (1,2), (1,3), (1,4), (2,3),
   (2,4), (3,4), (5,6)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem void_count : countWays blocks sides 18 (complement void18) = 0 := by
  decide +kernel

theorem void_impossible (xs : List Triple) :
    ¬ Exact blocks sides (complement void18) 18 xs := by
  intro h
  have c := triangular_certificate (complement void18) 18 []
    (pairs_nodup.filter _) (by simp) (by simp) (by simp [void_count]) xs h
  simp at c


end Classify.Twelve

theorem List.Nodup.circle_getElem_inj {α : Type} {i j : Nat} {xs : List α}
    (h : xs.Nodup) {hi : i < xs.length} {hj : j < xs.length} :
    xs[i] = xs[j] ↔ i = j := by
  constructor
  · intro he
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact False.elim ((List.pairwise_iff_getElem.mp h i j hi hj hlt) he)
    · exact heq
    · exact False.elim ((List.pairwise_iff_getElem.mp h j i hj hi hgt) he.symm)
  · intro heq
    subst j
    rfl
end

-- From orchard.lean
section
/- SPDX-License-Identifier: MIT
   A kernel check for orientation obstructions to real orchard configurations. -/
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
  rw [circle_mul_comm, circle_sub_self]

theorem cross_reverse (p q : Point K) : cross p q + cross q p = 0 := by
  unfold cross
  rw [circle_mul_comm q.1, circle_mul_comm q.2, circle_sub_sub_chain, circle_sub_self]

theorem sub_plus_sub (a b c d : K) : (a-b)+(c-d) = (a+c)-(b+d) := by
  apply circle_add_cancel_right (c := b+d)
  rw [circle_sub_add_cancel, circle_add_assoc, circle_add_comm b d, ← circle_add_assoc (c-d), circle_sub_add_cancel,
      circle_add_comm c b, ← circle_add_assoc, circle_sub_add_cancel]

theorem cross_plus (p q r : Point K) : cross (plus p q) r = cross p r + cross q r := by
  unfold cross plus
  simp only [circle_add_mul, sub_plus_sub]

theorem cross_plus_right (p q r : Point K) : cross p (plus q r) = cross p q + cross p r := by
  unfold cross plus
  simp only [circle_mul_add, sub_plus_sub]

theorem cross_zero (p : Point K) : cross (zero : Point K) p = 0 := by
  unfold cross zero
  simp only [circle_zero_mul, circle_sub_self]

theorem det_rev (a b c : Point K) : det a b c + det b a c = 0 := by
  unfold det
  rw [← diff_chain c a b, cross_plus_right, cross_self, circle_add_zero,
      ← cross_plus, diff_chain]
  have h : diff b b = zero := Prod.ext (circle_sub_self _) (circle_sub_self _)
  rw [h, cross_zero]

theorem det_rev2 (a b c : Point K) : det a b c + det a c b = 0 :=
  cross_reverse _ _

theorem cross_factor (p q : Point K) (h : cross p q = 0) :
    ∀ r : Point K, p.1 * cross q r = q.1 * cross p r ∧
                   p.2 * cross q r = q.2 * cross p r := by
  intro r
  have e := (circle_sub_eq_zero_iff _ _).mp h
  unfold cross
  rw [circle_mul_sub, circle_mul_sub q.1, circle_mul_sub p.2, circle_mul_sub q.2]
  simp only [← circle_mul_assoc]
  rw [e, circle_mul_comm p.2 q.1, circle_mul_comm p.1 q.1, circle_mul_comm p.2 q.2, circle_mul_comm q.2 p.1, e]
  rw [circle_mul_comm p.2 q.1]
  exact ⟨rfl,rfl⟩

theorem products (u v x y a b : K)
    (ha : a ≠ 0) (c : a * x = b * u) (d : a * y = b * v) :
    u * y = v * x := by
  apply circle_cancel_left ha
  rw [circle_mul_comm u, circle_mul_comm v, ← circle_mul_assoc, ← circle_mul_assoc, c, d, circle_mul_assoc, circle_mul_assoc,
      circle_mul_comm v u]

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
end

-- From orchard_verify.lean
section
/- SPDX-License-Identifier: MIT -/
namespace Orchard
open Circles Circles.Coord Circles.Inversion

variable {K : Type} [Coord K]

/-- Alternating determinant sign in terms of one bit per sorted triple. -/
def atom (a b c : V) : Nat :=
  if a < b then
    if b < c then basis (idx a b c)
    else if a < c then basis 0 ^^^ basis (idx a c b)
    else basis (idx c a b)
  else
    if a < c then basis 0 ^^^ basis (idx b a c)
    else if b < c then basis (idx b c a)
    else basis 0 ^^^ basis (idx c b a)

def orient (s : Sign K) (p : V → Point K) (a b c : V) :=
  s.bit (det (p a) (p b) (p c))

theorem opposite (s : Sign K) {x y : K} (nz : x ≠ 0) (e : x+y=0) :
    y ≠ 0 ∧ s.bit y = !(s.bit x) := by
  refine ⟨?_, s.neg _ _ nz e⟩
  intro h
  rw [h, circle_add_zero] at e
  exact nz e

theorem atom_sound (s : Sign K) (p : V → Point K) (a b c : V)
    (hn : det (p a) (p b) (p c) ≠ 0) :
    eval (orient s p) (atom a b c) = orient s p a b c := by
  obtain ⟨h1,e1⟩ := opposite s hn (det_rev _ _ _)
  obtain ⟨h2,e2⟩ := opposite s hn (det_rev2 _ _ _)
  obtain ⟨h3,e3⟩ := opposite s h1 (det_rev2 _ _ _)
  obtain ⟨_,e4⟩ := opposite s h2 (det_rev _ _ _)
  obtain ⟨_,e5⟩ := opposite s h3 (det_rev _ _ _)
  unfold atom
  split <;> split <;> try split
  all_goals simp only [eval_xor, eval_basis, eval_one, orient, e1,e2,e3,e4,e5,
    Bool.true_xor, Bool.not_not]

def validRow (T : List Triple) (r : Row) : Prop :=
  let (a,b,c,i,j) := r
  ((a,b,c) ∈ T ∨ (b,a,c) ∈ T) ∧ a≠c ∧
    ¬(i=a ∨ i=b ∨ i=c) ∧ ¬(j=a ∨ j=b ∨ j=c)

instance (T : List Triple) (r : Row) : Decidable (validRow T r) := by
  change Decidable (((r.1,r.2.1,r.2.2.1) ∈ T ∨ (r.2.1,r.1,r.2.2.1) ∈ T) ∧ r.1≠r.2.2.1 ∧
    ¬(r.2.2.2.1=r.1 ∨ r.2.2.2.1=r.2.1 ∨ r.2.2.2.1=r.2.2.1) ∧ ¬(r.2.2.2.2=r.1 ∨ r.2.2.2.2=r.2.1 ∨ r.2.2.2.2=r.2.2.1))
  infer_instance

def row (r : Row) : Nat :=
  let (a,b,c,i,j) := r
  (atom a b i ^^^ atom a c j) ^^^ (atom a b j ^^^ atom a c i)

theorem row_sound (s : Sign K) {p : V → Point K} {T : List Triple}
    (hd : Distinct p) (h : Realizes p T) (r : Row) (hr : validRow T r) :
    eval (orient s p) (row r) = false := by
  obtain ⟨a,b,c,i,j⟩ := r
  obtain ⟨ht,hac,hi,hj⟩ := hr
  have habc := (h a b c ht c).mpr (Or.inr (Or.inr rfl))
  have hai := mt (h a b c ht i).mp hi
  have haj := mt (h a b c ht j).mp hj
  have prod := det_product _ _ _ _ (p j) habc hai
  have ac_nz (u : V) (hu : det (p a) (p b) (p u) ≠ 0) :
      det (p a) (p c) (p u) ≠ 0 := by
    have h2 : det (p a) (p c) (p b) = 0 := by
      have e := det_rev2 (p a) (p b) (p c)
      rw [habc, circle_zero_add] at e
      exact e
    intro e
    have fac := cross_factor (diff (p c) (p a)) (diff (p b) (p a)) h2
      (diff (p u) (p a))
    unfold det at e hu
    rw [e, circle_mul_zero, circle_mul_zero] at fac
    have h1 := circle_cancel_right hu (fac.1.trans (circle_zero_mul _).symm)
    have h2' := circle_cancel_right hu (fac.2.trans (circle_zero_mul _).symm)
    have he : p c = p a := Prod.ext ((circle_sub_eq_zero_iff _ _).mp h1)
      ((circle_sub_eq_zero_iff _ _).mp h2')
    exact hac (hd _ _ he).symm
  have hci := ac_nz i hai
  have hcj := ac_nz j haj
  change eval _ ((atom a b i ^^^ atom a c j) ^^^ (atom a b j ^^^ atom a c i)) = false
  rw [eval_xor, eval_xor, eval_xor, atom_sound _ _ _ _ _ hai, atom_sound _ _ _ _ _ hcj,
      atom_sound _ _ _ _ _ haj, atom_sound _ _ _ _ _ hci]
  unfold orient
  rw [← s.mul _ _ hai hcj, ← s.mul _ _ haj hci, prod, Bool.xor_self]

def total : List Row → Nat
  | [] => 0
  | r :: rs => row r ^^^ total rs

def check (T : List Triple) (rs : List Row) : Bool :=
  rs.all (fun r => decide (validRow T r)) && (total rs == basis 0)

theorem impossible (T : List Triple) (rs : List Row) (good : check T rs = true) :
    Claim T := by
  intro K _ s p hd h
  simp only [check, Bool.and_eq_true_iff, beq_iff_eq] at good
  obtain ⟨ok,z⟩ := good
  have sound (u : List Row) (hu : ∀ r ∈ u, decide (validRow T r) = true) :
      eval (orient s p) (total u) = false := by
    induction u with
    | nil => exact parity_zero _ _
    | cons r t ih =>
      have hr := of_decide_eq_true (hu r (List.mem_cons.mpr (Or.inl rfl)))
      rw [total, eval_xor, row_sound s hd h r hr,
        ih (fun y hy => hu y (List.mem_cons.mpr (Or.inr hy)))]
      rfl
  have bad := sound rs (List.all_eq_true.mp ok)
  rw [z, eval_one] at bad
  contradiction

end Orchard
end

-- From orchard20.lean
section
/- SPDX-License-Identifier: MIT -/
namespace Orchard
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t1 : List Triple := [
    (0,1,2),(0,3,4),(0,5,7),(0,8,9),(0,10,11),
    (1,3,5),(1,4,6),(1,8,10),(1,9,11),(2,3,7),
    (2,4,9),(2,5,10),(2,6,11),(3,6,10),(3,8,11),
    (4,5,8),(4,7,11),(5,6,9),(6,7,8),(7,9,10)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def cert1 : List Row := [
    (0,1,2,3,4),(0,1,2,3,5),(0,1,2,3,8),(0,1,2,3,11),(1,0,2,3,4),
    (1,0,2,3,6),(0,3,4,1,9),(0,8,9,1,3),(8,0,9,1,2),(0,10,11,1,3),
    (0,10,11,1,6),(10,0,11,1,2),(1,3,5,0,4),(1,3,5,0,6),(1,3,5,0,9),
    (1,4,6,0,3),(1,4,6,0,10),(1,4,6,0,11),(1,8,10,0,3),(1,8,10,0,4),
    (1,8,10,0,11),(1,9,11,0,3),(1,9,11,0,4),(1,9,11,0,8),(2,4,9,0,5),
    (2,4,9,0,8),(4,2,9,0,1),(2,5,10,0,11),(2,6,11,0,5),(6,2,11,0,1),
    (3,6,10,0,1),(6,3,10,0,1),(3,8,11,0,1),(4,5,8,0,1),(4,5,8,0,2),
    (5,6,9,0,1),(5,6,9,0,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem forbid1 : Claim t1 := impossible t1 cert1 (by rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t2 : List Triple := [
    (0,1,2),(0,3,4),(0,5,7),(0,8,9),(0,10,11),
    (1,3,5),(1,4,6),(1,8,10),(1,9,11),(2,3,10),
    (2,4,5),(2,6,9),(2,7,11),(3,6,11),(3,7,8),
    (4,7,9),(4,8,11),(5,6,8),(5,9,10),(6,7,10)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def cert2 : List Row := [
    (0,1,2,3,6),(0,1,2,3,7),(0,1,2,3,9),(0,1,2,3,10),(0,1,2,3,11),
    (1,0,2,3,4),(1,0,2,3,6),(1,0,2,3,7),(1,0,2,3,8),(0,3,4,1,6),
    (0,3,4,1,7),(0,3,4,1,8),(0,3,4,1,11),(3,0,4,1,7),(0,5,7,1,8),
    (0,5,7,1,9),(0,8,9,1,5),(0,8,9,1,11),(0,10,11,1,8),(1,4,6,0,3),
    (1,4,6,0,9),(4,1,6,0,2),(8,1,10,0,2),(1,9,11,0,3),(1,9,11,0,7),
    (9,1,11,0,3),(2,3,10,0,8),(2,6,9,0,4),(6,2,9,0,1),(6,2,9,0,3),
    (2,7,11,0,3),(7,2,11,0,1),(7,2,11,0,4),(3,6,11,0,1),(3,6,11,0,2),
    (3,6,11,0,9),(3,7,8,0,2),(7,3,8,0,4),(4,7,9,0,1),(4,7,9,0,2),
    (7,4,9,0,1),(4,8,11,0,7)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem forbid2 : Claim t2 := impossible t2 cert2 (by rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t3 : List Triple := [
    (0,1,2),(0,3,4),(0,5,7),(0,8,9),(0,10,11),
    (1,3,5),(1,4,6),(1,8,10),(1,9,11),(2,3,6),
    (2,4,11),(2,5,10),(2,7,9),(3,7,10),(3,8,11),
    (4,5,9),(4,7,8),(5,6,8),(6,7,11),(6,9,10)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def cert3 : List Row := [
    (0,1,2,3,4),(0,1,2,3,6),(0,3,4,1,7),(0,3,4,1,8),(0,3,4,1,9),
    (0,3,4,1,11),(3,0,4,1,2),(5,0,7,1,4),(0,8,9,1,3),(0,10,11,1,3),
    (1,3,5,0,6),(1,3,5,0,7),(1,3,5,0,8),(1,4,6,0,3),(4,1,6,0,2),
    (4,1,6,0,5),(1,8,10,0,3),(1,9,11,0,4),(2,3,6,0,4),(4,2,11,0,1),
    (3,7,10,0,1),(4,5,9,0,1),(4,7,8,0,5),(5,6,8,0,1),(5,6,8,0,4)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem forbid3 : Claim t3 := impossible t3 cert3 (by rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t4 : List Triple := [
    (0,1,2),(0,3,4),(0,5,7),(0,8,9),(0,10,11),
    (1,3,5),(1,4,6),(1,8,10),(1,9,11),(2,3,7),
    (2,4,11),(2,5,10),(2,6,9),(3,6,10),(3,8,11),
    (4,5,9),(4,7,8),(5,6,8),(6,7,11),(7,9,10)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def cert4 : List Row := [
    (0,1,2,3,4),(0,1,2,3,5),(0,1,2,3,7),(1,0,2,3,4),(0,3,4,1,6),
    (0,3,4,1,7),(0,3,4,1,8),(0,3,4,1,9),(0,3,4,1,11),(0,5,7,1,3),
    (5,0,7,1,2),(5,0,7,1,4),(0,8,9,1,3),(0,10,11,1,3),(1,3,5,0,6),
    (1,3,5,0,8),(3,1,5,0,2),(4,1,6,0,5),(1,8,10,0,3),(1,9,11,0,4),
    (2,3,7,0,5),(4,2,11,0,1),(3,6,10,0,1),(4,5,9,0,1),(4,7,8,0,5),
    (5,6,8,0,1),(5,6,8,0,4)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem forbid4 : Claim t4 := impossible t4 cert4 (by rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def t5 : List Triple := [
    (0,1,2),(0,3,4),(0,5,7),(0,8,9),(0,10,11),
    (1,3,5),(1,4,6),(1,8,11),(1,9,10),(2,3,6),
    (2,4,11),(2,5,10),(2,7,9),(3,7,11),(3,8,10),
    (4,5,9),(4,7,8),(5,6,8),(6,7,10),(6,9,11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def cert5 : List Row := [
    (0,1,2,3,4),(0,1,2,3,6),(0,1,2,3,9),(0,1,2,3,10),(1,0,2,3,4),
    (1,0,2,3,9),(0,3,4,1,8),(0,3,4,1,9),(0,3,4,1,11),(3,0,4,1,2),
    (0,5,7,1,8),(0,5,7,1,9),(5,0,7,1,2),(5,0,7,1,4),(0,8,9,1,3),
    (0,8,9,1,5),(0,8,9,1,10),(0,10,11,1,3),(1,3,5,0,6),(1,3,5,0,8),
    (1,4,6,0,3),(1,8,11,0,3),(1,8,11,0,4),(1,8,11,0,7),(9,1,10,0,2),
    (2,3,6,0,5),(2,4,11,0,3),(2,4,11,0,7),(4,2,11,0,1),(2,5,10,0,3),
    (2,5,10,0,8),(2,5,10,0,9),(2,7,9,0,5),(7,2,9,0,4),(3,7,11,0,1),
    (3,7,11,0,2),(7,3,11,0,1),(7,3,11,0,2),(3,8,10,0,2),(8,3,10,0,2),
    (4,5,9,0,7),(4,7,8,0,1),(7,4,8,0,1),(5,6,8,0,1),(5,6,8,0,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem forbid5 : Claim t5 := impossible t5 cert5 (by rfl)

end Orchard
end

-- From orchardClassified.lean
section
/- SPDX-License-Identifier: MIT -/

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
    rw [hc, circle_zero_add] at r
    exact r
  have fac := cross_factor (diff c a) (diff b a) rev (diff x a)
  unfold det at hx ⊢
  rw [hx, circle_mul_zero, circle_mul_zero] at fac
  by_cases h : cross (diff b a) (diff x a) = 0
  · exact h
  have hx1 := circle_cancel_right h (fac.1.trans (circle_zero_mul _).symm)
  have hx2 := circle_cancel_right h (fac.2.trans (circle_zero_mul _).symm)
  exact (hne (Prod.ext ((circle_sub_eq_zero_iff _ _).mp hx1) ((circle_sub_eq_zero_iff _ _).mp hx2))).elim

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
    · intro t; rw [t, circle_add_zero] at r; exact r
    · intro t; rw [t, circle_zero_add] at r; exact r
  rw [e,h.2.2.2]
  grind

theorem Listed.turn {p : V → Point K} {a b c : V}
    (h : Listed p a b c) (hd : Distinct p) : Listed p a c b := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, ?_⟩
  have hc := (h.2.2.2 c).mpr (Or.inr (Or.inr rfl))
  have hb := det_rev2 (p a) (p b) (p c)
  rw [hc, circle_zero_add] at hb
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

end Orchard
end

-- From CirclesOrientation.lean
section
/- Converting arbitrary real coordinates to the finite packing convention.
   This module targets Lean 4.36, which supplies List.finRange in core. -/
namespace Circles.Orientation
open Coord Inversion Classify.Twelve
variable {K : Type} [Coord K] {n m : Nat}

theorem line_det_iff {a b N : Point K} (h : a ≠ b) (ha : dot a N = 1) (hb : dot b N = 1)
    (z : Point K) : _root_.Orchard.det a b z = 0 ↔ dot z N = 1 := by
  let δ := a.1 * b.2 - b.1 * a.2
  have h₂ : δ * N.2 = a.1 - b.1 := cross_mul ha hb
  have h₁ : δ * N.1 = b.2 - a.2 := by
    unfold dot at ha hb
    rw [circle_add_comm] at ha hb
    have v := cross_mul hb ha
    rw [circle_mul_comm b.2 a.1, circle_mul_comm a.2 b.1] at v
    exact v
  have hd : δ ≠ 0 := by
    intro he
    rw [he,circle_zero_mul] at h₁ h₂
    exact h (Prod.ext ((circle_sub_eq_zero_iff _ _).mp h₂.symm) ((circle_sub_eq_zero_iff _ _).mp h₁.symm).symm)
  let w := diff z a
  have hv : (b.1-a.1) * w.2 + δ * dot w N = (b.2-a.2) * w.1 := by
    rw [dot_comm]
    unfold dot
    rw [circle_mul_add, ← circle_mul_assoc, ← circle_mul_assoc δ N.2, h₁, h₂,
        circle_add_comm ((b.2-a.2)*w.1), ← circle_add_assoc, ← circle_add_mul, circle_sub_sub_chain, circle_sub_self,
        circle_zero_mul, circle_zero_add]
  change (b.1-a.1) * w.2 - (b.2-a.2) * w.1 = 0 ↔ _
  rw [circle_sub_eq_zero_iff, ← hv]
  have he : dot w N = dot z N - 1 := by rw [show w = diff z a from rfl, Lift.dot_sub, ha]
  constructor
  · intro e
    have hz := circle_add_cancel_left ((circle_add_zero _).trans e)
    have hs := circle_cancel_left hd (hz.symm.trans (circle_mul_zero _).symm)
    exact (circle_sub_eq_zero_iff _ _).mp (he.symm.trans hs)
  · intro e
    rw [he, e, circle_sub_self, circle_mul_zero, circle_add_zero]

noncomputable def test (p : Prop) : Bool := @decide p (Classical.propDecidable p)
theorem test_iff (p : Prop) : test p = true ↔ p := by
  unfold test; exact @decide_eq_true_iff p (Classical.propDecidable p)

noncomputable def indices (p : Fin n → Prop) : List (Fin n) :=
  (List.finRange n).filter (fun i => test (p i))

theorem mem_indices {p : Fin n → Prop} {i : Fin n} : i ∈ indices p ↔ p i := by
  simp [indices,List.mem_finRange,test_iff]

theorem nodup_indices (p : Fin n → Prop) : (indices p).Nodup :=
  (List.nodup_finRange n).filter _

theorem indices_count (p : Fin n → Prop) : (indices p).length = count p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : count p = bit (p 0) + count (fun i => p i.succ) := rfl
    rw [h, ← ih]
    unfold indices
    rw [List.finRange_succ, List.filter_cons, List.filter_map]
    by_cases e : p 0
    · rw [if_pos ((test_iff _).mpr e), List.length_cons, List.length_map, bit_yes e, Nat.add_comm]
      rfl
    · rw [if_neg (fun ht => e ((test_iff _).mp ht)), List.length_map, bit_no e, Nat.zero_add]
      rfl

/-- Labels are a bijection to exactly the selected twelve points. -/
structure Label (p : Fin n → Prop) where
  index : V → Fin n
  inj : Distinct index
  mem : ∀ i, p (index i)
  onto : ∀ a, p a → ∃ i, index i = a

theorem label_exists {p : Fin n → Prop} (hp : count p = 12) : Nonempty (Label p) := by
  have h := (indices_count p).trans hp
  let f (i : V) := (indices p).get (i.cast h.symm)
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro i j he
    unfold f at he
    rw [List.get_eq_getElem, List.get_eq_getElem, List.Nodup.circle_getElem_inj (nodup_indices p)] at he
    exact Fin.ext he
  · intro i
    exact mem_indices.mp (List.get_mem _ _)
  · intro a ha
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (mem_indices.mpr ha)
    exact ⟨i.cast h, hi⟩

theorem Label.count_reindex {p : Fin n → Prop} (e : Label p) (r : Fin n → Prop) :
    count (fun i => r (e.index i)) = count (fun a => p a ∧ r a) := by
  let L := indices (fun i => r (e.index i))
  have hn : (L.map e.index).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun {i j} hne he => hne (e.inj i j he))
      (nodup_indices _))
  have h : (L.map e.index).Perm (indices (fun a => p a ∧ r a)) := by
    apply (List.perm_ext_iff_of_nodup hn (nodup_indices _)).mpr
    intro a
    rw [List.mem_map, mem_indices]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨e.mem i,(mem_indices (p := fun i => r (e.index i))).mp hi⟩
    · rintro ⟨hp,hr⟩
      obtain ⟨i,rfl⟩ := e.onto _ hp
      exact ⟨i,mem_indices.mpr hr,rfl⟩
  have hh := h.length_eq
  rw [List.length_map] at hh
  exact (indices_count _).symm.trans (hh.trans (indices_count _))

def marked (t : Triple) (i : V) := i = t.1 ∨ i = t.2.1 ∨ i = t.2.2

theorem triple_exists (r : V → Prop) (h : count r = 3) :
    ∃ t : Triple, t ∈ blocks ∧ ∀ i, r i ↔ marked t i := by
  have hl := (indices_count r).trans h
  have hp : (indices r).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have ht : ∃ a b c, indices r = [a,b,c] := by
    generalize indices r = L at hl ⊢
    cases L with
    | nil => simp at hl
    | cons a as =>
      cases as with
      | nil => simp at hl
      | cons b bs =>
        cases bs with
        | nil => simp at hl
        | cons c cs =>
          cases cs with
          | nil => exact ⟨a,b,c,rfl⟩
          | cons => simp at hl
  obtain ⟨a,b,c,he⟩ := ht
  rw [he] at hp
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hp
  refine ⟨(a,b,c), (mem_blocks _ _ _).mpr ⟨hp.1 b (Or.inl rfl), hp.2.1 c rfl⟩,?_⟩
  intro i
  rw [← mem_indices (p := r) (i := i), he]
  simp [marked]

end Circles.Orientation

namespace Circles.Orientation
open Classify.Twelve
variable {K : Type} [Coord K] {n m : Nat}

theorem block_info {t : Triple} (ht : t ∈ blocks) :
    (sides t).Nodup ∧ ∀ e ∈ sides t, e.1 ≠ e.2 ∧ marked t e.1 ∧ marked t e.2 := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨ha,hb⟩ := (mem_blocks _ _ _).mp ht
  have hab := Fin.ne_of_lt ha
  have hbc := Fin.ne_of_lt hb
  have hac := Fin.ne_of_lt (Fin.lt_trans ha hb)
  constructor
  · simp [sides,hab,hbc]
  · intro e he
    simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [marked,hab,hbc,hac]

theorem table {p : Fin n → Prop} {s : Fin m → Prop} {r : Fin n → Fin m → Prop}
    (sys : TripleSystem p s r) (e : Label p) :
    ∃ T : List Triple, Packing T ∧ T.length = count s ∧
      (∀ t ∈ T, ∃ j, s j ∧ ∀ i, r (e.index i) j ↔ marked t i) ∧
      (∀ j, s j → ∃ t ∈ T, ∀ i, r (e.index i) j ↔ marked t i) := by
  have ht : ∀ j, ∃ t, s j → t ∈ blocks ∧ ∀ i, r (e.index i) j ↔ marked t i := by
    intro j
    by_cases hj : s j
    · have hc := (e.count_reindex (fun i => r i j)).trans (sys.three j hj)
      obtain ⟨t,h⟩ := triple_exists _ hc
      exact ⟨t,fun _ => h⟩
    · exact ⟨(0,0,0),fun hs => False.elim (hj hs)⟩
  obtain ⟨t,ht⟩ := Classical.skolem.mp ht
  let T := (indices s).map t
  have all : T ⊆ blocks := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact (ht j (mem_indices.mp hj)).1
  refine ⟨T,⟨all,?_⟩,(List.length_map _).trans (indices_count s),?_,?_⟩
  · unfold used
    rw [List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    refine ⟨fun a ha => (block_info (all ha)).1,?_⟩
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (nodup_indices s)
    intro j k hj hk hne E hE F hF he
    subst F
    have sj := mem_indices.mp hj
    have sk := mem_indices.mp hk
    have i₁ := (block_info (ht j sj).1).2 E hE
    have i₂ := (block_info (ht k sk).1).2 E hF
    exact hne (sys.linear (e.index E.1) (e.index E.2) j k (e.mem _) (e.mem _)
      (fun h => i₁.1 (e.inj _ _ h)) sj sk
      (((ht j sj).2 _).mpr i₁.2.1) (((ht j sj).2 _).mpr i₁.2.2)
      (((ht k sk).2 _).mpr i₂.2.1) (((ht k sk).2 _).mpr i₂.2.2))
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact ⟨j,mem_indices.mp hj,(ht j (mem_indices.mp hj)).2⟩
  · intro j hj
    exact ⟨t j,List.mem_map.mpr ⟨j,mem_indices.mpr hj,rfl⟩,(ht j hj).2⟩

/-- Any selected system of exact triples yields a packing in the concrete
    enumerator's convention, on the same set of relabelled points. -/
theorem from_lines {x : Fin n → Point K} {N : Fin m → Point K}
    {p : Fin n → Prop} {s : Fin m → Prop}
    (hp : count p = 12) (hx : UniqueOn x p) (hn : UniqueOn N s)
    (ht : ∀ j, s j → count (fun i => p i ∧ dot (x i) (N j) = 1) = 3) :
    ∃ (e : Label p) (T : List Triple), Packing T ∧ T.length = count s ∧
      Distinct (fun i => x (e.index i)) ∧ _root_.Orchard.Realizes (fun i => x (e.index i)) T := by
  obtain ⟨e⟩ := label_exists hp
  obtain ⟨T,hT,hl,hr,_⟩ := table (TripleSystem.of_lines hp hx hn ht) e
  have hd : Distinct (fun i => x (e.index i)) :=
    fun i j he => e.inj _ _ (hx _ _ (e.mem i) (e.mem j) he)
  refine ⟨e,T,hT,hl,hd,?_⟩
  intro a b c hab i
  have helper (a b c : V) (h : (a,b,c) ∈ T) :
      a ≠ b ∧ ∃ j, ∀ i, dot (x (e.index i)) (N j) = 1 ↔ i = a ∨ i = b ∨ i = c := by
    obtain ⟨j,_,hj⟩ := hr _ h
    exact ⟨Fin.ne_of_lt ((mem_blocks _ _ _).mp (hT.1 h)).1,j,hj⟩
  rcases hab with he | he
  · obtain ⟨hne,j,hj⟩ := helper a b c he
    exact (line_det_iff (fun he => hne (hd a b he)) ((hj a).mpr (Or.inl rfl))
      ((hj b).mpr (Or.inr (Or.inl rfl))) _).trans (hj i)
  · obtain ⟨hne,j,hj⟩ := helper b a c he
    apply (line_det_iff (fun he => hne (hd b a he.symm)) ((hj a).mpr (Or.inr (Or.inl rfl)))
      ((hj b).mpr (Or.inl rfl)) _).trans
    rw [hj,or_left_comm]

/-- Exclusion of the twenty-line packings. -/
def Classified20 : Prop :=
  ∀ xs, Packing xs → xs.length = 20 → _root_.Orchard.Claim xs

theorem orchard19 (sign : _root_.Orchard.Sign K) (closed : Classified20) : Circles.Orchard K 19 := by
  intro n m x p N s hp hx hn ht
  obtain ⟨e,T,pack,hL,hd,hr⟩ := from_lines hp hx hn ht
  have hu := (Classify.Twelve.leave_claim T pack).2.2.1
  have he : T.length ≠ 20 := fun h => closed T pack h K sign _ hd hr
  omega

theorem upper_of_classified (sign : _root_.Orchard.Sign K) (closed : Classified20) :
    Upper K 61 := upper61 (orchard19 sign closed)

theorem two_high_of_classified (sign : _root_.Orchard.Sign K) (closed : Classified20)
    {x : Fin 13 → Point K} {c : Fin m → Circle K} (h : Valid x c) (hm : 56 ≤ m) :
    2 ≤ count (fun i => 18 ≤ degree x c i) :=
  two_high_anchors (orchard19 sign closed) h hm

theorem orchard19_of_cover (sign : _root_.Orchard.Sign K)
    (cover : _root_.Orchard.Covers20) : Circles.Orchard K 19 :=
  orchard19 sign (_root_.Orchard.classified cover)

theorem upper_of_cover (sign : _root_.Orchard.Sign K)
    (cover : _root_.Orchard.Covers20) : Upper K 61 :=
  upper61 (orchard19_of_cover sign cover)

end Circles.Orientation
end

-- From orchardNormalizeBase.lean
section
/- SPDX-License-Identifier: MIT -/
namespace Orchard
open Classify.Twelve hiding Triple V

def StarA : List Triple := [(0,2,3),(0,4,5),(0,6,7),(0,8,9),(0,10,11)]
def StarB1 : List Triple := [(1,3,4),(1,5,6),(1,7,8),(1,9,10),(1,2,11)]
def StarB2 : List Triple := [(1,3,4),(1,2,5),(1,7,8),(1,9,10),(1,6,11)]

variable {xs : List Triple} {a b c d : V}

theorem appe_flip (h : Appears xs a b c) : Appears xs b a c := by
  unfold Appears at *
  grind

theorem appe_swap (h : Appears xs a b c) : Appears xs a c b := by
  unfold Appears at *
  grind

theorem weight_at (L : List V) (G : List Edge) (odd : ∀ v, degree v G % 2 = 1)
    (x : V) (hx : x ∈ L) : degree x G + L.length ≤ weight L G + 1 := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    change degree x G + (L.length + 1) ≤ degree y G + weight L G + 1
    rcases List.mem_cons.mp hx with h|h
    · subst y
      have := weight_lb L G odd
      omega
    · have := ih h
      have := odd y
      omega

theorem degree_one (hp : Packing xs) (hn : xs.length = 20) (x : V) :
    degree x (leave xs) = 1 := by
  have hl := (leave_claim xs hp).1
  have hd := leave_odd hp
  have hv := weight_at vs (leave xs) hd x (List.mem_finRange x)
  have hsub : leave xs ⊆ pairs := fun _ he => (List.mem_filter.mp he).1
  have h : vs.length = 12 := by decide +kernel
  rw [weight_eq hsub,h] at hv
  have := hd x
  omega

def edge (a b : V) : Edge := if a < b then (a,b) else (b,a)

theorem appe_info (hp : Packing xs) (h : Appears xs a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∃ t ∈ xs, edge a b ∈ sides t ∧
      t.1.val + t.2.1.val + t.2.2.val = a.val+b.val+c.val := by
  rcases h with h|h|h|h|h|h
  all_goals
    obtain ⟨l,r⟩ := (mem_blocks _ _ _).mp (hp.1 h)
    have right := Fin.lt_trans l r
    have n1 := Fin.ne_of_lt l
    have n2 := Fin.ne_of_lt r
    have n3 := Fin.ne_of_lt right
    refine ⟨by grind, by grind, by grind, _, h, ?_, by simp only <;> omega⟩
    simp only [edge, sides, List.mem_cons, List.not_mem_nil, or_false]
    split <;> simp_all only [Prod.mk.injEq] <;> grind

theorem unique_incident {i j : Triple} {e : Edge} (hp : Packing xs)
    (hi : i ∈ xs) (hj : j ∈ xs) (ei : e ∈ sides i) (ej : e ∈ sides j) : i = j := by
  have nodup := hp.2
  clear hp
  induction xs with
  | nil => simp at hi
  | cons u tail ih =>
    change (sides u ++ used tail).Nodup at nodup
    obtain ⟨_,hn,hs⟩ := List.nodup_append.mp nodup
    rcases List.mem_cons.mp hi with rfl | h1 <;>
      rcases List.mem_cons.mp hj with rfl | h2
    · rfl
    · exact (hs _ ei _ (List.mem_flatMap.mpr ⟨_,h2,ej⟩) rfl).elim
    · exact (hs _ ej _ (List.mem_flatMap.mpr ⟨_,h1,ei⟩) rfl).elim
    · exact ih h1 h2 hn

theorem appe_unique (hp : Packing xs) (h : Appears xs a b c)
    (k : Appears xs a b d) : c = d := by
  obtain ⟨_,_,_,i,hi,ei,si⟩ := appe_info hp h
  obtain ⟨_,_,_,j,hj,ej,sj⟩ := appe_info hp k
  have e := unique_incident hp hi hj ei ej
  subst j
  apply Fin.ext
  exact Nat.add_left_cancel (si.symm.trans sj)

theorem appe_used (hp : Packing xs) (h : Appears xs a b c) : edge a b ∈ used xs := by
  obtain ⟨_,_,_,i,hi,ei,_⟩ := appe_info hp h
  exact List.mem_flatMap.mpr ⟨_,hi,ei⟩

theorem used_appe (h : edge a b ∈ used xs) : ∃ c, Appears xs a b c := by
  obtain ⟨⟨i,j,k⟩,ht,he⟩ := List.mem_flatMap.mp h
  unfold edge at he
  split at he <;> simp [sides] at he <;> rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    first
    | exact ⟨_,Or.inl ht⟩
    | exact ⟨_,Or.inr (Or.inl ht)⟩
    | exact ⟨_,Or.inr (Or.inr (Or.inl ht))⟩
    | exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inl ht)))⟩
    | exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))⟩
    | exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht))))⟩


theorem edge_flip (u v : V) : edge u v = edge v u := by
  unfold edge
  split <;> split <;> grind

theorem edge_lt (u v : V) (h : u ≠ v) : edge u v ∈ pairs := by
  unfold edge
  split <;> rw [mem_pairs] <;> grind

theorem missing (hp : Packing xs) (hn : xs.length = 20) :
    ∃ a b, a ≠ b ∧ edge a b ∈ leave xs := by
  have len := (leave_claim xs hp).1
  have he : leave xs ≠ [] := by
    intro e
    rw [e,List.length_nil] at len
    omega
  obtain ⟨⟨x,y⟩,hm⟩ := List.exists_mem_of_ne_nil _ he
  have h := (mem_pairs x y).mp (List.mem_filter.mp hm).1
  exact ⟨x,y,Fin.ne_of_lt h,by simpa [edge,h]⟩

theorem mate (hp : Packing xs) (hn : xs.length = 20)
    (hm : edge a b ∈ leave xs) (hx : c ≠ a) (hy : c ≠ b) :
    ∃ u, Appears xs a c u := by
  apply used_appe
  apply Classical.byContradiction
  intro hu
  have hh : edge a c ∈ leave xs := List.mem_filter.mpr ⟨edge_lt _ _ hx.symm, by simp [hu]⟩
  have sub {v : V} (h : edge a v ∈ leave xs) :
      edge a v ∈ (leave xs).filter (touches a) := by
    apply List.mem_filter.mpr
    refine ⟨h,?_⟩
    unfold edge
    split <;> simp [touches]
  obtain ⟨e,he⟩ := List.length_eq_one_iff.mp (degree_one hp hn a)
  have p := sub hm
  have q := sub hh
  rw [he,List.mem_singleton] at p q
  have r := p.trans q.symm
  unfold edge at r
  split at r <;> split at r <;> grind

theorem no_appe (hp : Packing xs)
    (hm : edge a b ∈ leave xs) : ¬ Appears xs a b c := by
  intro h
  have z := (List.mem_filter.mp hm).2
  have ha := appe_used hp h
  simp [ha] at z

structure Matching (xs : List Triple) (a b : V) (A : V → V) : Prop where
  step : ∀ x, x ≠ a → x ≠ b →
    A x ≠ a ∧ A x ≠ b ∧ A x ≠ x ∧ A (A x) = x ∧ Appears xs a x (A x)

theorem build_matching (hp : Packing xs) (hn : xs.length = 20)
    (hm : edge a b ∈ leave xs) : ∃ A, Matching xs a b A := by
  have f (x : V) : ∃ u, x ≠ a → x ≠ b → Appears xs a x u := by
    by_cases hx : x=a
    · exact ⟨x,fun h => (h hx).elim⟩
    by_cases hy : x=b
    · exact ⟨x,fun _ h => (h hy).elim⟩
    obtain ⟨u,hu⟩ := mate hp hn hm hx hy
    exact ⟨u,fun _ _ => hu⟩
  let A := fun x => Classical.choose (f x)
  have H : ∀ x, x ≠ a → x ≠ b → Appears xs a x (A x) :=
    fun x => Classical.choose_spec (f x)
  refine ⟨A,?_⟩
  constructor
  intro x hx hy
  have t := H x hx hy
  obtain ⟨_,ha,hnx,_⟩ := appe_info hp t
  have hb : A x ≠ b := by
    intro e
    rw [e] at t
    exact no_appe hp hm (appe_swap t)
  exact ⟨ha.symm,hb,hnx.symm,appe_unique hp (H _ ha.symm hb) (appe_swap t), t⟩

structure Rules (xs : List Triple) (a b : V) (A B : V → V) : Prop where
  ab : a ≠ b
  left : Matching xs a b A
  right : Matching xs b a B
  sep : ∀ x, x ≠ a → x ≠ b → A x ≠ B x

theorem get_rules (hp : Packing xs) (hn : xs.length = 20) :
    ∃ a b A B, Rules xs a b A B := by
  obtain ⟨u,v,hu,hm⟩ := missing hp hn
  obtain ⟨A,hA⟩ := build_matching hp hn hm
  rw [edge_flip] at hm
  obtain ⟨B,hB⟩ := build_matching hp hn hm
  refine ⟨u,v,A,B,hu,hA,hB,?_⟩
  intro x hx hy he
  have s := (hA.step x hx hy).2.2.2.2
  have t := (hB.step x hy hx).2.2.2.2
  rw [he] at s
  exact hu (appe_unique hp (appe_swap (appe_flip s)) (appe_swap (appe_flip t)))

end Orchard
end

-- From orchardNormalize.lean
section
/- SPDX-License-Identifier: MIT -/

namespace Orchard
open Classify.Twelve hiding Triple V

def Normalized (xs : List Triple) : Prop :=
  ∃ (f : V → V) (z : Bool), Function.Injective f ∧
  ∀ a b c, (a,b,c) ∈ (StarA ++ if z then StarB1 else StarB2) →
    Appears xs (f a) (f b) (f c)

def lookup (L : List V) (hl : L.length = 12) (x : V) : V :=
  L[x.val]'(by rw [hl]; exact x.isLt)

theorem unique_lookup (L : List V) (hl : L.length = 12) (h : L.Nodup) :
    Function.Injective (lookup L hl) := by
  intro i j e
  exact Fin.ext (h.circle_getElem_inj.mp e)

theorem outside (L : List V) (hl : L.length < 12) : ∃ x, x ∉ L := by
  apply Classical.byContradiction
  intro hn
  have hs : List.finRange 12 ⊆ L :=
    fun x _ => Classical.byContradiction (fun h => hn ⟨x,h⟩)
  have hh := (List.nodup_finRange _).length_le_of_subset hs
  rw [List.length_finRange] at hh
  omega

theorem overcrowd (L : List V) (hl : L.length = 13) (h : L.Nodup) : False := by
  have hs : L ⊆ List.finRange 12 := fun _ _ => List.mem_finRange _
  have hh := h.length_le_of_subset hs
  rw [List.length_finRange] at hh
  omega

variable {xs : List Triple} {a b : V} {A B : V → V}

theorem finish (a b c d e f g h i j k l : V)
    (hd : [a,b,c,d,e,f,g,h,i,j,k,l].Nodup)
    (A1 : Appears xs a c d) (A2 : Appears xs a e f) (A3 : Appears xs a g h)
    (A4 : Appears xs a i j) (A5 : Appears xs a k l)
    (B1 : Appears xs b d e) (B2 : Appears xs b h i) (B3 : Appears xs b j k)
    (close : (Appears xs b f g ∧ Appears xs b l c) ∨
             (Appears xs b f c ∧ Appears xs b l g)) : Normalized xs := by
  let L := [a,b,c,d,e,f,g,h,i,j,k,l]
  have hl : L.length = 12 := rfl
  rcases close with ⟨B4,B5⟩|⟨B4,B5⟩
  · refine ⟨lookup L hl,true,unique_lookup _ _ hd,?_⟩
    intro x y z hm
    simp [StarA,StarB1] at hm
    rcases hm with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact A1
    · exact A2
    · exact A3
    · exact A4
    · exact A5
    · exact B1
    · exact B4
    · exact B2
    · exact B3
    · exact appe_swap B5
  · refine ⟨lookup L hl,false,unique_lookup _ _ hd,?_⟩
    intro x y z hm
    simp [StarA,StarB2] at hm
    rcases hm with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact A1
    · exact A2
    · exact A3
    · exact A4
    · exact A5
    · exact B1
    · exact appe_swap B4
    · exact B2
    · exact B3
    · exact appe_swap B5

theorem Rules.go {u : V} (R : Rules xs a b A B) (ha : u ≠ a) (hb : u ≠ b) :
    ∃ v, v ≠ a ∧ v ≠ b ∧ Appears xs a u v ∧
      (v ≠ u ∧ A u = v ∧ A v = u ∧ B u ≠ v ∧ B v ≠ u) := by
  obtain ⟨ha',hb',hne,inv,app⟩ := R.left.step u ha hb
  exact ⟨A u,ha',hb',app,hne,rfl,inv,(R.sep u ha hb).symm,
    fun e => R.sep _ ha' hb' (inv.trans e.symm)⟩

theorem Rules.back {u : V} (R : Rules xs a b A B) (ha : u ≠ a) (hb : u ≠ b) :
    ∃ v, v ≠ a ∧ v ≠ b ∧ Appears xs b u v ∧
      (v ≠ u ∧ B u = v ∧ B v = u ∧ A u ≠ v ∧ A v ≠ u) := by
  obtain ⟨hb',ha',hne,inv,app⟩ := R.right.step u hb ha
  exact ⟨B u,ha',hb',app,hne,rfl,inv,R.sep u ha hb,
    fun e => R.sep _ ha' hb' (e.trans inv.symm)⟩

theorem clash {x y u : V} (F : V → V) (h : F x = u) (k : F y ≠ u) : x ≠ y := by
  intro p
  exact k ((congrArg F p.symm).trans h)

theorem pull {x y u v : V} (F : V → V) (h : F x = u) (k : F y = v) (e : u ≠ v) : x ≠ y := by
  intro p
  exact e (h.symm.trans ((congrArg F p).trans k))

/- The two alternating perfect matchings on the ten remaining points
    have cycle lengths 10 or 4+6. -/
set_option maxHeartbeats 4000000 in
theorem normalize : ∀ xs : List Triple, Packing xs → xs.length = 20 → Normalized xs := by
  intro xs hp hn
  obtain ⟨a,b,A,B,R⟩ := get_rules hp hn
  have neq := R.ab
  obtain ⟨x2,out2⟩ := outside [a,b] (by simp)
  simp only [List.mem_cons,List.not_mem_nil] at out2
  have p2 : x2 ≠ a := by grind
  have q2 : x2 ≠ b := by grind
  obtain ⟨x3,p3,q3,t2_3,r3⟩ := R.go p2 q2
  obtain ⟨x4,p4,q4,t3_4,r4⟩ := R.back p3 q3
  obtain ⟨x5,p5,q5,t4_5,r5⟩ := R.go p4 q4
  obtain ⟨x6,p6,q6,t5_6,r6⟩ := R.back p5 q5
  by_cases e6 : x6 = x2
  · subst x6
    obtain ⟨x6,out6⟩ := outside [a,b,x2,x3,x4,x5] (by simp)
    simp only [List.mem_cons,List.not_mem_nil] at out6
    have p6 : x6 ≠ a := by grind
    have q6 : x6 ≠ b := by grind
    obtain ⟨x7,p7,q7,t6_7,r7⟩ := R.go p6 q6
    obtain ⟨x8,p8,q8,t7_8,r8⟩ := R.back p7 q7
    obtain ⟨x9,p9,q9,t8_9,r9⟩ := R.go p8 q8
    obtain ⟨x10,p10,q10,t9_10,r10⟩ := R.back p9 q9
    by_cases e10 : x10 = x6
    · subst x10
      obtain ⟨x10,out10⟩ := outside [a,b,x2,x3,x4,x5,x6,x7,x8,x9] (by simp)
      simp only [List.mem_cons,List.not_mem_nil] at out10
      have p10 : x10 ≠ a := by grind
      have q10 : x10 ≠ b := by grind
      obtain ⟨x11,p11,q11,t10_11,r11⟩ := R.go p10 q10
      obtain ⟨x12,p12,q12,t11_12,r12⟩ := R.back p11 q11
      exfalso; apply overcrowd [a,b,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] rfl
      have k0_1 : a ≠ b := neq
      have k0_2 : a ≠ x2 := Ne.symm (p2)
      have k1_2 : b ≠ x2 := Ne.symm (q2)
      have k0_3 : a ≠ x3 := Ne.symm (p3)
      have k1_3 : b ≠ x3 := Ne.symm (q3)
      have k0_4 : a ≠ x4 := Ne.symm (p4)
      have k1_4 : b ≠ x4 := Ne.symm (q4)
      have k0_5 : a ≠ x5 := Ne.symm (p5)
      have k1_5 : b ≠ x5 := Ne.symm (q5)
      have k0_6 : a ≠ x6 := Ne.symm (p6)
      have k1_6 : b ≠ x6 := Ne.symm (q6)
      have k0_7 : a ≠ x7 := Ne.symm (p7)
      have k1_7 : b ≠ x7 := Ne.symm (q7)
      have k0_8 : a ≠ x8 := Ne.symm (p8)
      have k1_8 : b ≠ x8 := Ne.symm (q8)
      have k0_9 : a ≠ x9 := Ne.symm (p9)
      have k1_9 : b ≠ x9 := Ne.symm (q9)
      have k0_10 : a ≠ x10 := Ne.symm (p10)
      have k1_10 : b ≠ x10 := Ne.symm (q10)
      have k0_11 : a ≠ x11 := Ne.symm (p11)
      have k1_11 : b ≠ x11 := Ne.symm (q11)
      have k0_12 : a ≠ x12 := Ne.symm (p12)
      have k1_12 : b ≠ x12 := Ne.symm (q12)
      have k2_6 : x2 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inl z))))
      have k3_6 : x3 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inl z)))))
      have k4_6 : x4 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
      have k5_6 : x5 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
      have k2_10 : x2 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inl z))))
      have k3_10 : x3 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inl z)))))
      have k4_10 : x4 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
      have k5_10 : x5 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
      have k6_10 : x6 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
      have k7_10 : x7 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
      have k8_10 : x8 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
      have k9_10 : x9 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
      have k2_3 : x2 ≠ x3 := Ne.symm (r3.1)
      have k3_4 : x3 ≠ x4 := Ne.symm (r4.1)
      have k4_5 : x4 ≠ x5 := Ne.symm (r5.1)
      have k2_5 : x2 ≠ x5 := r6.1
      have k6_7 : x6 ≠ x7 := Ne.symm (r7.1)
      have k7_8 : x7 ≠ x8 := Ne.symm (r8.1)
      have k8_9 : x8 ≠ x9 := Ne.symm (r9.1)
      have k6_9 : x6 ≠ x9 := r10.1
      have k10_11 : x10 ≠ x11 := Ne.symm (r11.1)
      have k11_12 : x11 ≠ x12 := Ne.symm (r12.1)
      have k2_4 : x2 ≠ x4 := clash A r3.2.1 r4.2.2.2.2
      have k2_7 : x2 ≠ x7 := pull A r3.2.1 r7.2.2.1 k3_6
      have k2_9 : x2 ≠ x9 := pull B r6.2.2.1 r10.2.1 k5_6
      have k2_11 : x2 ≠ x11 := pull A r3.2.1 r11.2.2.1 k3_10
      have k3_5 : x3 ≠ x5 := clash A r3.2.2.1 r6.2.2.2.1
      have k3_7 : x3 ≠ x7 := pull A r3.2.2.1 r7.2.2.1 k2_6
      have k3_8 : x3 ≠ x8 := pull A r3.2.2.1 r9.2.1 k2_9
      have k3_9 : x3 ≠ x9 := pull B r4.2.1 r10.2.1 k4_6
      have k3_11 : x3 ≠ x11 := pull A r3.2.2.1 r11.2.2.1 k2_10
      have k4_7 : x4 ≠ x7 := pull A r5.2.1 r7.2.2.1 k5_6
      have k4_8 : x4 ≠ x8 := pull B r4.2.2.1 r8.2.2.1 k3_7
      have k4_9 : x4 ≠ x9 := pull B r4.2.2.1 r10.2.1 k3_6
      have k4_11 : x4 ≠ x11 := pull A r5.2.1 r11.2.2.1 k5_10
      have k4_12 : x4 ≠ x12 := pull B r4.2.2.1 r12.2.2.1 k3_11
      have k5_7 : x5 ≠ x7 := pull A r5.2.2.1 r7.2.2.1 k4_6
      have k5_8 : x5 ≠ x8 := pull A r5.2.2.1 r9.2.1 k4_9
      have k5_9 : x5 ≠ x9 := pull A r5.2.2.1 r9.2.2.1 k4_8
      have k5_11 : x5 ≠ x11 := pull A r5.2.2.1 r11.2.2.1 k4_10
      have k5_12 : x5 ≠ x12 := pull B r6.2.1 r12.2.2.1 k2_11
      have k6_8 : x6 ≠ x8 := clash A r7.2.1 r8.2.2.2.2
      have k6_11 : x6 ≠ x11 := pull A r7.2.1 r11.2.2.1 k7_10
      have k7_9 : x7 ≠ x9 := clash A r7.2.2.1 r10.2.2.2.1
      have k7_11 : x7 ≠ x11 := pull A r7.2.2.1 r11.2.2.1 k6_10
      have k2_8 : x2 ≠ x8 := Ne.symm (pull A r9.2.1 r3.2.1 (Ne.symm k3_9))
      have k8_11 : x8 ≠ x11 := pull A r9.2.1 r11.2.2.1 k9_10
      have k8_12 : x8 ≠ x12 := pull B r8.2.2.1 r12.2.2.1 k7_11
      have k9_11 : x9 ≠ x11 := pull A r9.2.2.1 r11.2.2.1 k8_10
      have k9_12 : x9 ≠ x12 := pull B r10.2.1 r12.2.2.1 k6_11
      have k10_12 : x10 ≠ x12 := clash A r11.2.1 r12.2.2.2.2
      have k2_12 : x2 ≠ x12 := Ne.symm (pull B r12.2.2.1 r6.2.2.1 (Ne.symm k5_11))
      have k3_12 : x3 ≠ x12 := Ne.symm (pull B r12.2.2.1 r4.2.1 (Ne.symm k4_11))
      have k6_12 : x6 ≠ x12 := Ne.symm (pull B r12.2.2.1 r10.2.2.1 (Ne.symm k9_11))
      have k7_12 : x7 ≠ x12 := Ne.symm (pull B r12.2.2.1 r8.2.1 (Ne.symm k8_11))
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
      exact ⟨⟨k0_1,k0_2,k0_3,k0_4,k0_5,k0_6,k0_7,k0_8,k0_9,k0_10,k0_11,k0_12⟩,
             ⟨k1_2,k1_3,k1_4,k1_5,k1_6,k1_7,k1_8,k1_9,k1_10,k1_11,k1_12⟩,
             ⟨k2_3,k2_4,k2_5,k2_6,k2_7,k2_8,k2_9,k2_10,k2_11,k2_12⟩,
             ⟨k3_4,k3_5,k3_6,k3_7,k3_8,k3_9,k3_10,k3_11,k3_12⟩,
             ⟨k4_5,k4_6,k4_7,k4_8,k4_9,k4_10,k4_11,k4_12⟩,
             ⟨k5_6,k5_7,k5_8,k5_9,k5_10,k5_11,k5_12⟩,
             ⟨k6_7,k6_8,k6_9,k6_10,k6_11,k6_12⟩,
             ⟨k7_8,k7_9,k7_10,k7_11,k7_12⟩,
             ⟨k8_9,k8_10,k8_11,k8_12⟩,
             ⟨k9_10,k9_11,k9_12⟩,
             ⟨k10_11,k10_12⟩,
             k11_12⟩
    obtain ⟨x11,p11,q11,t10_11,r11⟩ := R.go p10 q10
    obtain ⟨x12,p12,q12,t11_12,r12⟩ := R.back p11 q11
    have close : x12 = x6 := by
      apply Classical.byContradiction
      intro ne
      exfalso; apply overcrowd [a,b,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] rfl
      have k0_1 : a ≠ b := neq
      have k0_2 : a ≠ x2 := Ne.symm (p2)
      have k1_2 : b ≠ x2 := Ne.symm (q2)
      have k0_3 : a ≠ x3 := Ne.symm (p3)
      have k1_3 : b ≠ x3 := Ne.symm (q3)
      have k0_4 : a ≠ x4 := Ne.symm (p4)
      have k1_4 : b ≠ x4 := Ne.symm (q4)
      have k0_5 : a ≠ x5 := Ne.symm (p5)
      have k1_5 : b ≠ x5 := Ne.symm (q5)
      have k0_6 : a ≠ x6 := Ne.symm (p6)
      have k1_6 : b ≠ x6 := Ne.symm (q6)
      have k0_7 : a ≠ x7 := Ne.symm (p7)
      have k1_7 : b ≠ x7 := Ne.symm (q7)
      have k0_8 : a ≠ x8 := Ne.symm (p8)
      have k1_8 : b ≠ x8 := Ne.symm (q8)
      have k0_9 : a ≠ x9 := Ne.symm (p9)
      have k1_9 : b ≠ x9 := Ne.symm (q9)
      have k0_10 : a ≠ x10 := Ne.symm (p10)
      have k1_10 : b ≠ x10 := Ne.symm (q10)
      have k0_11 : a ≠ x11 := Ne.symm (p11)
      have k1_11 : b ≠ x11 := Ne.symm (q11)
      have k0_12 : a ≠ x12 := Ne.symm (p12)
      have k1_12 : b ≠ x12 := Ne.symm (q12)
      have k2_6 : x2 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inl z))))
      have k3_6 : x3 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inl z)))))
      have k4_6 : x4 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
      have k5_6 : x5 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
      have k6_10 : x6 ≠ x10 := Ne.symm (e10)
      have k6_12 : x6 ≠ x12 := Ne.symm (ne)
      have k2_3 : x2 ≠ x3 := Ne.symm (r3.1)
      have k3_4 : x3 ≠ x4 := Ne.symm (r4.1)
      have k4_5 : x4 ≠ x5 := Ne.symm (r5.1)
      have k2_5 : x2 ≠ x5 := r6.1
      have k6_7 : x6 ≠ x7 := Ne.symm (r7.1)
      have k7_8 : x7 ≠ x8 := Ne.symm (r8.1)
      have k8_9 : x8 ≠ x9 := Ne.symm (r9.1)
      have k9_10 : x9 ≠ x10 := Ne.symm (r10.1)
      have k10_11 : x10 ≠ x11 := Ne.symm (r11.1)
      have k11_12 : x11 ≠ x12 := Ne.symm (r12.1)
      have k2_4 : x2 ≠ x4 := clash A r3.2.1 r4.2.2.2.2
      have k2_7 : x2 ≠ x7 := pull A r3.2.1 r7.2.2.1 k3_6
      have k3_5 : x3 ≠ x5 := clash A r3.2.2.1 r6.2.2.2.1
      have k3_7 : x3 ≠ x7 := pull A r3.2.2.1 r7.2.2.1 k2_6
      have k4_7 : x4 ≠ x7 := pull A r5.2.1 r7.2.2.1 k5_6
      have k4_8 : x4 ≠ x8 := pull B r4.2.2.1 r8.2.2.1 k3_7
      have k5_7 : x5 ≠ x7 := pull A r5.2.2.1 r7.2.2.1 k4_6
      have k5_8 : x5 ≠ x8 := pull B r6.2.1 r8.2.2.1 k2_7
      have k5_9 : x5 ≠ x9 := pull A r5.2.2.1 r9.2.2.1 k4_8
      have k6_8 : x6 ≠ x8 := clash A r7.2.1 r8.2.2.2.2
      have k6_9 : x6 ≠ x9 := pull A r7.2.1 r9.2.2.1 k7_8
      have k7_9 : x7 ≠ x9 := pull A r7.2.2.1 r9.2.2.1 k6_8
      have k7_10 : x7 ≠ x10 := pull B r8.2.1 r10.2.2.1 k8_9
      have k7_11 : x7 ≠ x11 := pull A r7.2.2.1 r11.2.2.1 k6_10
      have k2_8 : x2 ≠ x8 := Ne.symm (pull B r8.2.2.1 r6.2.2.1 (Ne.symm k5_7))
      have k3_8 : x3 ≠ x8 := Ne.symm (pull B r8.2.2.1 r4.2.1 (Ne.symm k4_7))
      have k8_10 : x8 ≠ x10 := clash A r9.2.1 r10.2.2.2.2
      have k8_11 : x8 ≠ x11 := pull A r9.2.1 r11.2.2.1 k9_10
      have k8_12 : x8 ≠ x12 := pull B r8.2.2.1 r12.2.2.1 k7_11
      have k2_9 : x2 ≠ x9 := Ne.symm (pull A r9.2.2.1 r3.2.1 (Ne.symm k3_8))
      have k3_9 : x3 ≠ x9 := Ne.symm (pull A r9.2.2.1 r3.2.2.1 (Ne.symm k2_8))
      have k4_9 : x4 ≠ x9 := Ne.symm (pull A r9.2.2.1 r5.2.1 (Ne.symm k5_8))
      have k9_11 : x9 ≠ x11 := pull A r9.2.2.1 r11.2.2.1 k8_10
      have k9_12 : x9 ≠ x12 := pull B r10.2.1 r12.2.2.1 k10_11
      have k2_10 : x2 ≠ x10 := Ne.symm (pull B r10.2.2.1 r6.2.2.1 (Ne.symm k5_9))
      have k3_10 : x3 ≠ x10 := Ne.symm (pull B r10.2.2.1 r4.2.1 (Ne.symm k4_9))
      have k4_10 : x4 ≠ x10 := Ne.symm (pull B r10.2.2.1 r4.2.2.1 (Ne.symm k3_9))
      have k5_10 : x5 ≠ x10 := Ne.symm (pull B r10.2.2.1 r6.2.1 (Ne.symm k2_9))
      have k10_12 : x10 ≠ x12 := clash A r11.2.1 r12.2.2.2.2
      have k2_11 : x2 ≠ x11 := Ne.symm (pull A r11.2.2.1 r3.2.1 (Ne.symm k3_10))
      have k3_11 : x3 ≠ x11 := Ne.symm (pull A r11.2.2.1 r3.2.2.1 (Ne.symm k2_10))
      have k4_11 : x4 ≠ x11 := Ne.symm (pull A r11.2.2.1 r5.2.1 (Ne.symm k5_10))
      have k5_11 : x5 ≠ x11 := Ne.symm (pull A r11.2.2.1 r5.2.2.1 (Ne.symm k4_10))
      have k6_11 : x6 ≠ x11 := Ne.symm (pull A r11.2.2.1 r7.2.1 (Ne.symm k7_10))
      have k2_12 : x2 ≠ x12 := Ne.symm (pull B r12.2.2.1 r6.2.2.1 (Ne.symm k5_11))
      have k3_12 : x3 ≠ x12 := Ne.symm (pull B r12.2.2.1 r4.2.1 (Ne.symm k4_11))
      have k4_12 : x4 ≠ x12 := Ne.symm (pull B r12.2.2.1 r4.2.2.1 (Ne.symm k3_11))
      have k5_12 : x5 ≠ x12 := Ne.symm (pull B r12.2.2.1 r6.2.1 (Ne.symm k2_11))
      have k7_12 : x7 ≠ x12 := Ne.symm (pull B r12.2.2.1 r8.2.1 (Ne.symm k8_11))
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
      exact ⟨⟨k0_1,k0_2,k0_3,k0_4,k0_5,k0_6,k0_7,k0_8,k0_9,k0_10,k0_11,k0_12⟩,
             ⟨k1_2,k1_3,k1_4,k1_5,k1_6,k1_7,k1_8,k1_9,k1_10,k1_11,k1_12⟩,
             ⟨k2_3,k2_4,k2_5,k2_6,k2_7,k2_8,k2_9,k2_10,k2_11,k2_12⟩,
             ⟨k3_4,k3_5,k3_6,k3_7,k3_8,k3_9,k3_10,k3_11,k3_12⟩,
             ⟨k4_5,k4_6,k4_7,k4_8,k4_9,k4_10,k4_11,k4_12⟩,
             ⟨k5_6,k5_7,k5_8,k5_9,k5_10,k5_11,k5_12⟩,
             ⟨k6_7,k6_8,k6_9,k6_10,k6_11,k6_12⟩,
             ⟨k7_8,k7_9,k7_10,k7_11,k7_12⟩,
             ⟨k8_9,k8_10,k8_11,k8_12⟩,
             ⟨k9_10,k9_11,k9_12⟩,
             ⟨k10_11,k10_12⟩,
             k11_12⟩
    subst x12
    apply finish a b x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    · have k0_1 : a ≠ b := neq
      have k0_2 : a ≠ x2 := Ne.symm (p2)
      have k1_2 : b ≠ x2 := Ne.symm (q2)
      have k0_3 : a ≠ x3 := Ne.symm (p3)
      have k1_3 : b ≠ x3 := Ne.symm (q3)
      have k0_4 : a ≠ x4 := Ne.symm (p4)
      have k1_4 : b ≠ x4 := Ne.symm (q4)
      have k0_5 : a ≠ x5 := Ne.symm (p5)
      have k1_5 : b ≠ x5 := Ne.symm (q5)
      have k0_6 : a ≠ x6 := Ne.symm (p6)
      have k1_6 : b ≠ x6 := Ne.symm (q6)
      have k0_7 : a ≠ x7 := Ne.symm (p7)
      have k1_7 : b ≠ x7 := Ne.symm (q7)
      have k0_8 : a ≠ x8 := Ne.symm (p8)
      have k1_8 : b ≠ x8 := Ne.symm (q8)
      have k0_9 : a ≠ x9 := Ne.symm (p9)
      have k1_9 : b ≠ x9 := Ne.symm (q9)
      have k0_10 : a ≠ x10 := Ne.symm (p10)
      have k1_10 : b ≠ x10 := Ne.symm (q10)
      have k0_11 : a ≠ x11 := Ne.symm (p11)
      have k1_11 : b ≠ x11 := Ne.symm (q11)
      have k2_6 : x2 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inl z))))
      have k3_6 : x3 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inl z)))))
      have k4_6 : x4 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
      have k5_6 : x5 ≠ x6 := Ne.symm (fun z => out6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
      have k6_10 : x6 ≠ x10 := Ne.symm (e10)
      have k2_3 : x2 ≠ x3 := Ne.symm (r3.1)
      have k3_4 : x3 ≠ x4 := Ne.symm (r4.1)
      have k4_5 : x4 ≠ x5 := Ne.symm (r5.1)
      have k2_5 : x2 ≠ x5 := r6.1
      have k6_7 : x6 ≠ x7 := Ne.symm (r7.1)
      have k7_8 : x7 ≠ x8 := Ne.symm (r8.1)
      have k8_9 : x8 ≠ x9 := Ne.symm (r9.1)
      have k9_10 : x9 ≠ x10 := Ne.symm (r10.1)
      have k10_11 : x10 ≠ x11 := Ne.symm (r11.1)
      have k6_11 : x6 ≠ x11 := r12.1
      have k2_4 : x2 ≠ x4 := clash A r3.2.1 r4.2.2.2.2
      have k2_7 : x2 ≠ x7 := pull A r3.2.1 r7.2.2.1 k3_6
      have k2_11 : x2 ≠ x11 := pull B r6.2.2.1 r12.2.1 k5_6
      have k3_5 : x3 ≠ x5 := clash A r3.2.2.1 r6.2.2.2.1
      have k3_7 : x3 ≠ x7 := pull A r3.2.2.1 r7.2.2.1 k2_6
      have k3_10 : x3 ≠ x10 := pull A r3.2.2.1 r11.2.1 k2_11
      have k3_11 : x3 ≠ x11 := pull B r4.2.1 r12.2.1 k4_6
      have k4_7 : x4 ≠ x7 := pull A r5.2.1 r7.2.2.1 k5_6
      have k4_8 : x4 ≠ x8 := pull B r4.2.2.1 r8.2.2.1 k3_7
      have k4_9 : x4 ≠ x9 := pull B r4.2.2.1 r10.2.1 k3_10
      have k4_11 : x4 ≠ x11 := pull B r4.2.2.1 r12.2.1 k3_6
      have k5_7 : x5 ≠ x7 := pull A r5.2.2.1 r7.2.2.1 k4_6
      have k5_8 : x5 ≠ x8 := pull A r5.2.2.1 r9.2.1 k4_9
      have k5_9 : x5 ≠ x9 := pull A r5.2.2.1 r9.2.2.1 k4_8
      have k5_10 : x5 ≠ x10 := pull A r5.2.2.1 r11.2.1 k4_11
      have k5_11 : x5 ≠ x11 := pull B r6.2.1 r12.2.1 k2_6
      have k6_8 : x6 ≠ x8 := clash A r7.2.1 r8.2.2.2.2
      have k6_9 : x6 ≠ x9 := pull A r7.2.1 r9.2.2.1 k7_8
      have k7_9 : x7 ≠ x9 := pull A r7.2.2.1 r9.2.2.1 k6_8
      have k7_10 : x7 ≠ x10 := pull A r7.2.2.1 r11.2.1 k6_11
      have k7_11 : x7 ≠ x11 := clash A r7.2.2.1 r12.2.2.2.1
      have k2_8 : x2 ≠ x8 := Ne.symm (pull B r8.2.2.1 r6.2.2.1 (Ne.symm k5_7))
      have k3_8 : x3 ≠ x8 := Ne.symm (pull B r8.2.2.1 r4.2.1 (Ne.symm k4_7))
      have k8_10 : x8 ≠ x10 := clash A r9.2.1 r10.2.2.2.2
      have k8_11 : x8 ≠ x11 := pull A r9.2.1 r11.2.2.1 k9_10
      have k2_9 : x2 ≠ x9 := Ne.symm (pull A r9.2.2.1 r3.2.1 (Ne.symm k3_8))
      have k3_9 : x3 ≠ x9 := Ne.symm (pull A r9.2.2.1 r3.2.2.1 (Ne.symm k2_8))
      have k9_11 : x9 ≠ x11 := pull A r9.2.2.1 r11.2.2.1 k8_10
      have k2_10 : x2 ≠ x10 := Ne.symm (pull A r11.2.1 r3.2.1 (Ne.symm k3_11))
      have k4_10 : x4 ≠ x10 := Ne.symm (pull A r11.2.1 r5.2.1 (Ne.symm k5_11))
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
      exact ⟨⟨k0_1,k0_2,k0_3,k0_4,k0_5,k0_6,k0_7,k0_8,k0_9,k0_10,k0_11⟩,
             ⟨k1_2,k1_3,k1_4,k1_5,k1_6,k1_7,k1_8,k1_9,k1_10,k1_11⟩,
             ⟨k2_3,k2_4,k2_5,k2_6,k2_7,k2_8,k2_9,k2_10,k2_11⟩,
             ⟨k3_4,k3_5,k3_6,k3_7,k3_8,k3_9,k3_10,k3_11⟩,
             ⟨k4_5,k4_6,k4_7,k4_8,k4_9,k4_10,k4_11⟩,
             ⟨k5_6,k5_7,k5_8,k5_9,k5_10,k5_11⟩,
             ⟨k6_7,k6_8,k6_9,k6_10,k6_11⟩,
             ⟨k7_8,k7_9,k7_10,k7_11⟩,
             ⟨k8_9,k8_10,k8_11⟩,
             ⟨k9_10,k9_11⟩,
             k10_11⟩
    · exact t2_3
    · exact t4_5
    · exact t6_7
    · exact t8_9
    · exact t10_11
    · exact t3_4
    · exact t7_8
    · exact t9_10
    · exact Or.inr ⟨t5_6, t11_12⟩
  obtain ⟨x7,p7,q7,t6_7,r7⟩ := R.go p6 q6
  obtain ⟨x8,p8,q8,t7_8,r8⟩ := R.back p7 q7
  by_cases e8 : x8 = x2
  · subst x8
    obtain ⟨x8,out8⟩ := outside [a,b,x2,x3,x4,x5,x6,x7] (by simp)
    simp only [List.mem_cons,List.not_mem_nil] at out8
    have p8 : x8 ≠ a := by grind
    have q8 : x8 ≠ b := by grind
    obtain ⟨x9,p9,q9,t8_9,r9⟩ := R.go p8 q8
    obtain ⟨x10,p10,q10,t9_10,r10⟩ := R.back p9 q9
    obtain ⟨x11,p11,q11,t10_11,r11⟩ := R.go p10 q10
    obtain ⟨x12,p12,q12,t11_12,r12⟩ := R.back p11 q11
    have close : x12 = x8 := by
      apply Classical.byContradiction
      intro ne
      exfalso; apply overcrowd [a,b,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] rfl
      have k0_1 : a ≠ b := neq
      have k0_2 : a ≠ x2 := Ne.symm (p2)
      have k1_2 : b ≠ x2 := Ne.symm (q2)
      have k0_3 : a ≠ x3 := Ne.symm (p3)
      have k1_3 : b ≠ x3 := Ne.symm (q3)
      have k0_4 : a ≠ x4 := Ne.symm (p4)
      have k1_4 : b ≠ x4 := Ne.symm (q4)
      have k0_5 : a ≠ x5 := Ne.symm (p5)
      have k1_5 : b ≠ x5 := Ne.symm (q5)
      have k0_6 : a ≠ x6 := Ne.symm (p6)
      have k1_6 : b ≠ x6 := Ne.symm (q6)
      have k0_7 : a ≠ x7 := Ne.symm (p7)
      have k1_7 : b ≠ x7 := Ne.symm (q7)
      have k0_8 : a ≠ x8 := Ne.symm (p8)
      have k1_8 : b ≠ x8 := Ne.symm (q8)
      have k0_9 : a ≠ x9 := Ne.symm (p9)
      have k1_9 : b ≠ x9 := Ne.symm (q9)
      have k0_10 : a ≠ x10 := Ne.symm (p10)
      have k1_10 : b ≠ x10 := Ne.symm (q10)
      have k0_11 : a ≠ x11 := Ne.symm (p11)
      have k1_11 : b ≠ x11 := Ne.symm (q11)
      have k0_12 : a ≠ x12 := Ne.symm (p12)
      have k1_12 : b ≠ x12 := Ne.symm (q12)
      have k2_8 : x2 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inl z))))
      have k3_8 : x3 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inl z)))))
      have k4_8 : x4 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
      have k5_8 : x5 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
      have k6_8 : x6 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
      have k7_8 : x7 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
      have k2_6 : x2 ≠ x6 := Ne.symm (e6)
      have k8_12 : x8 ≠ x12 := Ne.symm (ne)
      have k2_3 : x2 ≠ x3 := Ne.symm (r3.1)
      have k3_4 : x3 ≠ x4 := Ne.symm (r4.1)
      have k4_5 : x4 ≠ x5 := Ne.symm (r5.1)
      have k5_6 : x5 ≠ x6 := Ne.symm (r6.1)
      have k6_7 : x6 ≠ x7 := Ne.symm (r7.1)
      have k2_7 : x2 ≠ x7 := r8.1
      have k8_9 : x8 ≠ x9 := Ne.symm (r9.1)
      have k9_10 : x9 ≠ x10 := Ne.symm (r10.1)
      have k10_11 : x10 ≠ x11 := Ne.symm (r11.1)
      have k11_12 : x11 ≠ x12 := Ne.symm (r12.1)
      have k2_4 : x2 ≠ x4 := clash A r3.2.1 r4.2.2.2.2
      have k2_5 : x2 ≠ x5 := pull A r3.2.1 r5.2.2.1 k3_4
      have k2_9 : x2 ≠ x9 := pull A r3.2.1 r9.2.2.1 k3_8
      have k3_5 : x3 ≠ x5 := pull A r3.2.2.1 r5.2.2.1 k2_4
      have k3_6 : x3 ≠ x6 := pull A r3.2.2.1 r7.2.1 k2_7
      have k3_7 : x3 ≠ x7 := clash A r3.2.2.1 r8.2.2.2.1
      have k3_9 : x3 ≠ x9 := pull A r3.2.2.1 r9.2.2.1 k2_8
      have k4_6 : x4 ≠ x6 := clash A r5.2.1 r6.2.2.2.2
      have k4_7 : x4 ≠ x7 := pull A r5.2.1 r7.2.2.1 k5_6
      have k4_9 : x4 ≠ x9 := pull A r5.2.1 r9.2.2.1 k5_8
      have k4_10 : x4 ≠ x10 := pull B r4.2.2.1 r10.2.2.1 k3_9
      have k5_7 : x5 ≠ x7 := pull A r5.2.2.1 r7.2.2.1 k4_6
      have k5_9 : x5 ≠ x9 := pull A r5.2.2.1 r9.2.2.1 k4_8
      have k5_11 : x5 ≠ x11 := pull A r5.2.2.1 r11.2.2.1 k4_10
      have k6_9 : x6 ≠ x9 := pull A r7.2.1 r9.2.2.1 k7_8
      have k6_10 : x6 ≠ x10 := pull B r6.2.2.1 r10.2.2.1 k5_9
      have k6_12 : x6 ≠ x12 := pull B r6.2.2.1 r12.2.2.1 k5_11
      have k7_9 : x7 ≠ x9 := pull A r7.2.2.1 r9.2.2.1 k6_8
      have k7_10 : x7 ≠ x10 := pull B r8.2.1 r10.2.2.1 k2_9
      have k7_11 : x7 ≠ x11 := pull A r7.2.2.1 r11.2.2.1 k6_10
      have k8_10 : x8 ≠ x10 := clash A r9.2.1 r10.2.2.2.2
      have k8_11 : x8 ≠ x11 := pull A r9.2.1 r11.2.2.1 k9_10
      have k9_11 : x9 ≠ x11 := pull A r9.2.2.1 r11.2.2.1 k8_10
      have k9_12 : x9 ≠ x12 := pull B r10.2.1 r12.2.2.1 k10_11
      have k2_10 : x2 ≠ x10 := Ne.symm (pull B r10.2.2.1 r8.2.2.1 (Ne.symm k7_9))
      have k3_10 : x3 ≠ x10 := Ne.symm (pull B r10.2.2.1 r4.2.1 (Ne.symm k4_9))
      have k5_10 : x5 ≠ x10 := Ne.symm (pull B r10.2.2.1 r6.2.1 (Ne.symm k6_9))
      have k10_12 : x10 ≠ x12 := clash A r11.2.1 r12.2.2.2.2
      have k2_11 : x2 ≠ x11 := Ne.symm (pull A r11.2.2.1 r3.2.1 (Ne.symm k3_10))
      have k3_11 : x3 ≠ x11 := Ne.symm (pull A r11.2.2.1 r3.2.2.1 (Ne.symm k2_10))
      have k4_11 : x4 ≠ x11 := Ne.symm (pull A r11.2.2.1 r5.2.1 (Ne.symm k5_10))
      have k6_11 : x6 ≠ x11 := Ne.symm (pull A r11.2.2.1 r7.2.1 (Ne.symm k7_10))
      have k2_12 : x2 ≠ x12 := Ne.symm (pull B r12.2.2.1 r8.2.2.1 (Ne.symm k7_11))
      have k3_12 : x3 ≠ x12 := Ne.symm (pull B r12.2.2.1 r4.2.1 (Ne.symm k4_11))
      have k4_12 : x4 ≠ x12 := Ne.symm (pull B r12.2.2.1 r4.2.2.1 (Ne.symm k3_11))
      have k5_12 : x5 ≠ x12 := Ne.symm (pull B r12.2.2.1 r6.2.1 (Ne.symm k6_11))
      have k7_12 : x7 ≠ x12 := Ne.symm (pull B r12.2.2.1 r8.2.1 (Ne.symm k2_11))
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
      exact ⟨⟨k0_1,k0_2,k0_3,k0_4,k0_5,k0_6,k0_7,k0_8,k0_9,k0_10,k0_11,k0_12⟩,
             ⟨k1_2,k1_3,k1_4,k1_5,k1_6,k1_7,k1_8,k1_9,k1_10,k1_11,k1_12⟩,
             ⟨k2_3,k2_4,k2_5,k2_6,k2_7,k2_8,k2_9,k2_10,k2_11,k2_12⟩,
             ⟨k3_4,k3_5,k3_6,k3_7,k3_8,k3_9,k3_10,k3_11,k3_12⟩,
             ⟨k4_5,k4_6,k4_7,k4_8,k4_9,k4_10,k4_11,k4_12⟩,
             ⟨k5_6,k5_7,k5_8,k5_9,k5_10,k5_11,k5_12⟩,
             ⟨k6_7,k6_8,k6_9,k6_10,k6_11,k6_12⟩,
             ⟨k7_8,k7_9,k7_10,k7_11,k7_12⟩,
             ⟨k8_9,k8_10,k8_11,k8_12⟩,
             ⟨k9_10,k9_11,k9_12⟩,
             ⟨k10_11,k10_12⟩,
             k11_12⟩
    subst x12
    apply finish a b x8 x9 x10 x11 x2 x3 x4 x5 x6 x7
    · have k0_1 : a ≠ b := neq
      have k0_2 : a ≠ x2 := Ne.symm (p2)
      have k1_2 : b ≠ x2 := Ne.symm (q2)
      have k0_3 : a ≠ x3 := Ne.symm (p3)
      have k1_3 : b ≠ x3 := Ne.symm (q3)
      have k0_4 : a ≠ x4 := Ne.symm (p4)
      have k1_4 : b ≠ x4 := Ne.symm (q4)
      have k0_5 : a ≠ x5 := Ne.symm (p5)
      have k1_5 : b ≠ x5 := Ne.symm (q5)
      have k0_6 : a ≠ x6 := Ne.symm (p6)
      have k1_6 : b ≠ x6 := Ne.symm (q6)
      have k0_7 : a ≠ x7 := Ne.symm (p7)
      have k1_7 : b ≠ x7 := Ne.symm (q7)
      have k0_8 : a ≠ x8 := Ne.symm (p8)
      have k1_8 : b ≠ x8 := Ne.symm (q8)
      have k0_9 : a ≠ x9 := Ne.symm (p9)
      have k1_9 : b ≠ x9 := Ne.symm (q9)
      have k0_10 : a ≠ x10 := Ne.symm (p10)
      have k1_10 : b ≠ x10 := Ne.symm (q10)
      have k0_11 : a ≠ x11 := Ne.symm (p11)
      have k1_11 : b ≠ x11 := Ne.symm (q11)
      have k2_8 : x2 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inl z))))
      have k3_8 : x3 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inl z)))))
      have k4_8 : x4 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
      have k5_8 : x5 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
      have k6_8 : x6 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
      have k7_8 : x7 ≠ x8 := Ne.symm (fun z => out8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
      have k2_6 : x2 ≠ x6 := Ne.symm (e6)
      have k2_3 : x2 ≠ x3 := Ne.symm (r3.1)
      have k3_4 : x3 ≠ x4 := Ne.symm (r4.1)
      have k4_5 : x4 ≠ x5 := Ne.symm (r5.1)
      have k5_6 : x5 ≠ x6 := Ne.symm (r6.1)
      have k6_7 : x6 ≠ x7 := Ne.symm (r7.1)
      have k2_7 : x2 ≠ x7 := r8.1
      have k8_9 : x8 ≠ x9 := Ne.symm (r9.1)
      have k9_10 : x9 ≠ x10 := Ne.symm (r10.1)
      have k10_11 : x10 ≠ x11 := Ne.symm (r11.1)
      have k8_11 : x8 ≠ x11 := r12.1
      have k2_4 : x2 ≠ x4 := clash A r3.2.1 r4.2.2.2.2
      have k2_5 : x2 ≠ x5 := pull A r3.2.1 r5.2.2.1 k3_4
      have k2_9 : x2 ≠ x9 := pull A r3.2.1 r9.2.2.1 k3_8
      have k2_11 : x2 ≠ x11 := pull B r8.2.2.1 r12.2.1 k7_8
      have k3_5 : x3 ≠ x5 := pull A r3.2.2.1 r5.2.2.1 k2_4
      have k3_6 : x3 ≠ x6 := pull A r3.2.2.1 r7.2.1 k2_7
      have k3_7 : x3 ≠ x7 := clash A r3.2.2.1 r8.2.2.2.1
      have k3_9 : x3 ≠ x9 := pull A r3.2.2.1 r9.2.2.1 k2_8
      have k3_10 : x3 ≠ x10 := pull A r3.2.2.1 r11.2.1 k2_11
      have k3_11 : x3 ≠ x11 := pull B r4.2.1 r12.2.1 k4_8
      have k4_6 : x4 ≠ x6 := clash A r5.2.1 r6.2.2.2.2
      have k4_7 : x4 ≠ x7 := pull A r5.2.1 r7.2.2.1 k5_6
      have k4_9 : x4 ≠ x9 := pull A r5.2.1 r9.2.2.1 k5_8
      have k4_10 : x4 ≠ x10 := pull B r4.2.2.1 r10.2.2.1 k3_9
      have k4_11 : x4 ≠ x11 := pull B r4.2.2.1 r12.2.1 k3_8
      have k5_7 : x5 ≠ x7 := pull A r5.2.2.1 r7.2.2.1 k4_6
      have k5_9 : x5 ≠ x9 := pull A r5.2.2.1 r9.2.2.1 k4_8
      have k5_10 : x5 ≠ x10 := pull A r5.2.2.1 r11.2.1 k4_11
      have k5_11 : x5 ≠ x11 := pull A r5.2.2.1 r11.2.2.1 k4_10
      have k6_9 : x6 ≠ x9 := pull A r7.2.1 r9.2.2.1 k7_8
      have k6_10 : x6 ≠ x10 := pull B r6.2.2.1 r10.2.2.1 k5_9
      have k6_11 : x6 ≠ x11 := pull B r6.2.2.1 r12.2.1 k5_8
      have k7_9 : x7 ≠ x9 := pull A r7.2.2.1 r9.2.2.1 k6_8
      have k7_10 : x7 ≠ x10 := pull A r7.2.2.1 r11.2.1 k6_11
      have k7_11 : x7 ≠ x11 := pull A r7.2.2.1 r11.2.2.1 k6_10
      have k8_10 : x8 ≠ x10 := clash A r9.2.1 r10.2.2.2.2
      have k9_11 : x9 ≠ x11 := clash A r9.2.2.1 r12.2.2.2.1
      have k2_10 : x2 ≠ x10 := Ne.symm (pull A r11.2.1 r3.2.1 (Ne.symm k3_11))
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
      exact ⟨⟨k0_1,k0_8,k0_9,k0_10,k0_11,k0_2,k0_3,k0_4,k0_5,k0_6,k0_7⟩,
             ⟨k1_8,k1_9,k1_10,k1_11,k1_2,k1_3,k1_4,k1_5,k1_6,k1_7⟩,
             ⟨k8_9,k8_10,k8_11,(Ne.symm k2_8),(Ne.symm k3_8),(Ne.symm k4_8),(Ne.symm k5_8),(Ne.symm k6_8),(Ne.symm k7_8)⟩,
             ⟨k9_10,k9_11,(Ne.symm k2_9),(Ne.symm k3_9),(Ne.symm k4_9),(Ne.symm k5_9),(Ne.symm k6_9),(Ne.symm k7_9)⟩,
             ⟨k10_11,(Ne.symm k2_10),(Ne.symm k3_10),(Ne.symm k4_10),(Ne.symm k5_10),(Ne.symm k6_10),(Ne.symm k7_10)⟩,
             ⟨(Ne.symm k2_11),(Ne.symm k3_11),(Ne.symm k4_11),(Ne.symm k5_11),(Ne.symm k6_11),(Ne.symm k7_11)⟩,
             ⟨k2_3,k2_4,k2_5,k2_6,k2_7⟩,
             ⟨k3_4,k3_5,k3_6,k3_7⟩,
             ⟨k4_5,k4_6,k4_7⟩,
             ⟨k5_6,k5_7⟩,
             k6_7⟩
    · exact t8_9
    · exact t10_11
    · exact t2_3
    · exact t4_5
    · exact t6_7
    · exact t9_10
    · exact t3_4
    · exact t5_6
    · exact Or.inr ⟨t11_12, t7_8⟩
  obtain ⟨x9,p9,q9,t8_9,r9⟩ := R.go p8 q8
  obtain ⟨x10,p10,q10,t9_10,r10⟩ := R.back p9 q9
  by_cases e10 : x10 = x2
  · subst x10
    obtain ⟨x10,out10⟩ := outside [a,b,x2,x3,x4,x5,x6,x7,x8,x9] (by simp)
    simp only [List.mem_cons,List.not_mem_nil] at out10
    have p10 : x10 ≠ a := by grind
    have q10 : x10 ≠ b := by grind
    obtain ⟨x11,p11,q11,t10_11,r11⟩ := R.go p10 q10
    obtain ⟨x12,p12,q12,t11_12,r12⟩ := R.back p11 q11
    exfalso; apply overcrowd [a,b,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] rfl
    have k0_1 : a ≠ b := neq
    have k0_2 : a ≠ x2 := Ne.symm (p2)
    have k1_2 : b ≠ x2 := Ne.symm (q2)
    have k0_3 : a ≠ x3 := Ne.symm (p3)
    have k1_3 : b ≠ x3 := Ne.symm (q3)
    have k0_4 : a ≠ x4 := Ne.symm (p4)
    have k1_4 : b ≠ x4 := Ne.symm (q4)
    have k0_5 : a ≠ x5 := Ne.symm (p5)
    have k1_5 : b ≠ x5 := Ne.symm (q5)
    have k0_6 : a ≠ x6 := Ne.symm (p6)
    have k1_6 : b ≠ x6 := Ne.symm (q6)
    have k0_7 : a ≠ x7 := Ne.symm (p7)
    have k1_7 : b ≠ x7 := Ne.symm (q7)
    have k0_8 : a ≠ x8 := Ne.symm (p8)
    have k1_8 : b ≠ x8 := Ne.symm (q8)
    have k0_9 : a ≠ x9 := Ne.symm (p9)
    have k1_9 : b ≠ x9 := Ne.symm (q9)
    have k0_10 : a ≠ x10 := Ne.symm (p10)
    have k1_10 : b ≠ x10 := Ne.symm (q10)
    have k0_11 : a ≠ x11 := Ne.symm (p11)
    have k1_11 : b ≠ x11 := Ne.symm (q11)
    have k0_12 : a ≠ x12 := Ne.symm (p12)
    have k1_12 : b ≠ x12 := Ne.symm (q12)
    have k2_10 : x2 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inl z))))
    have k3_10 : x3 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    have k4_10 : x4 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    have k5_10 : x5 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    have k6_10 : x6 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
    have k7_10 : x7 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
    have k8_10 : x8 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
    have k9_10 : x9 ≠ x10 := Ne.symm (fun z => out10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
    have k2_6 : x2 ≠ x6 := Ne.symm (e6)
    have k2_8 : x2 ≠ x8 := Ne.symm (e8)
    have k2_3 : x2 ≠ x3 := Ne.symm (r3.1)
    have k3_4 : x3 ≠ x4 := Ne.symm (r4.1)
    have k4_5 : x4 ≠ x5 := Ne.symm (r5.1)
    have k5_6 : x5 ≠ x6 := Ne.symm (r6.1)
    have k6_7 : x6 ≠ x7 := Ne.symm (r7.1)
    have k7_8 : x7 ≠ x8 := Ne.symm (r8.1)
    have k8_9 : x8 ≠ x9 := Ne.symm (r9.1)
    have k2_9 : x2 ≠ x9 := r10.1
    have k10_11 : x10 ≠ x11 := Ne.symm (r11.1)
    have k11_12 : x11 ≠ x12 := Ne.symm (r12.1)
    have k2_4 : x2 ≠ x4 := clash A r3.2.1 r4.2.2.2.2
    have k2_5 : x2 ≠ x5 := pull A r3.2.1 r5.2.2.1 k3_4
    have k2_7 : x2 ≠ x7 := pull B r10.2.2.1 r8.2.1 (Ne.symm k8_9)
    have k2_11 : x2 ≠ x11 := pull A r3.2.1 r11.2.2.1 k3_10
    have k3_5 : x3 ≠ x5 := pull A r3.2.2.1 r5.2.2.1 k2_4
    have k3_6 : x3 ≠ x6 := pull A r3.2.2.1 r7.2.1 k2_7
    have k3_7 : x3 ≠ x7 := pull A r3.2.2.1 r7.2.2.1 k2_6
    have k3_8 : x3 ≠ x8 := pull A r3.2.2.1 r9.2.1 k2_9
    have k3_9 : x3 ≠ x9 := clash A r3.2.2.1 r10.2.2.2.1
    have k3_11 : x3 ≠ x11 := pull A r3.2.2.1 r11.2.2.1 k2_10
    have k4_6 : x4 ≠ x6 := clash A r5.2.1 r6.2.2.2.2
    have k4_7 : x4 ≠ x7 := pull A r5.2.1 r7.2.2.1 k5_6
    have k4_8 : x4 ≠ x8 := pull B r4.2.2.1 r8.2.2.1 k3_7
    have k4_9 : x4 ≠ x9 := pull B r4.2.2.1 r10.2.1 (Ne.symm k2_3)
    have k4_11 : x4 ≠ x11 := pull A r5.2.1 r11.2.2.1 k5_10
    have k4_12 : x4 ≠ x12 := pull B r4.2.2.1 r12.2.2.1 k3_11
    have k5_7 : x5 ≠ x7 := pull A r5.2.2.1 r7.2.2.1 k4_6
    have k5_8 : x5 ≠ x8 := pull A r5.2.2.1 r9.2.1 k4_9
    have k5_9 : x5 ≠ x9 := pull A r5.2.2.1 r9.2.2.1 k4_8
    have k5_11 : x5 ≠ x11 := pull A r5.2.2.1 r11.2.2.1 k4_10
    have k6_8 : x6 ≠ x8 := clash A r7.2.1 r8.2.2.2.2
    have k6_9 : x6 ≠ x9 := pull A r7.2.1 r9.2.2.1 k7_8
    have k6_11 : x6 ≠ x11 := pull A r7.2.1 r11.2.2.1 k7_10
    have k6_12 : x6 ≠ x12 := pull B r6.2.2.1 r12.2.2.1 k5_11
    have k7_9 : x7 ≠ x9 := pull A r7.2.2.1 r9.2.2.1 k6_8
    have k7_11 : x7 ≠ x11 := pull A r7.2.2.1 r11.2.2.1 k6_10
    have k8_11 : x8 ≠ x11 := pull A r9.2.1 r11.2.2.1 k9_10
    have k8_12 : x8 ≠ x12 := pull B r8.2.2.1 r12.2.2.1 k7_11
    have k9_11 : x9 ≠ x11 := pull A r9.2.2.1 r11.2.2.1 k8_10
    have k9_12 : x9 ≠ x12 := pull B r10.2.1 r12.2.2.1 k2_11
    have k10_12 : x10 ≠ x12 := clash A r11.2.1 r12.2.2.2.2
    have k2_12 : x2 ≠ x12 := Ne.symm (pull B r12.2.2.1 r10.2.2.1 (Ne.symm k9_11))
    have k3_12 : x3 ≠ x12 := Ne.symm (pull B r12.2.2.1 r4.2.1 (Ne.symm k4_11))
    have k5_12 : x5 ≠ x12 := Ne.symm (pull B r12.2.2.1 r6.2.1 (Ne.symm k6_11))
    have k7_12 : x7 ≠ x12 := Ne.symm (pull B r12.2.2.1 r8.2.1 (Ne.symm k8_11))
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
    exact ⟨⟨k0_1,k0_2,k0_3,k0_4,k0_5,k0_6,k0_7,k0_8,k0_9,k0_10,k0_11,k0_12⟩,
           ⟨k1_2,k1_3,k1_4,k1_5,k1_6,k1_7,k1_8,k1_9,k1_10,k1_11,k1_12⟩,
           ⟨k2_3,k2_4,k2_5,k2_6,k2_7,k2_8,k2_9,k2_10,k2_11,k2_12⟩,
           ⟨k3_4,k3_5,k3_6,k3_7,k3_8,k3_9,k3_10,k3_11,k3_12⟩,
           ⟨k4_5,k4_6,k4_7,k4_8,k4_9,k4_10,k4_11,k4_12⟩,
           ⟨k5_6,k5_7,k5_8,k5_9,k5_10,k5_11,k5_12⟩,
           ⟨k6_7,k6_8,k6_9,k6_10,k6_11,k6_12⟩,
           ⟨k7_8,k7_9,k7_10,k7_11,k7_12⟩,
           ⟨k8_9,k8_10,k8_11,k8_12⟩,
           ⟨k9_10,k9_11,k9_12⟩,
           ⟨k10_11,k10_12⟩,
           k11_12⟩
  obtain ⟨x11,p11,q11,t10_11,r11⟩ := R.go p10 q10
  obtain ⟨x12,p12,q12,t11_12,r12⟩ := R.back p11 q11
  have close : x12 = x2 := by
    apply Classical.byContradiction
    intro ne
    exfalso; apply overcrowd [a,b,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] rfl
    have k0_1 : a ≠ b := neq
    have k0_2 : a ≠ x2 := Ne.symm (p2)
    have k1_2 : b ≠ x2 := Ne.symm (q2)
    have k0_3 : a ≠ x3 := Ne.symm (p3)
    have k1_3 : b ≠ x3 := Ne.symm (q3)
    have k0_4 : a ≠ x4 := Ne.symm (p4)
    have k1_4 : b ≠ x4 := Ne.symm (q4)
    have k0_5 : a ≠ x5 := Ne.symm (p5)
    have k1_5 : b ≠ x5 := Ne.symm (q5)
    have k0_6 : a ≠ x6 := Ne.symm (p6)
    have k1_6 : b ≠ x6 := Ne.symm (q6)
    have k0_7 : a ≠ x7 := Ne.symm (p7)
    have k1_7 : b ≠ x7 := Ne.symm (q7)
    have k0_8 : a ≠ x8 := Ne.symm (p8)
    have k1_8 : b ≠ x8 := Ne.symm (q8)
    have k0_9 : a ≠ x9 := Ne.symm (p9)
    have k1_9 : b ≠ x9 := Ne.symm (q9)
    have k0_10 : a ≠ x10 := Ne.symm (p10)
    have k1_10 : b ≠ x10 := Ne.symm (q10)
    have k0_11 : a ≠ x11 := Ne.symm (p11)
    have k1_11 : b ≠ x11 := Ne.symm (q11)
    have k0_12 : a ≠ x12 := Ne.symm (p12)
    have k1_12 : b ≠ x12 := Ne.symm (q12)
    have k2_6 : x2 ≠ x6 := Ne.symm (e6)
    have k2_8 : x2 ≠ x8 := Ne.symm (e8)
    have k2_10 : x2 ≠ x10 := Ne.symm (e10)
    have k2_12 : x2 ≠ x12 := Ne.symm (ne)
    have k2_3 : x2 ≠ x3 := Ne.symm (r3.1)
    have k3_4 : x3 ≠ x4 := Ne.symm (r4.1)
    have k4_5 : x4 ≠ x5 := Ne.symm (r5.1)
    have k5_6 : x5 ≠ x6 := Ne.symm (r6.1)
    have k6_7 : x6 ≠ x7 := Ne.symm (r7.1)
    have k7_8 : x7 ≠ x8 := Ne.symm (r8.1)
    have k8_9 : x8 ≠ x9 := Ne.symm (r9.1)
    have k9_10 : x9 ≠ x10 := Ne.symm (r10.1)
    have k10_11 : x10 ≠ x11 := Ne.symm (r11.1)
    have k11_12 : x11 ≠ x12 := Ne.symm (r12.1)
    have k2_4 : x2 ≠ x4 := clash A r3.2.1 r4.2.2.2.2
    have k2_5 : x2 ≠ x5 := pull A r3.2.1 r5.2.2.1 k3_4
    have k3_5 : x3 ≠ x5 := pull A r3.2.2.1 r5.2.2.1 k2_4
    have k3_6 : x3 ≠ x6 := pull B r4.2.1 r6.2.2.1 k4_5
    have k3_7 : x3 ≠ x7 := pull A r3.2.2.1 r7.2.2.1 k2_6
    have k3_9 : x3 ≠ x9 := pull A r3.2.2.1 r9.2.2.1 k2_8
    have k3_11 : x3 ≠ x11 := pull A r3.2.2.1 r11.2.2.1 k2_10
    have k4_6 : x4 ≠ x6 := clash A r5.2.1 r6.2.2.2.2
    have k4_7 : x4 ≠ x7 := pull A r5.2.1 r7.2.2.1 k5_6
    have k4_8 : x4 ≠ x8 := pull B r4.2.2.1 r8.2.2.1 k3_7
    have k4_10 : x4 ≠ x10 := pull B r4.2.2.1 r10.2.2.1 k3_9
    have k4_12 : x4 ≠ x12 := pull B r4.2.2.1 r12.2.2.1 k3_11
    have k5_7 : x5 ≠ x7 := pull A r5.2.2.1 r7.2.2.1 k4_6
    have k5_8 : x5 ≠ x8 := pull B r6.2.1 r8.2.2.1 k6_7
    have k5_9 : x5 ≠ x9 := pull A r5.2.2.1 r9.2.2.1 k4_8
    have k5_11 : x5 ≠ x11 := pull A r5.2.2.1 r11.2.2.1 k4_10
    have k6_8 : x6 ≠ x8 := clash A r7.2.1 r8.2.2.2.2
    have k6_9 : x6 ≠ x9 := pull A r7.2.1 r9.2.2.1 k7_8
    have k6_10 : x6 ≠ x10 := pull B r6.2.2.1 r10.2.2.1 k5_9
    have k6_12 : x6 ≠ x12 := pull B r6.2.2.1 r12.2.2.1 k5_11
    have k2_7 : x2 ≠ x7 := Ne.symm (pull A r7.2.2.1 r3.2.1 (Ne.symm k3_6))
    have k7_9 : x7 ≠ x9 := pull A r7.2.2.1 r9.2.2.1 k6_8
    have k7_10 : x7 ≠ x10 := pull B r8.2.1 r10.2.2.1 k8_9
    have k7_11 : x7 ≠ x11 := pull A r7.2.2.1 r11.2.2.1 k6_10
    have k3_8 : x3 ≠ x8 := Ne.symm (pull B r8.2.2.1 r4.2.1 (Ne.symm k4_7))
    have k8_10 : x8 ≠ x10 := clash A r9.2.1 r10.2.2.2.2
    have k8_11 : x8 ≠ x11 := pull A r9.2.1 r11.2.2.1 k9_10
    have k8_12 : x8 ≠ x12 := pull B r8.2.2.1 r12.2.2.1 k7_11
    have k2_9 : x2 ≠ x9 := Ne.symm (pull A r9.2.2.1 r3.2.1 (Ne.symm k3_8))
    have k4_9 : x4 ≠ x9 := Ne.symm (pull A r9.2.2.1 r5.2.1 (Ne.symm k5_8))
    have k9_11 : x9 ≠ x11 := pull A r9.2.2.1 r11.2.2.1 k8_10
    have k9_12 : x9 ≠ x12 := pull B r10.2.1 r12.2.2.1 k10_11
    have k3_10 : x3 ≠ x10 := Ne.symm (pull B r10.2.2.1 r4.2.1 (Ne.symm k4_9))
    have k5_10 : x5 ≠ x10 := Ne.symm (pull B r10.2.2.1 r6.2.1 (Ne.symm k6_9))
    have k10_12 : x10 ≠ x12 := clash A r11.2.1 r12.2.2.2.2
    have k2_11 : x2 ≠ x11 := Ne.symm (pull A r11.2.2.1 r3.2.1 (Ne.symm k3_10))
    have k4_11 : x4 ≠ x11 := Ne.symm (pull A r11.2.2.1 r5.2.1 (Ne.symm k5_10))
    have k6_11 : x6 ≠ x11 := Ne.symm (pull A r11.2.2.1 r7.2.1 (Ne.symm k7_10))
    have k3_12 : x3 ≠ x12 := Ne.symm (pull B r12.2.2.1 r4.2.1 (Ne.symm k4_11))
    have k5_12 : x5 ≠ x12 := Ne.symm (pull B r12.2.2.1 r6.2.1 (Ne.symm k6_11))
    have k7_12 : x7 ≠ x12 := Ne.symm (pull B r12.2.2.1 r8.2.1 (Ne.symm k8_11))
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
    exact ⟨⟨k0_1,k0_2,k0_3,k0_4,k0_5,k0_6,k0_7,k0_8,k0_9,k0_10,k0_11,k0_12⟩,
           ⟨k1_2,k1_3,k1_4,k1_5,k1_6,k1_7,k1_8,k1_9,k1_10,k1_11,k1_12⟩,
           ⟨k2_3,k2_4,k2_5,k2_6,k2_7,k2_8,k2_9,k2_10,k2_11,k2_12⟩,
           ⟨k3_4,k3_5,k3_6,k3_7,k3_8,k3_9,k3_10,k3_11,k3_12⟩,
           ⟨k4_5,k4_6,k4_7,k4_8,k4_9,k4_10,k4_11,k4_12⟩,
           ⟨k5_6,k5_7,k5_8,k5_9,k5_10,k5_11,k5_12⟩,
           ⟨k6_7,k6_8,k6_9,k6_10,k6_11,k6_12⟩,
           ⟨k7_8,k7_9,k7_10,k7_11,k7_12⟩,
           ⟨k8_9,k8_10,k8_11,k8_12⟩,
           ⟨k9_10,k9_11,k9_12⟩,
           ⟨k10_11,k10_12⟩,
           k11_12⟩
  subst x12
  apply finish a b x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  · have k0_1 : a ≠ b := neq
    have k0_2 : a ≠ x2 := Ne.symm (p2)
    have k1_2 : b ≠ x2 := Ne.symm (q2)
    have k0_3 : a ≠ x3 := Ne.symm (p3)
    have k1_3 : b ≠ x3 := Ne.symm (q3)
    have k0_4 : a ≠ x4 := Ne.symm (p4)
    have k1_4 : b ≠ x4 := Ne.symm (q4)
    have k0_5 : a ≠ x5 := Ne.symm (p5)
    have k1_5 : b ≠ x5 := Ne.symm (q5)
    have k0_6 : a ≠ x6 := Ne.symm (p6)
    have k1_6 : b ≠ x6 := Ne.symm (q6)
    have k0_7 : a ≠ x7 := Ne.symm (p7)
    have k1_7 : b ≠ x7 := Ne.symm (q7)
    have k0_8 : a ≠ x8 := Ne.symm (p8)
    have k1_8 : b ≠ x8 := Ne.symm (q8)
    have k0_9 : a ≠ x9 := Ne.symm (p9)
    have k1_9 : b ≠ x9 := Ne.symm (q9)
    have k0_10 : a ≠ x10 := Ne.symm (p10)
    have k1_10 : b ≠ x10 := Ne.symm (q10)
    have k0_11 : a ≠ x11 := Ne.symm (p11)
    have k1_11 : b ≠ x11 := Ne.symm (q11)
    have k2_6 : x2 ≠ x6 := Ne.symm (e6)
    have k2_8 : x2 ≠ x8 := Ne.symm (e8)
    have k2_10 : x2 ≠ x10 := Ne.symm (e10)
    have k2_3 : x2 ≠ x3 := Ne.symm (r3.1)
    have k3_4 : x3 ≠ x4 := Ne.symm (r4.1)
    have k4_5 : x4 ≠ x5 := Ne.symm (r5.1)
    have k5_6 : x5 ≠ x6 := Ne.symm (r6.1)
    have k6_7 : x6 ≠ x7 := Ne.symm (r7.1)
    have k7_8 : x7 ≠ x8 := Ne.symm (r8.1)
    have k8_9 : x8 ≠ x9 := Ne.symm (r9.1)
    have k9_10 : x9 ≠ x10 := Ne.symm (r10.1)
    have k10_11 : x10 ≠ x11 := Ne.symm (r11.1)
    have k2_11 : x2 ≠ x11 := r12.1
    have k2_4 : x2 ≠ x4 := clash A r3.2.1 r4.2.2.2.2
    have k2_5 : x2 ≠ x5 := pull A r3.2.1 r5.2.2.1 k3_4
    have k2_9 : x2 ≠ x9 := pull B r12.2.2.1 r10.2.1 (Ne.symm k10_11)
    have k3_5 : x3 ≠ x5 := pull A r3.2.2.1 r5.2.2.1 k2_4
    have k3_6 : x3 ≠ x6 := pull B r4.2.1 r6.2.2.1 k4_5
    have k3_7 : x3 ≠ x7 := pull A r3.2.2.1 r7.2.2.1 k2_6
    have k3_8 : x3 ≠ x8 := pull A r3.2.2.1 r9.2.1 k2_9
    have k3_9 : x3 ≠ x9 := pull A r3.2.2.1 r9.2.2.1 k2_8
    have k3_10 : x3 ≠ x10 := pull A r3.2.2.1 r11.2.1 k2_11
    have k3_11 : x3 ≠ x11 := clash A r3.2.2.1 r12.2.2.2.1
    have k4_6 : x4 ≠ x6 := clash A r5.2.1 r6.2.2.2.2
    have k4_7 : x4 ≠ x7 := pull A r5.2.1 r7.2.2.1 k5_6
    have k4_8 : x4 ≠ x8 := pull B r4.2.2.1 r8.2.2.1 k3_7
    have k4_9 : x4 ≠ x9 := pull B r4.2.2.1 r10.2.1 k3_10
    have k4_10 : x4 ≠ x10 := pull B r4.2.2.1 r10.2.2.1 k3_9
    have k4_11 : x4 ≠ x11 := pull B r4.2.2.1 r12.2.1 (Ne.symm k2_3)
    have k5_7 : x5 ≠ x7 := pull A r5.2.2.1 r7.2.2.1 k4_6
    have k5_8 : x5 ≠ x8 := pull A r5.2.2.1 r9.2.1 k4_9
    have k5_9 : x5 ≠ x9 := pull A r5.2.2.1 r9.2.2.1 k4_8
    have k5_10 : x5 ≠ x10 := pull A r5.2.2.1 r11.2.1 k4_11
    have k5_11 : x5 ≠ x11 := pull A r5.2.2.1 r11.2.2.1 k4_10
    have k6_8 : x6 ≠ x8 := clash A r7.2.1 r8.2.2.2.2
    have k6_9 : x6 ≠ x9 := pull A r7.2.1 r9.2.2.1 k7_8
    have k6_10 : x6 ≠ x10 := pull B r6.2.2.1 r10.2.2.1 k5_9
    have k6_11 : x6 ≠ x11 := pull B r6.2.2.1 r12.2.1 (Ne.symm k2_5)
    have k2_7 : x2 ≠ x7 := Ne.symm (pull A r7.2.2.1 r3.2.1 (Ne.symm k3_6))
    have k7_9 : x7 ≠ x9 := pull A r7.2.2.1 r9.2.2.1 k6_8
    have k7_10 : x7 ≠ x10 := pull A r7.2.2.1 r11.2.1 k6_11
    have k7_11 : x7 ≠ x11 := pull A r7.2.2.1 r11.2.2.1 k6_10
    have k8_10 : x8 ≠ x10 := clash A r9.2.1 r10.2.2.2.2
    have k8_11 : x8 ≠ x11 := pull A r9.2.1 r11.2.2.1 k9_10
    have k9_11 : x9 ≠ x11 := pull A r9.2.2.1 r11.2.2.1 k8_10
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,and_true]
    exact ⟨⟨k0_1,k0_2,k0_3,k0_4,k0_5,k0_6,k0_7,k0_8,k0_9,k0_10,k0_11⟩,
           ⟨k1_2,k1_3,k1_4,k1_5,k1_6,k1_7,k1_8,k1_9,k1_10,k1_11⟩,
           ⟨k2_3,k2_4,k2_5,k2_6,k2_7,k2_8,k2_9,k2_10,k2_11⟩,
           ⟨k3_4,k3_5,k3_6,k3_7,k3_8,k3_9,k3_10,k3_11⟩,
           ⟨k4_5,k4_6,k4_7,k4_8,k4_9,k4_10,k4_11⟩,
           ⟨k5_6,k5_7,k5_8,k5_9,k5_10,k5_11⟩,
           ⟨k6_7,k6_8,k6_9,k6_10,k6_11⟩,
           ⟨k7_8,k7_9,k7_10,k7_11⟩,
           ⟨k8_9,k8_10,k8_11⟩,
           ⟨k9_10,k9_11⟩,
           k10_11⟩
  · exact t2_3
  · exact t4_5
  · exact t6_7
  · exact t8_9
  · exact t10_11
  · exact t3_4
  · exact t7_8
  · exact t9_10
  · exact Or.inl ⟨t5_6, t11_12⟩

end Orchard
end

-- From classifyCore.lean
section
-- SPDX-License-Identifier: MIT
namespace Classify.Twenty
open Classify.Twelve
open Orchard hiding Triple V

def star (z:Bool) := StarA ++ if z then StarB1 else StarB2
def U := blocks ++ pairs.map (fun e => (e.1,e.1,e.2))
def footprint (t : Triple) :=
  if t.1 = t.2.1 then [(t.1,t.1),(t.1,t.2.2),(t.2.2,t.2.2)] else sides t
def slots := vs.flatMap fun a => (vs.filter fun b => a≤b).map fun b => (a,b)
def flag (e : Edge) : Nat := 2^(e.1.val*12+e.2.val)
def tag (t : Triple) := ((footprint t).map flag).foldr (· ||| ·) 0
def fill (ts : List Triple) := (ts.map tag).foldr (· ||| ·) 0
abbrev Panel := List (Nat × List (Nat × Triple))
def table : Panel :=
  slots.map fun e => (flag e, (U.filter (fun t => (footprint t).contains e)).map (fun t => (tag t,t)))
def paths : Panel → Nat → List Triple → List (List Triple)
  | [],_,acc => [acc]
  | (bit,opts)::rs,m,acc =>
    if m &&& bit != 0 then paths rs m acc
    else opts.flatMap fun (code,t) =>
       if m &&& code == 0 then paths rs (m ||| code) (t :: acc) else []

/- A row (a,a,b) denotes an uncovered pair a<b. Its footprint contains
   the edge (a,b) and the two required unmatched-vertex slots (a,a),(b,b).
   Ordinary rows are the triples with three distinct increasing labels. -/
def holds (xs : List Triple) (f : V → V) (t : Triple) : Prop :=
  if t.1 = t.2.1 then edge (f t.1) (f t.2.2) ∈ leave xs
  else Appears xs (f t.1) (f t.2.1) (f t.2.2)

variable {xs : List Triple} {f : V → V} {a b c d : V}

theorem onto (hf : Function.Injective f) (x : V) : ∃ y, f y = x := by
  apply Classical.byContradiction
  intro h
  apply overcrowd (x :: vs.map f) (by simp [vs])
  apply List.nodup_cons.mpr
  refine ⟨fun hm => ?_,?_⟩
  · obtain ⟨y,_,hy⟩ := List.mem_map.mp hm
    exact h ⟨y,hy⟩
  · exact List.Pairwise.map f (fun _ _ ne eq => ne (hf eq)) (List.nodup_finRange _)

theorem miss_unique (hp : Packing xs) (hn : xs.length = 20)
    (h : edge a b ∈ leave xs) (k : edge a c ∈ leave xs) : b = c := by
  by_cases e : c=a
  · subst c
    have m := (mem_pairs a a).mp (by simpa [edge] using (List.mem_filter.mp k).1)
    exact (Fin.lt_irrefl a m).elim
  by_cases l : c=b
  · exact l.symm
  obtain ⟨u,hu⟩ := mate hp hn h e l
  exact (no_appe hp k hu).elim

theorem missing_at (hp : Packing xs) (hn : xs.length = 20) (a : V) :
    ∃ b, b ≠ a ∧ edge a b ∈ leave xs := by
  obtain ⟨⟨i,j⟩,h⟩ := List.length_eq_one_iff.mp (degree_one hp hn a)
  obtain ⟨hm,ht⟩ := List.mem_filter.mp
    (show (i,j) ∈ (leave xs).filter (touches a) by rw [h]; simp)
  have hl := (mem_pairs i j).mp (List.mem_filter.mp hm).1
  simp [touches] at ht
  rcases ht with rfl|rfl
  · exact ⟨j,(Fin.ne_of_lt hl).symm,by simpa [edge,hl]⟩
  · exact ⟨i,Fin.ne_of_lt hl,by rw [edge_flip]; simpa [edge,hl]⟩

theorem inU (i j k : V) : (i,j,k) ∈ U ↔ (i<j ∧ j<k) ∨ (i=j ∧ j<k) := by
  rw [U,List.mem_append,mem_blocks,List.mem_map]
  constructor
  · rintro (h|⟨⟨a,b⟩,hm,he⟩)
    · exact Or.inl h
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact Or.inr ⟨rfl,(mem_pairs _ _).mp hm⟩
  · rintro (h|⟨rfl,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(_,k),(mem_pairs _ _).mpr h,rfl⟩

theorem slot_exists (hp : Packing xs) (hn : xs.length = 20) (hf : Function.Injective f)
    (e : Edge) (he : e ∈ slots) :
    ∃ t ∈ U, holds xs f t ∧ e ∈ footprint t := by
  obtain ⟨i,j⟩ := e
  have le : i ≤ j := by simpa [slots,vs,List.mem_finRange] using he
  by_cases eq : i=j
  · subst j
    obtain ⟨b,hb,hm⟩ := missing_at hp hn (f i)
    obtain ⟨k,rfl⟩ := onto hf b
    have hi : i ≠ k := fun e => hb (congrArg f e.symm)
    rcases Fin.lt_or_le i k with h|h
    · exact ⟨(i,i,k),(inU _ _ _).mpr (Or.inr ⟨rfl,h⟩),by simp [holds,hm],by simp [footprint]⟩
    · have hk : k<i := by grind
      rw [edge_flip] at hm
      exact ⟨(k,k,i),(inU _ _ _).mpr (Or.inr ⟨rfl,hk⟩),by simp [holds,hm],by simp [footprint]⟩
  have lt : i < j := by grind
  by_cases hij : edge (f i) (f j) ∈ used xs
  · obtain ⟨c,hc⟩ := used_appe hij
    obtain ⟨k,rfl⟩ := onto hf c
    obtain ⟨_,ni,nj,_⟩ := appe_info hp hc
    have ki : k ≠ i := fun e => ni (congrArg f e.symm)
    have kj : k ≠ j := fun e => nj (congrArg f e.symm)
    rcases Fin.lt_or_le k i with h|h
    · refine ⟨(k,i,j),(inU _ _ _).mpr (Or.inl ⟨h,lt⟩),?_,by simp [footprint,sides,ki]⟩
      simpa [holds,ki] using appe_flip (appe_swap hc)
    rcases Fin.lt_or_le j k with h'|h'
    · refine ⟨(i,j,k),(inU _ _ _).mpr (Or.inl ⟨lt,h'⟩),?_,by simp [footprint,sides,eq]⟩
      simpa [holds,eq] using hc
    · refine ⟨(i,k,j),(inU _ _ _).mpr (Or.inl ⟨by grind,by grind⟩),?_,by simp [footprint,sides,ki.symm]⟩
      simpa [holds,ki.symm] using appe_swap hc
  · have h : edge (f i) (f j) ∈ leave xs :=
      List.mem_filter.mpr ⟨edge_lt _ _ (fun e => eq (hf e)), by simp [hij]⟩
    exact ⟨(i,i,j),(inU _ _ _).mpr (Or.inr ⟨rfl,lt⟩),by simp [holds,h],by simp [footprint]⟩


def marker (i k : V) := if i<k then (i,i,k) else (k,k,i)
def ordered (i j k : V) := if k<i then (k,i,j) else if j<k then (i,j,k) else (i,k,j)

def resolved (xs : List Triple) (f : V → V) (t : Triple) (i j : V) : Prop :=
  if i=j then ∃ k, k ≠ i ∧ edge (f i) (f k) ∈ leave xs ∧ t = marker i k
  else (edge (f i) (f j) ∈ leave xs ∧ t = (i,i,j)) ∨
    ∃ k, Appears xs (f i) (f j) (f k) ∧ t = ordered i j k

theorem resolve {t : Triple} {i j : V} (ht : t ∈ U) (hh : holds xs f t)
    (he : (i,j) ∈ footprint t) : resolved xs f t i j := by
  obtain ⟨a,b,c⟩ := t
  rcases (inU a b c).mp ht with ⟨ab,bc⟩|⟨rfl,ac⟩
  · have ac := Fin.lt_trans ab bc
    have na := Fin.ne_of_lt ab
    have nb := Fin.ne_of_lt bc
    have nc := Fin.ne_of_lt ac
    simp only [holds,na,ite_false] at hh
    simp [footprint,na,sides] at he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [resolved,if_neg na]
      exact Or.inr ⟨c,hh,by unfold ordered; split <;> grind⟩
    · rw [resolved,if_neg nc]
      exact Or.inr ⟨b,appe_swap hh,by unfold ordered; split <;> grind⟩
    · rw [resolved,if_neg nb]
      exact Or.inr ⟨a,appe_swap (appe_flip hh),by unfold ordered; split <;> grind⟩
  · have na := Fin.ne_of_lt ac
    simp [holds] at hh
    simp [footprint] at he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [resolved,if_pos rfl]
      exact ⟨c,na.symm,hh,by simp [marker,ac]⟩
    · rw [resolved,if_neg na]
      exact Or.inl ⟨hh,rfl⟩
    · rw [resolved,if_pos rfl]
      exact ⟨a,na,by rw [edge_flip]; exact hh,by unfold marker; split <;> grind⟩

theorem shared {s t : Triple} {e : Edge} (hp : Packing xs) (hn : xs.length=20)
    (hf : Function.Injective f)
    (hs : s ∈ U) (ht : t ∈ U) (ps : holds xs f s) (pt : holds xs f t)
    (es : e ∈ footprint s) (et : e ∈ footprint t) : s = t := by
  obtain ⟨i,j⟩ := e
  have a := resolve hs ps es
  have b := resolve ht pt et
  unfold resolved at a b
  by_cases h : i=j
  · rw [if_pos h] at a b
    obtain ⟨x,_,hx,rfl⟩ := a
    obtain ⟨y,_,hy,rfl⟩ := b
    rw [hf (miss_unique hp hn hx hy)]
  · rw [if_neg h] at a b
    rcases a with ⟨ha,rfl⟩|⟨x,hx,rfl⟩ <;> rcases b with ⟨hb,rfl⟩|⟨y,hy,rfl⟩
    · rfl
    · exact (no_appe hp ha hy).elim
    · exact (no_appe hp hb hx).elim
    · rw [hf (appe_unique hp hx hy)]

def slotID (e : Edge) := e.1.val*12+e.2.val
theorem slotID_inj (i j : Edge) (h : slotID i = slotID j) : i = j := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  change a.val*12+b.val = c.val*12+d.val at h
  have ac : a=c := by apply Fin.ext; omega
  have bd : b=d := by apply Fin.ext; omega
  rw [ac,bd]

theorem bit_mem (L : List Edge) (n : Nat) :
    ((L.map flag).foldr (· ||| ·) 0).testBit n = true ↔ ∃ e ∈ L, slotID e = n := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,ih]
    simp [flag,slotID,Nat.testBit_two_pow]

theorem tag_hit {e : Edge} {t : Triple} (he : e ∈ footprint t) :
    tag t &&& flag e ≠ 0 := by
  intro h
  have hm : (tag t).testBit (slotID e) = true := (bit_mem _ _).mpr ⟨e,he,rfl⟩
  have hb := congrArg (fun m : Nat => m.testBit (slotID e)) h
  simp only [Nat.testBit_and,hm] at hb
  simp [flag,slotID] at hb

theorem tag_shared {s t : Triple} (hp : Packing xs) (hn : xs.length=20)
    (hf : Function.Injective f)
    (hs : s ∈ U) (ht : t ∈ U) (ps : holds xs f s) (pt : holds xs f t)
    (ne : s ≠ t) : tag s &&& tag t = 0 := by
  apply Nat.eq_of_testBit_eq
  intro n
  simp only [Nat.testBit_and,Nat.zero_testBit]
  by_cases h : (tag s).testBit n = true ∧ (tag t).testBit n = true
  · obtain ⟨x,hx,ex⟩ := (bit_mem _ _).mp h.1
    obtain ⟨y,hy,ey⟩ := (bit_mem _ _).mp h.2
    rw [slotID_inj x y (ex.trans ey.symm)] at hx
    exact (ne (shared hp hn hf hs ht ps pt hx hy)).elim
  · exact Bool.eq_false_iff.mpr (fun a => h (Bool.and_eq_true_iff.mp a))

theorem free_fill (A : List Triple) (c : Nat) :
    fill A &&& c = 0 ↔ ∀ t ∈ A, tag t &&& c = 0 := by
  induction A with
  | nil => simp [fill]
  | cons a A ih =>
    change (tag a ||| fill A) &&& c = 0 ↔ _
    rw [Nat.and_or_distrib_right,Nat.or_eq_zero_iff,ih,List.forall_mem_cons]

def Fits (xs : List Triple) (f : V → V) (L : List Triple) : Prop :=
  ∀ t ∈ L, t ∈ U ∧ holds xs f t

theorem path_exists (hp : Packing xs) (hn : xs.length=20) (hf : Function.Injective f)
    (P : Panel) (hP : P ⊆ table) (A : List Triple) (ha : Fits xs f A) :
    ∃ C ∈ paths P (fill A) A, Fits xs f C := by
  induction P generalizing A with
  | nil => exact ⟨A,List.mem_cons_self,ha⟩
  | cons r rs ih =>
    obtain ⟨bit,opts⟩ := r
    have hr := hP List.mem_cons_self
    have sub : rs ⊆ table := fun _ h => hP (List.mem_cons_of_mem _ h)
    rw [paths]
    split
    · exact ih sub A ha
    rename_i free
    obtain ⟨e,he,eq⟩ := List.mem_map.mp hr
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨t,ht,pt,et⟩ := slot_exists hp hn hf e he
    have avail : fill A &&& tag t = 0 := by
      apply (free_fill _ _).mpr
      intro b hb
      have ne : b ≠ t := by
        intro same
        subst b
        have hh : fill A &&& flag e = 0 := by simpa using free
        exact tag_hit et ((free_fill _ _).mp hh _ hb)
      exact tag_shared hp hn hf (ha b hb).1 ht (ha b hb).2 pt ne
    have hi : Fits xs f (t :: A) := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|h
      · exact ⟨ht,pt⟩
      · exact ha b h
    obtain ⟨C,hc,hh⟩ := ih sub _ hi
    refine ⟨C,List.mem_flatMap.mpr ⟨(tag t,t),?_,?_⟩,hh⟩
    · exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht,List.contains_iff_mem.mpr et⟩, rfl⟩
    · change C ∈ (if fill A &&& tag t == 0 then paths rs (fill A ||| tag t) (t::A) else [])
      rw [if_pos (by simp [avail]),Nat.or_comm]
      exact hc

theorem star_valid : ∀ z : Bool, (star z).all
    (fun t => decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true := by decide +kernel

theorem star_fits (z : Bool)
    (n : ∀ a b c, (a,b,c) ∈ star z → Appears xs (f a) (f b) (f c)) :
    Fits xs f (star z) := by
  rintro ⟨i,j,k⟩ ht
  have h := of_decide_eq_true (List.all_eq_true.mp (star_valid z) _ ht)
  refine ⟨(inU _ _ _).mpr (Or.inl h),?_⟩
  have ne : i≠j := Fin.ne_of_lt h.1
  simpa [holds,ne] using n _ _ _ ht

/- Verification of the compact relabeling witnesses. A code specifies
   a representative and the twelve digits of its vertex permutation. -/
def repr (n : Nat) := reps20[n%5]'(show n%5 < 5 from Nat.mod_lt _ (by decide))
def perm (n : Nat) (i : V) : V :=
  ⟨((n/5)/(12^i.val))%12, Nat.mod_lt _ (by decide)⟩
def injCheck (p : V → V) :=
  vs.all fun i => vs.all fun j => decide (p i ≠ p j ∨ i=j)

def sort3 (a b c : V) := if a<b then ordered a b c else ordered b a c

def ordinary (L : List Triple) := L.filter (fun t => t.1 != t.2.1)

def witness (L : List Triple) (n : Nat) : Bool :=
  let p := perm n
  let tr := ordinary L
  injCheck p && (repr n).all fun (a,b,c) => tr.contains (sort3 (p a) (p b) (p c))

def allChecked : List (List Triple) → List Nat → Bool
  | [],[] => true
  | L::Ls, c::cs => witness L c && allChecked Ls cs
  | _,_ => false

theorem accepted {Ls : List (List Triple)} {cs : List Nat} (h : allChecked Ls cs = true)
    {L : List Triple} (hm : L ∈ Ls) : ∃ n, witness L n = true := by
  induction Ls generalizing cs with
  | nil => simp at hm
  | cons a Ls ih =>
    cases cs with
    | nil => simp [allChecked] at h
    | cons c cs =>
      rw [allChecked,Bool.and_eq_true_iff] at h
      rcases List.mem_cons.mp hm with rfl | hx
      · exact ⟨c,h.1⟩
      · exact ih h.2 hx

theorem inj_pass {p : V → V} (h : injCheck p = true) : Function.Injective p := by
  intro i j eq
  have t := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange _)) j (List.mem_finRange _)
  exact (of_decide_eq_true t).resolve_left (fun ne => ne eq)

theorem transfer {L : List Triple} (hl : Fits xs f L)
    (h : (a,b,c) ∈ ordinary L) : Appears xs (f a) (f b) (f c) := by
  obtain ⟨hm,ha⟩ := List.mem_filter.mp h
  have he : a≠b := by simpa using ha
  simpa [holds,he] using (hl _ hm).2

theorem transfer_ord {L : List Triple} (hl : Fits xs f L)
    (h : ordered a b c ∈ ordinary L) : Appears xs (f a) (f b) (f c) := by
  unfold ordered at h
  split at h
  · exact appe_swap (appe_flip (transfer hl h))
  split at h
  · exact transfer hl h
  · exact appe_swap (transfer hl h)

theorem transfer_sorted {L : List Triple} (hl : Fits xs f L)
    (h : sort3 a b c ∈ ordinary L) : Appears xs (f a) (f b) (f c) := by
  unfold sort3 at h
  split at h
  · exact transfer_ord hl h
  · exact appe_flip (transfer_ord hl h)

theorem apply_witness {L : List Triple} (hf : Function.Injective f) (hl : Fits xs f L)
    {n : Nat} (h : witness L n = true) :
    ∃ T ∈ reps20, ∃ g : V → V, Function.Injective g ∧
      ∀ a b c, (a,b,c) ∈ T → Appears xs (g a) (g b) (g c) := by
  obtain ⟨hi,hm⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨repr n, List.getElem_mem _, f ∘ perm n, hf.comp (inj_pass hi), ?_⟩
  intro a b c ht
  have hh := List.all_eq_true.mp hm (a,b,c) ht
  exact transfer_sorted (f := f) (a := perm n a) (b := perm n b) (c := perm n c) hl (List.contains_iff_mem.mp hh)

end Classify.Twenty
end

-- From classifyKernelBase.lean
section
-- SPDX-License-Identifier: MIT

namespace Classify.Twenty.Kernel
open Classify.Twelve Classify.Twenty

def source (e : Edge) : Nat × List (Nat × Triple) :=
  (flag e,(U.filter fun t => (footprint t).contains e).map fun t => (tag t,t))

theorem row_in {r : Nat × List (Nat × Triple)} (e : Edge) (h : e ∈ slots)
    (he : source e = r) : r ∈ table :=
  List.mem_map.mpr ⟨e,h,he⟩

theorem separate (P Q : Panel) (hP : P ⊆ table) (A : List Triple) {C : List Triple}
    (h : C ∈ paths (P++Q) (fill A) A) :
    ∃ B ∈ paths P (fill A) A, C ∈ paths Q (fill B) B := by
  induction P generalizing A with
  | nil => exact ⟨A,List.mem_cons_self,h⟩
  | cons r rs ih =>
    obtain ⟨bit,opts⟩ := r
    have tail : rs ⊆ table := fun _ ht => hP (List.mem_cons_of_mem _ ht)
    rw [List.cons_append,paths] at h
    rw [paths]
    split at h
    · rename_i nz
      rw [if_pos nz]
      exact ih tail _ h
    · rename_i hz
      rw [if_neg hz]
      obtain ⟨⟨code,t⟩,hm,hit⟩ := List.mem_flatMap.mp h
      change C ∈ (if fill A &&& code == 0 then paths (rs ++ Q) (fill A ||| code) (t::A) else []) at hit
      -- Only panels with the correct block tag are allowed.
      have hc : code = tag t := by
        obtain ⟨e,_,eq⟩ := List.mem_map.mp (hP List.mem_cons_self)
        simp only [Prod.mk.injEq] at eq
        rw [← eq.2] at hm
        obtain ⟨u,_,he⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at he
        exact he.1.symm.trans (congrArg tag he.2)
      split at hit
      · rename_i hz'
        rw [Nat.or_comm,hc] at hit
        obtain ⟨B,hb,hen⟩ := ih tail (t :: A) hit
        refine ⟨B,List.mem_flatMap.mpr ⟨(code,t),hm,?_⟩,hen⟩
        change B ∈ (if fill A &&& code == 0 then paths rs (fill A ||| code) (t::A) else [])
        rw [if_pos hz', Nat.or_comm, hc]
        exact hb
      · exact (List.not_mem_nil hit).elim

def Verified (P : Panel) (A : List Triple) : Prop :=
  ∀ C ∈ paths P (fill A) A, ∃ n, witness C n = true

def VerifiedAfter (P : Panel) (L : List (List Triple)) :=
  ∀ A ∈ L, Verified P A

theorem checked (P : Panel) (A : List Triple) (codes : List Nat)
    (h : allChecked (paths P (fill A) A) codes = true) : Verified P A :=
  fun _ hc => accepted h hc

theorem together (P Q : Panel) (hP : P ⊆ table) (A : List Triple)
    (h : VerifiedAfter Q (paths P (fill A) A)) : Verified (P++Q) A := by
  intro C hc
  obtain ⟨B,hb,hc'⟩ := separate P Q hP A hc
  exact h B hb C hc'

theorem covered (P : Panel) (hP : P ⊆ table)
    (ha : Verified P (star true)) (hb : Verified P (star false)) : Orchard.Covers20 := by
  intro xs hp hn
  obtain ⟨f,z,hf,hs⟩ := Orchard.normalize xs hp hn
  obtain ⟨C,hc,fit⟩ := path_exists hp hn hf P hP _ (star_fits z hs)
  have ok : Verified P (star z) := by cases z; exact hb; exact ha
  obtain ⟨n,h⟩ := ok C hc
  exact apply_witness hf fit h

end Classify.Twenty.Kernel
end

-- From classifyKernelRows.lean
section
-- SPDX-License-Identifier: MIT
-- Generated by classifyKernelGen.py. Checked by Lean's kernel.

namespace Classify.Twenty.Kernel
open Classify.Twelve Classify.Twenty
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row23 : Nat × List (Nat × Triple) := (67108864, [(67108869, (0, 0, 2)), (67133440, (1, 1, 2)), (549957140480, (2, 2, 3)), (4503599962914816, (2, 2, 4)), (36893488148023083008, (2, 2, 5)), (302231454903658434527232, (2, 2, 6)), (2475880078570760552012840960, (2, 2, 7)), (20282409603651670423951613362176, (2, 2, 8)), (166153499473114484112975891192086528, (2, 2, 9)), (1361129467683753853853498429744319823872, (2, 2, 10)), (11150372599265311570767859136324215179837440, (2, 2, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row24 : Nat × List (Nat × Triple) := (134217728, [(134217740, (0, 2, 3)), (134266880, (1, 2, 3)), (1099914280960, (2, 3, 4)), (2199694344192, (2, 3, 5)), (4399254470656, (2, 3, 6)), (8798374723584, (2, 3, 7)), (17596615229440, (2, 3, 8)), (35193096241152, (2, 3, 9)), (70386058264576, (2, 3, 10)), (140771982311424, (2, 3, 11)), (549957140480, (2, 2, 3))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row25 : Nat × List (Nat × Triple) := (268435456, [(268435476, (0, 2, 4)), (268517376, (1, 2, 4)), (1099914280960, (2, 3, 4)), (9007200060047360, (2, 4, 5)), (18014399851659264, (2, 4, 6)), (36028799434883072, (2, 4, 7)), (72057598601330688, (2, 4, 8)), (144115196934225920, (2, 4, 9)), (288230393600016384, (2, 4, 10)), (576460786931597312, (2, 4, 11)), (4503599962914816, (2, 2, 4))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row26 : Nat × List (Nat × Triple) := (536870912, [(536870948, (0, 2, 5)), (537018368, (1, 2, 5)), (2199694344192, (2, 3, 5)), (9007200060047360, (2, 4, 5)), (73786976296448819200, (2, 5, 6)), (147573952592360767488, (2, 5, 7)), (295147905184184664064, (2, 5, 8)), (590295810367832457216, (2, 5, 9)), (1180591620735128043520, (2, 5, 10)), (2361183241469719216128, (2, 5, 11)), (36893488148023083008, (2, 2, 5))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row27 : Nat × List (Nat × Triple) := (1073741824, [(1073741892, (0, 2, 6)), (1074020352, (1, 2, 6)), (4399254470656, (2, 3, 6)), (18014399851659264, (2, 4, 6)), (73786976296448819200, (2, 5, 6)), (604462909807317808578560, (2, 6, 7)), (1208925819614634543415296, (2, 6, 8)), (2417851639229268013088768, (2, 6, 9)), (4835703278458534952435712, (2, 6, 10)), (9671406556917068831129600, (2, 6, 11)), (302231454903658434527232, (2, 2, 6))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row28 : Nat × List (Nat × Triple) := (2147483648, [(2147483780, (0, 2, 7)), (2148024320, (1, 2, 7)), (8798374723584, (2, 3, 7)), (36028799434883072, (2, 4, 7)), (147573952592360767488, (2, 5, 7)), (604462909807317808578560, (2, 6, 7)), (4951760157141521106038947840, (2, 7, 8)), (9903520314283042209930412032, (2, 7, 9)), (19807040628566084417713340416, (2, 7, 10)), (39614081257132168833279197184, (2, 7, 11)), (2475880078570760552012840960, (2, 2, 7))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem mem23 : row23 ∈ table := row_in (2, 2) (by decide +kernel) (by decide +kernel)
  theorem mem24 : row24 ∈ table := row_in (2, 3) (by decide +kernel) (by decide +kernel)
  theorem mem25 : row25 ∈ table := row_in (2, 4) (by decide +kernel) (by decide +kernel)
  theorem mem26 : row26 ∈ table := row_in (2, 5) (by decide +kernel) (by decide +kernel)
  theorem mem27 : row27 ∈ table := row_in (2, 6) (by decide +kernel) (by decide +kernel)
  theorem mem28 : row28 ∈ table := row_in (2, 7) (by decide +kernel) (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row29 : Nat × List (Nat × Triple) := (4294967296, [(4294967556, (0, 2, 8)), (4296032256, (1, 2, 8)), (17596615229440, (2, 3, 8)), (72057598601330688, (2, 4, 8)), (295147905184184664064, (2, 5, 8)), (1208925819614634543415296, (2, 6, 8)), (4951760157141521106038947840, (2, 7, 8)), (40564819207303340847907387473920, (2, 8, 9)), (81129638414606681695810479980544, (2, 8, 10)), (162259276829213363391616664993792, (2, 8, 11)), (20282409603651670423951613362176, (2, 2, 8))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row30 : Nat × List (Nat × Triple) := (8589934592, [(8589935108, (0, 2, 9)), (8592048128, (1, 2, 9)), (35193096241152, (2, 3, 9)), (144115196934225920, (2, 4, 9)), (590295810367832457216, (2, 5, 9)), (2417851639229268013088768, (2, 6, 9)), (9903520314283042209930412032, (2, 7, 9)), (40564819207303340847907387473920, (2, 8, 9)), (332306998946228968225951790839889920, (2, 9, 10)), (664613997892457936451903573089845248, (2, 9, 11)), (166153499473114484112975891192086528, (2, 2, 9))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row31 : Nat × List (Nat × Triple) := (17179869184, [(17179870212, (0, 2, 10)), (17184079872, (1, 2, 10)), (70386058264576, (2, 3, 10)), (288230393600016384, (2, 4, 10)), (1180591620735128043520, (2, 5, 10)), (4835703278458534952435712, (2, 6, 10)), (19807040628566084417713340416, (2, 7, 10)), (81129638414606681695810479980544, (2, 8, 10)), (332306998946228968225951790839889920, (2, 9, 10)), (2722258935367507707706996859505685299200, (2, 10, 11)), (1361129467683753853853498429744319823872, (2, 2, 10))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row32 : Nat × List (Nat × Triple) := (34359738368, [(34359740420, (0, 2, 11)), (34368143360, (1, 2, 11)), (140771982311424, (2, 3, 11)), (576460786931597312, (2, 4, 11)), (2361183241469719216128, (2, 5, 11)), (9671406556917068831129600, (2, 6, 11)), (39614081257132168833279197184, (2, 7, 11)), (162259276829213363391616664993792, (2, 8, 11)), (664613997892457936451903573089845248, (2, 9, 11)), (2722258935367507707706996859505685299200, (2, 10, 11)), (11150372599265311570767859136324215179837440, (2, 2, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row33 : Nat × List (Nat × Triple) := (549755813888, [(549755813897, (0, 0, 3)), (549755854848, (1, 1, 3)), (549957140480, (2, 2, 3)), (4505248894812160, (3, 3, 4)), (36893490896198172672, (3, 3, 5)), (302231454908605096001536, (3, 3, 6)), (2475880078570769895647084544, (3, 3, 7)), (20282409603651670442089193144320, (3, 3, 8)), (166153499473114484113011616662945792, (3, 3, 9)), (1361129467683753853853498500645572837376, (3, 3, 10)), (11150372599265311570767859136465467997159424, (3, 3, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row34 : Nat × List (Nat × Triple) := (1099511627776, [(1099511627800, (0, 3, 4)), (1099511726080, (1, 3, 4)), (1099914280960, (2, 3, 4)), (9010497789624320, (3, 4, 5)), (18019896067620864, (3, 4, 6)), (36038692623613952, (3, 4, 7)), (72076285735600128, (3, 4, 8)), (144151471959572480, (3, 4, 9)), (288301844407517184, (3, 4, 10)), (576602589303406592, (3, 4, 11)), (4505248894812160, (3, 3, 4))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem mem29 : row29 ∈ table := row_in (2, 8) (by decide +kernel) (by decide +kernel)
  theorem mem30 : row30 ∈ table := row_in (2, 9) (by decide +kernel) (by decide +kernel)
  theorem mem31 : row31 ∈ table := row_in (2, 10) (by decide +kernel) (by decide +kernel)
  theorem mem32 : row32 ∈ table := row_in (2, 11) (by decide +kernel) (by decide +kernel)
  theorem mem33 : row33 ∈ table := row_in (3, 3) (by decide +kernel) (by decide +kernel)
  theorem mem34 : row34 ∈ table := row_in (3, 4) (by decide +kernel) (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row35 : Nat × List (Nat × Triple) := (2199023255552, [(2199023255592, (0, 3, 5)), (2199023419392, (1, 3, 5)), (2199694344192, (2, 3, 5)), (9010497789624320, (3, 4, 5)), (73786982891907973120, (3, 5, 6)), (147573963584792690688, (3, 5, 7)), (295147924970562125824, (3, 5, 8)), (590295847742100996096, (3, 5, 9)), (1180591693285178736640, (3, 5, 10)), (2361183384371334217728, (3, 5, 11)), (36893490896198172672, (3, 3, 5))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row36 : Nat × List (Nat × Triple) := (4398046511104, [(4398046511176, (0, 3, 6)), (4398046806016, (1, 3, 6)), (4399254470656, (2, 3, 6)), (18019896067620864, (3, 4, 6)), (73786982891907973120, (3, 5, 6)), (604462909820508726886400, (3, 6, 7)), (1208925819636619407261696, (3, 6, 8)), (2417851639268840768012288, (3, 6, 9)), (4835703278533283489513472, (3, 6, 10)), (9671406557062168932515840, (3, 6, 11)), (302231454908605096001536, (3, 3, 6))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row37 : Nat × List (Nat × Triple) := (8796093022208, [(8796093022344, (0, 3, 7)), (8796093579264, (1, 3, 7)), (8798374723584, (2, 3, 7)), (36038692623613952, (3, 4, 7)), (147573963584792690688, (3, 5, 7)), (604462909820508726886400, (3, 6, 7)), (4951760157141547487875563520, (3, 7, 8)), (9903520314283086179658104832, (3, 7, 9)), (19807040628566163563223187456, (3, 7, 10)), (39614081257132318330353352704, (3, 7, 11)), (2475880078570769895647084544, (3, 3, 7))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row38 : Nat × List (Nat × Triple) := (17592186044416, [(17592186044680, (0, 3, 8)), (17592187125760, (1, 3, 8)), (17596615229440, (2, 3, 8)), (72076285735600128, (3, 4, 8)), (295147924970562125824, (3, 5, 8)), (1208925819636619407261696, (3, 6, 8)), (4951760157141547487875563520, (3, 7, 8)), (40564819207303340900671060705280, (3, 8, 9)), (81129638414606681783749935366144, (3, 8, 10)), (162259276829213363549907684687872, (3, 8, 11)), (20282409603651670442089193144320, (3, 3, 8))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row39 : Nat × List (Nat × Triple) := (35184372088832, [(35184372089352, (0, 3, 9)), (35184374218752, (1, 3, 9)), (35193096241152, (2, 3, 9)), (144151471959572480, (3, 4, 9)), (590295847742100996096, (3, 5, 9)), (2417851639268840768012288, (3, 6, 9)), (9903520314283086179658104832, (3, 7, 9)), (40564819207303340900671060705280, (3, 8, 9)), (332306998946228968226057318186352640, (3, 9, 10)), (664613997892457936452079452000616448, (3, 9, 11)), (166153499473114484113011616662945792, (3, 3, 9))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row40 : Nat × List (Nat × Triple) := (70368744177664, [(70368744178696, (0, 3, 10)), (70368748404736, (1, 3, 10)), (70386058264576, (2, 3, 10)), (288301844407517184, (3, 4, 10)), (1180591693285178736640, (3, 5, 10)), (4835703278533283489513472, (3, 6, 10)), (19807040628566163563223187456, (3, 7, 10)), (81129638414606681783749935366144, (3, 8, 10)), (332306998946228968226057318186352640, (3, 9, 10)), (2722258935367507707706997070560378224640, (3, 10, 11)), (1361129467683753853853498500645572837376, (3, 3, 10))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem mem35 : row35 ∈ table := row_in (3, 5) (by decide +kernel) (by decide +kernel)
  theorem mem36 : row36 ∈ table := row_in (3, 6) (by decide +kernel) (by decide +kernel)
  theorem mem37 : row37 ∈ table := row_in (3, 7) (by decide +kernel) (by decide +kernel)
  theorem mem38 : row38 ∈ table := row_in (3, 8) (by decide +kernel) (by decide +kernel)
  theorem mem39 : row39 ∈ table := row_in (3, 9) (by decide +kernel) (by decide +kernel)
  theorem mem40 : row40 ∈ table := row_in (3, 10) (by decide +kernel) (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row41 : Nat × List (Nat × Triple) := (140737488355328, [(140737488357384, (0, 3, 11)), (140737496776704, (1, 3, 11)), (140771982311424, (2, 3, 11)), (576602589303406592, (3, 4, 11)), (2361183384371334217728, (3, 5, 11)), (9671406557062168932515840, (3, 6, 11)), (39614081257132318330353352704, (3, 7, 11)), (162259276829213363549907684687872, (3, 8, 11)), (664613997892457936452079452000616448, (3, 9, 11)), (2722258935367507707706997070560378224640, (3, 10, 11)), (11150372599265311570767859136465467997159424, (3, 3, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row42 : Nat × List (Nat × Triple) := (4503599627370496, [(4503599627370513, (0, 0, 4)), (4503599627444224, (1, 1, 4)), (4503599962914816, (2, 2, 4)), (4505248894812160, (3, 3, 4)), (36906998946301214720, (4, 4, 5)), (302231477421655430529024, (4, 4, 6)), (2475880078611292946444582912, (4, 4, 7)), (20282409603651746985140916584448, (4, 4, 8)), (166153499473114484261594670238269440, (4, 4, 9)), (1361129467683753853853791163702851928064, (4, 4, 10)), (11150372599265311570767859717288532683784192, (4, 4, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row43 : Nat × List (Nat × Triple) := (9007199254740992, [(9007199254741040, (0, 4, 5)), (9007199254937600, (1, 4, 5)), (9007200060047360, (2, 4, 5)), (9010497789624320, (3, 4, 5)), (73813997892602429440, (4, 5, 6)), (147618988585950117888, (4, 5, 7)), (295228969972645494784, (4, 5, 8)), (590448932746036248576, (4, 5, 9)), (1180888858292817756160, (4, 5, 10)), (2361768709386380771328, (4, 5, 11)), (36906998946301214720, (4, 4, 5))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row44 : Nat × List (Nat × Triple) := (18014398509481984, [(18014398509482064, (0, 4, 6)), (18014398509809664, (1, 4, 6)), (18014399851659264, (2, 4, 6)), (18019896067620864, (3, 4, 6)), (73813997892602429440, (4, 5, 6)), (604462963850510115799040, (4, 6, 7)), (1208925909686621722116096, (4, 6, 8)), (2417851801358844934750208, (4, 6, 9)), (4835703584703291360018432, (4, 6, 10)), (9671407151392184210554880, (4, 6, 11)), (302231477421655430529024, (4, 4, 6))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row45 : Nat × List (Nat × Triple) := (36028797018963968, [(36028797018964112, (0, 4, 7)), (36028797019553792, (1, 4, 7)), (36028799434883072, (2, 4, 7)), (36038692623613952, (3, 4, 7)), (147618988585950117888, (4, 5, 7)), (604462963850510115799040, (4, 6, 7)), (4951760157249607490653388800, (4, 7, 8)), (9903520314463186184287813632, (4, 7, 9)), (19807040628890343571556663296, (4, 7, 10)), (39614081257744658346094362624, (4, 7, 11)), (2475880078611292946444582912, (4, 4, 7))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row46 : Nat × List (Nat × Triple) := (72057594037927936, [(72057594037928208, (0, 4, 8)), (72057594039042048, (1, 4, 8)), (72057598601330688, (2, 4, 8)), (72076285735600128, (3, 4, 8)), (295228969972645494784, (4, 5, 8)), (1208925909686621722116096, (4, 6, 8)), (4951760157249607490653388800, (4, 7, 8)), (40564819207303557020676616355840, (4, 8, 9)), (81129638414607041983759194783744, (4, 8, 10)), (162259276829214011909924351639552, (4, 8, 11)), (20282409603651746985140916584448, (4, 4, 8))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem mem41 : row41 ∈ table := row_in (3, 11) (by decide +kernel) (by decide +kernel)
  theorem mem42 : row42 ∈ table := row_in (4, 4) (by decide +kernel) (by decide +kernel)
  theorem mem43 : row43 ∈ table := row_in (4, 5) (by decide +kernel) (by decide +kernel)
  theorem mem44 : row44 ∈ table := row_in (4, 6) (by decide +kernel) (by decide +kernel)
  theorem mem45 : row45 ∈ table := row_in (4, 7) (by decide +kernel) (by decide +kernel)
  theorem mem46 : row46 ∈ table := row_in (4, 8) (by decide +kernel) (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row47 : Nat × List (Nat × Triple) := (144115188075855872, [(144115188075856400, (0, 4, 9)), (144115188078018560, (1, 4, 9)), (144115196934225920, (2, 4, 9)), (144151471959572480, (3, 4, 9)), (590448932746036248576, (4, 5, 9)), (2417851801358844934750208, (4, 6, 9)), (9903520314463186184287813632, (4, 7, 9)), (40564819207303557020676616355840, (4, 8, 9)), (332306998946228968658297329297653760, (4, 9, 10)), (664613997892457937172479470519451648, (4, 9, 11)), (166153499473114484261594670238269440, (4, 4, 9))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row48 : Nat × List (Nat × Triple) := (288230376151711744, [(288230376151712784, (0, 4, 10)), (288230376155971584, (1, 4, 10)), (288230393600016384, (2, 4, 10)), (288301844407517184, (3, 4, 10)), (1180888858292817756160, (4, 5, 10)), (4835703584703291360018432, (4, 6, 10)), (19807040628890343571556663296, (4, 7, 10)), (81129638414607041983759194783744, (4, 8, 10)), (332306998946228968658297329297653760, (4, 9, 10)), (2722258935367507707707861550582600826880, (4, 10, 11)), (1361129467683753853853791163702851928064, (4, 4, 10))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row49 : Nat × List (Nat × Triple) := (576460752303423488, [(576460752303425552, (0, 4, 11)), (576460752311877632, (1, 4, 11)), (576460786931597312, (2, 4, 11)), (576602589303406592, (3, 4, 11)), (2361768709386380771328, (4, 5, 11)), (9671407151392184210554880, (4, 6, 11)), (39614081257744658346094362624, (4, 7, 11)), (162259276829214011909924351639552, (4, 8, 11)), (664613997892457937172479470519451648, (4, 9, 11)), (2722258935367507707707861550582600826880, (4, 10, 11)), (11150372599265311570767859717288532683784192, (4, 4, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row50 : Nat × List (Nat × Triple) := (36893488147419103232, [(36893488147419103265, (0, 0, 5)), (36893488147419242496, (1, 1, 5)), (36893488148023083008, (2, 2, 5)), (36893490896198172672, (3, 3, 5)), (36906998946301214720, (4, 4, 5)), (302342135368099550986240, (5, 5, 6)), (2475880263038201286893764608, (5, 5, 7)), (20282409603983711817274023215104, (5, 5, 8)), (166153499473115111302274388659798016, (5, 5, 9)), (1361129467683753855070983538591903252480, (5, 5, 10)), (11150372599265311570770257213053762994700288, (5, 5, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row51 : Nat × List (Nat × Triple) := (73786976294838206464, [(73786976294838206560, (0, 5, 6)), (73786976294838599680, (1, 5, 6)), (73786976296448819200, (2, 5, 6)), (73786982891907973120, (3, 5, 6)), (73813997892602429440, (4, 5, 6)), (604684270736199101972480, (5, 6, 7)), (1209294754496103365738496, (5, 6, 8)), (2418515722015911893270528, (5, 6, 9)), (4836957657055528948334592, (5, 6, 10)), (9673841527134763058462720, (5, 6, 11)), (302342135368099550986240, (5, 5, 6))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row52 : Nat × List (Nat × Triple) := (147573952589676412928, [(147573952589676413088, (0, 5, 7)), (147573952589677068288, (1, 5, 7)), (147573952592360767488, (2, 5, 7)), (147573963584792690688, (3, 5, 7)), (147618988585950117888, (4, 5, 7)), (604684270736199101972480, (5, 6, 7)), (4951760599863378868625735680, (5, 7, 8)), (9903521052152805147575058432, (5, 7, 9)), (19807041956731657705473703936, (5, 7, 10)), (39614083765889362821270994944, (5, 7, 11)), (2475880263038201286893764608, (5, 5, 7))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem mem47 : row47 ∈ table := row_in (4, 9) (by decide +kernel) (by decide +kernel)
  theorem mem48 : row48 ∈ table := row_in (4, 10) (by decide +kernel) (by decide +kernel)
  theorem mem49 : row49 ∈ table := row_in (4, 11) (by decide +kernel) (by decide +kernel)
  theorem mem50 : row50 ∈ table := row_in (5, 5) (by decide +kernel) (by decide +kernel)
  theorem mem51 : row51 ∈ table := row_in (5, 6) (by decide +kernel) (by decide +kernel)
  theorem mem52 : row52 ∈ table := row_in (5, 7) (by decide +kernel) (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row53 : Nat × List (Nat × Triple) := (295147905179352825856, [(295147905179352826144, (0, 5, 8)), (295147905179354005504, (1, 5, 8)), (295147905184184664064, (2, 5, 8)), (295147924970562125824, (3, 5, 8)), (295228969972645494784, (4, 5, 8)), (1209294754496103365738496, (5, 6, 8)), (4951760599863378868625735680, (5, 7, 8)), (40564819208188784563432561049600, (5, 8, 9)), (81129638416082421221685769273344, (5, 8, 10)), (162259276831869694538192185720832, (5, 8, 11)), (20282409603983711817274023215104, (5, 5, 8))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row54 : Nat × List (Nat × Triple) := (590295810358705651712, [(590295810358705652256, (0, 5, 9)), (590295810358707879936, (1, 5, 9)), (590295810367832457216, (2, 5, 9)), (590295847742100996096, (3, 5, 9)), (590448932746036248576, (4, 5, 9)), (2418515722015911893270528, (5, 6, 9)), (9903521052152805147575058432, (5, 7, 9)), (40564819208188784563432561049600, (5, 8, 9)), (332306998946230739113382841187041280, (5, 9, 10)), (664613997892460887930955323668430848, (5, 9, 11)), (166153499473115111302274388659798016, (5, 5, 9))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row55 : Nat × List (Nat × Triple) := (1180591620717411303424, [(1180591620717411304480, (0, 5, 10)), (1180591620717415628800, (1, 5, 10)), (1180591620735128043520, (2, 5, 10)), (1180591693285178736640, (3, 5, 10)), (1180888858292817756160, (4, 5, 10)), (4836957657055528948334592, (5, 6, 10)), (19807041956731657705473703936, (5, 7, 10)), (81129638416082421221685769273344, (5, 8, 10)), (332306998946230739113382841187041280, (5, 9, 10)), (2722258935367507711248771721606379601920, (5, 10, 11)), (1361129467683753855070983538591903252480, (5, 5, 10))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row56 : Nat × List (Nat × Triple) := (2361183241434822606848, [(2361183241434822608928, (0, 5, 11)), (2361183241434831126528, (1, 5, 11)), (2361183241469719216128, (2, 5, 11)), (2361183384371334217728, (3, 5, 11)), (2361768709386380771328, (4, 5, 11)), (9673841527134763058462720, (5, 6, 11)), (39614083765889362821270994944, (5, 7, 11)), (162259276831869694538192185720832, (5, 8, 11)), (664613997892460887930955323668430848, (5, 9, 11)), (2722258935367507711248771721606379601920, (5, 10, 11)), (11150372599265311570770257213053762994700288, (5, 5, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row57 : Nat × List (Nat × Triple) := (302231454903657293676544, [(302231454903657293676609, (0, 0, 6)), (302231454903657293946880, (1, 1, 6)), (302231454903658434527232, (2, 2, 6)), (302231454908605096001536, (3, 3, 6)), (302231477421655430529024, (4, 4, 6)), (302342135368099550986240, (5, 5, 6)), (2476786772935471521679278080, (6, 6, 7)), (20282411114808944942233719668736, (6, 6, 8)), (166153499475834567207108798178131968, (6, 6, 9)), (1361129467683758991788231791901065347072, (6, 6, 10)), (11150372599265311580741497148144871444316160, (6, 6, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem mem53 : row53 ∈ table := row_in (5, 8) (by decide +kernel) (by decide +kernel)
  theorem mem54 : row54 ∈ table := row_in (5, 9) (by decide +kernel) (by decide +kernel)
  theorem mem55 : row55 ∈ table := row_in (5, 10) (by decide +kernel) (by decide +kernel)
  theorem mem56 : row56 ∈ table := row_in (5, 11) (by decide +kernel) (by decide +kernel)
  theorem mem57 : row57 ∈ table := row_in (6, 6) (by decide +kernel) (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row58 : Nat × List (Nat × Triple) := (604462909807314587353088, [(604462909807314587353280, (0, 6, 7)), (604462909807314588139520, (1, 6, 7)), (604462909807317808578560, (2, 6, 7)), (604462909820508726886400, (3, 6, 7)), (604462963850510115799040, (4, 6, 7)), (604684270736199101972480, (5, 6, 7)), (4953573545870943043358556160, (6, 7, 8)), (9906542628832078772129759232, (6, 7, 9)), (19812480794754350229672165376, (6, 7, 10)), (39624357126598893144756977664, (6, 7, 11)), (2476786772935471521679278080, (6, 6, 7))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row59 : Nat × List (Nat × Triple) := (1208925819614629174706176, [(1208925819614629174706496, (0, 6, 8)), (1208925819614629176016896, (1, 6, 8)), (1208925819614634543415296, (2, 6, 8)), (1208925819636619407261696, (3, 6, 8)), (1208925909686621722116096, (4, 6, 8)), (1209294754496103365738496, (5, 6, 8)), (4953573545870943043358556160, (6, 7, 8)), (40564822834080799691782026690560, (6, 8, 9)), (81129644459235779768934878674944, (6, 8, 10)), (162259287709545739923240582643712, (6, 8, 11)), (20282411114808944942233719668736, (6, 6, 8))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row60 : Nat × List (Nat × Triple) := (2417851639229258349412352, [(2417851639229258349412928, (0, 6, 9)), (2417851639229258351771648, (1, 6, 9)), (2417851639229268013088768, (2, 6, 9)), (2417851639268840768012288, (3, 6, 9)), (2417851801358844934750208, (4, 6, 9)), (2418515722015911893270528, (5, 6, 9)), (9906542628832078772129759232, (6, 7, 9)), (40564822834080799691782026690560, (6, 8, 9)), (332306998953482523143639540118323200, (6, 9, 10)), (664613997904547194648049821887234048, (6, 9, 11)), (166153499475834567207108798178131968, (6, 6, 9))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row61 : Nat × List (Nat × Triple) := (4835703278458516698824704, [(4835703278458516698825792, (0, 6, 10)), (4835703278458516703281152, (1, 6, 10)), (4835703278458534952435712, (2, 6, 10)), (4835703278533283489513472, (3, 6, 10)), (4835703584703291360018432, (4, 6, 10)), (4836957657055528948334592, (5, 6, 10)), (19812480794754350229672165376, (6, 7, 10)), (81129644459235779768934878674944, (6, 8, 10)), (332306998953482523143639540118323200, (6, 9, 10)), (2722258935367522214816832235004242165760, (6, 10, 11)), (1361129467683758991788231791901065347072, (6, 6, 10))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row62 : Nat × List (Nat × Triple) := (9671406556917033397649408, [(9671406556917033397651520, (0, 6, 11)), (9671406556917033406300160, (1, 6, 11)), (9671406556917068831129600, (2, 6, 11)), (9671406557062168932515840, (3, 6, 11)), (9671407151392184210554880, (4, 6, 11)), (9673841527134763058462720, (5, 6, 11)), (39624357126598893144756977664, (6, 7, 11)), (162259287709545739923240582643712, (6, 8, 11)), (664613997904547194648049821887234048, (6, 9, 11)), (2722258935367522214816832235004242165760, (6, 10, 11)), (11150372599265311580741497148144871444316160, (6, 6, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem mem58 : row58 ∈ table := row_in (6, 7) (by decide +kernel) (by decide +kernel)
  theorem mem59 : row59 ∈ table := row_in (6, 8) (by decide +kernel) (by decide +kernel)
  theorem mem60 : row60 ∈ table := row_in (6, 9) (by decide +kernel) (by decide +kernel)
  theorem mem61 : row61 ∈ table := row_in (6, 10) (by decide +kernel) (by decide +kernel)
  theorem mem62 : row62 ∈ table := row_in (6, 11) (by decide +kernel) (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row63 : Nat × List (Nat × Triple) := (2475880078570760549798248448, [(2475880078570760549798248577, (0, 0, 7)), (2475880078570760549798780928, (1, 1, 7)), (2475880078570760552012840960, (2, 2, 7)), (2475880078570769895647084544, (3, 3, 7)), (2475880078611292946444582912, (4, 4, 7)), (2475880263038201286893764608, (5, 5, 7)), (2476786772935471521679278080, (6, 6, 7)), (20289837243887382705596646031360, (7, 7, 8)), (166153511852514876966778631526285312, (7, 7, 9)), (1361129467706036774560635274675257081856, (7, 7, 10)), (11150372599265353660729194839253527323213824, (7, 7, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row64 : Nat × List (Nat × Triple) := (4951760157141521099596496896, [(4951760157141521099596497280, (0, 7, 8)), (4951760157141521099598069760, (1, 7, 8)), (4951760157141521106038947840, (2, 7, 8)), (4951760157141547487875563520, (3, 7, 8)), (4951760157249607490653388800, (4, 7, 8)), (4951760599863378868625735680, (5, 7, 8)), (4953573545870943043358556160, (6, 7, 8)), (40579674487774765411193292062720, (7, 8, 9)), (81154397215392389301286987628544, (7, 8, 10)), (162303842670627637081474378760192, (7, 8, 11)), (20289837243887382705596646031360, (7, 7, 8))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row65 : Nat × List (Nat × Triple) := (9903520314283042199192993792, [(9903520314283042199192994432, (0, 7, 9)), (9903520314283042199195615232, (1, 7, 9)), (9903520314283042209930412032, (2, 7, 9)), (9903520314283086179658104832, (3, 7, 9)), (9903520314463186184287813632, (4, 7, 9)), (9903521052152805147575058432, (5, 7, 9)), (9906542628832078772129759232, (6, 7, 9)), (40579674487774765411193292062720, (7, 8, 9)), (332307028656789911075078362649067520, (7, 9, 10)), (664614047410059507867114526105141248, (7, 9, 11)), (166153511852514876966778631526285312, (7, 7, 9))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row66 : Nat × List (Nat × Triple) := (19807040628566084398385987584, [(19807040628566084398385988736, (0, 7, 10)), (19807040628566084398390706176, (1, 7, 10)), (19807040628566084417713340416, (2, 7, 10)), (19807040628566163563223187456, (3, 7, 10)), (19807040628890343571556663296, (4, 7, 10)), (19807041956731657705473703936, (5, 7, 10)), (19812480794754350229672165376, (6, 7, 10)), (81154397215392389301286987628544, (7, 8, 10)), (332307028656789911075078362649067520, (7, 9, 10)), (2722258935426928829592695112649303654400, (7, 10, 11)), (1361129467706036774560635274675257081856, (7, 7, 10))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row67 : Nat × List (Nat × Triple) := (39614081257132168796771975168, [(39614081257132168796771977344, (0, 7, 11)), (39614081257132168796780888064, (1, 7, 11)), (39614081257132168833279197184, (2, 7, 11)), (39614081257132318330353352704, (3, 7, 11)), (39614081257744658346094362624, (4, 7, 11)), (39614083765889362821270994944, (5, 7, 11)), (39624357126598893144756977664, (6, 7, 11)), (162303842670627637081474378760192, (7, 8, 11)), (664614047410059507867114526105141248, (7, 9, 11)), (2722258935426928829592695112649303654400, (7, 10, 11)), (11150372599265353660729194839253527323213824, (7, 7, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem mem63 : row63 ∈ table := row_in (7, 7) (by decide +kernel) (by decide +kernel)
  theorem mem64 : row64 ∈ table := row_in (7, 8) (by decide +kernel) (by decide +kernel)
  theorem mem65 : row65 ∈ table := row_in (7, 9) (by decide +kernel) (by decide +kernel)
  theorem mem66 : row66 ∈ table := row_in (7, 10) (by decide +kernel) (by decide +kernel)
  theorem mem67 : row67 ∈ table := row_in (7, 11) (by decide +kernel) (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row68 : Nat × List (Nat × Triple) := (20282409603651670423947251286016, [(20282409603651670423947251286273, (0, 0, 8)), (20282409603651670423947252342784, (1, 1, 8)), (20282409603651670423951613362176, (2, 2, 8)), (20282409603651670442089193144320, (3, 3, 8)), (20282409603651746985140916584448, (4, 4, 8)), (20282409603983711817274023215104, (5, 5, 8)), (20282411114808944942233719668736, (6, 6, 8)), (20289837243887382705596646031360, (7, 7, 8)), (166214346701925439124247724288901120, (8, 8, 9)), (1361129569095801872111850549463329275904, (8, 8, 10)), (11150372599447853257200724170139706014564352, (8, 8, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row69 : Nat × List (Nat × Triple) := (40564819207303340847894502572032, [(40564819207303340847894502572800, (0, 8, 9)), (40564819207303340847894505717760, (1, 8, 9)), (40564819207303340847907387473920, (2, 8, 9)), (40564819207303340900671060705280, (3, 8, 9)), (40564819207303557020676616355840, (4, 8, 9)), (40564819208188784563432561049600, (5, 8, 9)), (40564822834080799691782026690560, (6, 8, 9)), (40579674487774765411193292062720, (7, 8, 9)), (332428693403850878248495448577802240, (8, 9, 10)), (664816821988494453156143002653032448, (8, 9, 11)), (166214346701925439124247724288901120, (8, 8, 9))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row70 : Nat × List (Nat × Triple) := (81129638414606681695789005144064, [(81129638414606681695789005145344, (0, 8, 10)), (81129638414606681695789010386944, (1, 8, 10)), (81129638414606681695810479980544, (2, 8, 10)), (81129638414606681783749935366144, (3, 8, 10)), (81129638414607041983759194783744, (4, 8, 10)), (81129638416082421221685769273344, (5, 8, 10)), (81129644459235779768934878674944, (6, 8, 10)), (81154397215392389301286987628544, (7, 8, 10)), (332428693403850878248495448577802240, (8, 9, 10)), (2722259178756422951527041946821161123840, (8, 10, 11)), (1361129569095801872111850549463329275904, (8, 8, 10))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row71 : Nat × List (Nat × Triple) := (162259276829213363391578010288128, [(162259276829213363391578010290432, (0, 8, 11)), (162259276829213363391578019725312, (1, 8, 11)), (162259276829213363391616664993792, (2, 8, 11)), (162259276829213363549907684687872, (3, 8, 11)), (162259276829214011909924351639552, (4, 8, 11)), (162259276831869694538192185720832, (5, 8, 11)), (162259287709545739923240582643712, (6, 8, 11)), (162303842670627637081474378760192, (7, 8, 11)), (664816821988494453156143002653032448, (8, 9, 11)), (2722259178756422951527041946821161123840, (8, 10, 11)), (11150372599447853257200724170139706014564352, (8, 8, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row72 : Nat × List (Nat × Triple) := (166153499473114484112975882535043072, [(166153499473114484112975882535043585, (0, 0, 9)), (166153499473114484112975882537148416, (1, 1, 9)), (166153499473114484112975891192086528, (2, 2, 9)), (166153499473114484113011616662945792, (3, 3, 9)), (166153499473114484261594670238269440, (4, 4, 9)), (166153499473115111302274388659798016, (5, 5, 9)), (166153499475834567207108798178131968, (6, 6, 9)), (166153511852514876966778631526285312, (7, 7, 9)), (166214346701925439124247724288901120, (8, 8, 9)), (1361627928182173197305837357374677975040, (9, 9, 10)), (11150373430032808936340279701203593428205568, (9, 9, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem mem68 : row68 ∈ table := row_in (8, 8) (by decide +kernel) (by decide +kernel)
  theorem mem69 : row69 ∈ table := row_in (8, 9) (by decide +kernel) (by decide +kernel)
  theorem mem70 : row70 ∈ table := row_in (8, 10) (by decide +kernel) (by decide +kernel)
  theorem mem71 : row71 ∈ table := row_in (8, 11) (by decide +kernel) (by decide +kernel)
  theorem mem72 : row72 ∈ table := row_in (9, 9) (by decide +kernel) (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row73 : Nat × List (Nat × Triple) := (332306998946228968225951765070086144, [(332306998946228968225951765070087680, (0, 9, 10)), (332306998946228968225951765076377600, (1, 9, 10)), (332306998946228968225951790839889920, (2, 9, 10)), (332306998946228968226057318186352640, (3, 9, 10)), (332306998946228968658297329297653760, (4, 9, 10)), (332306998946230739113382841187041280, (5, 9, 10)), (332306998953482523143639540118323200, (6, 9, 10)), (332307028656789911075078362649067520, (7, 9, 10)), (332428693403850878248495448577802240, (8, 9, 10)), (2723255856364346394611674714749355950080, (9, 10, 11)), (1361627928182173197305837357374677975040, (9, 9, 10))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row74 : Nat × List (Nat × Triple) := (664613997892457936451903530140172288, [(664613997892457936451903530140174848, (0, 9, 11)), (664613997892457936451903530150658048, (1, 9, 11)), (664613997892457936451903573089845248, (2, 9, 11)), (664613997892457936452079452000616448, (3, 9, 11)), (664613997892457937172479470519451648, (4, 9, 11)), (664613997892460887930955323668430848, (5, 9, 11)), (664613997904547194648049821887234048, (6, 9, 11)), (664614047410059507867114526105141248, (7, 9, 11)), (664816821988494453156143002653032448, (8, 9, 11)), (2723255856364346394611674714749355950080, (9, 10, 11)), (11150373430032808936340279701203593428205568, (9, 9, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row75 : Nat × List (Nat × Triple) := (1361129467683753853853498429727072845824, [(1361129467683753853853498429727072846849, (0, 0, 10)), (1361129467683753853853498429727077048320, (1, 1, 10)), (1361129467683753853853498429744319823872, (2, 2, 10)), (1361129467683753853853498500645572837376, (3, 3, 10)), (1361129467683753853853791163702851928064, (4, 4, 10)), (1361129467683753855070983538591903252480, (5, 5, 10)), (1361129467683758991788231791901065347072, (6, 6, 10)), (1361129467706036774560635274675257081856, (7, 7, 10)), (1361129569095801872111850549463329275904, (8, 8, 10)), (1361627928182173197305837357374677975040, (9, 9, 10)), (11154455987668362832329419631613361971527680, (10, 10, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row76 : Nat × List (Nat × Triple) := (2722258935367507707706996859454145691648, [(2722258935367507707706996859454145694720, (0, 10, 11)), (2722258935367507707706996859454158274560, (1, 10, 11)), (2722258935367507707706996859505685299200, (2, 10, 11)), (2722258935367507707706997070560378224640, (3, 10, 11)), (2722258935367507707707861550582600826880, (4, 10, 11)), (2722258935367507711248771721606379601920, (5, 10, 11)), (2722258935367522214816832235004242165760, (6, 10, 11)), (2722258935426928829592695112649303654400, (7, 10, 11)), (2722259178756422951527041946821161123840, (8, 10, 11)), (2723255856364346394611674714749355950080, (9, 10, 11)), (11154455987668362832329419631613361971527680, (10, 10, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def row77 : Nat × List (Nat × Triple) := (11150372599265311570767859136324180752990208, [(11150372599265311570767859136324180752992257, (0, 0, 11)), (11150372599265311570767859136324180761387008, (1, 1, 11)), (11150372599265311570767859136324215179837440, (2, 2, 11)), (11150372599265311570767859136465467997159424, (3, 3, 11)), (11150372599265311570767859717288532683784192, (4, 4, 11)), (11150372599265311570770257213053762994700288, (5, 5, 11)), (11150372599265311580741497148144871444316160, (6, 6, 11)), (11150372599265353660729194839253527323213824, (7, 7, 11)), (11150372599447853257200724170139706014564352, (8, 8, 11)), (11150373430032808936340279701203593428205568, (9, 9, 11)), (11154455987668362832329419631613361971527680, (10, 10, 11))])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem mem73 : row73 ∈ table := row_in (9, 10) (by decide +kernel) (by decide +kernel)
  theorem mem74 : row74 ∈ table := row_in (9, 11) (by decide +kernel) (by decide +kernel)
  theorem mem75 : row75 ∈ table := row_in (10, 10) (by decide +kernel) (by decide +kernel)
  theorem mem76 : row76 ∈ table := row_in (10, 11) (by decide +kernel) (by decide +kernel)
  theorem mem77 : row77 ∈ table := row_in (11, 11) (by decide +kernel) (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def front : Panel := [row23,row24,row25,row26,row27,row28,row29,row30,row31,row32]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem front_sub : front ⊆ table := by
  have h : ∀ r ∈ front, r ∈ table := List.forall_mem_cons.mpr ⟨mem23,List.forall_mem_cons.mpr ⟨mem24,List.forall_mem_cons.mpr ⟨mem25,List.forall_mem_cons.mpr ⟨mem26,List.forall_mem_cons.mpr ⟨mem27,List.forall_mem_cons.mpr ⟨mem28,List.forall_mem_cons.mpr ⟨mem29,List.forall_mem_cons.mpr ⟨mem30,List.forall_mem_cons.mpr ⟨mem31,List.forall_mem_cons.mpr ⟨mem32,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact fun _ hr => h _ hr
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def back : Panel := [row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47,row48,row49,row50,row51,row52,row53,row54,row55,row56,row57,row58,row59,row60,row61,row62,row63,row64,row65,row66,row67,row68,row69,row70,row71,row72,row73,row74,row75,row76,row77]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem back_sub : back ⊆ table := by
  have h : ∀ r ∈ back, r ∈ table := List.forall_mem_cons.mpr ⟨mem33,List.forall_mem_cons.mpr ⟨mem34,List.forall_mem_cons.mpr ⟨mem35,List.forall_mem_cons.mpr ⟨mem36,List.forall_mem_cons.mpr ⟨mem37,List.forall_mem_cons.mpr ⟨mem38,List.forall_mem_cons.mpr ⟨mem39,List.forall_mem_cons.mpr ⟨mem40,List.forall_mem_cons.mpr ⟨mem41,List.forall_mem_cons.mpr ⟨mem42,List.forall_mem_cons.mpr ⟨mem43,List.forall_mem_cons.mpr ⟨mem44,List.forall_mem_cons.mpr ⟨mem45,List.forall_mem_cons.mpr ⟨mem46,List.forall_mem_cons.mpr ⟨mem47,List.forall_mem_cons.mpr ⟨mem48,List.forall_mem_cons.mpr ⟨mem49,List.forall_mem_cons.mpr ⟨mem50,List.forall_mem_cons.mpr ⟨mem51,List.forall_mem_cons.mpr ⟨mem52,List.forall_mem_cons.mpr ⟨mem53,List.forall_mem_cons.mpr ⟨mem54,List.forall_mem_cons.mpr ⟨mem55,List.forall_mem_cons.mpr ⟨mem56,List.forall_mem_cons.mpr ⟨mem57,List.forall_mem_cons.mpr ⟨mem58,List.forall_mem_cons.mpr ⟨mem59,List.forall_mem_cons.mpr ⟨mem60,List.forall_mem_cons.mpr ⟨mem61,List.forall_mem_cons.mpr ⟨mem62,List.forall_mem_cons.mpr ⟨mem63,List.forall_mem_cons.mpr ⟨mem64,List.forall_mem_cons.mpr ⟨mem65,List.forall_mem_cons.mpr ⟨mem66,List.forall_mem_cons.mpr ⟨mem67,List.forall_mem_cons.mpr ⟨mem68,List.forall_mem_cons.mpr ⟨mem69,List.forall_mem_cons.mpr ⟨mem70,List.forall_mem_cons.mpr ⟨mem71,List.forall_mem_cons.mpr ⟨mem72,List.forall_mem_cons.mpr ⟨mem73,List.forall_mem_cons.mpr ⟨mem74,List.forall_mem_cons.mpr ⟨mem75,List.forall_mem_cons.mpr ⟨mem76,List.forall_mem_cons.mpr ⟨mem77,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact fun _ hr => h _ hr
end Classify.Twenty.Kernel
end

-- From classifyKernelSeedsA.lean
section
-- SPDX-License-Identifier: MIT
-- Generated by classifyKernelGen.py. Checked by Lean's kernel.

namespace Classify.Twenty.Kernel
open Classify.Twelve Classify.Twenty
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA0 : List Triple := [(2, 8, 10), (2, 6, 9), (2, 5, 7), (2, 2, 4), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA1 : List Triple := [(2, 7, 10), (2, 6, 9), (2, 5, 8), (2, 2, 4), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA2 : List Triple := [(2, 7, 9), (2, 6, 10), (2, 5, 8), (2, 2, 4), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA3 : List Triple := [(2, 7, 10), (2, 6, 8), (2, 5, 9), (2, 2, 4), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA4 : List Triple := [(2, 7, 9), (2, 6, 8), (2, 5, 10), (2, 2, 4), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA5 : List Triple := [(2, 8, 10), (2, 7, 9), (2, 4, 6), (2, 2, 5), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA6 : List Triple := [(2, 8, 10), (2, 6, 9), (2, 4, 7), (2, 2, 5), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA7 : List Triple := [(2, 7, 10), (2, 6, 9), (2, 4, 8), (2, 2, 5), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA8 : List Triple := [(2, 7, 9), (2, 6, 10), (2, 4, 8), (2, 2, 5), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA9 : List Triple := [(2, 7, 10), (2, 6, 8), (2, 4, 9), (2, 2, 5), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA10 : List Triple := [(2, 7, 9), (2, 6, 8), (2, 4, 10), (2, 2, 5), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA11 : List Triple := [(2, 8, 10), (2, 5, 9), (2, 4, 7), (2, 2, 6), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA12 : List Triple := [(2, 7, 10), (2, 5, 9), (2, 4, 8), (2, 2, 6), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA13 : List Triple := [(2, 7, 9), (2, 5, 10), (2, 4, 8), (2, 2, 6), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA14 : List Triple := [(2, 8, 10), (2, 5, 7), (2, 4, 9), (2, 2, 6), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA15 : List Triple := [(2, 7, 10), (2, 5, 8), (2, 4, 9), (2, 2, 6), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA16 : List Triple := [(2, 7, 9), (2, 5, 8), (2, 4, 10), (2, 2, 6), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA17 : List Triple := [(2, 8, 10), (2, 5, 9), (2, 4, 6), (2, 2, 7), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA18 : List Triple := [(2, 6, 10), (2, 5, 9), (2, 4, 8), (2, 2, 7), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA19 : List Triple := [(2, 6, 9), (2, 5, 10), (2, 4, 8), (2, 2, 7), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA20 : List Triple := [(2, 6, 10), (2, 5, 8), (2, 4, 9), (2, 2, 7), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA21 : List Triple := [(2, 6, 8), (2, 5, 10), (2, 4, 9), (2, 2, 7), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA22 : List Triple := [(2, 6, 9), (2, 5, 8), (2, 4, 10), (2, 2, 7), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA23 : List Triple := [(2, 6, 8), (2, 5, 9), (2, 4, 10), (2, 2, 7), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA24 : List Triple := [(2, 7, 10), (2, 5, 9), (2, 4, 6), (2, 2, 8), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA25 : List Triple := [(2, 7, 9), (2, 5, 10), (2, 4, 6), (2, 2, 8), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA26 : List Triple := [(2, 6, 10), (2, 5, 9), (2, 4, 7), (2, 2, 8), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA27 : List Triple := [(2, 6, 9), (2, 5, 10), (2, 4, 7), (2, 2, 8), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA28 : List Triple := [(2, 6, 10), (2, 5, 7), (2, 4, 9), (2, 2, 8), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA29 : List Triple := [(2, 6, 9), (2, 5, 7), (2, 4, 10), (2, 2, 8), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA30 : List Triple := [(2, 8, 10), (2, 5, 7), (2, 4, 6), (2, 2, 9), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA31 : List Triple := [(2, 7, 10), (2, 5, 8), (2, 4, 6), (2, 2, 9), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA32 : List Triple := [(2, 6, 10), (2, 5, 8), (2, 4, 7), (2, 2, 9), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA33 : List Triple := [(2, 6, 8), (2, 5, 10), (2, 4, 7), (2, 2, 9), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA34 : List Triple := [(2, 6, 10), (2, 5, 7), (2, 4, 8), (2, 2, 9), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA35 : List Triple := [(2, 6, 8), (2, 5, 7), (2, 4, 10), (2, 2, 9), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA36 : List Triple := [(2, 7, 9), (2, 5, 8), (2, 4, 6), (2, 2, 10), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA37 : List Triple := [(2, 6, 9), (2, 5, 8), (2, 4, 7), (2, 2, 10), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA38 : List Triple := [(2, 6, 8), (2, 5, 9), (2, 4, 7), (2, 2, 10), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA39 : List Triple := [(2, 6, 9), (2, 5, 7), (2, 4, 8), (2, 2, 10), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accA40 : List Triple := [(2, 6, 8), (2, 5, 7), (2, 4, 9), (2, 2, 10), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 5, 6), (1, 7, 8), (1, 9, 10), (1, 2, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def seedsA := [accA0,accA1,accA2,accA3,accA4,accA5,accA6,accA7,accA8,accA9,accA10,accA11,accA12,accA13,accA14,accA15,accA16,accA17,accA18,accA19,accA20,accA21,accA22,accA23,accA24,accA25,accA26,accA27,accA28,accA29,accA30,accA31,accA32,accA33,accA34,accA35,accA36,accA37,accA38,accA39,accA40]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem stageA : paths front (fill (star true)) (star true) = seedsA := by decide +kernel
end Classify.Twenty.Kernel
end

-- From classifyKernelA0.lean
section
-- SPDX-License-Identifier: MIT
-- Generated by classifyKernelGen.py. Checked by Lean's kernel.

namespace Classify.Twenty.Kernel
open Classify.Twelve Classify.Twenty
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okA0 : Verified back accA0 := checked back accA0 [15162560660007, 38627577610657, 5829268685189, 17994363949650] (by decide +kernel)
  theorem okA1 : Verified back accA1 := checked back accA1 [41684228843348, 7338235831632, 5389089949651, 22585204311396, 6718359855351, 41421996826870, 28569066173948, 29180057804591] (by decide +kernel)
  theorem okA2 : Verified back accA2 := checked back accA2 [2850048986620, 35995588663983, 18778416811880, 10111159994489, 3471641378151, 1778543711122] (by decide +kernel)
  theorem okA3 : Verified back accA3 := checked back accA3 [32590133631661, 17288476963726, 26270623932632, 23062124758421, 16690295210163, 1540515467427] (by decide +kernel)
  theorem okA4 : Verified back accA4 := checked back accA4 [2378860448251, 35373922136961, 38683536204281, 11001625170968, 31974521206266, 37613417822806, 20064044769783, 10373209281876] (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okA5 : Verified back accA5 := checked back accA5 [] (by decide +kernel)
  theorem okA6 : Verified back accA6 := checked back accA6 [21537905904076, 29517136819337, 1104950802670, 11992038272281] (by decide +kernel)
  theorem okA7 : Verified back accA7 := checked back accA7 [42284890003291, 10205757235521, 37299946783496, 16658589737461] (by decide +kernel)
  theorem okA8 : Verified back accA8 := checked back accA8 [23478041480576, 8553074858461] (by decide +kernel)
end
end Classify.Twenty.Kernel
end

-- From classifyKernelA1.lean
section
-- SPDX-License-Identifier: MIT
-- Generated by classifyKernelGen.py. Checked by Lean's kernel.

namespace Classify.Twenty.Kernel
open Classify.Twelve Classify.Twenty
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okA9 : Verified back accA9 := checked back accA9 [43038073971255, 865130975775] (by decide +kernel)
  theorem okA10 : Verified back accA10 := checked back accA10 [26076213976891, 20095750242481, 9521653447902, 1778617842320] (by decide +kernel)
  theorem okA11 : Verified back accA11 := checked back accA11 [18847843423641, 38570826025052, 5777670308906, 28558859785446] (by decide +kernel)
  theorem okA12 : Verified back accA12 := checked back accA12 [11667173900361, 21482168770812, 918848944696, 14931768985705, 35103988900094, 38238208479626, 26951678017605, 40727353983363] (by decide +kernel)
  theorem okA13 : Verified back accA13 := checked back accA13 [22900603705706, 5102211686056, 19429568367111, 11361471504791, 31246508324352, 44132809015681, 6485348780075, 31321298506576, 31964314817768, 6485274648877] (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okA14 : Verified back accA14 := checked back accA14 [43303761156976, 15344966822295, 1336319593346, 19153396613011] (by decide +kernel)
  theorem okA15 : Verified back accA15 := checked back accA15 [29587343786662, 7635900261496, 43209163915944, 13235716475741] (by decide +kernel)
  theorem okA16 : Verified back accA16 := checked back accA16 [25534570942157, 29621594276726] (by decide +kernel)
  theorem okA17 : Verified back accA17 := checked back accA17 [39307096118897, 34630764310176, 22837024644447, 22105578356676] (by decide +kernel)
end
end Classify.Twenty.Kernel
end

-- From classifyKernelA2.lean
section
-- SPDX-License-Identifier: MIT
-- Generated by classifyKernelGen.py. Checked by Lean's kernel.

namespace Classify.Twenty.Kernel
open Classify.Twelve Classify.Twenty
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okA18 : Verified back accA18 := checked back accA18 [21995389777955, 32621839104363, 5809815069027, 24116787840368, 5809889200225, 17485503732731, 39250988233271, 11728973812822] (by decide +kernel)
  theorem okA19 : Verified back accA19 := checked back accA19 [11321170669932, 25590678748581, 30469741722202, 16042989753066, 20711332808046, 1051232833751, 17345037270550, 44099300634183] (by decide +kernel)
  theorem okA20 : Verified back accA20 := checked back accA20 [36027294136681, 39058397928550, 13574425340687, 41393020341972, 7392027931751, 31145813131071, 40693845601861, 12637534720748] (by decide +kernel)
  theorem okA21 : Verified back accA21 := checked back accA21 [7340430512474, 11756158714520, 34575164034512, 4917827280082] (by decide +kernel)
  theorem okA22 : Verified back accA22 := checked back accA22 [30323247357097, 42477961799626, 14000541148826, 15373943307197] (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okA23 : Verified back accA23 := checked back accA23 [2011629874596, 22831189534945, 6431481591756, 25685275989619] (by decide +kernel)
  theorem okA24 : Verified back accA24 := checked back accA24 [42623598868237, 33866347581111, 27921778142281, 2665589419846] (by decide +kernel)
  theorem okA25 : Verified back accA25 := checked back accA25 [13432730801876, 33560645099741, 7106941171606, 30296050020995] (by decide +kernel)
  theorem okA26 : Verified back accA26 := checked back accA26 [21632503065914, 7705177581255, 4428543609656, 41025518026791, 5155929654975, 35254323195192, 18472663648726, 16011272875568] (by decide +kernel)
end
end Classify.Twenty.Kernel
end

-- From classifyKernelA3.lean
section
-- SPDX-License-Identifier: MIT
-- Generated by classifyKernelGen.py. Checked by Lean's kernel.

namespace Classify.Twenty.Kernel
open Classify.Twelve Classify.Twenty
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okA27 : Verified back accA27 := checked back accA27 [42680201242362, 7927872216056, 43475154702211, 4920021960924] (by decide +kernel)
  theorem okA28 : Verified back accA28 := checked back accA28 [3339257489096, 41352719507111, 12605817843246, 25464363890352, 34185435636441, 29813574864646, 5156003786177, 24516323109963, 13941603477505, 25131584690576] (by decide +kernel)
  theorem okA29 : Verified back accA29 := checked back accA29 [27093398604526, 9582197320907] (by decide +kernel)
  theorem okA30 : Verified back accA30 := checked back accA30 [] (by decide +kernel)
  theorem okA31 : Verified back accA31 := checked back accA31 [7338309962830, 17621106864352, 35198573620376, 41650720461846] (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okA32 : Verified back accA32 := checked back accA32 [14424190621061, 15414244142056, 40080036171066, 9380316196131] (by decide +kernel)
  theorem okA33 : Verified back accA33 := checked back accA33 [6902670130125, 21397809147495] (by decide +kernel)
  theorem okA34 : Verified back accA34 := checked back accA34 [33232830733576, 11035133552466] (by decide +kernel)
  theorem okA35 : Verified back accA35 := checked back accA35 [26379988017461, 36642864261246, 22952294480500, 34522502210187] (by decide +kernel)
end
end Classify.Twenty.Kernel
end

-- From classifyKernelA4.lean
section
-- SPDX-License-Identifier: MIT
-- Generated by classifyKernelGen.py. Checked by Lean's kernel.

namespace Classify.Twenty.Kernel
open Classify.Twelve Classify.Twenty
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okA36 : Verified back accA36 := checked back accA36 [39156391071439, 30543890188407, 2432578337970, 7676201096357] (by decide +kernel)
  theorem okA37 : Verified back accA37 := checked back accA37 [1105024933872, 11958529890783, 27530814410111, 30127195110156, 11292194185030, 1724900903001, 28169560764183, 3054170729501] (by decide +kernel)
  theorem okA38 : Verified back accA38 := checked back accA38 [865056844577, 40048319293568, 39422382809426, 24126994228866, 30578498996431, 18805751005582] (by decide +kernel)
  theorem okA39 : Verified back accA39 := checked back accA39 [20721539196548, 9940428350600, 4713630369801, 2432504206772, 867251525419, 26243289738930] (by decide +kernel)
  theorem okA40 : Verified back accA40 := checked back accA40 [8586583239963, 21336800778591, 9187244398476, 15100773188546, 36674581138748, 24764105731861, 18052954724971, 6042901232501] (by decide +kernel)
end
end Classify.Twenty.Kernel
end

-- From classifyKernelSeedsB.lean
section
-- SPDX-License-Identifier: MIT
-- Generated by classifyKernelGen.py. Checked by Lean's kernel.

namespace Classify.Twenty.Kernel
open Classify.Twelve Classify.Twenty
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB0 : List Triple := [(2, 9, 11), (2, 7, 10), (2, 6, 8), (2, 2, 4), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB1 : List Triple := [(2, 8, 11), (2, 7, 10), (2, 6, 9), (2, 2, 4), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB2 : List Triple := [(2, 8, 10), (2, 7, 11), (2, 6, 9), (2, 2, 4), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB3 : List Triple := [(2, 8, 11), (2, 7, 9), (2, 6, 10), (2, 2, 4), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB4 : List Triple := [(2, 9, 11), (2, 8, 10), (2, 4, 7), (2, 2, 6), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB5 : List Triple := [(2, 9, 11), (2, 7, 10), (2, 4, 8), (2, 2, 6), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB6 : List Triple := [(2, 8, 11), (2, 7, 10), (2, 4, 9), (2, 2, 6), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB7 : List Triple := [(2, 8, 10), (2, 7, 11), (2, 4, 9), (2, 2, 6), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB8 : List Triple := [(2, 8, 11), (2, 7, 9), (2, 4, 10), (2, 2, 6), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB9 : List Triple := [(2, 8, 10), (2, 7, 9), (2, 4, 11), (2, 2, 6), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB10 : List Triple := [(2, 9, 11), (2, 8, 10), (2, 4, 6), (2, 2, 7), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB11 : List Triple := [(2, 9, 11), (2, 6, 10), (2, 4, 8), (2, 2, 7), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB12 : List Triple := [(2, 8, 11), (2, 6, 10), (2, 4, 9), (2, 2, 7), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB13 : List Triple := [(2, 9, 11), (2, 6, 8), (2, 4, 10), (2, 2, 7), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB14 : List Triple := [(2, 8, 11), (2, 6, 9), (2, 4, 10), (2, 2, 7), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB15 : List Triple := [(2, 8, 10), (2, 6, 9), (2, 4, 11), (2, 2, 7), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB16 : List Triple := [(2, 9, 11), (2, 7, 10), (2, 4, 6), (2, 2, 8), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB17 : List Triple := [(2, 9, 11), (2, 6, 10), (2, 4, 7), (2, 2, 8), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB18 : List Triple := [(2, 7, 11), (2, 6, 10), (2, 4, 9), (2, 2, 8), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB19 : List Triple := [(2, 7, 11), (2, 6, 9), (2, 4, 10), (2, 2, 8), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB20 : List Triple := [(2, 7, 10), (2, 6, 9), (2, 4, 11), (2, 2, 8), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB21 : List Triple := [(2, 7, 9), (2, 6, 10), (2, 4, 11), (2, 2, 8), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB22 : List Triple := [(2, 8, 11), (2, 7, 10), (2, 4, 6), (2, 2, 9), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB23 : List Triple := [(2, 8, 10), (2, 7, 11), (2, 4, 6), (2, 2, 9), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB24 : List Triple := [(2, 8, 11), (2, 6, 10), (2, 4, 7), (2, 2, 9), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB25 : List Triple := [(2, 7, 11), (2, 6, 10), (2, 4, 8), (2, 2, 9), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB26 : List Triple := [(2, 7, 11), (2, 6, 8), (2, 4, 10), (2, 2, 9), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB27 : List Triple := [(2, 7, 10), (2, 6, 8), (2, 4, 11), (2, 2, 9), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB28 : List Triple := [(2, 8, 11), (2, 7, 9), (2, 4, 6), (2, 2, 10), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB29 : List Triple := [(2, 9, 11), (2, 6, 8), (2, 4, 7), (2, 2, 10), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB30 : List Triple := [(2, 8, 11), (2, 6, 9), (2, 4, 7), (2, 2, 10), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB31 : List Triple := [(2, 7, 11), (2, 6, 9), (2, 4, 8), (2, 2, 10), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB32 : List Triple := [(2, 7, 11), (2, 6, 8), (2, 4, 9), (2, 2, 10), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB33 : List Triple := [(2, 7, 9), (2, 6, 8), (2, 4, 11), (2, 2, 10), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB34 : List Triple := [(2, 8, 10), (2, 7, 9), (2, 4, 6), (2, 2, 11), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB35 : List Triple := [(2, 8, 10), (2, 6, 9), (2, 4, 7), (2, 2, 11), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB36 : List Triple := [(2, 7, 10), (2, 6, 9), (2, 4, 8), (2, 2, 11), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB37 : List Triple := [(2, 7, 9), (2, 6, 10), (2, 4, 8), (2, 2, 11), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB38 : List Triple := [(2, 7, 10), (2, 6, 8), (2, 4, 9), (2, 2, 11), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def accB39 : List Triple := [(2, 7, 9), (2, 6, 8), (2, 4, 10), (2, 2, 11), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (1, 3, 4), (1, 2, 5), (1, 7, 8), (1, 9, 10), (1, 6, 11)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def seedsB := [accB0,accB1,accB2,accB3,accB4,accB5,accB6,accB7,accB8,accB9,accB10,accB11,accB12,accB13,accB14,accB15,accB16,accB17,accB18,accB19,accB20,accB21,accB22,accB23,accB24,accB25,accB26,accB27,accB28,accB29,accB30,accB31,accB32,accB33,accB34,accB35,accB36,accB37,accB38,accB39]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem stageB : paths front (fill (star false)) (star false) = seedsB := by decide +kernel
end Classify.Twenty.Kernel
end

-- From classifyKernelB0.lean
section
-- SPDX-License-Identifier: MIT
-- Generated by classifyKernelGen.py. Checked by Lean's kernel.

namespace Classify.Twenty.Kernel
open Classify.Twelve Classify.Twenty
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okB0 : Verified back accB0 := checked back accB0 [] (by decide +kernel)
  theorem okB1 : Verified back accB1 := checked back accB1 [] (by decide +kernel)
  theorem okB2 : Verified back accB2 := checked back accB2 [] (by decide +kernel)
  theorem okB3 : Verified back accB3 := checked back accB3 [] (by decide +kernel)
  theorem okB4 : Verified back accB4 := checked back accB4 [43927205785213, 40806362098924, 44211817131242, 31950511489325, 43374920435661, 35822109713778, 28169560541102, 33072317869690] (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okB5 : Verified back accB5 := checked back accB5 [24967234120348, 33131102851276, 29587358612900, 44043941734980, 32701928646424, 40727353983362] (by decide +kernel)
  theorem okB6 : Verified back accB6 := checked back accB6 [29587343786663, 43349422628051, 43204717286723, 32620939579800, 29138527362011, 36107383678742, 40046710599005, 36829374686227] (by decide +kernel)
  theorem okB7 : Verified back accB7 := checked back accB7 [35302192951466, 35328325276696, 24595508917320, 25782601800725] (by decide +kernel)
  theorem okB8 : Verified back accB8 := checked back accB8 [25689364300878, 25689379127115, 39348337080086, 28662055357929, 28615825442105, 32067510390247] (by decide +kernel)
end
end Classify.Twenty.Kernel
end

-- From classifyKernelB1.lean
section
-- SPDX-License-Identifier: MIT
-- Generated by classifyKernelGen.py. Checked by Lean's kernel.

namespace Classify.Twenty.Kernel
open Classify.Twelve Classify.Twenty
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okB9 : Verified back accB9 := checked back accB9 [32142220765329, 29019559153753, 28736765733007, 40614659667120, 29112402497421, 37111845350968, 39874447069270, 42922575936187] (by decide +kernel)
  theorem okB10 : Verified back accB10 := checked back accB10 [43927220611450, 24685097616302, 39307096118898, 33158539165401, 32789531291882, 42786049926785, 36194986324204, 33072332695933] (by decide +kernel)
  theorem okB11 : Verified back accB11 := checked back accB11 [25689365537113, 43001583924369, 39874522433848, 25087814880921, 32067510105787, 37111829291350, 35970857256180, 25974308762767] (by decide +kernel)
  theorem okB12 : Verified back accB12 := checked back accB12 [29019557917518, 25895301059049, 25829543957525, 42922576220647, 35323667349026, 29019632048715] (by decide +kernel)
  theorem okB13 : Verified back accB13 := checked back accB13 [28000964077020, 28568883285305, 39326805449966, 39352995007756] (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okB14 : Verified back accB14 := checked back accB14 [33133073704391, 24967235356583, 40160119154707, 36641255486825, 25113914859551, 40727354110742, 31782238706243, 44075651640900] (by decide +kernel)
  theorem okB15 : Verified back accB15 := checked back accB15 [24967220530340, 43347451774936, 29587342550428, 36107383551362, 44132809143064, 32589229673880] (by decide +kernel)
  theorem okB16 : Verified back accB16 := checked back accB16 [36754664218089, 36665082394985, 40160119250407, 31782235000398, 31782249826635, 25107286078766] (by decide +kernel)
  theorem okB17 : Verified back accB17 := checked back accB17 [43204716050488, 35304163804581, 25689380363350, 28736765637307, 40234829625489, 37111844117593, 36829374593167, 24516145195080] (by decide +kernel)
end
end Classify.Twenty.Kernel
end

-- From classifyKernelB2.lean
section
-- SPDX-License-Identifier: MIT
-- Generated by classifyKernelGen.py. Checked by Lean's kernel.

namespace Classify.Twenty.Kernel
open Classify.Twelve Classify.Twenty
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okB18 : Verified back accB18 := checked back accB18 [43927204548978, 39307082528890, 36107383455662, 24764105827564, 39999768442205, 28169560859882, 29587346290813, 29133869434341] (by decide +kernel)
  theorem okB19 : Verified back accB19 := checked back accB19 [40806362003224, 24685097712002, 39322864158436, 33072328955548, 35822123272100, 27945427262940] (by decide +kernel)
  theorem okB20 : Verified back accB20 := checked back accB20 [44211817035542, 35330296129811, 42922576124947, 25805717049365, 29108461205891, 35822108445863, 40670196481200, 29019561623363] (by decide +kernel)
  theorem okB21 : Verified back accB21 := checked back accB21 [31974338397485, 32644766487960, 43377607510216, 43351393066466] (by decide +kernel)
  theorem okB22 : Verified back accB22 := checked back accB22 [39874523670083, 27977137168860, 33072330191783, 39324835011551, 42832992083585, 25974308855827, 33163197093071, 24685097839382] (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okB23 : Verified back accB23 := checked back accB23 [25085844027806, 25111944006436, 36050220978420, 36618140238185] (by decide +kernel)
  theorem okB24 : Verified back accB24 := checked back accB24 [40638486575280, 33072315365540, 35822107209628, 29106490352776, 44211816908162, 28090552871704] (by decide +kernel)
  theorem okB25 : Verified back accB25 := checked back accB25 [39350307933201, 39307097355133, 28545056377145, 40727354206442, 44132809238764, 32789530973102, 29587361117050, 24967236624498] (by decide +kernel)
  theorem okB26 : Verified back accB26 := checked back accB26 [44020114826820, 32067510201487, 31782236236633, 28662055169169, 40160118965947, 43204699990870, 25689366770488, 33137014995921] (by decide +kernel)
end
end Classify.Twenty.Kernel
end

-- From classifyKernelB3.lean
section
-- SPDX-License-Identifier: MIT
-- Generated by classifyKernelGen.py. Checked by Lean's kernel.

namespace Classify.Twenty.Kernel
open Classify.Twelve Classify.Twenty
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okB27 : Verified back accB27 := checked back accB27 [43372949582546, 37111828055115, 37111842881358, 28736765921767, 32021280554285, 32142220954089] (by decide +kernel)
  theorem okB28 : Verified back accB28 := checked back accB28 [35994684164340, 24764105731864, 32789531068802, 39307093614748, 25081902736276, 43927218107300] (by decide +kernel)
  theorem okB29 : Verified back accB29 := checked back accB29 [29136556508896, 29110431644306, 40023595350365, 40694023389360] (by decide +kernel)
  theorem okB30 : Verified back accB30 := checked back accB30 [24571682009160, 37111846587203, 28169560764182, 43379578363331, 31997453646125, 28736765826067, 43927203281063, 35300222513051] (by decide +kernel)
  theorem okB31 : Verified back accB31 := checked back accB31 [39874445833035, 33156568312286, 25974308951527, 42856818991745, 43001584113129, 39874519964238] (by decide +kernel)
end
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okB32 : Verified back accB32 := checked back accB32 [42922576031887, 32565402765720, 31782251062870, 36829374497467, 29019560387128, 43353363919581, 25895300870289, 43204714817113] (by decide +kernel)
  theorem okB33 : Verified back accB33 := checked back accB33 [35822110950013, 32701928742124, 36107383774442, 25758774892565, 35325638202141, 29587345054578, 44211816812462, 24967223034490] (by decide +kernel)
  theorem okB34 : Verified back accB34 := checked back accB34 [25974308667067, 29019633284950, 39328776303081, 31782237470008, 27921600354780, 40160119061647, 39874521200473, 36754664029329] (by decide +kernel)
  theorem okB35 : Verified back accB35 := checked back accB35 [36829374781927, 40070537507165, 40234829814249, 29131898581226, 43204698754635, 43204713580878] (by decide +kernel)
end
end Classify.Twenty.Kernel
end

-- From classifyKernelB4.lean
section
-- SPDX-License-Identifier: MIT
-- Generated by classifyKernelGen.py. Checked by Lean's kernel.

namespace Classify.Twenty.Kernel
open Classify.Twelve Classify.Twenty
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
mutual
  theorem okB36 : Verified back accB36 := checked back accB36 [32067510294547, 28591998533945, 32789531196182, 39354965860871, 36026394070260, 25689368006723, 25083873589391, 39307094850983] (by decide +kernel)
  theorem okB37 : Verified back accB37 := checked back accB37 [42809876834945, 44099478549060, 33161226239956, 33135044142806] (by decide +kernel)
  theorem okB38 : Verified back accB38 := checked back accB38 [28169560636802, 36194986228504, 24539972103240, 39307080024740, 35298251659936, 43927202044828] (by decide +kernel)
  theorem okB39 : Verified back accB39 := checked back accB39 [35822125776250, 40727353887662, 33072331459698, 25109256931881, 24685097935082, 36594313330025, 28090552967404, 24967237860733] (by decide +kernel)
end
end Classify.Twenty.Kernel
end

-- From classifyKernel.lean
section
-- SPDX-License-Identifier: MIT
-- Generated by classifyKernelGen.py. Checked by Lean's kernel.

namespace Classify.Twenty.Kernel
open Classify.Twelve Classify.Twenty
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem checkedA : Verified (front++back) (star true) := by
  apply together front back front_sub
  rw [stageA]
  unfold VerifiedAfter seedsA
  exact List.forall_mem_cons.mpr ⟨okA0,List.forall_mem_cons.mpr ⟨okA1,List.forall_mem_cons.mpr ⟨okA2,List.forall_mem_cons.mpr ⟨okA3,List.forall_mem_cons.mpr ⟨okA4,List.forall_mem_cons.mpr ⟨okA5,List.forall_mem_cons.mpr ⟨okA6,List.forall_mem_cons.mpr ⟨okA7,List.forall_mem_cons.mpr ⟨okA8,List.forall_mem_cons.mpr ⟨okA9,List.forall_mem_cons.mpr ⟨okA10,List.forall_mem_cons.mpr ⟨okA11,List.forall_mem_cons.mpr ⟨okA12,List.forall_mem_cons.mpr ⟨okA13,List.forall_mem_cons.mpr ⟨okA14,List.forall_mem_cons.mpr ⟨okA15,List.forall_mem_cons.mpr ⟨okA16,List.forall_mem_cons.mpr ⟨okA17,List.forall_mem_cons.mpr ⟨okA18,List.forall_mem_cons.mpr ⟨okA19,List.forall_mem_cons.mpr ⟨okA20,List.forall_mem_cons.mpr ⟨okA21,List.forall_mem_cons.mpr ⟨okA22,List.forall_mem_cons.mpr ⟨okA23,List.forall_mem_cons.mpr ⟨okA24,List.forall_mem_cons.mpr ⟨okA25,List.forall_mem_cons.mpr ⟨okA26,List.forall_mem_cons.mpr ⟨okA27,List.forall_mem_cons.mpr ⟨okA28,List.forall_mem_cons.mpr ⟨okA29,List.forall_mem_cons.mpr ⟨okA30,List.forall_mem_cons.mpr ⟨okA31,List.forall_mem_cons.mpr ⟨okA32,List.forall_mem_cons.mpr ⟨okA33,List.forall_mem_cons.mpr ⟨okA34,List.forall_mem_cons.mpr ⟨okA35,List.forall_mem_cons.mpr ⟨okA36,List.forall_mem_cons.mpr ⟨okA37,List.forall_mem_cons.mpr ⟨okA38,List.forall_mem_cons.mpr ⟨okA39,List.forall_mem_cons.mpr ⟨okA40,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem checkedB : Verified (front++back) (star false) := by
  apply together front back front_sub
  rw [stageB]
  unfold VerifiedAfter seedsB
  exact List.forall_mem_cons.mpr ⟨okB0,List.forall_mem_cons.mpr ⟨okB1,List.forall_mem_cons.mpr ⟨okB2,List.forall_mem_cons.mpr ⟨okB3,List.forall_mem_cons.mpr ⟨okB4,List.forall_mem_cons.mpr ⟨okB5,List.forall_mem_cons.mpr ⟨okB6,List.forall_mem_cons.mpr ⟨okB7,List.forall_mem_cons.mpr ⟨okB8,List.forall_mem_cons.mpr ⟨okB9,List.forall_mem_cons.mpr ⟨okB10,List.forall_mem_cons.mpr ⟨okB11,List.forall_mem_cons.mpr ⟨okB12,List.forall_mem_cons.mpr ⟨okB13,List.forall_mem_cons.mpr ⟨okB14,List.forall_mem_cons.mpr ⟨okB15,List.forall_mem_cons.mpr ⟨okB16,List.forall_mem_cons.mpr ⟨okB17,List.forall_mem_cons.mpr ⟨okB18,List.forall_mem_cons.mpr ⟨okB19,List.forall_mem_cons.mpr ⟨okB20,List.forall_mem_cons.mpr ⟨okB21,List.forall_mem_cons.mpr ⟨okB22,List.forall_mem_cons.mpr ⟨okB23,List.forall_mem_cons.mpr ⟨okB24,List.forall_mem_cons.mpr ⟨okB25,List.forall_mem_cons.mpr ⟨okB26,List.forall_mem_cons.mpr ⟨okB27,List.forall_mem_cons.mpr ⟨okB28,List.forall_mem_cons.mpr ⟨okB29,List.forall_mem_cons.mpr ⟨okB30,List.forall_mem_cons.mpr ⟨okB31,List.forall_mem_cons.mpr ⟨okB32,List.forall_mem_cons.mpr ⟨okB33,List.forall_mem_cons.mpr ⟨okB34,List.forall_mem_cons.mpr ⟨okB35,List.forall_mem_cons.mpr ⟨okB36,List.forall_mem_cons.mpr ⟨okB37,List.forall_mem_cons.mpr ⟨okB38,List.forall_mem_cons.mpr ⟨okB39,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem covers20 : Orchard.Covers20 := by
  apply covered (front++back) _ checkedA checkedB
  intro row h
  rcases List.mem_append.mp h with h|h
  · exact front_sub h
  · exact back_sub h

end Classify.Twenty.Kernel
end

namespace Circles.Ellipse

open Lean.Grind

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

def Aniso (K : Type) [Lean.Grind.Field K] : Prop :=
  ∀ a b : K, a*a+b*b=0 → a=0 ∧ b=0

abbrev coord (an : Aniso K) : Coord K where
  add := (·+·)
  sub := (·-·)
  mul := (·*·)
  zero := 0
  one := 1
  inv := Inv.inv
  circle_one_ne_zero := by grind
  circle_add_zero := by grind
  circle_add_comm := by grind
  circle_add_assoc := by grind
  circle_sub_add_cancel := by grind
  circle_mul_comm := by grind
  circle_mul_assoc := by grind
  circle_mul_one := by grind
  circle_mul_add := by grind
  circle_mul_inv := by intro a h; exact Lean.Grind.Field.mul_inv_cancel h
  anisotropic := by intro a b h; exact an _ _ h

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

theorem aniso : Aniso K := by
  intro x y h
  have h1 := Lean.Grind.OrderedRing.sq_nonneg (a:=x)
  have h2 := Lean.Grind.OrderedRing.sq_nonneg (a:=y)
  have hxx : x*x=0 := by grind
  have hyy : y*y=0 := by grind
  grind

end Circles.Ellipse

namespace Circles.Compact

open Lean.Grind Ellipse

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] [Lean.Grind.IsCharP K 0]

noncomputable def negBit (x : K) : Bool := Orientation.test (x < 0)

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] [Lean.Grind.IsCharP K 0] in
theorem negBit_iff (x : K) : negBit x = true ↔ x < 0 := Orientation.test_iff _

omit [Lean.Grind.IsCharP K 0] in
theorem negBit_pos (x : K) (h : 0 < x) : negBit x = false := by
  have he := negBit_iff x
  grind

omit [Lean.Grind.IsCharP K 0] in
theorem negBit_mul (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    negBit (x*y) = xor (negBit x) (negBit y) := by
  by_cases hx' : 0 < x
  · rw [negBit_pos _ hx']
    by_cases hy' : 0 < y
    · rw [negBit_pos _ hy',negBit_pos _ (Lean.Grind.OrderedRing.mul_pos hx' hy')]; rfl
    · have h := Lean.Grind.OrderedRing.mul_pos hx' (show 0 < -y by grind)
      rw [(negBit_iff _).mpr (show y < 0 by grind),
        (negBit_iff _).mpr (show x*y < 0 by grind)]
      rfl
  · rw [(negBit_iff _).mpr (show x < 0 by grind)]
    by_cases hy' : 0 < y
    · have h := Lean.Grind.OrderedRing.mul_pos (show 0 < -x by grind) hy'
      rw [negBit_pos _ hy',(negBit_iff _).mpr (show x*y < 0 by grind)]
      rfl
    · have h := Lean.Grind.OrderedRing.mul_pos (show 0 < -x by grind) (show 0 < -y by grind)
      rw [(negBit_iff _).mpr (show y < 0 by grind),
        negBit_pos _ (show 0 < x*y by grind)]
      rfl

noncomputable def sign : @_root_.Orchard.Sign K (coord aniso) :=
  @_root_.Orchard.Sign.mk K (coord aniso) negBit (by
    intro x y hx he
    change x ≠ (0 : K) at hx
    change x + y = (0 : K) at he
    have h₁ := negBit_iff x
    have h₂ := negBit_iff y
    grind) negBit_mul

end Circles.Compact

-- From CirclesGeneral.lean
section
/- Include straight lines by counting supports of *all* proper planes
   meeting the lifted set in exactly four points. -/
namespace Circles.General
open Inversion Coord Lift
variable {K : Type} [Coord K] {n m : Nat}

theorem dot_zero (x : Point K) : dot x zero = 0 := by
  unfold dot zero; simp only [circle_mul_zero, circle_add_zero]

theorem zero_scale (x : Point K) : scale 0 x = zero :=
  Prod.ext (circle_zero_mul _) (circle_zero_mul _)

theorem Q_ne {x : Point K} (hx : x ≠ zero) : Q x ≠ 0 := by
  intro he
  have h := anisotropic he
  exact hx (Prod.ext h.1 h.2)

theorem plus_zero (x : Point K) : plus zero x = x := Prod.ext (circle_zero_add _) (circle_zero_add _)

theorem diff_translate (x y a b : Point K) :
    diff (plus (diff x a) b) (plus (diff y a) b) = diff x y := by
  have h (x y a b : K) : (x-a+b) - (y-a+b) = x-y := by
    rw [sub_eq_iff, ← circle_add_assoc,circle_sub_sub_chain]
  exact Prod.ext (h _ _ _ _) (h _ _ _ _)

theorem general_det_iff {a b N : Point K} {k : K} (h : a ≠ b) (hn : N ≠ zero)
    (ha : dot a N = k) (hb : dot b N = k) (z : Point K) :
    _root_.Orchard.det a b z = 0 ↔ dot z N = k := by
  let f (x : Point K) := plus (diff x a) N
  let M := scale (inv (Q N)) N
  have line (x : Point K) : dot (f x) M = 1 ↔ dot x N = k := by
    unfold f M
    rw [dot_scale_right, dot_plus, dot_sub, ha]
    have e := circle_inv_mul (Q_ne hn)
    constructor
    · intro he
      have hz := circle_cancel_left (circle_inv_ne_zero (Q_ne hn)) (he.trans e.symm)
      exact (circle_sub_eq_zero_iff _ _).mp (circle_add_cancel_right (hz.trans (circle_zero_add _).symm))
    · intro he
      rw [he,circle_sub_self,circle_zero_add]
      exact e
  have ne : f a ≠ f b := by
    intro he
    have ht := diff_translate a b a N
    change diff (f a) (f b) = diff a b at ht
    rw [he, (diff_eq_zero_iff _ _).mpr rfl] at ht
    exact h ((diff_eq_zero_iff a b).mp ht.symm)
  have e := Orientation.line_det_iff ne ((line a).mpr ha) ((line b).mpr hb) (f z)
  rw [line] at e
  unfold _root_.Orchard.det f at e
  rw [diff_translate, diff_translate] at e
  exact e

def Proper (f : Space4 K) : Prop := f.1.1 ≠ zero ∨ f.1.2 ≠ 0

def projectedNormal (a : Point K) (f : Space4 K) : Point K :=
  diff f.1.1 (scale f.1.2 (plus a a))

def planeFromLine (a N : Point K) (k : K) : Space4 K :=
  let v := plus N (scale k (plus a a))
  ((v,k), dot a v - Q a * k)

theorem Q_change (p a : Point K) :
    Q p = Q (diff p a) + dot (diff p a) (plus a a) + Q a := by
  let u := diff p a
  have h : Q (plus u a) = Q u + dot u (plus a a) + Q a := by
    unfold Q
    rw [dot_plus, dot_plus_right, dot_plus_right a, dot_plus_right, dot_comm a u]
    rw [← circle_add_assoc, circle_add_assoc (dot u u)]
  rw [show plus u a = p from diff_add p a] at h
  exact h

theorem projected_contains {a : Point K} {f : Space4 K} (ha : contains f (lift a))
    {p : Point K} (h : p ≠ a) :
    contains f (lift p) ↔ dot (image a p) (projectedNormal a f) = f.1.2 := by
  change Q a * f.1.2 + 1 * f.2 = dot a f.1.1 at ha
  change Q p * f.1.2 + 1 * f.2 = dot p f.1.1 ↔ _
  have e : dot (image a p) (projectedNormal a f) = f.1.2 ↔
      dot (diff p a) (projectedNormal a f) = Q (diff p a) * f.1.2 := by
    constructor
    · intro he
      rw [← he, ← dot_scale, unscale_image h]
    · intro he
      unfold image invPt
      rw [dot_scale, he, Q, ← circle_mul_assoc,circle_inv_mul (sq_ne h),circle_one_mul]
  rw [e]
  unfold projectedNormal
  rw [dot_sub_right, dot_scale_right, Lift.sub_eq_iff, dot_sub, Lift.sub_eq_iff,
      Q_change p a, circle_add_mul, circle_add_mul, circle_add_assoc, ha, circle_mul_comm f.1.2]
  exact eq_comm

theorem plane_from_line_through (a N : Point K) (k : K) :
    contains (planeFromLine a N k) (lift a) := by
  let v := plus N (scale k (plus a a))
  change Q a * k + 1 * (dot a v - Q a * k) = dot a v
  rw [circle_one_mul,circle_add_comm,circle_sub_add_cancel]

theorem plane_from_line_normal (a N : Point K) (k : K) :
    projectedNormal a (planeFromLine a N k) = N :=
  Prod.ext (circle_add_sub _ _) (circle_add_sub _ _)

theorem normal_nonzero {a p : Point K} {f : Space4 K} (hf : Proper f)
    (ha : contains f (lift a)) (hp : contains f (lift p)) (hne : p ≠ a) :
    projectedNormal a f ≠ zero := by
  intro e
  have hk := (projected_contains ha hne).mp hp
  rw [e,dot_zero] at hk
  unfold projectedNormal at e
  rw [← hk,zero_scale] at e
  exact hf.elim (fun h => h ((diff_eq_zero_iff _ _).mp e)) (fun h => h hk.symm)

theorem plane_from_line_proper (a : Point K) {N : Point K} (hn : N ≠ zero) (k : K) :
    Proper (planeFromLine a N k) := by
  by_cases h : k = 0
  · left
    change plus N (scale k (plus a a)) ≠ zero
    rw [h,zero_scale]
    exact fun he => hn ((Prod.ext (circle_add_zero _) (circle_add_zero _)).symm.trans he)
  · exact Or.inr h

theorem of_positive {p : Fin n → Prop} (h : 0 < count p) : ∃ i, p i := by
  apply Classical.byContradiction
  intro he
  have hz := count_empty p (fun i hi => he ⟨i,hi⟩)
  omega

theorem of_two {p : Fin n → Prop} (h : 2 ≤ count p) : ∃ i j, p i ∧ p j ∧ i ≠ j := by
  obtain ⟨i,hi⟩ := of_positive (p := p) (by omega)
  have hc := count_erase p i hi
  obtain ⟨j,hj⟩ := of_positive (p := fun j => j ≠ i ∧ p j) (by omega)
  exact ⟨i,j,hi,hj.2,Ne.symm hj.1⟩

def Support (x : Fin n → Point K) (u : Fin n → Prop) : Prop :=
  count u = 4 ∧ ∃ f : Space4 K, Proper f ∧ ∀ i, u i ↔ contains f (lift (x i))

structure Family (x : Fin n → Point K) (r : Fin n → Fin m → Prop) : Prop where
  distinct : Distinct x
  support : ∀ j, Support x (fun i => r i j)
  separate : ∀ j l, (∀ i, r i j ↔ r i l) → j = l

def Full (x : Fin n → Point K) (r : Fin n → Fin m → Prop) : Prop :=
  ∀ u : Fin n → Prop, Support x u → ∃ j, ∀ i, r i j ↔ u i

theorem from_circles {x : Fin n → Point K} {c : Fin m → Circle K} (h : Valid x c) :
    Family x (fun i j => On (x i) (c j)) := by
  refine ⟨h.1,fun j => ⟨(h.2.2 j).2,plane (c j),Or.inr (plane_nonzero _),
    fun i => Lift.on_iff (x i) (c j)⟩,?_⟩
  intro j l he
  obtain ⟨a,ha⟩ := of_positive (p := fun i => On (x i) (c j)) (by rw [(h.2.2 j).2]; decide)
  have hb := (he a).mp ha
  obtain ⟨hx,hn,ht⟩ := anchor_inversion h a
  let r (i : Fin n) := i ≠ a ∧ dot (image (x a) (x i)) (normal (x a) (c j)) = 1
  obtain ⟨i,k,hi,hk,heq⟩ := of_two (p := r) (by rw [show count r = 3 from ht j ha]; decide)
  have transfer (i : Fin n) (hi : r i) :
      dot (image (x a) (x i)) (normal (x a) (c l)) = 1 := by
    have ne : x i ≠ x a := fun e => hi.1 (h.1 _ _ e)
    exact (circle_to_line ne hb).mp ((he i).mp ((circle_to_line ne ha).mpr hi.2))
  exact hn j l ha hb (line_unique (fun e => heq (hx i k hi.1 hk.1 e))
    hi.2 hk.2 (transfer i hi) (transfer k hk))

end Circles.General

namespace Circles.General
open Inversion Coord Lift Classify.Twelve
variable {K : Type} [Coord K] {n m : Nat}
variable {x : Fin n → Point K} {r : Fin n → Fin m → Prop}

def chart (x : Fin n → Point K) (a i : Fin n) := image (x a) (x i)
noncomputable def val (r : Fin n → Fin m → Prop) (a : Fin n) := count (r a)

theorem Family.chart_inj (h : Family x r) (a : Fin n) :
    UniqueOn (chart x a) (fun i => i ≠ a) := by
  intro i k hi hk e
  exact h.distinct i k (image_inj (fun he => hi (h.distinct i a he))
    (fun he => hk (h.distinct k a he)) e)

theorem Family.three (h : Family x r) (a : Fin n) (j : Fin m) (hj : r a j) :
    count (fun i => i ≠ a ∧ r i j) = 3 := by
  have ht := count_erase (fun i => r i j) a hj
  rw [(h.support j).1] at ht
  exact Nat.add_right_cancel (m := 1) ht

theorem Family.line (h : Family x r) (a : Fin n) (j : Fin m) (hj : r a j) :
    ∃ (N : Point K) (k : K), N ≠ zero ∧
      ∀ i, i ≠ a → (r i j ↔ dot (chart x a i) N = k) := by
  obtain ⟨_,f,hf,he⟩ := h.support j
  have h₁ := (he a).mp hj
  obtain ⟨b,hb⟩ := of_positive (p := fun i => i ≠ a ∧ r i j) (by rw [h.three a j hj]; decide)
  refine ⟨projectedNormal (x a) f,f.1.2,?_,?_⟩
  · exact normal_nonzero hf h₁ ((he b).mp hb.2) (fun e => hb.1 (h.distinct _ _ e))
  · intro i hi
    exact (he i).trans (projected_contains h₁ (fun e => hi (h.distinct _ _ e)))

theorem Family.det (h : Family x r) {a i k : Fin n} {j : Fin m}
    (hi : i ≠ a) (hk : k ≠ a) (hik : i ≠ k) (ha : r a j) (hij : r i j) (hkj : r k j)
    (b : Fin n) (hb : b ≠ a) :
    _root_.Orchard.det (chart x a i) (chart x a k) (chart x a b) = 0 ↔ r b j := by
  obtain ⟨N,t,hn,he⟩ := h.line a j ha
  exact (general_det_iff (fun e => hik (h.chart_inj a _ _ hi hk e)) hn
    ((he i hi).mp hij) ((he k hk).mp hkj) _).trans (he b hb).symm

theorem Family.system {x : Fin 13 → Point K} {r : Fin 13 → Fin m → Prop}
    (h : Family x r) (a : Fin 13) : TripleSystem (fun i => i ≠ a) (r a) r := by
  have hp := count_except a
  refine ⟨by omega, h.three a,?_⟩
  intro i k j l hi hk hik hj hl hij hkj hil hkl
  apply h.separate
  intro b
  by_cases hb : b = a
  · subst b; exact ⟨fun _ => hl,fun _ => hj⟩
  · exact (h.det hi hk hik hj hij hkj b hb).symm.trans (h.det hi hk hik hl hil hkl b hb)

/-- Every projected line with exactly three marked points, even a line through
    the origin of the inverted chart, is included in a full family. -/
theorem Full.contains_line (h : Full x r) (hd : Distinct x) (a : Fin n)
    (N : Point K) (k : K) (hn : N ≠ zero)
    (ht : count (fun i => i ≠ a ∧ dot (chart x a i) N = k) = 3) :
    ∃ j, r a j ∧ ∀ i, i ≠ a → (r i j ↔ dot (chart x a i) N = k) := by
  let f := planeFromLine (x a) N k
  let u (i : Fin n) := contains f (lift (x i))
  have ha : u a := plane_from_line_through _ _ _
  have he (i : Fin n) (hi : i ≠ a) : u i ↔ dot (chart x a i) N = k := by
    have hh := projected_contains (f := f) (a := x a) ha
      (p := x i) (fun e => hi (hd i a e))
    unfold f at hh
    rw [plane_from_line_normal] at hh
    exact hh
  have hc := count_erase u a ha
  have hi : count (fun i => i ≠ a ∧ u i) = 3 := by
    apply Eq.trans _ ht
    exact count_eq fun i => ⟨fun v => ⟨v.1,(he i v.1).mp v.2⟩,
      fun v => ⟨v.1,(he i v.1).mpr v.2⟩⟩
  rw [hi] at hc
  obtain ⟨j,hj⟩ := h u ⟨hc.symm,f,plane_from_line_proper _ hn _,fun _ => Iff.rfl⟩
  exact ⟨j,(hj a).mpr ha,fun i h => (hj i).trans (he i h)⟩

variable {X : Fin 13 → Point K} {R : Fin 13 → Fin m → Prop}

theorem Family.encoded (h : Family X R) (a : Fin 13) :
    ∃ (e : Orientation.Label (fun i => i ≠ a)) (T : List Triple),
      Packing T ∧ T.length = val R a ∧ Distinct (fun i => chart X a (e.index i)) ∧
      _root_.Orchard.Realizes (fun i => chart X a (e.index i)) T ∧
      (∀ j, R a j → ∃ t ∈ T, ∀ i, R (e.index i) j ↔ Orientation.marked t i) := by
  have sys := h.system a
  obtain ⟨e⟩ := Orientation.label_exists sys.size
  obtain ⟨T,hT,hl,hr,hs⟩ := Orientation.table sys e
  have hd : Distinct (fun i => chart X a (e.index i)) :=
    fun i j he => e.inj _ _ (h.chart_inj a _ _ (e.mem i) (e.mem j) he)
  refine ⟨e,T,hT,hl,hd,?_,hs⟩
  intro u v w huv i
  have helper (u v w : V) (hh : (u,v,w) ∈ T) :
      u ≠ v ∧ ∃ j, R a j ∧ ∀ i, R (e.index i) j ↔ i = u ∨ i = v ∨ i = w := by
    obtain ⟨j,hj,he⟩ := hr _ hh
    exact ⟨Fin.ne_of_lt ((mem_blocks _ _ _).mp (hT.1 hh)).1,j,hj,he⟩
  rcases huv with hu | hv
  · obtain ⟨hne,j,hj,he⟩ := helper u v w hu
    exact (h.det (e.mem u) (e.mem v) (fun he => hne (e.inj _ _ he))
      hj ((he u).mpr (Or.inl rfl)) ((he v).mpr (Or.inr (Or.inl rfl))) _ (e.mem i)).trans (he i)
  · obtain ⟨hne,j,hj,he⟩ := helper v u w hv
    apply (h.det (e.mem u) (e.mem v) (fun he => hne (e.inj _ _ he.symm))
      hj ((he u).mpr (Or.inr (Or.inl rfl))) ((he v).mpr (Or.inl rfl)) _ (e.mem i)).trans
    rw [he,or_left_comm]

theorem Family.bound20 (h : Family X R) (a : Fin 13) : val R a ≤ 20 :=
  (h.system a).lines_le_twenty

theorem Family.bound19 (h : Family X R) (sign : _root_.Orchard.Sign K)
    (cover : _root_.Orchard.Covers20) (a : Fin 13) : val R a ≤ 19 := by
  obtain ⟨e,T,hT,hl,hd,hr,_⟩ := h.encoded a
  have hn : T.length ≠ 20 := fun he => _root_.Orchard.classified cover T hT he K sign _ hd hr
  have hb := h.bound20 a
  omega

theorem Family.double_count (h : Family x r) : sum (val r) = 4 * m := by
  unfold val
  rw [sum_count_swap r]
  exact (sum_eq (g := fun _ => 4) (fun j => (h.support j).1)).trans (sum_const m 4)

theorem Family.bound65 (h : Family X R) : m ≤ 65 := by
  have hb := sum_mono (g := fun _ => 20) h.bound20
  rw [h.double_count,sum_const] at hb
  omega

theorem Family.bound61 (h : Family X R) (sign : _root_.Orchard.Sign K)
    (cover : _root_.Orchard.Covers20) : m ≤ 61 := by
  have hb := sum_mono (g := fun _ => 19) (h.bound19 sign cover)
  rw [h.double_count,sum_const] at hb
  omega

end Circles.General
end

namespace Circles.Pointwise
theorem count_filter {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    Circles.count p = (Finset.univ.filter p).card := by
  have hsum : ∀ {k : ℕ} (f : Fin k → ℕ), Circles.sum f = ∑ i, f i := by
    intro k f
    induction k with
    | zero => simp [Circles.sum]
    | succ k ih =>
      rw [Circles.sum, Fin.sum_univ_succ, ih]
  unfold Circles.count
  rw [hsum, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [Circles.bit,h]
end Circles.Pointwise

namespace Circles.Pointwise
open Circles.Ellipse

theorem support_of_normal (p : Fin 13 → ℝ × ℝ) (r : Fin 13 → Prop)
    (hr : count r = 4)
    (hn : ∃ n : ℝ × ℝ × ℝ × ℝ, n ≠ (0,0,0,0) ∧
      ∀ u, n.1*(p u).1+n.2.1*(p u).2+
        n.2.2.1*((p u).1*(p u).1+(p u).2*(p u).2)+n.2.2.2*1 = 0 ↔ r u) :
    @General.Support ℝ (coord aniso) 13 p r := by
  obtain ⟨⟨a,b,c,d⟩,hne,he⟩ := hn
  change ∀ u, a*(p u).1+b*(p u).2+c*((p u).1*(p u).1+(p u).2*(p u).2)+d*1 = 0 ↔ r u at he
  refine ⟨hr, (((a,b),-c),-d), ?_, ?_⟩
  · change (a,b) ≠ ((0:ℝ),0) ∨ -c ≠ 0
    by_cases e : (a,b) = ((0:ℝ),0)
    · right
      intro ec
      have ha : a = 0 := congrArg Prod.fst e
      have hb : b = 0 := congrArg Prod.snd e
      have hc : c = 0 := by simpa using ec
      have hex : ∃ u, r u := by
        apply Classical.byContradiction
        intro h
        have hz := count_empty r (fun i hi => h ⟨i,hi⟩)
        omega
      obtain ⟨i,hi⟩ := hex
      have hd : d = 0 := by simpa [ha,hb,hc] using (he i).mpr hi
      exact hne (by rw [ha,hb,hc,hd])
    · exact Or.inl e
  · intro i
    change r i ↔ ((p i).1*(p i).1+(p i).2*(p i).2)*(-c)+1*(-d) =
      (p i).1*a + (p i).2*b
    rw [← he i]
    grind

end Circles.Pointwise

open Circles Circles.Ellipse

theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H1_R1.H1
  intro I V C p hp P E m s hs sep i
  have card {n : Nat} (r : Fin n → Prop) : Circles.count r = C r :=
    @Pointwise.count_filter n r (fun j => Classical.propDecidable (r j))
  have h : @General.Family ℝ (coord aniso) 13 m p s := by
    refine @General.Family.mk ℝ (coord aniso) 13 m p s (fun _ _ e => hp e) ?_ sep
    intro j
    exact Pointwise.support_of_normal p (fun u => s u j)
      ((card _).trans (hs j).1) (hs j).2
  rw [← card]
  exact @General.Family.bound19 ℝ (coord aniso) m p s h Compact.sign Classify.Twenty.Kernel.covers20 i
