import OMAReductions.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H1_R1
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

/- Lifting to the paraboloid and completing the family of four-point planes.
   Every projected four-point line must be included at this stage. -/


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

theorem converts {m : Nat} (p : Fin 13 → K × K) (o : Fin m → K × K) (r2 : Fin m → K)
    (hp : ∀ i k, p i = p k → i = k)
    (ho : ∀ j k, o j = o k → r2 j = r2 k → j = k)
    (he : ∀ j, 0 < r2 j ∧ count (fun i =>
      ((p i).1 - (o j).1)^2 + ((p i).2 - (o j).2)^2 = r2 j) = 4) :
    @Valid K (coord aniso) 13 m p (fun j => ⟨o j,r2 j⟩) := by
  refine ⟨hp,?_,?_⟩
  · intro i j eq
    exact ho _ _ (congrArg Circle.center eq) (congrArg Circle.rsq eq)
  · intro j
    refine ⟨?_,?_⟩
    · have := (he j).1
      change r2 j ≠ (0 : K)
      grind
    · refine (count_eq ?_).trans (he j).2
      intro i
      exact (show ∀ x y t : K, x*x+y*y=t ↔ x^2+y^2=t by grind)
        ((p i).1 - (o j).1) ((p i).2 - (o j).2) (r2 j)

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

-- From CirclesSaturation.lean
section
/- Saturate the ordinary circles by all four-point plane supports, including
   vertical planes. Every projected exact triple now counts at its anchor. -/
namespace Circles.General
variable {K : Type} [Coord K] {m n : Nat}
variable {x : Fin 13 → Point K} {r : Fin 13 → Fin m → Prop}

def Extends (r : Fin 13 → Fin m → Prop) (s : Fin 13 → Fin n → Prop) : Prop :=
  ∀ j, ∃ l, ∀ i, s i l ↔ r i j

theorem Extends.trans {s : Fin 13 → Fin n → Prop} {k : Nat} {t : Fin 13 → Fin k → Prop}
    (h : Extends r s) (g : Extends s t) : Extends r t := by
  intro j
  obtain ⟨l,hl⟩ := h j
  obtain ⟨a,ha⟩ := g l
  exact ⟨a,fun i => (ha i).trans (hl i)⟩

theorem Family.extend (h : Family x r) (hf : ¬Full x r) :
    ∃ s : Fin 13 → Fin (m+1) → Prop, Family x s ∧ Extends r s := by
  have ht : ∃ u, Support x u ∧ ¬ ∃ j, ∀ i, r i j ↔ u i := by
    apply Classical.byContradiction
    intro he
    exact hf fun u hu => Classical.byContradiction fun hn => he ⟨u,hu,hn⟩
  obtain ⟨u,hu,hn⟩ := ht
  let s (i : Fin 13) (j : Fin (m+1)) : Prop :=
    Fin.cases (motive := fun _ => Prop) (u i) (r i) j
  refine ⟨s,⟨h.distinct,?_,?_⟩,fun j => ⟨j.succ,fun _ => Iff.rfl⟩⟩
  · intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · exact hu
    · exact h.support l
  · intro j l
    refine Fin.cases ?_ (fun a => ?_) j
    · refine Fin.cases (fun _ => rfl) (fun b => ?_) l
      intro e
      exact False.elim (hn ⟨b,fun i => (e i).symm⟩)
    · refine Fin.cases ?_ (fun b => ?_) l
      · intro e
        exact False.elim (hn ⟨a,e⟩)
      · intro e
        exact congrArg Fin.succ (h.separate a b e)

/-- A maximal family exists by finite ascent, since the elementary geometric
    bound is already valid for families with the vertical planes included. -/
theorem Family.saturate (h : Family x r) :
    ∃ (n : Nat) (s : Fin 13 → Fin n → Prop), m ≤ n ∧ Family x s ∧ Full x s ∧ Extends r s := by
  have hleft : 65 ≤ m + (65 - m) := by have := h.bound65; omega
  generalize 65 - m = d at hleft
  induction d generalizing m with
  | zero =>
    by_cases hf : Full x r
    · exact ⟨m,r,Nat.le_refl _,h,hf,fun j => ⟨j,fun _ => Iff.rfl⟩⟩
    obtain ⟨s,hs,_⟩ := h.extend hf
    have := hs.bound65
    omega
  | succ d ih =>
    by_cases hf : Full x r
    · exact ⟨m,r,Nat.le_refl _,h,hf,fun j => ⟨j,fun _ => Iff.rfl⟩⟩
    obtain ⟨s,hs,he⟩ := h.extend hf
    obtain ⟨k,t,hk,ht,hf,het⟩ := ih hs (by omega)
    exact ⟨k,t,by omega,ht,hf,he.trans het⟩

theorem Family.high (h : Family x r) (hm : 56 ≤ m) : ∃ a, 18 ≤ val r a := by
  apply Classical.byContradiction
  intro hn
  have hl (i : Fin 13) : val r i ≤ 17 := by
    have he : ¬18 ≤ val r i := fun e => hn ⟨i,e⟩
    omega
  have ht := sum_mono (g := fun _ => 17) hl
  rw [h.double_count,sum_const] at ht
  omega

theorem Family.pair (h : Family x r) (hm : 56 ≤ m)
    (sign : _root_.Orchard.Sign K) (cover : _root_.Orchard.Covers20) :
    ∃ a b, 18 ≤ val r a ∧ 18 ≤ val r b ∧ a ≠ b := by
  have hi (i : Fin 13) : val r i ≤ 17 + 2 * bit (18 ≤ val r i) := by
    have hs := h.bound19 sign cover i
    by_cases e : 18 ≤ val r i
    · rw [bit_yes e]; omega
    · rw [bit_no e]; omega
  have ht := sum_mono (g := fun i => 17 + 2 * bit (18 ≤ val r i)) hi
  rw [h.double_count, sum_add (fun _ => 17) (fun i => 2 * bit (18 ≤ val r i)),
      sum_const, sum_mul] at ht
  apply of_two (p := fun i => 18 ≤ val r i)
  change 2 ≤ sum (fun i => bit (18 ≤ val r i))
  omega

theorem full_pair_of_56 (sign : _root_.Orchard.Sign K) (cover : _root_.Orchard.Covers20)
    {c : Fin m → Circle K} (h : Valid x c) (hm : 56 ≤ m) :
    ∃ (n : Nat) (s : Fin 13 → Fin n → Prop) (a b : Fin 13),
      m ≤ n ∧ n ≤ 61 ∧ Family x s ∧ Full x s ∧
      Extends (fun i j => On (x i) (c j)) s ∧ a ≠ b ∧
      (val s a = 18 ∨ val s a = 19) ∧ (val s b = 18 ∨ val s b = 19) := by
  obtain ⟨n,s,hn,hs,hf,he⟩ := (from_circles h).saturate
  obtain ⟨a,b,ha,hb,hab⟩ := hs.pair (by omega) sign cover
  have h₁ := hs.bound19 sign cover a
  have h₂ := hs.bound19 sign cover b
  exact ⟨n,s,a,b,hn,hs.bound61 sign cover,hs,hf,he,hab,by omega,by omega⟩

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

namespace Circles.Space
open Lean.Grind
abbrev Vec (K : Type) := K × K × K × K
abbrev Triple (K : Type) := K × K × K

variable {K : Type} [Lean.Grind.Field K]
def a : Vec K := (0,0,0,1)
def b : Vec K := (0,0,1,0)
def dropA (p : Vec K) : Triple K := (p.1, p.2.1, p.2.2.1)
def dropB (p : Vec K) : Triple K := (p.1, p.2.1, p.2.2.2)
def dropY (p : Vec K) : Triple K := (p.1, p.2.2.1, p.2.2.2)
def dropX (p : Vec K) : Triple K := (p.2.1, p.2.2.1, p.2.2.2)
def direction (p : Vec K) : K × K := (p.1, p.2.1)
def d2 (p q : K × K) : K := p.1*q.2-p.2*q.1
def d3 (p q r : Triple K) : K :=
  p.1*d2 q.2 r.2 - q.1*d2 p.2 r.2 + r.1*d2 p.2 q.2
def dot4 (n p : Vec K) : K :=
  n.1*p.1 + n.2.1*p.2.1 + n.2.2.1*p.2.2.1 + n.2.2.2*p.2.2.2
def normal (x y z : Vec K) : Vec K :=
  (-d3 (dropX x) (dropX y) (dropX z),
    d3 (dropY x) (dropY y) (dropY z),
   -d3 (dropB x) (dropB y) (dropB z),
    d3 (dropA x) (dropA y) (dropA z))
def d4 (x y z w : Vec K) : K := dot4 (normal x y z) w

def NoThree (x y z : Vec K) : Prop := normal x y z ≠ (0,0,0,0)

open Ellipse (Aniso)
def paraboloid (p : Point K) : Vec K :=
  (p.1,p.2,p.1*p.1+p.2*p.2,1)

private theorem ratio_unique (an : Aniso K) (x y u v : K)
    (hne₁ : x ≠ 0 ∨ y ≠ 0) (hne₂ : u ≠ 0 ∨ v ≠ 0)
    (hx : x*(u*u+v*v) = u*(x*x+y*y)) (hy : y*(u*u+v*v) = v*(x*x+y*y)) :
    x=u ∧ y=v := by
  let R := x*x+y*y
  let S := u*u+v*v
  have hr : R ≠ 0 := by intro h; have := an _ _ h; grind
  have hs : S ≠ 0 := by intro h; have := an _ _ h; grind
  have h : R*S*S = S*R*R := by
    calc
      _ = (x*S)*(x*S) + (y*S)*(y*S) := by unfold R; grind
      _ = (u*R)*(u*R) + (v*R)*(v*R) := by change x*S = u*R at hx; change y*S = v*R at hy; rw [hx,hy]
      _ = _ := by unfold S; grind
  have he : R = S := by grind
  change x*S = u*R at hx
  change y*S = v*R at hy
  grind

theorem paraboloid_noThree (an : Aniso K) {p q r : Point K}
    (hp : p ≠ q) (hq : q ≠ r) (hr : p ≠ r) :
    NoThree (paraboloid p) (paraboloid q) (paraboloid r) := by
  intro h
  simp only [normal,dropA,dropB,dropX,dropY,paraboloid,d3,d2,Prod.mk.injEq] at h
  have hx : p.1-q.1 ≠ 0 ∨ p.2-q.2 ≠ 0 := by grind
  have hy : r.1-q.1 ≠ 0 ∨ r.2-q.2 ≠ 0 := by grind
  obtain ⟨h1,h2⟩ := ratio_unique an _ _ _ _ hx hy (by grind) (by grind)
  grind
end Circles.Space

namespace Circles.Pointwise
open Circles.Ellipse

theorem normal_of_support (p : Fin 13 → ℝ × ℝ) (r : Fin 13 → Prop)
    (hs : @General.Support ℝ (coord aniso) 13 p r) :
    ∃ n : ℝ × ℝ × ℝ × ℝ, n ≠ (0,0,0,0) ∧
      ∀ u, n.1*(p u).1+n.2.1*(p u).2+
        n.2.2.1*((p u).1*(p u).1+(p u).2*(p u).2)+n.2.2.2*1 = 0 ↔ r u := by
  obtain ⟨_,⟨⟨⟨a,b⟩,c⟩,d⟩,hf,h⟩ := hs
  change (a,b) ≠ ((0:ℝ),0) ∨ c ≠ 0 at hf
  refine ⟨(-a,-b,c,d),by grind,?_⟩
  intro u
  have hu := h u
  change r u ↔ ((p u).1*(p u).1+(p u).2*(p u).2)*c + 1*d =
    (p u).1*a + (p u).2*b at hu
  change -a*(p u).1 + -b*(p u).2 +
    c*((p u).1*(p u).1+(p u).2*(p u).2) + d*1 = 0 ↔ r u
  grind
end Circles.Pointwise

open Circles Circles.Ellipse

theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H1_R1.H2
  intro I V D X Y Z W N C m p o r2 hp ho he P E
  have card {n : Nat} (r : Fin n → Prop) : Circles.count r = C r :=
    @Pointwise.count_filter n r (fun j => Classical.propDecidable (r j))
  have valid := Compact.converts p o r2 (fun _ _ e => hp e)
    (fun _ _ e h => ho (Prod.ext e h))
    (fun j => ⟨(he j).1,(Pointwise.count_filter _).trans (he j).2⟩)
  have lift (r : Fin 13 → Prop) : E r ↔ @General.Support ℝ (coord aniso) 13 p r := by
    constructor
    · intro h
      exact Pointwise.support_of_normal p r ((card r).trans h.1) h.2
    · intro h
      exact ⟨(card r).symm.trans h.1,Pointwise.normal_of_support p r h⟩
  have h := @General.from_circles ℝ (coord aniso) 13 m p (fun j => ⟨o j,r2 j⟩) valid
  let _ : Coord ℝ := coord aniso
  obtain ⟨k,s,hk,fam,full,_⟩ := h.saturate
  refine ⟨?_,k,s,hk,fun t => (lift _).mpr (fam.support t),fam.separate,?_⟩
  · intro i j k hne
    exact Space.paraboloid_noThree (aniso (K := ℝ))
      (fun e => hne.1 (hp e)) (fun e => hne.2.2 (hp e)) (fun e => hne.2.1 (hp e))
  · intro r hr
    exact full r ((lift r).mp hr)
