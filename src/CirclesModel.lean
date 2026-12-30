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
  one_ne_zero : (1 : K) ≠ 0
  add_zero (a : K) : a + 0 = a
  add_comm (a b : K) : a + b = b + a
  add_assoc (a b c : K) : (a + b) + c = a + (b + c)
  sub_add_cancel (a b : K) : (a - b) + b = a
  mul_comm (a b : K) : a * b = b * a
  mul_assoc (a b c : K) : (a * b) * c = a * (b * c)
  mul_one (a : K) : a * 1 = a
  mul_add (a b c : K) : a * (b + c) = a * b + a * c
  mul_inv {a : K} : a ≠ 0 → a * inv a = 1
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
