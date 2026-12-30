/- SPDX-License-Identifier: MIT
   Certifying a polynomial identity by evaluation above its coefficient bound. -/
import searchFreeBuckets

namespace Circles.Space.Buckets.Pack
open Lean.Grind Classify.Twelve Retained TwoCenters FreeFree
attribute [local instance] Lean.Grind.Ring.intCast

def base : Nat := 18446744073709551616

def mass : Z → Nat
  | [] => 0
  | a::p => a.natAbs + mass p

def val : Z → Int
  | [] => 0
  | a::p => a + (base : Int)*val p

theorem val_add (p q : Z) : val (add p q) = val p + val q := by
  induction p generalizing q with
  | nil => simp [add,val]
  | cons a p ih =>
    cases q with
    | nil => simp [add,val]
    | cons b q => rw [add,val,val,val,ih]; grind

theorem mass_add (p q : Z) : mass (add p q) ≤ mass p + mass q := by
  induction p generalizing q with
  | nil => simp [add,mass]
  | cons a p ih =>
    cases q with
    | nil => simp [add,mass]
    | cons b q =>
      rw [add,mass,mass,mass]
      have := ih q
      omega

theorem val_scale (a : Int) (p : Z) : val (scale a p) = a*val p := by
  induction p with
  | nil => simp [scale,val]
  | cons b p ih =>
    change val ((a*b)::scale a p) = _
    rw [val,ih,val]
    grind

theorem mass_scale (a : Int) (p : Z) : mass (scale a p) = a.natAbs*mass p := by
  induction p with
  | nil => simp [scale,mass]
  | cons b p ih =>
    change mass ((a*b)::scale a p) = _
    rw [mass,ih,mass,Int.natAbs_mul,Nat.mul_add]

theorem val_sub (p q : Z) : val (sub p q) = val p - val q := by
  rw [sub,val_add,val_scale]
  grind

theorem mass_sub (p q : Z) : mass (sub p q) ≤ mass p + mass q := by
  have h := mass_add p (scale (-1) q)
  simpa [sub,mass_scale] using h

theorem val_mul (p q : Z) : val (mul p q) = val p * val q := by
  induction p with
  | nil => simp [mul,val]
  | cons a p ih => rw [mul,val_add,val_scale,val,val,ih]; grind

theorem mass_mul (p q : Z) : mass (mul p q) ≤ mass p * mass q := by
  induction p with
  | nil => simp [mul,mass]
  | cons a p ih =>
    rw [mul,mass,Nat.add_mul]
    apply Nat.le_trans (mass_add _ _)
    rw [mass_scale,mass]
    omega

variable {K : Type} [Field K] {p q : Z}

theorem exact_zero (h : val p = 0) (hb : mass p < base) (t : K) : ev p t = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [val] at h
    rw [mass] at hb
    have h0 : val p = 0 := by unfold base at *; omega
    have h1 : a = 0 := by rw [h0] at h; simpa using h
    rw [ev,h1,ih h0 (by omega)]
    grind

abbrev Point := Int × Nat

def pack (p : Z) : Point := (val p,mass p)

def plus (a b : Point) : Point := (a.1+b.1,a.2+b.2)
def minus (a b : Point) : Point := (a.1-b.1,a.2+b.2)
def times (a b : Point) : Point := (a.1*b.1,a.2*b.2)
def Fits (x : Point) (p : Z) := val p = x.1 ∧ mass p ≤ x.2

variable {x y : Point}

theorem packed (p : Z) : Fits (pack p) p := ⟨rfl,Nat.le_refl _⟩

theorem Fits.plus (ha : Fits x p) (hb : Fits y q) : Fits (Pack.plus x y) (add p q) :=
  ⟨by rw [val_add,ha.1,hb.1];rfl, Nat.le_trans (mass_add p q) (Nat.add_le_add ha.2 hb.2)⟩
theorem Fits.minus (ha : Fits x p) (hb : Fits y q) : Fits (Pack.minus x y) (sub p q) :=
  ⟨by rw [val_sub,ha.1,hb.1];rfl, Nat.le_trans (mass_sub p q) (Nat.add_le_add ha.2 hb.2)⟩
theorem Fits.times (ha : Fits x p) (hb : Fits y q) : Fits (Pack.times x y) (mul p q) :=
  ⟨by rw [val_mul,ha.1,hb.1];rfl, Nat.le_trans (mass_mul p q) (Nat.mul_le_mul ha.2 hb.2)⟩

def matchAt (x y : Point) : Bool := x.1 == y.1 && decide (x.2 + y.2 < base)

theorem equal (hx : Fits x p) (hy : Fits y q) (h : matchAt x y = true) (t : K) :
    ev p t = ev q t := by
  simp only [matchAt,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at h
  have hz := exact_zero (p:=sub p q)
    (by rw [val_sub,hx.1,hy.1,h.1]; grind)
    (Nat.lt_of_le_of_lt (hx.minus hy).2 h.2) t
  rw [eval_sub] at hz
  grind

def det (Q : Idx → Vec Z) (q : Block Idx) : Point :=
  detAt plus minus times (fun u => Reduced.vect pack (Q u)) q

theorem detFits (Q : Idx → Vec Z) (q : Block Idx) :
    Fits (det Q q) (detAt add sub mul Q q) := by
  unfold det detAt bracket minor Reduced.vect
  dsimp only
  repeat' first | apply Fits.plus | apply Fits.minus | apply Fits.times | exact packed _

#print axioms equal
#print axioms detFits
end Circles.Space.Buckets.Pack

