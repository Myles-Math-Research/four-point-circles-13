/- SPDX-License-Identifier: MIT
  The value and mass identities are adapted from searchPacked.lean.
  The additional length bound controls the number of division steps. -/
import exactReducedDefs
namespace Circles.TwoCenters.Kernel
open Lean.Grind FreeFree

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


theorem length_add (p q : Z) : (add p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q =>
      have := ih q
      simp only [add,List.length_cons]
      omega

theorem length_scale (a : Int) (p : Z) : (scale a p).length = p.length := by
  simp [scale]

theorem length_sub (p q : Z) : (sub p q).length ≤ max p.length q.length := by
  have := length_add p (scale (-1) q)
  simpa only [sub,length_scale] using this

theorem length_mul (p q : Z) : (mul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    rw [mul]
    apply Nat.le_trans (length_add _ _)
    rw [length_scale,List.length_cons,List.length_cons]
    omega

def Fits (x : P) (p : Z) : Prop :=
  val p = x.1 ∧ mass p ≤ x.2.1 ∧ p.length ≤ x.2.2

variable {x y : P} {p q : Z}
theorem packed (p : Z) : Fits (pack p) p := ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩

theorem Fits.plus (a : Fits x p) (b : Fits y q) : Fits (Kernel.plus x y) (add p q) :=
  ⟨by rw [val_add,a.1,b.1]; rfl,
   Nat.le_trans (mass_add p q) (Nat.add_le_add a.2.1 b.2.1),
   Nat.le_trans (length_add p q) (by change _ ≤ max x.2.2 y.2.2; have h := a.2.2; have k := b.2.2; omega)⟩

theorem Fits.minus (a : Fits x p) (b : Fits y q) : Fits (Kernel.minus x y) (sub p q) :=
  ⟨by rw [val_sub,a.1,b.1]; rfl,
   Nat.le_trans (mass_sub p q) (Nat.add_le_add a.2.1 b.2.1),
   Nat.le_trans (length_sub p q) (by change _ ≤ max x.2.2 y.2.2; have h := a.2.2; have k := b.2.2; omega)⟩

theorem Fits.times (a : Fits x p) (b : Fits y q) : Fits (Kernel.times x y) (mul p q) :=
  ⟨by rw [val_mul,a.1,b.1]; rfl,
   Nat.le_trans (mass_mul p q) (Nat.mul_le_mul a.2.1 b.2.1),
   Nat.le_trans (length_mul p q) (Nat.add_le_add a.2.2 b.2.2)⟩

theorem Fits.factor (a : Fits x p) (z : Int) : Fits (Kernel.factor z x) (scale z p) :=
  ⟨by rw [val_scale,a.1];rfl,
   by rw [mass_scale]; exact Nat.mul_le_mul_left _ a.2.1,
   by rw [length_scale]; exact a.2.2⟩

theorem Fits.power (a : Fits x p) (n : Nat) : Fits (Kernel.power x n) (pow p n) := by
  induction n with
  | zero => exact packed [1]
  | succ n ih => exact ih.times a

theorem Fits.homogeneous (a : Fits x p) (b : Fits y q) (f : Z) :
    Fits (Kernel.homogeneous x y f) (hom p q f) := by
  induction f with
  | nil => exact packed []
  | cons d f ih => exact ((b.power f.length).factor d).plus (a.times ih)

#print axioms Fits.homogeneous
end Circles.TwoCenters.Kernel
