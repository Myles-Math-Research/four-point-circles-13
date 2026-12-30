/- SPDX-License-Identifier: MIT -/
import CirclesProof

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

namespace Circles.Profiles

open Lean.Grind Ellipse Space

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0]

theorem spatial {P : Fin 13 → Vec K} (hl : noLines P) (hm : planes P = 55) :
    Necessary (valence P) := by
  have top := valence_le hl
  apply arithmetic _ ((counting P).trans (by rw [hm])) top
  apply count_at_most_one
  intro i j hi hj
  have ti := top i
  have tj := top j
  apply Classical.byContradiction
  intro ne
  have impossible := Proof.pair53 K P i j hl ne
    (by unfold High; omega) (by unfold High; omega)
  omega

/-- A family of 55 proper circles already exhausts the exact plane supports.
    Otherwise we could add one and saturate, contradicting the spatial bound. -/
theorem planar {p : Fin 13 → Point K} {c : Fin 55 → Circle K}
    (h : @Valid K (coord aniso) 13 55 p c) :
    Necessary (@degree K (coord aniso) 13 55 p c) := by
  letI : Coord K := coord aniso
  let R := fun i j => On (p i) (c j)
  have fam : General.Family p R := General.from_circles h
  have hl := paraboloid_noLines aniso h.1
  have full : General.Full p R := by
    apply Classical.byContradiction
    intro missing
    obtain ⟨s,hs,_⟩ := fam.extend missing
    obtain ⟨k,t,hk,ht,hf,_⟩ := hs.saturate
    have eq := (full_score (an := aniso) ht hf).1
    have upper := spatial_bound (Proof.pair53 K) (by decide) hl
    omega
  obtain ⟨hm,hd⟩ := full_score (an := aniso) fam full
  change Necessary (General.val R)
  rw [funext hd]
  exact spatial hl hm.symm

#print axioms spatial
#print axioms planar
end Circles.Profiles
