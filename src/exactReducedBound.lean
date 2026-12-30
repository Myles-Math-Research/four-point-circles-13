/- SPDX-License-Identifier: MIT
  Faithfulness of the large-integer remainder test.
  All coefficient bounds and the integer divisibility are checked exactly. -/
import exactReducedFits
namespace Circles.TwoCenters.Kernel
open Lean.Grind FreeFree
set_option exponentiation.threshold 2400

private theorem positive : 0 < base := by decide +kernel

private theorem left {a : Nat} (ha : 0 < a) (m : Nat) : m ≤ a*m := by
  have := Nat.mul_le_mul_right m ha
  simpa only [Nat.one_mul] using this

private theorem right {a : Nat} (ha : 0 < a) (m : Nat) : m ≤ m*a := by
  rw [Nat.mul_comm]
  exact left ha _

theorem exact_zero {p : Z} (h : val p = 0) (hb : mass p < base) :
    p.all (· == 0) = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [val] at h
    rw [mass] at hb
    have hz : val p = 0 := by
      apply Classical.byContradiction
      intro hn
      have h1 : 0 < (val p).natAbs := by omega
      have eq : (base:Int)*val p = -a := by omega
      have h2 := congrArg Int.natAbs eq
      rw [Int.natAbs_mul,Int.natAbs_neg] at h2
      have he : base * (val p).natAbs = a.natAbs := h2
      have h3 := right h1 base
      omega
    rw [hz] at h
    have ha : a = 0 := by simpa using h
    rw [List.all_cons,ha,ih hz (by omega)]
    rfl

theorem val_le (p : Z) (n : Nat) (h : p.length ≤ n+1) :
    (val p).natAbs ≤ mass p * base^n := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp [mass,val]
    | cons a p =>
      have e : p = [] := by simpa using h
      subst p
      simp [mass,val]
  | succ n ih =>
    cases p with
    | nil => simp [mass,val]
    | cons a p =>
      rw [List.length_cons] at h
      have hp := ih p (by omega)
      rw [val,mass,Nat.add_mul]
      apply Nat.le_trans (show (a+(base:Int)*val p).natAbs ≤
        a.natAbs+((base:Int)*val p).natAbs by omega)
      refine Nat.add_le_add (right (Nat.pow_pos positive) _) ?_
      rw [Int.natAbs_mul,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ base]
      exact Nat.mul_le_mul_left base hp

theorem tiny {d z : Int} (h : d ∣ z) (hv : z.natAbs < d.natAbs) : z = 0 := by
  obtain ⟨k,rfl⟩ := h
  rw [Int.natAbs_mul] at hv
  by_cases hk : k=0
  · rw [hk,Int.mul_zero]
  · have hp : 0 < k.natAbs := by omega
    exact (Nat.not_le.mpr hv (right hp _)).elim

/-- Eliminating the constant term a with divisor b::bs yields the
    transformed tail. The displayed divisibility uses only multiplication. -/
theorem eliminate {b c a : Int} {bs p : Z}
    (h : val (b::bs) ∣ c * val (a::p)) :
    val (b::bs) ∣ c * val (sub (scale b p) (scale a bs)) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨c * val p - k * val bs,?_⟩
  rw [val_sub,val_scale,val_scale]
  rw [val,val] at hk
  rw [val]
  grind

theorem stepBound {b c : Int} {bs p : Z} {n M : Nat}
    (hb : b ≠ 0) (hc : c ≠ 0)
    (hz : val (b::bs) ∣ c * val p)
    (hl : p.length ≤ n + bs.length)
    (hm : c.natAbs * mass p * (mass (b::bs) * b.natAbs)^n ≤ M)
    (hmB : M < base)
    (hD : M * base^(bs.length-1) < (val (b::bs)).natAbs) :
    Witness.step b bs n p = true := by
  induction n generalizing c p with
  | zero =>
    rw [Nat.zero_add] at hl
    rw [Nat.pow_zero,Nat.mul_one] at hm
    have hp : (c * val p).natAbs < (val (b::bs)).natAbs := by
      rw [Int.natAbs_mul]
      apply Nat.lt_of_le_of_lt _ hD
      have e := Nat.mul_le_mul_left c.natAbs (val_le p (bs.length-1) (by omega))
      rw [← Nat.mul_assoc] at e
      exact Nat.le_trans e (Nat.mul_le_mul_right _ hm)
    have ht := tiny hz hp
    have hn : 0 < c.natAbs := by omega
    exact exact_zero (p:=p) ((Int.mul_eq_zero.mp ht).resolve_left hc)
      (Nat.lt_of_le_of_lt (Nat.le_trans (left hn _) hm) hmB)
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons a p =>
      rw [List.length_cons] at hl
      have hn : 0 < b.natAbs := by omega
      have hg : 0 < mass (b::bs) := by rw [mass]; omega
      have hd := eliminate hz
      rw [Nat.pow_succ,Nat.mul_comm _ (mass (b::bs) * b.natAbs),← Nat.mul_assoc] at hm
      rw [Witness.step]
      split
      · rename_i he
        have ha : a = 0 := beq_iff_eq.mp he
        subst a
        rw [val_sub,val_scale,val_scale,Int.zero_mul,Int.sub_zero,← Int.mul_assoc] at hd
        apply ih (c:=c*b) (Int.mul_ne_zero hc hb) hd (by omega)
        apply Nat.le_trans _ hm
        apply Nat.mul_le_mul_right
        rw [Int.natAbs_mul]
        change c.natAbs * b.natAbs * mass p ≤ c.natAbs * (0 + mass p) * (mass (b::bs)*b.natAbs)
        rw [Nat.zero_add,Nat.mul_right_comm]
        exact Nat.mul_le_mul_left _ (left hg _)
      · have hr := length_sub (scale b p) (scale a bs)
        rw [length_scale,length_scale] at hr
        apply ih hc hd (by omega)
        apply Nat.le_trans _ hm
        apply Nat.mul_le_mul_right
        rw [Nat.mul_assoc c.natAbs (mass (a::p))]
        apply Nat.mul_le_mul_left
        have h1 := mass_sub (scale b p) (scale a bs)
        rw [mass_scale,mass_scale] at h1
        apply Nat.le_trans h1
        rw [← Nat.mul_assoc]
        apply Nat.le_trans _ (right hn _)
        rw [mass,mass]
        have hu : b.natAbs * mass p ≤ mass p * (b.natAbs + mass bs) := by
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
        have hv : a.natAbs * mass bs ≤ a.natAbs * (b.natAbs+mass bs) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [Nat.add_mul, Nat.add_comm (a.natAbs * _)]
        exact Nat.add_le_add hu hv

theorem acceptsCode_sound {g p : Z} {x : P} (hx : Fits x p) (h : acceptsCode g x = true) :
    Witness.zero g p = true := by
  cases g with
  | nil =>
    simp only [acceptsCode,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at h
    exact exact_zero (hx.1.trans h.1) (Nat.lt_of_le_of_lt hx.2.1 h.2)
  | cons b bs =>
    simp only [acceptsCode,Bool.and_eq_true_iff,bne_iff_ne,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨⟨hb,hm⟩,hd⟩,he⟩ := h
    rw [Witness.zero,Bool.and_eq_true_iff,bne_iff_ne]
    refine ⟨hb,stepBound (c:=1) hb (by decide) ?_ (by omega) ?_ hm hd⟩
    · rw [Int.one_mul,hx.1]
      exact Int.dvd_of_emod_eq_zero he
    · have hp : 0 < b.natAbs := by omega
      have hk : 0 < mass (b::bs) * b.natAbs := Nat.mul_pos (by rw [mass]; omega) hp
      change 1 * _ * _ ≤ _
      rw [Nat.one_mul,Nat.mul_comm]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hk hx.2.2) hx.2.1

#print axioms acceptsCode_sound
end Circles.TwoCenters.Kernel
