/- SPDX-License-Identifier: MIT
A bounded integer pseudo-Euclidean test. A success proves nonvanishing at
every nonzero root of the defining quintic, including complex roots.
-/
import compatRing

namespace Circles.P5
open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

def leading (p : Z) : Nat × Int :=
  if p.2.2.2.2 != 0 then (4,p.2.2.2.2)
  else if p.2.2.2.1 != 0 then (3,p.2.2.2.1)
  else if p.2.2.1 != 0 then (2,p.2.2.1)
  else if p.2.1 != 0 then (1,p.2.1)
  else (0,p.1)

def onlyOne (p : Z) : Bool :=
  (p.1 != 0 && p.2 == (0,0,0,0)) ||
  (p.2.1 != 0 && (p.1,p.2.2) == (0,0,0,0)) ||
  (p.2.2.1 != 0 && (p.1,p.2.1,p.2.2.2) == (0,0,0,0)) ||
  (p.2.2.2.1 != 0 && (p.1,p.2.1,p.2.2.1,p.2.2.2.2) == (0,0,0,0)) ||
  (p.2.2.2.2 != 0 && (p.1,p.2.1,p.2.2.1,p.2.2.2.1) == (0,0,0,0))

def shifts (c p : Z) : Nat → Z
  | 0 => p
  | n+1 => shift c (shifts c p n)

def reduce (c p q : Z) :=
  sub (scale (leading q).2 p)
      (scale (leading p).2 (shifts c q ((leading p).1 - (leading q).1)))

def pseudo (c p q : Z) : Nat → Bool
  | 0 => false
  | n+1 =>
    if onlyOne p || onlyOne q then true
    else if p == zero || q == zero then false
    else if (leading q).1 ≤ (leading p).1 then pseudo c (reduce c p q) q n
    else pseudo c p (reduce c q p) n

def nonzero (c p : Z) : Bool :=
  pseudo c p (shifts c p (5 - (leading p).1)) 10

variable {K : Type} [Field K] {c p q : Z} {t : K}

theorem shifted_zero (hc : Valid c t) (hp : eval t p = 0) (k : Nat) :
    eval t (shifts c p k) = 0 := by
  induction k with
  | zero => exact hp
  | succ k ih => rw [shifts,eval_shift hc,ih]; grind

theorem reduced_zero (hc : Valid c t) (hp : eval t p = 0) (hq : eval t q = 0) :
    eval t (reduce c p q) = 0 := by
  rw [reduce,eval_sub,eval_scale,eval_scale,hp,shifted_zero hc hq]
  grind

variable [IsCharP K 0]

theorem one_not_zero (ht : t ≠ 0) (h : onlyOne p = true) : eval t p ≠ 0 := by
  obtain ⟨a,b,c,d,e⟩ := p
  simp [onlyOne] at h
  have nz (x : Int) (hx : x ≠ 0) : (Int.cast x : K) ≠ 0 := by
    simpa [IsCharP.intCast_eq_zero_iff 0] using hx
  rcases h with ((((h|h)|h)|h)|h) <;>
    obtain ⟨hn,rfl,rfl,rfl,rfl⟩ := h <;> have := nz _ hn <;>
      simp only [eval,Ring.intCast_zero] <;> grind

theorem pseudo_sound {n : Nat} (hc : Valid c t) (ht : t ≠ 0)
    (hp : eval t p = 0) (hq : eval t q = 0) : pseudo c p q n = false := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    have hn : onlyOne p = false := by
      apply Bool.eq_false_iff.mpr
      exact fun e => one_not_zero ht e hp
    have hm : onlyOne q = false := by
      apply Bool.eq_false_iff.mpr
      exact fun e => one_not_zero ht e hq
    rw [pseudo,hn,hm]
    simp only [Bool.or_self, Bool.false_eq_true,↓reduceIte]
    split
    · rfl
    split
    · exact ih (reduced_zero hc hp hq) hq
    · exact ih hp (reduced_zero hc hq hp)

theorem nonzero_sound (hc : Valid c t) (ht : t ≠ 0)
    (h : nonzero c p = true) : eval t p ≠ 0 := by
  intro hp
  have he := pseudo_sound (n:=10) hc ht hp (shifted_zero hc hp (5 - (leading p).1))
  unfold nonzero at h
  rw [he] at h
  contradiction

#print axioms nonzero_sound
end Circles.P5

