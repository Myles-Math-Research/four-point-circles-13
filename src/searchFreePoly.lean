/- SPDX-License-Identifier: MIT
   Univariate operations for the free tail.  A guessed exact quotient is
   accepted only after multiplying back, and common zeros persist through
   every bounded elimination step. -/
import exactFFPoly

namespace Circles.Space.Buckets.Free
open Lean.Grind Retained FreeFree
attribute [local instance] Lean.Grind.Ring.intCast

def norm (p : Z) : Z :=
  let q := (p.reverse.dropWhile (· == 0)).reverse
  if same p q then q else p

def quoAux (a : Int) (ds : Z) : Nat → Z → Z
  | 0, _ => []
  | _+1, [] => []
  | k+1, b::p =>
    let c := b/a
    c :: quoAux a ds k (sub p (scale c ds))

def quot (p d : Z) : Z :=
  if d == [0,1] then p.tail else
    match d with
    | [] => []
    | a::ds => quoAux a ds (p.length+1-d.length) p

def factors : List Z :=
  [[0,1],[1,1],[1,2],[1,1,1],[1,2,2],[2,1],[2,2,1],[-1,1]]

def known (bad : Z) := factors.filter (fun d => same bad (mul d (quot bad d)))

def peel (d : Z) : Nat → Z → Z
  | 0, p => p
  | k+1, p =>
    if p.length < d.length then p else
    let q := quot p d
    if same p (mul d q) then peel d k q else p

def clean : List Z → Z → Z
  | [],p => p
  | d::ds,p => clean ds (peel d p.length p)

def constNz : Z → Bool
  | [a] => a != 0
  | _ => false

def shift (n : Nat) (p : Z) := List.replicate n 0 ++ p

def reduce (p q : Z) : Z :=
  norm (sub (scale (q.getLast?.getD 0) p)
    (scale (p.getLast?.getD 0) (shift (p.length-q.length) q)))

def cop : Nat → Z → Z → Bool
  | 0, _, _ => false
  | n+1,p,q =>
    if constNz p || constNz q then true
    else if p.isEmpty || q.isEmpty then false
    else if q.length ≤ p.length then cop n (reduce p q) q
    else cop n p (reduce q p)

variable {K : Type} [Field K] {p q d bad : Z} {t : K}

theorem norm_zero (hp : ev p t = 0) : ev (norm p) t = 0 := by
  unfold norm
  dsimp only
  split
  · rename_i h
    exact (eval_same h t).symm.trans hp
  · exact hp

theorem peel_zero (hd : ev d t ≠ 0) (hp : ev p t = 0) (n : Nat) :
    ev (peel d n p) t = 0 := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    rw [peel]
    split
    · exact hp
    dsimp only
    split
    · rename_i h
      rw [eval_same h t,eval_mul] at hp
      apply ih
      grind
    · exact hp

theorem clean_zero {ds : List Z} (hd : ∀ d ∈ ds, ev d t ≠ 0) (hp : ev p t = 0) :
    ev (clean ds p) t = 0 := by
  induction ds generalizing p with
  | nil => exact hp
  | cons d ds ih =>
    rw [clean]
    exact ih (fun x h => hd x (List.mem_cons_of_mem d h))
      (peel_zero (hd d List.mem_cons_self) hp _)

theorem known_sound (hb : ev bad t ≠ 0) : ∀ d ∈ known bad, ev d t ≠ 0 := by
  intro d hd
  have h := (List.mem_filter.mp hd).2
  rw [eval_same h t,eval_mul] at hb
  grind

theorem residual_zero (hb : ev bad t ≠ 0) (hp : ev p t = 0) :
    ev (clean (known bad) (norm p)) t = 0 :=
  clean_zero (known_sound hb) (norm_zero hp)

theorem shift_zero (hp : ev p t = 0) (n : Nat) : ev (shift n p) t = 0 := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    change ev (0 :: shift n p) t = 0
    rw [ev,ih]
    grind

theorem reduce_zero (hp : ev p t = 0) (hq : ev q t = 0) :
    ev (reduce p q) t = 0 := by
  apply norm_zero
  rw [eval_sub,eval_scale,eval_scale,hp,shift_zero hq]
  grind

variable [IsCharP K 0]

theorem const_false (hp : ev p t = 0) : constNz p = false := by
  cases p with
  | nil => rfl
  | cons a p =>
    cases p with
    | cons b p => rfl
    | nil =>
      have hn : (Int.cast a : K) = 0 := by
        rw [ev,ev] at hp
        grind
      simp [IsCharP.intCast_eq_zero_iff 0] at hn
      simp [constNz,hn]

theorem cop_sound {n : Nat} (hp : ev p t = 0) (hq : ev q t = 0) :
    cop n p q = false := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    rw [cop,const_false hp,const_false hq]
    simp only [Bool.or_self,Bool.false_eq_true,↓reduceIte]
    split
    · rfl
    split
    · exact ih (reduce_zero hp hq) hq
    · exact ih hp (reduce_zero hq hp)

#print axioms residual_zero
#print axioms cop_sound
end Circles.Space.Buckets.Free

