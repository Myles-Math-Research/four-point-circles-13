/- SPDX-License-Identifier: MIT
Optional compression of the mixed direction tests by symmetric functions.
This module is separate from the coverage theorem in globalFD.lean.
-/
import CirclesRatios
namespace Circles.Symmetric
open Lean.Grind Ratios
attribute [local instance] Lean.Grind.Ring.intCast
variable {K I J : Type} [Field K]

/-- Coefficient of X^j in the product of y + x X over the pairs (x,y). -/
def coeff : List (K × K) → Nat → K
  | [], j => if j=0 then 1 else 0
  | p::l, 0 => p.2 * coeff l 0
  | p::l, j+1 => p.2 * coeff l (j+1) + p.1 * coeff l j

theorem invariant {l r : List (K × K)} (p : l.Perm r) : coeff l = coeff r := by
  induction p with
  | nil => rfl
  | cons a _ ih => funext j; cases j <;> simp only [coeff,ih]
  | swap a b l =>
    funext j
    match j with
    | 0 | 1 | j+2 => simp only [coeff] <;> grind
  | trans _ _ ih ih' => exact ih.trans ih'

def proportional (p q : K × K) := ∃ k : K, k ≠ 0 ∧ p.1 = k*q.1 ∧ p.2 = k*q.2

theorem common_scale (L R : I → K × K) (l : List I)
    (h : ∀ i, proportional (L i) (R i)) :
    ∃ t : K, t ≠ 0 ∧ ∀ j, coeff (l.map L) j = t * coeff (l.map R) j := by
  induction l with
  | nil => exact ⟨1,by grind,fun _ => by grind⟩
  | cons i l ih =>
    obtain ⟨s,hs,hx,hy⟩ := h i
    obtain ⟨t,ht,he⟩ := ih
    refine ⟨s*t,by grind,?_⟩
    intro j
    cases j <;> simp only [List.map,coeff,hx,hy,he] <;> grind

/-- Lower-degree terms are homogenized with index zero. -/
abbrev Term := Int × Nat × Nat × Nat

def form (e : Nat → K) : List Term → K
  | [] => 0
  | (z,a,b,c)::w => Int.cast z * e a * e b * e c + form e w

theorem homogeneous {u v : Nat → K} {k : K} (h : ∀ j, u j = k*v j) (w : List Term) :
    form u w = k^3 * form v w := by
  induction w with
  | nil => simp only [form]; grind
  | cons a w ih =>
    obtain ⟨z,i,j,l⟩ := a
    simp only [form,h,ih]
    grind

def coords (M : I → I → K) (a b c i : I) :=
  (xCoord M a b c i,yCoord M a b c i)

def test (M : I → I → K) (a b c : I) (l : List I) (w : List Term) : K :=
  form (coeff (l.map (coords M a b c))) w

theorem transfer (L : I → I → K) (R : J → J → K) (f : I → J)
    (hp : Projective L (fun i j => R (f i) (f j))) {a b c : I}
    {l : List I} {r : List J} (p : (l.map f).Perm r) (w : List Term)
    (h : test L a b c l w = 0) :
    test R (f a) (f b) (f c) r w = 0 := by
  let F := coords R (f a) (f b) (f c)
  obtain ⟨k,hk,hc⟩ := common_scale (coords L a b c) (F ∘ f) l (fun i => hp.sameXY a b c i)
  have he := invariant (p.map F)
  rw [List.map_map] at he
  rw [he] at hc
  unfold test at h
  rw [homogeneous hc w] at h
  change form (coeff (r.map F)) w = 0
  grind

#print axioms transfer
end Circles.Symmetric

