/- SPDX-License-Identifier: MIT
One-sided modular test for polynomial determinants at an integral parameter. -/
import sourcesIntegral
import sourcesFixed
import exactFFPoly
namespace Circles.Space.Coarse
open Lean.Grind Retained Classify.Twelve TwoCenters Buckets
attribute [local instance] Lean.Grind.Ring.intCast

variable {K : Type} [Field K] {t : K}

def divBy (t : K) (p : Int) (x : K) : Prop :=
  ∃ u, stable t u ∧ x = (p:K)*u

namespace divBy
variable {p : Int} {x y : K}

theorem scale (h : divBy t p x) (hy : stable t y) : divBy t p (x*y) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u*y,hu.mul hy,by grind⟩

theorem sub (hx : divBy t p x) (hy : divBy t p y) : divBy t p (x-y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨u-v,hu.sub hv,by grind⟩

theorem abs {z : Int} (hx : divBy t p (z:K)) :
    divBy t p ((z.natAbs:Int):K) := by
  rcases Int.natAbs_eq z with h|h
  · rwa [←h]
  · have e : (z.natAbs:Int) = -z := by omega
    rw [e,show ((-z:Int):K) = (z:K)*((-1:Int):K) by grind]
    exact hx.scale (stable.const _ _)

theorem gcd (a b : Nat)
    (ha : divBy t p ((a:Int):K)) (hb : divBy t p ((b:Int):K)) :
    divBy t p (((Nat.gcd a b):Int):K) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases e : a = 0
    · simpa [e] using hb
    · rw [Nat.gcd_rec]
      apply ih _ (Nat.mod_lt b (Nat.pos_of_ne_zero e)) _ _ ha
      have he : ((b % a : Nat):Int) = (b:Int) - (a:Int)*(↑(b/a):Int) := by
        have h := congrArg (fun x : Nat => (x:Int)) (Nat.mod_add_div b a)
        change ((b % a : Nat):Int) + (a:Int)*((b/a:Nat):Int) = (b:Int) at h
        omega
      rw [he,show (((b:Int) - (a:Int)*(↑(b/a):Int):Int):K) =
        ((b:Int):K)-((a:Int):K)*(((b/a:Nat):Int):K) by grind]
      exact hb.sub (ha.scale (stable.const _ _))

theorem reject [IsCharP K 0] (hp : 1 < p) {z : Int}
    (h : divBy t p (z:K)) : Nat.gcd p.natAbs z.natAbs ≠ 1 := by
  intro he
  have h₁ : divBy t p (p:K) := ⟨((1:Int):K),stable.const t 1,by grind⟩
  have h₂ := gcd _ _ h₁.abs h.abs
  rw [he] at h₂
  obtain ⟨u,hu,eu⟩ := h₂
  exact stable.no_inverse hp hu (by grind)

end divBy

def gap (t : K) (a : Int) (x : K) (b : Int) : Prop :=
  stable t x ∧ ∃ z, stable t z ∧ (b:K) = x + ((a:K)-t)*z

namespace gap
variable {a b c : Int} {x y : K}

theorem const (t : K) (a b : Int) : gap t a (b:K) b :=
  ⟨stable.const t b,((0:Int):K),stable.const t 0,by grind⟩

theorem gen (ht : stable t t) (a : Int) : gap t a t a :=
  ⟨ht,((1:Int):K),stable.const t 1,by grind⟩

theorem add (hx : gap t a x b) (hy : gap t a y c) : gap t a (x+y) (b+c) := by
  obtain ⟨hx,u,hu,ex⟩ := hx
  obtain ⟨hy,v,hv,ey⟩ := hy
  exact ⟨hx.add hy,u+v,hu.add hv,by grind⟩

theorem mul (hx : gap t a x b) (hy : gap t a y c) : gap t a (x*y) (b*c) := by
  obtain ⟨hx,u,hu,ex⟩ := hx
  obtain ⟨hy,v,hv,ey⟩ := hy
  exact ⟨hx.mul hy,u*(c:K)+x*v,(hu.mul (stable.const t _)).add (hx.mul hv),by grind⟩

theorem sub (hx : gap t a x b) (hy : gap t a y c) : gap t a (x-y) (b-c) := by
  obtain ⟨hx,u,hu,ex⟩ := hx
  obtain ⟨hy,v,hv,ey⟩ := hy
  exact ⟨hx.sub hy,u-v,hu.sub hv,by grind⟩

end gap

def integer (a : Int) : List Int → Int
  | [] => 0
  | b::p => b + a * integer a p

theorem gap_ev (a : Int) (ht : stable t t) (p : List Int) :
    gap t a (ev p t) (integer a p) := by
  induction p with
  | nil => simpa only [ev,integer,Ring.intCast_zero] using gap.const t a 0
  | cons b p ih => exact (gap.const t a b).add ((gap.gen ht a).mul ih)

theorem stable_ev (ht : stable t t) (p : List Int) : stable t (ev p t) :=
  (gap_ev 0 ht p).1

def factors : List Int → List Int
  | [] => [1]
  | a::xs => FreeFree.mul [-a,1] (factors xs)

def prod (z : Int → Int) : List Int → Int
  | [] => 1
  | a::xs => z a * prod z xs

theorem product_zero {z : Int → Int} (hg : ∀ a, gap t a 0 (z a)) (xs : List Int) :
    ∃ v, stable t v ∧ ((prod z xs):K) = ev (factors xs) t * v := by
  induction xs with
  | nil => exact ⟨((1:Int):K),stable.const t 1,by simp only [prod,factors,ev];grind⟩
  | cons a xs ih =>
    obtain ⟨u,hu,eu⟩ := (hg a).2
    obtain ⟨v,hv,evv⟩ := ih
    refine ⟨((-1:Int):K)*(u*v),(stable.const t (-1)).mul (hu.mul hv),?_⟩
    rw [prod,factors,FreeFree.eval_mul]
    simp only [ev]
    grind

def splitOK (g : List Int) (p : Int) (xs : List Int) : Bool :=
  let d := FreeFree.sub (factors xs) g
  FreeFree.same d (FreeFree.scale p (d.map (· / p)))

theorem split_sound {p : Int} {g xs : List Int} (ht : stable t t)
    (hg : ev g t = 0) (h : splitOK g p xs = true) :
    divBy t p (ev (factors xs) t) := by
  let w := (FreeFree.sub (factors xs) g).map (· / p)
  have e := FreeFree.eval_same (p:=FreeFree.sub (factors xs) g)
    (q:=FreeFree.scale p w) h t
  rw [FreeFree.eval_scale,FreeFree.eval_sub,hg] at e
  exact ⟨_,stable_ev ht w,by grind⟩

theorem criterion [IsCharP K 0] {p : Int} {g xs : List Int} (ht : stable t t)
    (hp : 1 < p) (hg : ev g t = 0) (h : splitOK g p xs = true)
    {z : Int → Int} (hz : ∀ a, gap t a 0 (z a)) :
    Nat.gcd p.natAbs (prod z xs).natAbs ≠ 1 := by
  obtain ⟨v,hv,e⟩ := product_zero hz xs
  apply divBy.reject (t:=t) hp
  rw [e]
  exact (split_sound ht hg h).scale hv

#print axioms criterion
end Circles.Space.Coarse
