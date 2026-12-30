/- SPDX-License-Identifier: MIT
An elementary integrality lemma for a possible modular accelerator.
It uses lattice elimination, without a polynomial factorization library. -/
import compatRing
namespace Circles.Space.Coarse
open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

variable {K : Type} [Field K]

def Span : List K → K → Prop
  | [], x => x = 0
  | u::L, x => ∃ (a : Int) (y : K), Span L y ∧ x = (a:K) * u + y

namespace Span
variable {L M : List K} {x y z : K}

theorem nil (L : List K) : Span L 0 := by
  induction L with
  | nil => exact rfl
  | cons u L ih => exact ⟨0,0,ih,by grind⟩

theorem mem (h : x ∈ L) : Span L x := by
  induction L with
  | nil => cases h
  | cons u L ih =>
    rcases List.mem_cons.mp h with rfl|hx
    · exact ⟨1,0,nil L,by grind⟩
    · exact ⟨0,x,ih hx,by grind⟩

theorem add (hx : Span L x) (hy : Span L y) : Span L (x+y) := by
  induction L generalizing x y with
  | nil =>
    rw [Span] at hx hy ⊢
    grind
  | cons u L ih =>
    obtain ⟨a,v,hv,rfl⟩ := hx
    obtain ⟨b,w,hw,rfl⟩ := hy
    exact ⟨a+b,v+w,ih hv hw,by grind⟩

theorem scale (hx : Span L x) (n : Int) : Span L ((n:K)*x) := by
  induction L generalizing x with
  | nil =>
    rw [Span] at hx ⊢
    grind
  | cons u L ih =>
    obtain ⟨a,v,hv,rfl⟩ := hx
    exact ⟨n*a,(n:K)*v,ih hv,by grind⟩

theorem transport (hx : Span L x) (f : ∀ u ∈ L, Span M (z*u)) : Span M (z*x) := by
  induction L generalizing x with
  | nil =>
    rw [Span] at hx
    rw [hx,Semiring.mul_zero]
    exact nil M
  | cons u L ih =>
    obtain ⟨a,v,hv,rfl⟩ := hx
    have h₁ := (f u List.mem_cons_self).scale a
    have h₂ := ih hv (fun w hw => f w (List.mem_cons_of_mem u hw))
    rw [show z*((a:K)*u+v) = (a:K)*(z*u)+z*v by grind]
    exact add h₁ h₂

variable {p : Int}

/-- A finite lattice with every generator divisible by p inside the lattice
must vanish. Coefficients congruent to one replace units in the induction. -/
theorem eliminate (hp : ∀ a : Int, (1:K) + (p:K)*(a:K) ≠ 0)
    (H : ∀ u ∈ L, ∃ (a : Int) (y : K), Span L y ∧
      (1 + (p:K)*(a:K))*u = (p:K)*y) : ∀ u ∈ L, u = 0 := by
  induction L with
  | nil => simp
  | cons u L ih =>
    obtain ⟨a,x,hx,he⟩ := H u List.mem_cons_self
    obtain ⟨b,z,hz,rfl⟩ := hx
    let c := a-b
    have h₀ : (1+(p:K)*(c:K))*u = (p:K)*z := by unfold c; grind
    have vanish : ∀ v ∈ L, v = 0 := by
      apply ih
      intro v hv
      obtain ⟨d,w,hw,hd⟩ := H v (List.mem_cons_of_mem _ hv)
      obtain ⟨e,y,hy,rfl⟩ := hw
      refine ⟨d+c+p*d*c,_,add (hz.scale (e*p)) (add hy (hy.scale (p*c))),?_⟩
      grind
    have z0 : z = 0 := by
      have hh : Span [] ((1:K)*z) := hz.transport (fun v hv => by
        rw [vanish v hv, Semiring.mul_zero]; exact nil [])
      rw [Span,Semiring.one_mul] at hh
      exact hh
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv'
    · have := hp c
      grind
    · exact vanish _ hv'

end Span

def basis (t : K) : List K := [1,t,t^2,t^3,t^4]
def stable (t x : K) := ∀ u, Span (basis t) u → Span (basis t) (x*u)

namespace stable
variable {t x y : K}
theorem const (t : K) (n : Int) : stable t (n:K) := fun _ h => h.scale n

theorem add (hx : stable t x) (hy : stable t y) : stable t (x+y) := by
  intro u hu
  rw [show (x+y)*u=x*u+y*u by grind]
  exact Span.add (hx u hu) (hy u hu)

theorem mul (hx : stable t x) (hy : stable t y) : stable t (x*y) := by
  intro u hu
  rw [Semiring.mul_assoc]
  exact hx _ (hy u hu)

theorem sub (hx : stable t x) (hy : stable t y) : stable t (x-y) := by
  have h := hx.add ((const t (-1)).mul hy)
  rwa [show x-y = x+((-1:Int):K)*y by grind]

theorem gen {c : P5.Z} (hc : P5.Valid c t) : stable t t := by
  intro u hu
  apply hu.transport
  intro x hx
  simp only [basis,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h <;> subst x
  · rw [Semiring.mul_one]
    exact Span.mem (by simp [basis])
  · rw [show t*t=t^2 by grind]
    exact Span.mem (by simp [basis])
  · rw [show t*t^2=t^3 by grind]
    exact Span.mem (by simp [basis])
  · rw [show t*t^3=t^4 by grind]
    exact Span.mem (by simp [basis])
  · rw [show t*t^4=t^5 by grind,hc]
    exact ⟨c.1,_,⟨c.2.1,_,⟨c.2.2.1,_,⟨c.2.2.2.1,_,⟨c.2.2.2.2,0,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,
      by simp only [P5.eval]; grind⟩

theorem no_inverse [IsCharP K 0] {p : Int} (hp : 1 < p)
    (hx : stable t x) (e : (p:K)*x = 1) : False := by
  have nz (a : Int) : (1:K) + (p:K)*(a:K) ≠ 0 := by
    have h : 1+p*a ≠ 0 := by
      by_cases h : a < 0
      · have : p*a ≤ p*(-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · have := Int.mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ a by omega)
        omega
    have h' : ((1+p*a:Int):K) ≠ 0 := by
      simpa [IsCharP.intCast_eq_zero_iff 0] using h
    grind
  have h := Span.eliminate (L:=basis t) nz (fun u hu =>
    ⟨0,x*u,hx u (Span.mem hu),by grind⟩) 1 List.mem_cons_self
  grind

end stable
#print axioms stable.no_inverse
end Circles.Space.Coarse
