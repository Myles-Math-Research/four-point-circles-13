/- SPDX-License-Identifier: MIT
   Algebraic parts of the smooth quartic construction in SMOOTH.md. -/
import Std

namespace Other55.Smooth
open Lean.Grind
variable {K : Type} [Field K]

/-- The parameters A,B stand for a²,b² and C,S for cosine and sine. -/
theorem common_section (A B C S z t : K)
    (hA : 2*A = 3-t) (hB : B = 3-t) (hc : C*C+S*S = 1)
    (hz : z*z = 1-A*C*C-B*S*S) :
    A*C*C+B*S*S+z*z=1 ∧ A*C*C+2*B*S*S+3*z*z=t := by
  constructor
  · grind
  · have h : (3-t)*(C*C+S*S)=3-t := by rw [hc]; grind
    grind

/-- At an affine point on the sphere no finite member G-rF of the pencil
    can have zero gradient. This covers every possible projection pole. -/
theorem no_vertex (x y z r t : K)
    (h1 : 1 ≠ t) (h2 : 2 ≠ t) (h3 : 3 ≠ t)
    (h : x*x+y*y+z*z=1)
    (hx : (1-r)*x=0) (hy : (2-r)*y=0) (hz : (3-r)*z=0)
    (hw : r-t=0) : False := by
  have h0 : x=0 ∧ y=0 ∧ z=0 := by grind
  grind

/-- The Laurent polynomial for z² after multiplication by w² has
    simple complex roots when the discriminant is nonzero. -/
theorem simple_root [IsCharP K 0] (D E w : K) (he : E ≠ 0)
    (hd : D*D ≠ 4*E*E) (h : E*w^4 + D*w^2 + E = 0) :
    4*E*w^3 + 2*D*w ≠ 0 := by
  intro hz
  have wn : w ≠ 0 := by grind
  have hf : 2*w*(2*E*w^2+D)=0 := by grind
  have hq : 2*E*w^2+D=0 := by grind
  have ht : (2*E*w^2+D)^2 = D*D-4*E*E + 4*E*(E*w^4 + D*w^2 + E) := by grind
  rw [h,hq] at ht
  grind

def eval2 (a b c x : K) : K := a*x*x+b*x+c
def deriv3 (x y z w : K) : K := (x-y)*(x-z)*(x-w)
def vand (x y z w : K) : K := (x-y)*(x-z)*(x-w)*(y-z)*(y-w)*(z-w)

/-- The four interpolation weights sum to zero for any polynomial of
    degree at most two. Their defining equations avoid division. -/
theorem interpolation (a b c x y z w u v s t : K)
    (hne : vand x y z w ≠ 0)
    (hx : deriv3 x y z w * u = eval2 a b c x)
    (hy : deriv3 y x z w * v = eval2 a b c y)
    (hz : deriv3 z x y w * s = eval2 a b c z)
    (hw : deriv3 w x y z * t = eval2 a b c w) : u+v+s+t=0 := by
  have he :
      eval2 a b c x * ((y-z)*(y-w)*(z-w)) -
      eval2 a b c y * ((x-z)*(x-w)*(z-w)) +
      eval2 a b c z * ((x-y)*(x-w)*(y-w)) -
      eval2 a b c w * ((x-y)*(x-z)*(y-z)) = 0 := by
    unfold eval2
    grind
  rw [← hx,← hy,← hz,← hw] at he
  have ex : deriv3 x y z w * u * ((y-z)*(y-w)*(z-w)) = vand x y z w * u := by
    unfold deriv3 vand; grind
  have ey : deriv3 y x z w * v * ((x-z)*(x-w)*(z-w)) = -(vand x y z w * v) := by
    unfold deriv3 vand; grind
  have ez : deriv3 z x y w * s * ((x-y)*(x-w)*(y-w)) = vand x y z w * s := by
    unfold deriv3 vand; grind
  have ew : deriv3 w x y z * t * ((x-y)*(x-z)*(y-z)) = -(vand x y z w * t) := by
    unfold deriv3 vand; grind
  rw [ex,ey,ez,ew] at he
  have h : vand x y z w*(u+v+s+t)=0 := by grind
  grind

/-- Equality of the displayed cross-ratios after clearing denominators. -/
theorem parameter_injective [IsCharP K 0] (t s : K)
    (h : 2*(t-2)*(s-1)=2*(s-2)*(t-1)) : t=s := by grind

#print axioms common_section
#print axioms no_vertex
#print axioms simple_root
#print axioms interpolation
#print axioms parameter_injective
end Other55.Smooth
