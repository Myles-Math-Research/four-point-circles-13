/- SPDX-License-Identifier: MIT
A change of coordinates for two centers in projective three-space.
No Euclidean signature, convexity or ordering is assumed. -/
import exactNormalize

namespace Circles.TwoCenters
open Lean.Grind Circles.Space
variable {K : Type} [Field K]

def mix (x y z w p : Vec K) : Vec K :=
  (x.1*p.1 + y.1*p.2.1 + z.1*p.2.2.1 + w.1*p.2.2.2,
   x.2.1*p.1 + y.2.1*p.2.1 + z.2.1*p.2.2.1 + w.2.1*p.2.2.2,
   x.2.2.1*p.1 + y.2.2.1*p.2.1 + z.2.2.1*p.2.2.1 + w.2.2.1*p.2.2.2,
   x.2.2.2*p.1 + y.2.2.2*p.2.1 + z.2.2.2*p.2.2.1 + w.2.2.2*p.2.2.2)

def cramer (x y z w p : Vec K) : Vec K :=
  (d4 p y z w, d4 x p z w, d4 x y p w, d4 x y z p)

theorem recover (x y z w p : Vec K) :
    mix x y z w (cramer x y z w p) = smul4 (d4 x y z w) p := by
  simp only [mix,cramer,smul4,d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY,
             Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> grind

theorem left (x y z w p u v r : Vec K) :
    d4 (mix x y z w p) u v r =
    p.1 * d4 x u v r + p.2.1 * d4 y u v r +
    p.2.2.1 * d4 z u v r + p.2.2.2 * d4 w u v r := by
  simp only [mix,d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY]
  grind

theorem rot (x y z w : Vec K) : d4 x y z w = -d4 y z w x := by
  simp only [d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY]
  grind

theorem second (x y z w p u v r : Vec K) :
    d4 u (mix x y z w p) v r =
    p.1 * d4 u x v r + p.2.1 * d4 u y v r +
    p.2.2.1 * d4 u z v r + p.2.2.2 * d4 u w v r := by
  rw [rot, left, rot u x, rot u y, rot u z, rot u w]
  grind

theorem third (x y z w p u v r : Vec K) :
    d4 u v (mix x y z w p) r =
    p.1 * d4 u v x r + p.2.1 * d4 u v y r +
    p.2.2.1 * d4 u v z r + p.2.2.2 * d4 u v w r := by
  rw [rot, second, rot u v x, rot u v y, rot u v z, rot u v w]
  grind

theorem last (x y z w p u v r : Vec K) :
    d4 u v r (mix x y z w p) =
    p.1 * d4 u v r x + p.2.1 * d4 u v r y +
    p.2.2.1 * d4 u v r z + p.2.2.2 * d4 u v r w := by
  rw [rot, third, rot u v r x, rot u v r y, rot u v r z, rot u v r w]
  grind

theorem d4_repeat (x y z : Vec K) :
    d4 x x y z = 0 ∧ d4 x y x z = 0 ∧ d4 x y z x = 0 ∧
    d4 x y y z = 0 ∧ d4 x y z y = 0 ∧ d4 x y z z = 0 := by
  simp only [d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY]
  grind

private theorem with_x (x y z w p q r : Vec K) :
    d4 (mix x y z w p) (mix x y z w q) (mix x y z w r) x =
    d4 x y z w * d4 p q r (1,0,0,0) := by
  have signs : d4 y z w x = -d4 x y z w ∧
      d4 y w z x = d4 x y z w ∧
      d4 z y w x = d4 x y z w ∧
      d4 z w y x = -d4 x y z w ∧
      d4 w y z x = -d4 x y z w ∧
      d4 w z y x = d4 x y z w := by
    simp only [d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY]
    grind
  have coord : d4 p q r (1,0,0,0) = -d3 (dropX p) (dropX q) (dropX r) := by
    simp only [d4,normal,dot4]
    grind
  rw [coord]
  simp only [left,second,third,d4_repeat,signs,d3,d2,dropX]
  grind

private theorem with_y (x y z w p q r : Vec K) :
    d4 (mix x y z w p) (mix x y z w q) (mix x y z w r) y =
    d4 x y z w * d4 p q r (0,1,0,0) := by
  have signs : d4 x z w y = d4 x y z w ∧
      d4 x w z y = -d4 x y z w ∧
      d4 z x w y = -d4 x y z w ∧
      d4 z w x y = d4 x y z w ∧
      d4 w x z y = d4 x y z w ∧
      d4 w z x y = -d4 x y z w := by
    simp only [d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY]
    grind
  have coord : d4 p q r (0,1,0,0) = d3 (dropY p) (dropY q) (dropY r) := by
    simp only [d4,normal,dot4]
    grind
  rw [coord]
  simp only [left,second,third,d4_repeat,signs,d3,d2,dropY]
  grind

private theorem with_z (x y z w p q r : Vec K) :
    d4 (mix x y z w p) (mix x y z w q) (mix x y z w r) z =
    d4 x y z w * d4 p q r b := by
  have signs : d4 x y w z = -d4 x y z w ∧
      d4 x w y z = d4 x y z w ∧
      d4 y x w z = d4 x y z w ∧
      d4 y w x z = -d4 x y z w ∧
      d4 w x y z = -d4 x y z w ∧
      d4 w y x z = d4 x y z w := by
    simp only [d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY]
    grind
  have coord : d4 p q r b = -d3 (dropB p) (dropB q) (dropB r) := by
    simp only [d4,normal,dot4,b]
    grind
  rw [coord]
  simp only [left,second,third,d4_repeat,signs,d3,d2,dropB]
  grind

private theorem with_w (x y z w p q r : Vec K) :
    d4 (mix x y z w p) (mix x y z w q) (mix x y z w r) w =
    d4 x y z w * d4 p q r a := by
  have signs : d4 x z y w = -d4 x y z w ∧
      d4 y x z w = -d4 x y z w ∧
      d4 y z x w = d4 x y z w ∧
      d4 z x y w = d4 x y z w ∧
      d4 z y x w = -d4 x y z w := by
    simp only [d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY]
    grind
  have coord : d4 p q r a = d3 (dropA p) (dropA q) (dropA r) := by
    simp only [d4,normal,dot4,a]
    grind
  rw [coord]
  simp only [left,second,third,d4_repeat,signs,d3,d2,dropA]
  grind

theorem mix_det (x y z w p q r s : Vec K) :
    d4 (mix x y z w p) (mix x y z w q) (mix x y z w r) (mix x y z w s) =
    d4 x y z w * d4 p q r s := by
  rw [last, with_x, with_y, with_z, with_w]
  simp only [d4,dot4,a,b]
  grind


theorem cramer_det (x y z w p q r s : Vec K) (h : d4 x y z w ≠ 0) :
    d4 (cramer x y z w p) (cramer x y z w q) (cramer x y z w r) (cramer x y z w s)
      = d4 x y z w ^ 3 * d4 p q r s := by
  have f := mix_det x y z w (cramer x y z w p) (cramer x y z w q)
    (cramer x y z w r) (cramer x y z w s)
  rw [recover,recover,recover,recover,ExactNormalize.smul_det] at f
  generalize d4 x y z w = D at f h ⊢
  have he := Field.mul_inv_cancel h
  grind

def factors (x y B A c : Vec K) : Vec K :=
  (d4 c y B A,d4 x c B A,d4 x y B A,d4 x y B A)

def normalize (x y B A c p : Vec K) : Vec K :=
  let f := factors x y B A c
  let u := cramer x y B A p
  (u.1/f.1,u.2.1/f.2.1,u.2.2.1/f.2.2.1,u.2.2.2/f.2.2.2)

/-- A choice of three directions. In the quotient by the two centers
    the images of x, y and c are pairwise distinct projective points. -/
def Valid (x y B A c : Vec K) : Prop :=
  d4 x y B A ≠ 0 ∧ d4 c y B A ≠ 0 ∧ d4 x c B A ≠ 0

def diag (i j k l : K) (p : Vec K) : Vec K :=
  (p.1/i,p.2.1/j,p.2.2.1/k,p.2.2.2/l)

theorem diag_det (i j k l : K) (p q r s : Vec K) :
    d4 (diag i j k l p) (diag i j k l q) (diag i j k l r) (diag i j k l s)
      = (i⁻¹*j⁻¹*k⁻¹*l⁻¹) * d4 p q r s := by
  simp only [diag,Field.div_eq_mul_inv,d4,normal,dot4,d3,d2,dropA,dropB,dropX,dropY]
  grind

variable {x y B A c : Vec K}

theorem norm_zero (h : Valid x y B A c) (p q r s : Vec K) :
    let T := normalize x y B A c
    d4 (T p) (T q) (T r) (T s) = 0 ↔ d4 p q r s = 0 := by
  obtain ⟨h0,h1,h2⟩ := h
  have Z := Field.mul_inv_cancel h0
  have U := Field.mul_inv_cancel h1
  have V := Field.mul_inv_cancel h2
  let D := diag (d4 c y B A) (d4 x c B A) (d4 x y B A) (d4 x y B A)
  let M := cramer x y B A
  change d4 (D (M p)) (D (M q)) (D (M r)) (D (M s)) = 0 ↔ _
  unfold D M
  rw [diag_det,cramer_det _ _ _ _ _ _ _ _ h0]
  grind

theorem anchors (h : Valid x y B A c) :
    let T := normalize x y B A c
    T A = a ∧ T B = b ∧ direction (T c) = (1,1) ∧
    (T x).1 ≠ 0 ∧ (T x).2.1 = 0 ∧ (T y).1 = 0 ∧ (T y).2.1 ≠ 0 := by
  obtain ⟨h0,h1,h2⟩ := h
  have Z := Field.mul_inv_cancel h0
  have U := Field.mul_inv_cancel h1
  have V := Field.mul_inv_cancel h2
  simp only [normalize,cramer,factors,a,b,direction,d4_repeat,Field.div_eq_mul_inv,Prod.mk.injEq]
  grind

theorem norm_noThree (h : Valid x y B A c) {p q r : Vec K}
    (hp : NoThree p q r) :
    let T := normalize x y B A c
    NoThree (T p) (T q) (T r) := by
  obtain ⟨w,hw⟩ := (noThree_iff _ _ _).mp hp
  apply (noThree_iff _ _ _).mpr
  exact ⟨normalize x y B A c w, fun e => hw ((norm_zero h p q r w).mp e)⟩

theorem norm_pencil (h : Valid x y B A c) {p : Vec K}
    (hp : NoThree p B A) :
    let T := normalize x y B A c
    (T p).1 ≠ 0 ∨ (T p).2.1 ≠ 0 := by
  have hn := norm_noThree h hp
  let T := normalize x y B A c
  change NoThree (T p) (T B) (T A) at hn
  have ha : T A = a := (anchors h).1
  have hb : T B = b := (anchors h).2.1
  rw [ha,hb] at hn
  change (T p).1 ≠ 0 ∨ (T p).2.1 ≠ 0
  generalize T p = u at hn ⊢
  simp only [NoThree,normal,d3,d2,dropX,dropY,dropA,dropB,a,b] at hn
  grind

theorem norm_exact {ι : Type} (h : Valid x y B A c) (P : ι → Vec K)
    {i j k l : ι} (hp : NoThree (P i) (P j) (P k)) :
    ExactPlane (fun d => normalize x y B A c (P d)) i j k l ↔ ExactPlane P i j k l := by
  rw [exact_iff (P:=fun d => normalize x y B A c (P d)) (i:=i) (j:=j) (k:=k) (norm_noThree h hp),exact_iff hp]
  simp only [Ne,norm_zero h]

#print axioms norm_exact
#print axioms norm_pencil
#print axioms anchors

end Circles.TwoCenters
