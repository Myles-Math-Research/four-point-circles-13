/- SPDX-License-Identifier: MIT -/
import CirclesJBase

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve Ratios
variable {K : Type} [Field K]

theorem jratio_symm (n d : K) : jratio n d = jratio d n := by
  have p : n^2 - n*d + d^2 = d^2 - d*n + n^2 := by grind
  have q : (n*d*(n-d))^2 = (d*n*(d-n))^2 := by grind
  unfold jratio
  rw [p,q]

theorem jratio_flip (n d : K) : jratio n d = jratio (-n) (d-n) := by
  have p : n^2 - n*d + d^2 = (-n)^2 - (-n)*(d-n) + (d-n)^2 := by grind
  have q : (n*d*(n-d))^2 = ((-n)*(d-n)*(-n-(d-n)))^2 := by grind
  unfold jratio
  rw [p,q]

private theorem cancel_div (x y k : K) (h : k ≠ 0) : (k*x)/(k*y) = x/y := by
  by_cases e : y = 0
  · rw [e,Semiring.mul_zero,Field.div_zero,Field.div_zero]
  have u : (k*x)/(k*y)*(k*y) = k*x := Field.div_mul_cancel (by grind)
  have v : x/y*y = x := Field.div_mul_cancel e
  grind

theorem jratio_scale (n d k : K) (h : k ≠ 0) : jratio (k*n) (k*d) = jratio n d := by
  have p : ((k*n)^2 - k*n*(k*d) + (k*d)^2)^3 = k^6*(n^2 - n*d + d^2)^3 := by grind
  have q : (k*n*(k*d)*(k*n-k*d))^2 = k^6*(n*d*(n-d))^2 := by grind
  unfold jratio
  rw [p,q]
  apply cancel_div
  grind

theorem relation (r a b c d : Space.Triple K) :
    d3 r d a * d3 r c b - d3 r d b * d3 r c a = d3 r d c * d3 r a b := by
  have h := exchange r d r c a b
  have e : d3 r d r = 0 := by simp only [d3,d2]; grind
  rw [e] at h
  grind

variable (m : Model) (r : V) (t : K)

theorem Model.cross (a b c d : Nat) :
    m.br r t d a * m.br r t c b - m.br r t d b * m.br r t c a =
    m.br r t d c * m.br r t a b := relation _ _ _ _ _

theorem Model.neg (a b : Nat) : m.br r t a b = -m.br r t b a := by
  simp only [br,d3,d2]; grind

theorem Model.swap12 (a b c d : Nat) : m.jval r t a b c d = m.jval r t b a c d :=
  jratio_symm _ _

theorem Model.swap34 (a b c d : Nat) : m.jval r t a b c d = m.jval r t a b d c := by
  unfold jval
  rw [jratio_symm]
  congr 1 <;> grind

theorem Model.swap23 (a b c d : Nat) : m.jval r t a b c d = m.jval r t a c b d := by
  unfold jval
  rw [jratio_flip,m.neg r t b c,m.neg r t b a]
  have h := m.cross r t a b c d
  congr 1 <;> grind

private theorem pairPerm (a b c d y z : Nat) (h : [c,d].Perm [y,z]) :
    m.jval r t a b c d = m.jval r t a b y z := by
  have h₁ : y ∈ [c,d] := h.symm.subset List.mem_cons_self
  have h₂ : z ∈ [c,d] := h.symm.subset (by simp)
  have h₃ : c ∈ [y,z] := h.subset List.mem_cons_self
  have h₄ : d ∈ [y,z] := h.subset (by simp)
  simp at h₁ h₂ h₃ h₄
  have s := m.swap34 r t a b c d
  grind

private theorem triPerm (a b c d x y z : Nat) (h : [b,c,d].Perm [x,y,z]) :
    m.jval r t a b c d = m.jval r t a x y z := by
  have hx : x ∈ [b,c,d] := h.symm.subset List.mem_cons_self
  simp at hx
  rcases hx with e|e|e
  · subst x
    exact pairPerm m r t _ _ _ _ _ _ h.cons_inv
  · subst x
    exact (m.swap23 r t a b c d).trans
      (pairPerm m r t _ _ _ _ _ _ ((List.Perm.swap b c [d]).trans h).cons_inv)
  · subst x
    have s := (List.Perm.cons b (List.Perm.swap c d [])).trans h
    exact (m.swap34 r t a b c d).trans ((m.swap23 r t a b d c).trans
      (pairPerm m r t _ _ _ _ _ _ ((List.Perm.swap b d [c]).trans s).cons_inv))

theorem Model.jval_perm {a b c d w x y z : Nat} (h : [a,b,c,d].Perm [w,x,y,z]) :
    m.jval r t a b c d = m.jval r t w x y z := by
  have hw : w ∈ [a,b,c,d] := h.symm.subset List.mem_cons_self
  simp at hw
  rcases hw with e|e|e|e
  · subst w
    exact triPerm m r t _ _ _ _ _ _ _ h.cons_inv
  · subst w
    exact (m.swap12 r t a b c d).trans
      (triPerm m r t _ _ _ _ _ _ _ ((List.Perm.swap a b [c,d]).trans h).cons_inv)
  · subst w
    have s := (List.Perm.cons a (List.Perm.swap b c [d])).trans h
    exact (m.swap23 r t a b c d).trans ((m.swap12 r t a c b d).trans
      (triPerm m r t _ _ _ _ _ _ _ ((List.Perm.swap a c [b,d]).trans s).cons_inv))
  · subst w
    have u := (List.Perm.cons a (List.Perm.cons b (List.Perm.swap c d []))).trans h
    have s := (List.Perm.cons a (List.Perm.swap b d [c])).trans u
    exact (m.swap34 r t a b c d).trans ((m.swap23 r t a b d c).trans
      ((m.swap12 r t a d b c).trans
        (triPerm m r t _ _ _ _ _ _ _ ((List.Perm.swap a d [b,c]).trans s).cons_inv)))

theorem Model.jval_pair (n : Model) (s : V) (u : K) (f : m.Dir r → n.Dir s)
    (hp : Projective (m.rays r t) (fun x y => n.rays s u (f x) (f y)))
    (a b c d : m.Dir r) :
    m.jval r t a.val b.val c.val d.val =
    n.jval s u (f a).val (f b).val (f c).val (f d).val := by
  obtain ⟨k,hk,hx,hy⟩ := hp.sameXY b a c d
  simp only [xCoord,yCoord,Model.rays] at hx hy
  unfold Model.jval
  rw [hx,hy]
  exact jratio_scale _ _ _ hk

theorem Model.jden (ht : m.admissible t) (a b c d : m.Dir r)
    (h : [a,b,c,d].Nodup) :
    let n := m.br r t d.val a.val * m.br r t c.val b.val
    let v := m.br r t d.val b.val * m.br r t c.val a.val
    (n*v*(n-v))^2 ≠ 0 := by
  have f (x y : m.Dir r) (he : x ≠ y) : m.br r t x.val y.val ≠ 0 :=
    Model.pivot_ne ht.2 r _ _ x.isLt y.isLt (fun h => he (Fin.ext h))
  simp at h
  dsimp only
  rw [m.cross]
  have ha := f d a (by grind)
  have hb := f c b (by grind)
  have hc := f d b (by grind)
  have hd := f c a (by grind)
  have he := f d c (by grind)
  have hf := f a b (by grind)
  grind

#print axioms Model.jval_perm
#print axioms Model.jval_pair
#print axioms Model.jden
end Circles.Space.Retained
