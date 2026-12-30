/- SPDX-License-Identifier: MIT
   A common normalized array for any three ordered directions. -/
import searchChoice
import exactTestNormalize

namespace Circles.TwoCenters

open Lean.Grind Space
open ExactNormalize (Frame pivot)
open scoped Classical

variable {K : Type} [Field K]

/-- Scale the first nonzero coordinate in the common quotient to one.
    The two centers, which have no such coordinate, are left fixed. -/
noncomputable def unitFactor (p : Vec K) : K :=
  if p.1 = 0 then (if p.2.1 = 0 then 1 else p.2.1⁻¹) else p.1⁻¹

noncomputable def unit (p : Vec K) : Vec K := smul4 (unitFactor p) p

theorem nonzero (p : Vec K) : unitFactor p ≠ 0 := by
  unfold unitFactor
  split
  · split
    · grind
    · rename_i h
      have := Field.mul_inv_cancel h
      grind
  · rename_i h
    have := Field.mul_inv_cancel h
    grind

theorem unit_centers : unit (a : Vec K) = a ∧ unit (b : Vec K) = b := by
  simp [unit,unitFactor,smul4,a,b]
  grind

theorem first {p : Vec K} (h : p.1 ≠ 0) :
    (unit p).1 = 1 ∧ (unit p).2.1 = p.2.1/p.1 := by
  have := Field.mul_inv_cancel h
  simp only [unit,unitFactor,ite_eq_right h,smul4,Field.div_eq_mul_inv]
  grind

theorem second_unit {p : Vec K} (hx : p.1 = 0) (hy : p.2.1 ≠ 0) :
    direction (unit p) = (0,1) := by
  have := Field.mul_inv_cancel hy
  simp only [unit,unitFactor,hx,ite_eq_right hy,smul4,direction,Prod.mk.injEq]
  grind

theorem unit_det (p q r s : Vec K) :
    d4 (unit p) (unit q) (unit r) (unit s) = 0 ↔ d4 p q r s = 0 := by
  unfold unit
  rw [ExactNormalize.smul_det]
  have := nonzero p
  have := nonzero q
  have := nonzero r
  have := nonzero s
  grind

theorem unit_noncol {p q r : Vec K} (h : NoThree p q r) :
    NoThree (unit p) (unit q) (unit r) := by
  obtain ⟨s,hs⟩ := (noThree_iff _ _ _).mp h
  exact (noThree_iff _ _ _).mpr ⟨unit s,fun e => hs ((unit_det _ _ _ _).mp e)⟩

theorem unit_equal {p q : Vec K} (hp : p.1 ≠ 0 ∨ p.2.1 ≠ 0)
    (hq : q.1 ≠ 0 ∨ q.2.1 ≠ 0) :
    d2 (direction p) (direction q) = 0 ↔ direction (unit p) = direction (unit q) := by
  simp only [d2,direction]
  by_cases a : p.1 = 0
  · have pa := second_unit a (by grind)
    by_cases b : q.1 = 0
    · have qb := second_unit b (by grind)
      simp only [direction,Prod.mk.injEq] at pa qb
      grind
    · have qb := first b
      simp only [direction,Prod.mk.injEq] at pa
      grind
  · have pa := first a
    by_cases b : q.1 = 0
    · have qb := second_unit b (by grind)
      simp only [direction,Prod.mk.injEq] at qb
      grind
    · have qb := first b
      have h := Field.mul_inv_cancel a
      have k := Field.mul_inv_cancel b
      simp only [Field.div_eq_mul_inv] at pa qb
      grind

noncomputable def deposit (x y B A c : Vec K) (p : Vec K) :=
  unit (normalize x y B A c p)

variable {P : Idx → Vec K} {i j l m n : Idx}

def target (p : Vec K) : Prop :=
  p.1 = 1 ∨ direction p = (0,1)

theorem target_has_pivot {p : Vec K} (h : target p) :
    ∃ t : Bool, pivot t (dropA p) = 1 := by
  rcases h with h|h
  · exact ⟨true,h⟩
  · exact ⟨false,congrArg Prod.snd h⟩

structure Ready (P : Idx → Vec K) (i j l m n : Idx) : Prop extends NormalizedPair P i j where
  left : direction (P l) = (1,0)
  right : direction (P m) = (0,1)
  third : direction (P n) = (1,1)
  all : ∀ r, r ≠ i → r ≠ j → target (P r)

theorem prepare (hP : noLines P) (hn : i ≠ j) (hi : High P i) (hj : High P j)
    (ok : Valid (P l) (P m) (P j) (P i) (P n)) :
    let Q := fun r => deposit (P l) (P m) (P j) (P i) (P n) (P r)
    det_map P Q id ∧ planes P = planes Q ∧ Ready Q i j l m n := by
  let T := normalize (P l) (P m) (P j) (P i) (P n)
  let Q (r : Idx) := unit (T (P r))
  have hl : noLines Q := fun u v w h => unit_noncol (norm_noThree ok (hP u v w h))
  have he : det_map P Q id := fun _ _ _ _ =>
    ((norm_zero ok _ _ _ _).symm.trans (unit_det _ _ _ _).symm)
  obtain ⟨pv,v⟩ := same_mask he
  obtain ⟨ha,hb,hc,hx,hx',hy,hy'⟩ := anchors ok
  have ha' : Q i = a := (congrArg unit ha).trans unit_centers.1
  have hb' : Q j = b := (congrArg unit hb).trans unit_centers.2
  have targetQ (r) (a : r ≠ i) (b : r ≠ j) : target (Q r) := by
    have h : (T (P r)).1 ≠ 0 ∨ (T (P r)).2.1 ≠ 0 :=
      norm_pencil ok (hP r j i ⟨b,a,Ne.symm hn⟩)
    by_cases e : (T (P r)).1 = 0
    · exact Or.inr (second_unit e (h.resolve_left (not_not_intro e)))
    · exact Or.inl (first e).1
  have pair : NormalizedPair Q i j := by
    refine ⟨hl,hn,ha',hb',?_,?_,?_,?_,?_⟩
    · unfold High at hi ⊢
      rw [← v]
      exact hi
    · unfold High at hj ⊢
      rw [← v]
      exact hj
    · intro r h g
      have := targetQ r h g
      simp only [target,direction,Prod.mk.injEq] at this
      grind
    · intro e
      exact chart hl (project_a e ha') (separated_a hl e ha')
    · intro e
      exact chart hl (project_b e hb') (separated_b hl e hb')
  refine ⟨he,pv,pair,?_,second_unit hy hy',?_,targetQ⟩
  · have h := first hx
    exact Prod.ext h.1 (h.2.trans (by rw [hx',Field.div_eq_mul_inv]; grind))
  · have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    change (T (P n)).1 = 1 at h1
    change (T (P n)).2.1 = 1 at h2
    have h3 := first (p:=T (P n)) (by grind)
    exact Prod.ext h3.1 (h3.2.trans (by
      have hv := Field.mul_inv_cancel (show (T (P n)).1 ≠ 0 by grind)
      rw [Field.div_eq_mul_inv]
      grind))

theorem replay {F G : Frame K} (hf : F.valid) (hg : G.valid)
    {Q R : Idx → Vec K} (hm : det_map P Q id)
    (packed : ∀ i, MarkFormula.Packed F G (Q i) (R i)) :
    det_map P R id ∧ planes P = planes R ∧ ∀ i, valence P i = valence R i := by
  have h : det_map P R id := fun i j k l =>
    (hm i j k l).trans (MarkFormula.determinant hf hg
      (packed i) (packed j) (packed k) (packed l)).symm
  exact ⟨h,same_mask h⟩

#print axioms unit_equal
#print axioms prepare
#print axioms replay
end Circles.TwoCenters
