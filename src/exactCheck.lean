import exactComplete

namespace Circles.Ellipse.Audit
open Lean.Grind

/-- Coordinate-level lower bound. The accepted radius parameter is strictly
positive. Distinct pairs of center and squared radius count as distinct circles. -/
def Statement (K : Type) [Field K] [LT K] (m : Nat) : Prop :=
  ∃ (p : Fin 13 → K × K) (o : Fin m → K × K) (r2 : Fin m → K),
    (∀ i k, p i = p k → i = k) ∧
    (∀ j k, o j = o k → r2 j = r2 k → j = k) ∧
    ∀ j, 0 < r2 j ∧ count (fun i =>
      ((p i).1 - (o j).1)^2 + ((p i).2 - (o j).2)^2 = r2 j) = 4

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0]

theorem bridge {m : Nat} (h : @Lower K (coord aniso) m) : Statement K m := by
  obtain ⟨p,c,hp,hc,hh⟩ := h
  refine ⟨p,fun i => (c i).center,fun i => (c i).rsq,hp,?_,?_⟩
  · intro i j ho hr
    apply hc i j
    exact (show ∀ x y : Circle K, x.center = y.center → x.rsq = y.rsq → x = y from by
      intro x y; cases x; cases y; simp; exact And.intro) _ _ ho hr
  · intro j
    obtain ⟨hn,hj⟩ := hh j
    let D := fun i => ((p i).1 - (c j).center.1)^2 + ((p i).2 - (c j).center.2)^2
    have hcount : count (fun i => D i = (c j).rsq) = 4 := by
      refine (count_eq ?_).trans hj
      intro i
      exact (show ∀ x y t : K, x^2+y^2=t ↔ x*x+y*y=t by grind)
        ((p i).1-(c j).center.1) ((p i).2-(c j).center.2) (c j).rsq
    refine ⟨?_,hcount⟩
    have hex : ∃ i, D i = (c j).rsq := by
      apply Classical.byContradiction
      intro ha
      have he := count_empty (fun i => D i = (c j).rsq) (fun i h => ha ⟨i,h⟩)
      omega
    obtain ⟨i,hi⟩ := hex
    have h1 := OrderedRing.sq_nonneg (a:=(p i).1 - (c j).center.1)
    have h2 := OrderedRing.sq_nonneg (a:=(p i).2 - (c j).center.2)
    unfold D at hi
    grind

/-- A genuine but too weak answer for the mismatch check below. -/
theorem weak (hc : Complete K) : Statement K 54 := by
  obtain ⟨p,o,r2,hp,ho,hs⟩ := bridge (lower_complete hc)
  refine ⟨p, fun j => o j.castSucc, fun j => r2 j.castSucc, hp, ?_, fun j => hs _⟩
  intro i j he hr
  have hh := ho i.castSucc j.castSucc he hr
  have heq := congrArg Fin.val hh
  exact Fin.ext heq

theorem accepted (hc : Complete K) : Statement K 55 := by
  fail_if_success exact weak hc
  exact bridge (lower_complete hc)

/-- A bad stretch factor fails even for four distinct rational unit vectors.
    The first point stops lying on the specified circle. -/
theorem wrong_stretch :
    let a : Point Rat := (3/5,4/5)
    let b : Point Rat := (3/5,-4/5)
    let c : Point Rat := (5/13,12/13)
    let d : Point Rat := (5/13,-12/13)
    let bad : Point Rat := (2*(a.1*a.1-a.2*a.2),7*a.1*a.2)
    cmul (cmul (cmul a b) c) d = (1,0) ∧
    a.1*a.1 + a.2*a.2 = 1 ∧
    residual (stretch a) (through a b c d) = 0 ∧
    residual bad (through a b c d) ≠ 0 := by
  decide +kernel

#print axioms wrong_stretch
#print axioms weak
#print axioms accepted
end Circles.Ellipse.Audit

