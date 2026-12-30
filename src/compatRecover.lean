/- SPDX-License-Identifier: MIT -/
import compatResolved
import CirclesPivots
import CirclesDirections

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve Ratios Directions

abbrev Model.Dir (m : Model) (r : V) := Fin (m.blocks r).length

variable {K : Type} [Field K] {m : Model} {t : K}

def Model.idx (m : Model) (r : V) (i : Fin 4) : m.Dir r :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (m.four r)⟩

def Model.rays (m : Model) (r : V) (t : K) (i j : m.Dir r) : K :=
  m.br r t i.val j.val

def Model.pair (m : Model) (r : V) (B : m.Dir r → m.Dir r → K) (i : m.Dir r) : K × K :=
  (xCoord B (m.idx r 1) (m.idx r 0) (m.idx r 2) i,
   yCoord B (m.idx r 1) (m.idx r 0) (m.idx r 2) i)

def Model.query (m : Model) (r : V) (B : m.Dir r → m.Dir r → K) : K :=
  let p := m.pair r B (m.idx r 3)
  p.1 / p.2

/-- Conditions on the second pencil, written as equalities and
    nonvanishing conditions after recovering the first parameter. -/
def Model.testPair (m : Model) (r : V) (B : m.Dir r → m.Dir r → K) : Prop :=
  let x := m.query r B
  let s := (m.formula r).get x
  (m.formula r).bottom x ≠ 0 ∧ m.admissible s ∧
    ∀ i : m.Dir r, 3 ≤ i.val →
      (m.pair r B i).2 ≠ 0 ∧ m.den r s i.val ≠ 0 ∧
      m.num r s i.val * (m.pair r B i).2 =
        m.den r s i.val * (m.pair r B i).1

theorem Model.same_pair (h : m.admissible t) {r : V} {B : m.Dir r → m.Dir r → K}
    (hp : Projective (m.rays r t) B) (i : m.Dir r) (hi : 3 ≤ i.val) :
    m.den r t i.val ≠ 0 ∧ (m.pair r B i).2 ≠ 0 ∧
    m.ratio r t i.val = (m.pair r B i).1 / (m.pair r B i).2 := by
  have hl := m.four r
  exact hp.ratio (m.idx r 1) (m.idx r 0) (m.idx r 2) i
    (Model.pivot_ne h.2 r i.val 1 i.isLt (by omega) (by omega))
    (Model.pivot_ne h.2 r 2 0 (by omega) (by omega) (by decide))

variable [IsCharP K 0]

theorem Model.recover (h : m.admissible t) (r : V) :
    (m.formula r).bottom (m.ratio r t 3) ≠ 0 ∧
    (m.formula r).get (m.ratio r t 3) = t := by
  obtain ⟨good, f⟩ := m.resolved (K:=K) r
  apply Formula.extract good (f t h.1)
  obtain ⟨a,b⟩ := Model.frame_ne h.2 r
  unfold Model.den Model.br
  grind

/-- For any two actual pencils, the parameter of the first projection is
    determined by one ratio of the second. The remaining ratios satisfy all
    cross-multiplied tests including the pivot ratio itself. -/
theorem Model.forced (h : m.admissible t) {r : V} {B : m.Dir r → m.Dir r → K}
    (hp : Projective (m.rays r t) B) :
    (m.formula r).get (m.query r B) = t ∧ m.testPair r B := by
  have e : m.ratio r t 3 = m.query r B :=
    (Model.same_pair h hp (m.idx r 3) (Nat.le_refl 3)).2.2
  have h₀ := Model.recover h r
  rw [e] at h₀
  refine ⟨h₀.2,?_⟩
  unfold Model.testPair
  dsimp only
  rw [h₀.2]
  refine ⟨h₀.1,h,?_⟩
  intro i hi
  obtain ⟨a,b,c⟩ := Model.same_pair h hp i hi
  refine ⟨b,a,?_⟩
  have left : m.ratio r t i.val * m.den r t i.val = m.num r t i.val :=
    Field.div_mul_cancel a
  have right : m.ratio r t i.val * (m.pair r B i).2 = (m.pair r B i).1 := by
    rw [c]; exact Field.div_mul_cancel b
  rw [← left, ← right]
  grind

theorem Model.unique {s : K} (hs : m.admissible s) (ht : m.admissible t)
    {r : V} {B : m.Dir r → m.Dir r → K}
    (hp : Projective (m.rays r s) B) (hq : Projective (m.rays r t) B) :
    s = t := (Model.forced hs hp).1.symm.trans (Model.forced ht hq).1

theorem Model.actual {r : V} {i j : Idx} {Q : Idx → Vec K}
    {v w : View K (m.Dir r) i j}
    (h : m.admissible t) (q : NormalizedPair Q i j) (e : Aligned Q v w)
    (ho : v.root = m.points t r)
    (ha : ∀ u, v.fromA Q u = m.points t (m.pivot r u.val)) :
    (m.formula r).get (m.query r (w.rightB Q)) = t ∧
    m.testPair r (w.rightB Q) := by
  apply Model.forced h
  have hc : m.rays r t = v.leftB Q := by
    funext u v'
    simp only [Model.rays,Model.br,View.leftB,bracket,ho,ha,ExactNormalize.vol_eq]
  rw [hc]
  exact (aligned q e).1

#print axioms Model.recover
#print axioms Model.forced
#print axioms Model.unique
#print axioms Model.actual
end Circles.Space.Retained

