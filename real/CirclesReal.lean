/- SPDX-License-Identifier: MIT -/
import Circles
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.S_maximum_four_point_circles_in_the_plane

/-- A family of m distinct Euclidean circles on the same thirteen distinct
points. A circle is specified by its center and positive squared radius.
The filter counts incidences with its circumference. -/
def Attainable (m : ℕ) : Prop :=
  ∃ (p : Fin 13 → ℝ × ℝ) (o : Fin m → ℝ × ℝ) (r2 : Fin m → ℝ),
    Function.Injective p ∧
    Function.Injective (fun j => (o j, r2 j)) ∧
    ∀ j, 0 < r2 j ∧
      (Finset.univ.filter (fun i : Fin 13 =>
        ((p i).1 - (o j).1)^2 + ((p i).2 - (o j).2)^2 = r2 j)).card = 4

theorem count_filter {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    Circles.count p = (Finset.univ.filter p).card := by
  have hsum : ∀ {k : ℕ} (f : Fin k → ℕ), Circles.sum f = ∑ i, f i := by
    intro k f
    induction k with
    | zero => simp [Circles.sum]
    | succ k ih =>
      rw [Circles.sum, Fin.sum_univ_succ, ih]
  unfold Circles.count
  rw [hsum, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [Circles.bit,h]

theorem complete_real : Circles.Ellipse.Complete ℝ := by
  intro A h h'
  have b : BddAbove {x : ℝ | A x} := by
    obtain ⟨u,hu⟩ := h'
    exact ⟨u,fun x hx => hu x hx⟩
  have a : Set.Nonempty {x : ℝ | A x} := h
  have hsup := isLUB_csSup a b
  exact ⟨_,fun x hx => hsup.1 hx, fun u hu => hsup.2 (fun x hx => hu x hx)⟩

theorem attainable_iff {m : ℕ} :
    Attainable m ↔ Circles.Ellipse.Audit.Statement ℝ m := by
  constructor
  · rintro ⟨p,o,r,hp,ho,he⟩
    refine ⟨p,o,r,fun _ _ e => hp e,fun _ _ e h => ho (Prod.ext e h),?_⟩
    intro j
    exact ⟨(he j).1, (count_filter _).trans (he j).2⟩
  · rintro ⟨p,o,r,hp,ho,he⟩
    refine ⟨p,o,r,fun {_ _} e => hp _ _ e,?_,?_⟩
    · intro i j e
      exact ho i j (congrArg Prod.fst e) (congrArg Prod.snd e)
    · intro j
      exact ⟨(he j).1, (count_filter _).symm.trans (he j).2⟩

theorem solution_iff {b : ℕ} :
    Circles.Main.Solution ℝ b ↔ IsGreatest {m : ℕ | Attainable m} b := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨attainable_iff.mpr a,?_⟩
    intro n hn
    obtain ⟨p,o,r,hp,ho,he⟩ := attainable_iff.mp hn
    exact h n p o r hp ho he
  · rintro ⟨a,h⟩
    exact ⟨attainable_iff.mp a,fun m p o r hp ho he =>
      h (show Attainable m from attainable_iff.mpr ⟨p,o,r,hp,ho,he⟩)⟩

#print axioms solution_iff
#print axioms complete_real
end OMA.S_maximum_four_point_circles_in_the_plane
