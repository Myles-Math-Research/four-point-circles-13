/- SPDX-License-Identifier: MIT -/
import CirclesProjectiveProof

namespace Circles.RealProjective

/-- Distinct planes can also be counted as distinct point sets. -/
def Loci (m : ℕ) : Prop :=
  ∃ (p : Fin 13 → Point) (L : Fin m → Set Point),
    Function.Injective p ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ∃ n : Plane, incident n (p i) ∧ incident n (p j) ∧ ¬incident n (p k)) ∧
    Function.Injective L ∧
    ∀ t, (∃ n : Plane, L t = {x | incident n x}) ∧
      (@Finset.filter _ (fun i => p i ∈ L t)
        (fun i => Classical.propDecidable (p i ∈ L t)) Finset.univ).card = 4

theorem loci_iff (m : ℕ) : Loci m ↔ Attainable m := by
  constructor
  · rintro ⟨p,L,hp,hl,hL,h⟩
    let a (t : Fin m) := Classical.choose (h t).1
    have eq (t : Fin m) : L t = {x | incident (a t) x} := Classical.choose_spec (h t).1
    refine ⟨p,a,hp,?_,?_,?_⟩
    · intro i j k hi hj hk hline
      obtain ⟨n,ni,nj,nk⟩ := hl i j k hi hj hk
      exact nk (hline n ni nj)
    · intro i j e
      apply hL
      rw [eq i,eq j,e]
    · intro t
      have hh := (h t).2
      rw [eq t] at hh
      exact hh
  · rintro ⟨p,a,hp,hl,ha,h⟩
    have g : General p := ⟨hp,fun i j k d => hl i j k d.1 d.2.1 d.2.2⟩
    refine ⟨p,fun t => {x | incident (a t) x},hp,?_,?_,fun t => ⟨⟨a t,rfl⟩,h t⟩⟩
    · intro i j k hi hj hk
      by_contra no
      apply hl i j k hi hj hk
      intro n ni nj
      exact Classical.byContradiction (fun nk => no ⟨n,ni,nj,nk⟩)
    · intro i j e
      apply ha
      apply unique_plane g (h i)
      intro t
      exact Iff.of_eq (congrArg (fun L : Set Point => p t ∈ L) e)

theorem answer_sets : IsGreatest {m : ℕ | Loci m} 55 :=
  ⟨(loci_iff _).mpr answer.1,fun _ h => answer.2 ((loci_iff _).mp h)⟩

example : IsGreatest {m : ℕ | Attainable m} 55 := by
  fail_if_success have _ : IsGreatest {m : ℕ | Attainable m} 54 := answer
  fail_if_success have _ : IsGreatest {m : ℕ | Attainable m} 56 := answer
  exact answer

example : ¬ General (fun _ => ray ⟨(1,0,0,0),by simp⟩) := by
  intro h
  exact (by decide : (0:Fin 13) ≠ 1) (h.1 (a₁:=0) (a₂:=1) rfl)

end Circles.RealProjective

#print axioms Circles.RealProjective.answer
#print axioms Circles.RealProjective.loci_iff
#print axioms Circles.RealProjective.answer_sets
