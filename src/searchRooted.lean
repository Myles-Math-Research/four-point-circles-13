/- SPDX-License-Identifier: MIT -/
import searchRealized
import searchRoots

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve
open Circles.ExactNormalize (Matrix3)

variable {K : Type} [Field K] [IsCharP K 0] {P : Idx → Vec K} {i : Idx}
    {e : Others i} {S : V → Triple K}

/-- The move is applied before solving for the parameter. The new parameter
    need not equal any parameter for the initial labeling. -/
theorem Model.rooted (m : Model) (h : noLines P) (C : Chart P i e S)
    (hl : valence P i = m.level) {f : V → V} (hf : Function.Injective f)
    (hm : ∀ a b c, (a,b,c) ∈ m.table → _root_.Orchard.Appears (allLines S) (f a) (f b) (f c))
    (r : V) :
    ∃ s ∈ m.roots, ∃ g : V → V, Function.Injective g ∧ g s = r ∧
      ∃ (t : K) (M : Matrix3 K), m.admissible t ∧
        change (S ∘ g) (m.points t) M ∧ m.fits (S ∘ g) := by
  obtain ⟨p,hp⟩ := onto_finite hf r
  obtain ⟨s,hs,q,hqs,hq,ha⟩ := m.moves p
  have h₁ := Audit.Bridge.pullback3 (Audit.Bridge.exactOn_iff.mpr C.exact) hf hm
  have h₂ := Audit.Bridge.pullback3 h₁ hq ha
  refine ⟨s,hs,f ∘ q,hf.comp hq,by simp [hqs,hp],?_⟩
  exact m.realized (C.reindex h (hf.comp hq)) hl (Audit.Bridge.exactOn_iff.mp h₂)

/-- The remaining single-projection coverage question is purely whether a
    realized high packing admits a label embedding of a retained model.
    No chart coordinates or normalization are assumed here. -/
def Coverage (K : Type) [Field K] : Prop :=
  ∀ S : V → Triple K, separated S →
    ((allLines S).length = 18 ∨ (allLines S).length = 19) →
    ∃ (m : Model) (f : V → V), m.level = (allLines S).length ∧
      Function.Injective f ∧ ∀ a b c, (a,b,c) ∈ m.table →
        _root_.Orchard.Appears (allLines S) (f a) (f b) (f c)

theorem Coverage.center (cover : Coverage K) (h : noLines P) (C : Chart P i e S)
    (hi : High P i) {j : Idx} (hj : j ≠ i) :
    ∃ m : Model, valence P i = m.level ∧
    ∃ s ∈ m.roots, ∃ g : V → V, Function.Injective g ∧ e.index (g s) = j ∧
      ∃ (t : K) (M : Matrix3 K), m.admissible t ∧
        change (S ∘ g) (m.points t) M ∧ m.fits (S ∘ g) := by
  obtain ⟨r,hr⟩ := e.onto j hj
  obtain ⟨m,f,hl,hf,hm⟩ := cover S C.distinct (by rw [C.length]; exact hi)
  have he := (hl.trans C.length).symm
  obtain ⟨s,hs,g,hg,hr',v⟩ := m.rooted h C he hf hm r
  exact ⟨m,he,s,hs,g,hg,congrArg e.index hr' |>.trans hr,v⟩

#print axioms Model.rooted
#print axioms Coverage.center
end Circles.Space.Retained

