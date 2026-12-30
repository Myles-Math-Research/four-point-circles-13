/- SPDX-License-Identifier: MIT -/
import searchForced

namespace Circles.Space
open Lean.Grind Classify.Twelve Orientation

variable {K : Type} [Field K] {S : V → Triple K} {f : V → V}

theorem separated_map (hs : separated S) (hf : Function.Injective f) :
    separated (S ∘ f) :=
  fun _ _ he => hs _ _ (fun e => he (hf e))

/-- Relabeling can put a triple into any of its six orders. -/
theorem image_slot (hs : separated S) (hf : Function.Injective f) {t : Slot}
    (he : exactLine (S ∘ f) t) :
    ∃ u, exactLine S u ∧ ∀ j, marked (tri t) j ↔ marked (tri u) (f j) := by
  let a := (tri t).1
  let b := (tri t).2.1
  let c := (tri t).2.2
  have lt : a < b ∧ b < c := tri_valid t
  have hn : distinct3 (f a) (f b) (f c) := by
    simp only [distinct3,Ne,hf.eq_iff]
    grind
  have ha : _root_.Orchard.Appears (allLines S) (f a) (f b) (f c) := by
    apply (appears_iff_exact hs hn).mpr
    intro i
    obtain ⟨k,rfl⟩ := onto_finite hf i
    simp only [hf.eq_iff]
    exact he k
  obtain ⟨_,u,hu,hv⟩ := appears_slot ha
  refine ⟨u,hu,fun j => ?_⟩
  rw [hv]
  simp only [hf.eq_iff]
  exact Iff.rfl

theorem allLines_length_map (hs : separated S) (hf : Function.Injective f) :
    (allLines (S ∘ f)).length = (allLines S).length := by
  rw [allLines_length,allLines_length]
  let M (t u : Slot) := exactLine (S ∘ f) t ∧ exactLine S u ∧
    ∀ j, marked (tri t) j ↔ marked (tri u) (f j)
  apply match_count _ _ M
  · intro t ht
    obtain ⟨u,hu,he⟩ := image_slot hs hf ht
    exact ⟨u,ht,hu,he⟩
  · intro u hu
    obtain ⟨g,hg⟩ := Classical.skolem.mp (onto_finite hf)
    have gf (i : V) : g (f i) = i := hf (hg _)
    have inj : Function.Injective g := fun i j h => (hg i).symm.trans ((congrArg f h).trans (hg j))
    have eq : (S ∘ f) ∘ g = S := funext fun i => congrArg S (hg i)
    have ht : exactLine ((S ∘ f) ∘ g) u := by rw [eq]; exact hu
    obtain ⟨t,ht',he⟩ := image_slot (separated_map hs hf) inj ht
    refine ⟨t,ht',hu,fun j => ?_⟩
    have hx := he (f j)
    rw [gf] at hx
    exact hx.symm
  · intro t t' u h h'
    exact tri_unique t t' (fun j => (h.2.2 j).trans (h'.2.2 j).symm)
  · intro t u u' h h'
    apply tri_unique
    intro j
    obtain ⟨k,rfl⟩ := onto_finite hf j
    exact (h.2.2 k).symm.trans (h'.2.2 k)
  · exact fun _ _ h => ⟨fun _ => h.2.1,fun _ => h.1⟩

theorem full_transfer {T : List Tri} (hs : separated S)
    (hl : T.length = (allLines S).length)
    (hn : T.Nodup) (ho : ∀ t ∈ T, t.1<t.2.1 ∧ t.2.1<t.2.2)
    (hf : Function.Injective f)
    (hm : ∀ a b c, (a,b,c) ∈ T → _root_.Orchard.Appears (allLines S) (f a) (f b) (f c)) :
    Audit.Forced.Full (S ∘ f) T := by
  have h := Audit.Bridge.pullback3 (Audit.Bridge.exactOn_iff.mpr (allLines_exact hs)) hf hm
  refine ⟨h,separated_map hs hf,same_length_subset hn ?_ (hl.trans (allLines_length_map hs hf).symm)⟩
  intro q hq
  have o := ho q hq
  exact sorted_member o.1 o.2 ((Audit.Bridge.exactOn_iff.mp h) _ _ _ (Or.inl hq))

#print axioms allLines_length_map
#print axioms full_transfer
end Circles.Space

