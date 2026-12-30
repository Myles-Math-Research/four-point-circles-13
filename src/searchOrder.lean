/- SPDX-License-Identifier: MIT -/
import searchChoice

namespace Circles.Space
open Lean.Grind Classify.Twelve

theorem same_length_subset {α : Type} [DecidableEq α] {X Y : List α}
    (h : X.Nodup) (hs : X ⊆ Y) (he : X.length = Y.length) : X.Perm Y := by
  induction X generalizing Y with
  | nil => rw [List.eq_nil_of_length_eq_zero he.symm]
  | cons x xs ih =>
    have hy : x ∈ Y := hs List.mem_cons_self
    have hn := List.nodup_cons.mp h
    have ht : xs ⊆ Y.erase x := by
      intro z hz
      have ne : z ≠ x := by intro eq; subst z; exact hn.1 hz
      exact (List.mem_erase_of_ne ne).mpr (hs (List.mem_cons_of_mem _ hz))
    have hr : xs.length = (Y.erase x).length := by
      rw [List.length_erase_of_mem hy, ← he]
      simp
    exact (List.Perm.cons x (ih hn.2 ht hr)).trans (List.perm_cons_erase hy).symm

theorem onto_finite {n : Nat} {f : Fin n → Fin n} (h : Function.Injective f) :
    Function.Surjective f := by
  have hn : ((List.finRange n).map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun _ ne => by grind [Function.Injective])
      (List.nodup_finRange n))
  have hs : ((List.finRange n).map f) ⊆ List.finRange n := fun _ _ => List.mem_finRange _
  have hp := same_length_subset hn hs (List.length_map _)
  intro z
  obtain ⟨x,_,hx⟩ := List.mem_map.mp (hp.symm.subset (List.mem_finRange z))
  exact ⟨x,hx⟩

theorem packing_nodup {T : List Tri} (h : Packing T) : T.Nodup := by
  have hh := h.2
  rw [used,List.nodup_iff_pairwise_ne,List.pairwise_flatMap] at hh
  apply List.Pairwise.imp _ hh.2
  intro x y e he
  subst y
  exact e (x.1,x.2.1) List.mem_cons_self (x.1,x.2.1) List.mem_cons_self rfl

variable {K : Type} [Field K] {P : Idx → Vec K} {i : Idx}
    {e : Others i} {S : V → Triple K}

def reindex (e : Others i) {f : V → V} (hf : Function.Injective f) : Others i where
  index := e.index ∘ f
  inj _ _ h := hf (e.inj _ _ h)
  mem _ := e.mem _
  onto k hk := by
    obtain ⟨x,hx⟩ := e.onto k hk
    obtain ⟨y,rfl⟩ := onto_finite hf x
    exact ⟨y,hx⟩

theorem Chart.reindex (h : noLines P) (C : Chart P i e S)
    {f : V → V} (hf : Function.Injective f) :
    Chart P i (Space.reindex e hf) (S ∘ f) := by
  exact chart h (fun u v w => C.projection (f u) (f v) (f w))
    (fun u v hn => C.distinct (f u) (f v) (fun he => hn (hf he)))

theorem exactOn3_subset {T : List Tri} (hp : Packing T) (ht : exactOn3 S T) :
    T ⊆ allLines S := by
  intro q hq
  obtain ⟨t,he⟩ := List.get_of_mem (hp.1 hq)
  let r := Fin.cast triple_count t
  have hr : tri r = q := by unfold tri r; rw [Fin.cast_cast]; exact he
  rw [← hr,allLines_complete]
  unfold exactLine
  rw [hr]
  exact ht _ _ _ (Or.inl hq)

theorem Chart.full {T : List Tri} (C : Chart P i e S) (hp : Packing T)
    (hl : T.length = valence P i) (ht : exactOn3 S T) : T.Perm (allLines S) :=
  same_length_subset (packing_nodup hp) (exactOn3_subset hp ht) (hl.trans C.length.symm)


theorem sorted_member {u v w : V} (h₁ : u<v) (h₂ : v<w)
    (he : ∀ z, d3 (S u) (S v) (S z) = 0 ↔ z=u ∨ z=v ∨ z=w) :
    (u,v,w) ∈ allLines S := by
  obtain ⟨t,ht⟩ := List.get_of_mem ((mem_blocks u v w).mpr ⟨h₁,h₂⟩)
  let r := Fin.cast triple_count t
  have hr : tri r = (u,v,w) := by unfold tri r; rw [Fin.cast_cast]; exact ht
  rw [← hr,allLines_complete]
  unfold exactLine
  rw [hr]
  exact he

theorem appears_iff_exact (hs : separated S) {a b c : V} (ht : distinct3 a b c) :
    _root_.Orchard.Appears (allLines S) a b c ↔
      ∀ z, d3 (S a) (S b) (S z) = 0 ↔ z=a ∨ z=b ∨ z=c := by
  refine ⟨allLines_exact hs a b c,?_⟩
  intro he
  let mark (v : V) := v=a ∨ v=b ∨ v=c
  have line (u v : V) (hne : u ≠ v) (hu : mark u) (hv : mark v) (z : V) :
      d3 (S u) (S v) (S z) = 0 ↔ mark z := by
    have q (w : Triple K) := exchange (S a) (S b) (S u) (S v) (S z) w
    have gu := (he u).mpr hu
    have gv := (he v).mpr hv
    unfold mark
    rw [← he]
    constructor
    · intro h
      obtain ⟨w,hw⟩ := hs u v hne
      have e := q w
      grind
    · intro h
      obtain ⟨w,hw⟩ := hs a b ht.1
      have e := q w
      grind
  have sort (u v w : V) (hu : u<v) (hv : v<w)
      (perm : ∀ z, mark z ↔ z=u ∨ z=v ∨ z=w) :
      (u,v,w) ∈ allLines S :=
    sorted_member hu hv (fun z => (line u v (Fin.ne_of_lt hu)
      ((perm u).mpr (Or.inl rfl)) ((perm v).mpr (Or.inr (Or.inl rfl))) z).trans (perm z))
  unfold distinct3 at ht
  unfold _root_.Orchard.Appears
  have hx : (a<b ∧ b<c) ∨ (b<a ∧ a<c) ∨ (a<c ∧ c<b) ∨
      (c<a ∧ a<b) ∨ (b<c ∧ c<a) ∨ (c<b ∧ b<a) := by grind
  rcases hx with g|g|g|g|g|g
  · exact Or.inl (sort _ _ _ g.1 g.2 (fun _ => Iff.rfl))
  · exact Or.inr (Or.inl (sort _ _ _ g.1 g.2 (fun _ => by unfold mark; grind)))
  · exact Or.inr (Or.inr (Or.inl (sort _ _ _ g.1 g.2 (fun _ => by unfold mark; grind))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (sort _ _ _ g.1 g.2 (fun _ => by unfold mark; grind)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sort _ _ _ g.1 g.2 (fun _ => by unfold mark; grind))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (sort _ _ _ g.1 g.2 (fun _ => by unfold mark; grind))))))

/-- Thus the classifier may only discard an extra collinearity after also
    excluding the possibility of a fourth point on the same line. -/
theorem Chart.unlisted_fourth {T : List Tri} (C : Chart P i e S) (hp : Packing T)
    (hl : T.length = valence P i) (he : exactOn3 S T)
    {a b c : V} (ht : distinct3 a b c) (hnot : ¬_root_.Orchard.Appears T a b c)
    (hz : d3 (S a) (S b) (S c) = 0) :
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ d3 (S a) (S b) (S d) = 0 := by
  have hp := C.full hp hl he
  have hne : ¬_root_.Orchard.Appears (allLines S) a b c := by
    unfold _root_.Orchard.Appears
    simp only [← hp.mem_iff]
    exact hnot
  apply Classical.byContradiction
  intro h
  apply hne
  apply (appears_iff_exact C.distinct ht).mpr
  intro d
  constructor
  · intro hd
    apply Classical.byContradiction
    intro e
    exact h ⟨d,by grind,by grind,by grind,hd⟩
  · rintro (rfl|rfl|rfl)
    · simp only [d3,d2]; grind
    · simp only [d3,d2]; grind
    · exact hz

#print axioms Chart.full
#print axioms Chart.reindex
#print axioms Chart.unlisted_fourth
end Circles.Space

