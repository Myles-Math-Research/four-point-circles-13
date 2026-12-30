import CirclesGeneral

/- Saturate the ordinary circles by all four-point plane supports, including
   vertical planes. Every projected exact triple now counts at its anchor. -/
namespace Circles.General
variable {K : Type} [Coord K] {m n : Nat}
variable {x : Fin 13 → Point K} {r : Fin 13 → Fin m → Prop}

def Extends (r : Fin 13 → Fin m → Prop) (s : Fin 13 → Fin n → Prop) : Prop :=
  ∀ j, ∃ l, ∀ i, s i l ↔ r i j

theorem Extends.trans {s : Fin 13 → Fin n → Prop} {k : Nat} {t : Fin 13 → Fin k → Prop}
    (h : Extends r s) (g : Extends s t) : Extends r t := by
  intro j
  obtain ⟨l,hl⟩ := h j
  obtain ⟨a,ha⟩ := g l
  exact ⟨a,fun i => (ha i).trans (hl i)⟩

theorem Family.extend (h : Family x r) (hf : ¬Full x r) :
    ∃ s : Fin 13 → Fin (m+1) → Prop, Family x s ∧ Extends r s := by
  have ht : ∃ u, Support x u ∧ ¬ ∃ j, ∀ i, r i j ↔ u i := by
    apply Classical.byContradiction
    intro he
    exact hf fun u hu => Classical.byContradiction fun hn => he ⟨u,hu,hn⟩
  obtain ⟨u,hu,hn⟩ := ht
  let s (i : Fin 13) (j : Fin (m+1)) : Prop :=
    Fin.cases (motive := fun _ => Prop) (u i) (r i) j
  refine ⟨s,⟨h.distinct,?_,?_⟩,fun j => ⟨j.succ,fun _ => Iff.rfl⟩⟩
  · intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · exact hu
    · exact h.support l
  · intro j l
    refine Fin.cases ?_ (fun a => ?_) j
    · refine Fin.cases (fun _ => rfl) (fun b => ?_) l
      intro e
      exact False.elim (hn ⟨b,fun i => (e i).symm⟩)
    · refine Fin.cases ?_ (fun b => ?_) l
      · intro e
        exact False.elim (hn ⟨a,e⟩)
      · intro e
        exact congrArg Fin.succ (h.separate a b e)

/-- A maximal family exists by finite ascent, since the elementary geometric
    bound is already valid for families with the vertical planes included. -/
theorem Family.saturate (h : Family x r) :
    ∃ (n : Nat) (s : Fin 13 → Fin n → Prop), m ≤ n ∧ Family x s ∧ Full x s ∧ Extends r s := by
  have hleft : 65 ≤ m + (65 - m) := by have := h.bound65; omega
  generalize 65 - m = d at hleft
  induction d generalizing m with
  | zero =>
    by_cases hf : Full x r
    · exact ⟨m,r,Nat.le_refl _,h,hf,fun j => ⟨j,fun _ => Iff.rfl⟩⟩
    obtain ⟨s,hs,_⟩ := h.extend hf
    have := hs.bound65
    omega
  | succ d ih =>
    by_cases hf : Full x r
    · exact ⟨m,r,Nat.le_refl _,h,hf,fun j => ⟨j,fun _ => Iff.rfl⟩⟩
    obtain ⟨s,hs,he⟩ := h.extend hf
    obtain ⟨k,t,hk,ht,hf,het⟩ := ih hs (by omega)
    exact ⟨k,t,by omega,ht,hf,he.trans het⟩

theorem Family.high (h : Family x r) (hm : 56 ≤ m) : ∃ a, 18 ≤ val r a := by
  apply Classical.byContradiction
  intro hn
  have hl (i : Fin 13) : val r i ≤ 17 := by
    have he : ¬18 ≤ val r i := fun e => hn ⟨i,e⟩
    omega
  have ht := sum_mono (g := fun _ => 17) hl
  rw [h.double_count,sum_const] at ht
  omega

theorem Family.pair (h : Family x r) (hm : 56 ≤ m)
    (sign : _root_.Orchard.Sign K) (cover : _root_.Orchard.Covers20) :
    ∃ a b, 18 ≤ val r a ∧ 18 ≤ val r b ∧ a ≠ b := by
  have hi (i : Fin 13) : val r i ≤ 17 + 2 * bit (18 ≤ val r i) := by
    have hs := h.bound19 sign cover i
    by_cases e : 18 ≤ val r i
    · rw [bit_yes e]; omega
    · rw [bit_no e]; omega
  have ht := sum_mono (g := fun i => 17 + 2 * bit (18 ≤ val r i)) hi
  rw [h.double_count, sum_add (fun _ => 17) (fun i => 2 * bit (18 ≤ val r i)),
      sum_const, sum_mul] at ht
  apply of_two (p := fun i => 18 ≤ val r i)
  change 2 ≤ sum (fun i => bit (18 ≤ val r i))
  omega

theorem full_pair_of_56 (sign : _root_.Orchard.Sign K) (cover : _root_.Orchard.Covers20)
    {c : Fin m → Circle K} (h : Valid x c) (hm : 56 ≤ m) :
    ∃ (n : Nat) (s : Fin 13 → Fin n → Prop) (a b : Fin 13),
      m ≤ n ∧ n ≤ 61 ∧ Family x s ∧ Full x s ∧
      Extends (fun i j => On (x i) (c j)) s ∧ a ≠ b ∧
      (val s a = 18 ∨ val s a = 19) ∧ (val s b = 18 ∨ val s b = 19) := by
  obtain ⟨n,s,hn,hs,hf,he⟩ := (from_circles h).saturate
  obtain ⟨a,b,ha,hb,hab⟩ := hs.pair (by omega) sign cover
  have h₁ := hs.bound19 sign cover a
  have h₂ := hs.bound19 sign cover b
  exact ⟨n,s,a,b,hn,hs.bound61 sign cover,hs,hf,he,hab,by omega,by omega⟩

#print axioms Family.saturate
#print axioms Family.pair
#print axioms full_pair_of_56
end Circles.General
