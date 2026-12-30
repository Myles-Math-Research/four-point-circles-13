/- SPDX-License-Identifier: MIT -/
import CirclesLedger
import searchSpan

namespace Circles.Masks
open Lean.Grind
open Space

/-- The three outcomes of the exact arithmetic after the two projections
    have been matched. The tests refer to the relabelled determinants. -/
def Branch (K : Type) [Coord K] (Z : Cell → Prop) : Prop :=
  (∃ S, full_star S ∧ ∀ r, S r → Z r) ∨ Listed Z ∨
  ∃ (m : Nat) (D : Events.Chart K 715 m) (x : K), Events.Certificate D ∧
    D.allowed x ∧ Z = Events.support D x ∧ Listed D.fixed ∧
    ∀ f, Listed (Events.extra D f)

theorem branch_cases {K : Type} [Coord K] {Z : Cell → Prop} (h : Branch K Z) :
    (∃ S, full_star S ∧ ∀ r, S r → Z r) ∨ Listed Z := by
  rcases h with u | u | ⟨m,D,x,c,hx,rfl,base,others⟩
  · exact .inl u
  · exact .inr u
  right
  rcases Events.support_cases c x hx with eq | ⟨f,eq⟩
  · rw [eq]
    exact base
  · rw [eq]
    exact others f

/-- Input from the matching of the two projections. The field structure
    used for projective geometry is kept separate from the arithmetic
    interface for polynomial evaluation. -/
def Matched {K : Type} [Field K] (C : Coord K) (Q : Idx → Vec K) (i j : Idx) : Prop :=
  ∃ f, LabelMap f ∧ (f 12 = i ∨ f 12 = j) ∧
    @Branch K C (fun r => zeroRow (fun u => Q (f u)) (row r))

theorem matched_hit {K : Type} [Field K] {C : Coord K} {Q : Idx → Vec K} {i j : Idx}
    (q : NormalizedPair Q i j) (cover : Matched C Q i j) : Ledger.Hit Q i j := by
  obtain ⟨f,hf,ha,hb⟩ := cover
  refine ⟨f,hf,ha,?_⟩
  rcases @branch_cases K C _ hb with ⟨S,hs,he⟩ | listed
  · have lines : noLines (fun a => Q (f a)) := by
      intro a b c ht
      apply q.lines
      simp only [distinct3,Ne,hf.eq]
      exact ht
    have high : High (fun k => Q (f k)) 12 := by
      unfold High
      rw [(permute_only hf q.lines).2 12]
      rcases ha with e|e
      · rw [e]; exact q.highA
      · rw [e]; exact q.highB
    exact (reject_star lines high hs he).elim
  · exact listed

/-- All chart and factorization data still have to be provided by the
    projection calculation. There is no bound on planes in this hypothesis. -/
def ProjectionCover (K : Type) [Field K] (C : Coord K) : Prop :=
  ∀ (Q : Idx → Vec K) (i j : Idx), NormalizedPair Q i j → Matched C Q i j

theorem covered {K : Type} [Field K] {C : Coord K}
    (cover : ProjectionCover K C) : Ledger.Coverage K :=
  fun Q i j q => matched_hit q (cover Q i j q)

theorem covered_pair {K : Type} [Field K] {C : Coord K}
    (cover : ProjectionCover K C) : Main.PairBound K 53 :=
  Ledger.pair_bound (covered cover)

#print axioms branch_cases
#print axioms matched_hit
#print axioms covered
#print axioms covered_pair
end Circles.Masks

