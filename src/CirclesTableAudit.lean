/- SPDX-License-Identifier: MIT -/
import CirclesBranches
import searchOrders

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def MatchRow.Structure (e : MatchRow) : Prop :=
  e.a.2 ∈ e.a.1.roots ∧ e.b.2 ∈ e.b.1.roots ∧
  e.a.1.key e.a.2 ≤ e.b.1.key e.b.2 ∧
  e.sigma.length = (e.a.1.blocks e.a.2).length ∧
  e.sigma.length = (e.b.1.blocks e.b.2).length ∧
  e.sigma.Nodup ∧ (∀ x ∈ e.sigma, x < (e.b.1.blocks e.b.2).length) ∧
  e.sigma.map (fun x => (e.b.1.sizes e.b.2)[x]?.getD 0) = e.a.1.sizes e.a.2

local instance (e : MatchRow) : Decidable e.Structure := by
  unfold MatchRow.Structure
  infer_instance

def MatchRow.check (e : MatchRow) : Bool := decide e.Structure

private theorem ff_ok : ff.all MatchRow.check = true := by decide +kernel
private theorem fd_ok : fd.all MatchRow.check = true := by decide +kernel
private theorem dd_ok : dd.all MatchRow.check = true := by decide +kernel

theorem lengths : ff.length = 111 ∧ fd.length = 85 ∧ dd.length = 160 ∧ allMatches.length = 356 :=
  by decide +kernel

theorem MatchRow.structure_ok {e : MatchRow} (h : e ∈ allMatches) : e.Structure := by
  have t : allMatches.all MatchRow.check = true := by
    rw [allMatches,List.all_append,List.all_append,ff_ok,fd_ok,dd_ok]
    rfl
  exact of_decide_eq_true (List.all_eq_true.mp t e h)

variable {K : Type} [Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}
    {H : T.Pairing} {e : MatchRow}

theorem MatchRow.same_sigma (he : e ∈ allMatches) (hv : e.Valid H) : e.sigma = H.sigma := by
  have eq := (MatchRow.structure_ok he).2.2.2.1
  rw [hv.1] at eq
  change e.sigma.length = (T.left.m.blocks T.left.root).length at eq
  have heq : H.sigma.length = (T.left.m.blocks T.left.root).length := by
    simp only [Twins.Pairing.sigma,List.length_map,List.length_finRange]
  apply List.ext_getElem?
  intro n
  by_cases h : n < (T.left.m.blocks T.left.root).length
  · exact (hv.2.2.1 ⟨n,h⟩).trans (H.sigma_at ⟨n,h⟩).symm
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

#print axioms lengths
#print axioms MatchRow.structure_ok
#print axioms MatchRow.same_sigma
end Circles.Space.Retained
