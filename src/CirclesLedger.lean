/- SPDX-License-Identifier: MIT -/
import Circles
import CirclesRatios
import searchChoice
import compatLink

/- Conditional geometric interface.  The finite list is checked by Lean.
   Exhaustion of normalized pairs by the list is a separate obligation. -/
namespace Circles.Ledger
open Lean.Grind Space

variable {K : Type} [Field K] {Q R : Idx → Vec K} {i j : Idx}

/-- In the ledger's convention label 12 is the first anchor. The two
    projections may be exchanged. The same bijection, from ledger labels to
    configuration labels, must transport all 715 determinant tests. -/
def Hit (Q : Idx → Vec K) (i j : Idx) : Prop :=
  ∃ f : Idx → Idx, LabelMap f ∧ (f 12 = i ∨ f 12 = j) ∧
    Masks.Listed (fun r => zeroRow (fun k => Q (f k)) (row r))

/-- The external coverage claim. No conclusion on the number of planes is
    built into this predicate. -/
def Coverage (K : Type) [Field K] : Prop :=
  ∀ (Q : Idx → Vec K) (i j : Idx), NormalizedPair Q i j → Hit Q i j

/-- A reconstruction may change the coordinates and the labeling at once.
    It suffices that its ordered four-point tests coincide after relabeling. -/
theorem of_model {f : Idx → Idx} (hf : LabelMap f) (ha : f 12 = i ∨ f 12 = j)
    (hm : det_map R Q f) (hr : Masks.Listed (fun r => zeroRow R (row r))) :
    Hit Q i j := by
  refine ⟨f,hf,ha,?_⟩
  have eq : (fun r => zeroRow (fun k => Q (f k)) (row r)) =
      (fun r => zeroRow R (row r)) := by
    funext r
    exact propext (hm (row r).1 (row r).2.1 (row r).2.2.1 (row r).2.2.2).symm
  rw [eq]
  exact hr

theorem bound (h : noLines Q) (hit : Hit Q i j) : planes Q ≤ 53 := by
  obtain ⟨f,hf,_,hm⟩ := hit
  have nl : noLines (fun k => Q (f k)) := by
    intro a b c hn
    apply h
    simp only [distinct3,Ne,hf.eq]
    exact hn
  have hh := Masks.plane_bound _ nl hm
  rw [count715 _ nl] at hh
  change planes (fun k => Q (f k)) ≤ 53 at hh
  rw [(permute_only hf h).1] at hh
  exact hh

theorem pair_bound (hc : Coverage K) : Main.PairBound K 53 :=
  fun _ _ _ h hn hi hj =>
    reduce_normalized 53 (fun Q x y p => bound p.lines (hc Q x y p)) h hn hi hj

#print axioms of_model
#print axioms bound
#print axioms pair_bound
end Circles.Ledger
