/- SPDX-License-Identifier: MIT -/
import compatDDCore
import compatIdKernel
import compatTagKernel
namespace Circles.Space.Retained.KDD
open Lean.Grind
theorem branch {K : Type} [Field K] [IsCharP K 0] : Branch dd K false false := by
  apply branch_of KId.checked
  intro i j z hi hj ha hb
  exact P5.KTag.unique P5.KTag.checked hi hj ha hb

#print axioms branch
end Circles.Space.Retained.KDD

