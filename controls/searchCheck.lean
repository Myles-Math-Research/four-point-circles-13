/- SPDX-License-Identifier: MIT
A rational control for the strict "exactly four" convention. -/
import searchLift

namespace Circles.Space.Test
open Lean.Grind

def five (u : Point Rat) : Fin 5 → Vec Rat :=
  fun i => paraboloid ([(1,0),(0,1),(-1,0),(0,-1),u].get i)

theorem base (u : Point Rat) :
    NoThree (five u 0) (five u 1) (five u 2) := by
  change NoThree (paraboloid ((1:Rat),0)) (paraboloid (0,1)) (paraboloid (-1,0))
  unfold NoThree
  decide +kernel

/-- Moving the fifth point from the origin onto the same unit circle leaves
    the initial four-point determinant unchanged but invalidates exactness. -/
theorem strict_test :
    let P := five (0,0)
    let Q := five (3/5,4/5)
    zeroRow P (0,1,2,3) ∧ exactRow P (0,1,2,3) ∧
    zeroRow Q (0,1,2,3) ∧ ¬exactRow Q (0,1,2,3) := by
  intro P Q
  have hz : zeroRow P (0,1,2,3) := by unfold zeroRow P; decide +kernel
  have he : zeroRow Q (0,1,2,3) := by unfold zeroRow Q; decide +kernel
  refine ⟨hz,?_,he,?_⟩
  · apply (exact_iff (i:=0) (j:=1) (k:=2) (l:=3) (base (0,0))).mpr
    refine ⟨hz,?_⟩
    intro j h₀ h₁ h₂ h₃
    have e : j = 4 := by omega
    subst j
    decide +kernel
  · have rep : d4 (Q 0) (Q 1) (Q 2) (Q 4) = 0 := by unfold Q; decide +kernel
    exact discard_repeated (l:=3) (base _) (by decide) (by decide) (by decide) (by decide) rep

#print axioms strict_test
end Circles.Space.Test

