/- SPDX-License-Identifier: MIT
Pure-kernel alternative to globalFD.lean. Import exactly one of the
two entry points. Both export the same mixed direction theorem.
-/
import globalPure

namespace Circles.Space.Retained.FD
open Lean.Grind

theorem coverage {K : Type} [Field K] [IsCharP K 0] : Branch fd K true false :=
  Sym.pure_coverage

#print axioms coverage
end Circles.Space.Retained.FD

