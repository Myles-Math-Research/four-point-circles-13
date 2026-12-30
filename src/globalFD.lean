/- SPDX-License-Identifier: MIT
Mixed branch. The only native step is in globalNative.lean.
-/
import globalNative
import globalValidation

namespace Circles.Space.Retained.FD
open Lean.Grind

theorem coverage {K : Type} [Field K] [IsCharP K 0] : Branch fd K true false :=
  checker_sound exhaustive

#print axioms coverage
end Circles.Space.Retained.FD

