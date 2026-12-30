-- SPDX-License-Identifier: MIT
import searchCoverageKernel
import auditFinal
namespace Audit.Screen
open Lean.Grind
theorem coverage (K : Type) [Field K] [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] :
    Circles.Space.Retained.Coverage K :=
  Circles.Space.Retained.full_coverage_kernel (final18 K) (final19 K)
#print axioms coverage
end Audit.Screen
