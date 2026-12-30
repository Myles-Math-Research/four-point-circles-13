/- SPDX-License-Identifier: MIT
   Shorter replay with native compilation of the two classification stages. -/
import TwoCentersComplete
import CirclesCombined
import auditCoverageFast

namespace Circles.Fast
open Lean.Grind Space Space.Retained Ellipse

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0]

theorem pair53 (K : Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] : Main.PairBound K 53 :=
  checked_pair (_root_.Audit.Screen.coverage K) TwoCenters.tail53

/-- All thirteen distinct planar points, with no genericity assumptions. -/
theorem answer (hc : Complete K) : Main.Solution K 55 :=
  combined hc (_root_.Audit.Screen.coverage K) TwoCenters.tail53 (by decide)

set_option pp.fullNames true
#check @answer
#print axioms answer
end Circles.Fast
