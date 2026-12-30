/- SPDX-License-Identifier: MIT
   Exact four-point circle count and its projective counterpart.
   This import graph requires no native evaluation certificates. -/
import TwoCentersKernel
import exactReduced
import sourcesModKernel
import searchPackProof
import compatDDPure
import globalFDKernel
import exactFF
import auditCoverageKernel
import CirclesSpace

namespace Circles.Proof
open Lean.Grind Space Space.Retained Ellipse

theorem residual {K : Type} [Field K] [IsCharP K 0] : Sync.Remaining K 53 :=
  TwoCenters.Kernel.remainder TwoCenters.Kernel.reduced_table
    Coarse.verifiedKernel Buckets.Pack.verifiedFreeKernel

theorem pair53 (K : Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0] : Main.PairBound K 53 :=
  pair_of_branches (_root_.Audit.Screen.coverage K) FreeFree.complete
    FD.coverage KDD.branch (Sync.finish residual)

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0]

/-- Every finite family of qualifying circles has size at most 55. -/
theorem upper : Main.AtMost K 55 :=
  Main.upper_bridge (Space.upper_of_high (an := aniso) Main.sign
    Classify.Twenty.Kernel.covers20 (pair53 K))

/-- The maximum is attained. No general-position assumption is made. -/
theorem answer (hc : Complete K) : Main.Solution K 55 :=
  ⟨Ellipse.Audit.accepted hc, upper⟩

/-- The corresponding maximum for planes in projective three-space. -/
theorem space (hc : Complete K) : SpatialMaximum K 55 :=
  spatial_max hc (pair53 K)

set_option pp.fullNames true
#check @answer
#print axioms residual
#print axioms pair53
#print axioms upper
#print axioms answer
#print axioms space
end Circles.Proof
