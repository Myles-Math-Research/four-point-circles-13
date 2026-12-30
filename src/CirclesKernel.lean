/- SPDX-License-Identifier: MIT -/
import CirclesLedger
import classifyKernel

/- The classification used here is checked entirely by the kernel.
   The exact-value theorem still takes an explicit coverage hypothesis. -/
namespace Circles.Kernel
open Lean.Grind Ellipse Main
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0]

theorem upper61 : AtMost K 61 := upper61_of_cover Classify.Twenty.Kernel.covers20

theorem interval61 (hc : Complete K) : Ellipse.Audit.Statement K 55 ∧ AtMost K 61 :=
  ⟨Ellipse.Audit.accepted hc, upper61⟩

theorem solution_of_pair (hc : Complete K) (hp : PairBound K 55) : Solution K 55 :=
  Main.solution_of_pair hc Classify.Twenty.Kernel.covers20 hp

theorem solution_of_coverage (hc : Complete K) (h : Ledger.Coverage K) : Solution K 55 := by
  fail_if_success exact interval61 hc
  exact Main.solution_of_strong_pair hc Classify.Twenty.Kernel.covers20 (Ledger.pair_bound h)

#print axioms upper61
#print axioms interval61
#print axioms solution_of_pair
#print axioms solution_of_coverage
end Circles.Kernel
