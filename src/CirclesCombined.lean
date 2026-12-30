/- SPDX-License-Identifier: MIT -/
import CirclesRemaining
import compatDD
import globalFD
import exactFF

set_option pp.fullNames true
namespace Circles.Space.Retained
open Lean.Grind Ellipse
variable {K : Type} [Field K] [IsCharP K 0]

theorem checked_pair {n : Nat} (cover : Coverage K)
    (tail : Sync.Remaining K n) : Main.PairBound K n :=
  pair_of_branches cover FreeFree.complete FD.coverage DD.branch (Sync.finish tail)

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem combined {n : Nat} (hc : Complete K) (cover : Coverage K)
    (tail : Sync.Remaining K n) (hn : n ≤ 55) :
    Main.Solution K 55 :=
  solution_of_branches hc cover FreeFree.complete FD.coverage DD.branch hn (Sync.finish tail)

#print axioms checked_pair
#print axioms combined
end Circles.Space.Retained
