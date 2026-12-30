-- SPDX-License-Identifier: MIT
import auditFinalBase
import auditRows
namespace Audit.Screen
open Lean.Grind

theorem final18 (K : Type) [Field K] [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] :
    conclusion K 18 Classify.Keys.keys18 retained18 :=
  finish18 residual18 screen18 (by decide +kernel) K

#print axioms final18

theorem final19 (K : Type) [Field K] [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [OrderedRing K] :
    conclusion K 19 Classify.Keys.keys19 retained19 :=
  finish19 residual19 screen19 (by decide +kernel) K

#print axioms final19
end Audit.Screen
