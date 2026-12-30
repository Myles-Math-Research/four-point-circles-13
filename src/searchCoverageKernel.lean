/- SPDX-License-Identifier: MIT
   Combining the pure-kernel classifications with exact geometric screening. -/
import searchScreen
import classifyValid18
import classifyValid19
import orchardCover18
import orchardCover19

namespace Circles.Space.Retained
open Lean.Grind Classify.Keys Audit.Screen

theorem full_coverage_kernel {K : Type} [Field K]
    (h18 : Filtered K 18 keys18 retained18)
    (h19 : Filtered K 19 keys19 retained19) : Coverage K := by
  intro S hs hl
  rcases hl with hl|hl
  · exact single _root_.Orchard.Stage.covers18 (Kernel.row_length 18)
      Kernel.valid18 h18 kept18 hs hl
  · exact single _root_.Orchard.Stage.covers19 (Kernel.row_length 19)
      Kernel.valid19 h19 kept19 hs hl

#print axioms full_coverage_kernel
end Circles.Space.Retained

