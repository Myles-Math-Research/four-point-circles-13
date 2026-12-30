/- SPDX-License-Identifier: MIT -/
import searchScreen
import classifyRowsValid
import classifyPack18
import classifyPack19

namespace Circles.Space.Retained
open Lean.Grind Classify.Keys Audit.Screen

theorem full_coverage {K : Type} [Field K]
    (h18 : Filtered K 18 keys18 retained18)
    (h19 : Filtered K 19 keys19 retained19) : Coverage K := by
  intro S hs hl
  rcases hl with hl|hl
  · exact single Classify.Pack.cover18 (row_length 18) valid18 h18 kept18 hs hl
  · exact single Classify.Pack.cover19 (row_length 19) valid19 h19 kept19 hs hl

#print axioms full_coverage
end Circles.Space.Retained

