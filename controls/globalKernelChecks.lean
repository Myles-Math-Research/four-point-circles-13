/- SPDX-License-Identifier: MIT
Negative controls for frame indexing and order coverage.
These checks are independent of globalFDKernel.lean.
-/
import globalLink00

namespace Circles.Space.Retained.FD.Sym
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem missing_frame :
    scan (c10_0.1,[(s10_0_0.1,0,s10_0_0.2.2.tail)],[]) = false := by
  decide +kernel

theorem wrong_mark :
    scan (c10_0.1,[((.c18_1673,1),0,s10_0_0.2.2)],[]) = false := by
  decide +kernel

theorem missing_permutation :
    scan (c15_1.1,c15_1.2.1,
      [(l15_1_0.1,1,l15_1_0.2.2.tail),l15_1_6,l15_1_12,l15_1_18]) = false := by
  decide +kernel

theorem false_exclusion :
    sliceOK (l15_1_0.1,1,[classified (inputFrame 1) [0,2,3,5,4,1]]) = false := by
  decide +kernel

#print axioms all_valid
#print axioms ok_Cut00
#print axioms frame_reject
#print axioms grouped_order
#print axioms accepted_sound
#print axioms assembled
#print axioms missing_frame
#print axioms wrong_mark
#print axioms missing_permutation
#print axioms false_exclusion
end Circles.Space.Retained.FD.Sym

