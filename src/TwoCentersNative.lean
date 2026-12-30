/- SPDX-License-Identifier: MIT
   One evaluation for all 356 reduced-coordinate tables. -/
import TwoCentersSafe

namespace Circles.TwoCenters
theorem reduced_table : allReduced = true := by native_decide

#print axioms reduced_table
end Circles.TwoCenters
