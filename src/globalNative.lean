/- SPDX-License-Identifier: MIT
This one Boolean evaluation uses native_decide. All soundness
lemmas are proved separately.
-/
import globalMixed

namespace Circles.Space.Retained.FD

theorem exhaustive : mixedCheck = true := by native_decide

#print axioms exhaustive
end Circles.Space.Retained.FD

