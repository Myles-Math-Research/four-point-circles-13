/- SPDX-License-Identifier: MIT
Only the computation over the 2285 retained fixed-parameter maps is native.
The implication from this computation to a plane bound is in sourcesFixedTable. -/
import sourcesFixedTable
namespace Circles.Space.Buckets

theorem verified5 : census5 51 = true := by native_decide

#print axioms verified5
end Circles.Space.Buckets
