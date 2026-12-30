/- SPDX-License-Identifier: MIT
   Native computation is confined to the 100 retained free maps. -/
import searchFreeTable
namespace Circles.Space.Buckets

theorem verifiedFree : censusFree 53 = true := by native_decide

#print axioms verifiedFree
end Circles.Space.Buckets

