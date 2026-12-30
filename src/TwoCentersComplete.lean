/- SPDX-License-Identifier: MIT
   Specializing the uniform two-center proof to the verified data. -/
import TwoCentersEnd
import TwoCentersNative
import sourcesFixedNative
import searchFreeNative

namespace Circles.TwoCenters
open Lean.Grind Space Space.Retained Space.Buckets

theorem tail53 {K : Type} [Field K] [IsCharP K 0] : Sync.Remaining K 53 :=
  remainder reduced_table verified5 verifiedFree (by decide)

set_option pp.fullNames true
#print axioms tail53
end Circles.TwoCenters
