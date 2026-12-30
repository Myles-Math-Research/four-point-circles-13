/- SPDX-License-Identifier: MIT -/
import CirclesLoci
import CirclesRealProof

namespace CircleSets

/-- Exactly 55 circles are possible. Both the points and the circumferences
    are unordered sets. This counts the full family for each configuration. -/
theorem exactMaximum : ExactGeometricMaximum 55 :=
  from_statement OMA.S_maximum_four_point_circles_in_the_plane.main

#check exactMaximum
#print axioms exactMaximum
end CircleSets
