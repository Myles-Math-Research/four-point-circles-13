/- SPDX-License-Identifier: MIT -/
import CirclesReal
import CirclesProofFast
import CirclesSpace

namespace OMA.S_maximum_four_point_circles_in_the_plane

theorem main : IsGreatest {m : ℕ | Attainable m} 55 :=
  solution_iff.mp (Circles.Fast.answer complete_real)

theorem spatial : Circles.Space.SpatialMaximum ℝ 55 :=
  Circles.Space.spatial_max complete_real (Circles.Fast.pair53 ℝ)

#check main
#print axioms main
#print axioms spatial
end OMA.S_maximum_four_point_circles_in_the_plane
