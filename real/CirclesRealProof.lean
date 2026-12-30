/- SPDX-License-Identifier: MIT -/
import CirclesReal
import CirclesProof
import CirclesSpace

namespace OMA.S_maximum_four_point_circles_in_the_plane

theorem main : IsGreatest {m : ℕ | Attainable m} 55 :=
  solution_iff.mp (Circles.Proof.answer complete_real)

theorem spatial : Circles.Space.SpatialMaximum ℝ 55 :=
  Circles.Space.spatial_max complete_real (Circles.Proof.pair53 ℝ)

#check main
#print axioms main
#print axioms spatial
end OMA.S_maximum_four_point_circles_in_the_plane
