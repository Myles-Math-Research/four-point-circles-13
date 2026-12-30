/- SPDX-License-Identifier: MIT -/
import CirclesMapIndex
namespace Circles.Space.Retained.Sync
open Lean.Grind Classify.Twelve
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem group0_ok : group0.all Group.check = true := by decide +kernel
theorem group1_ok : group1.all Group.check = true := by decide +kernel
theorem group2_ok : group2.all Group.check = true := by decide +kernel
theorem group3_ok : group3.all Group.check = true := by decide +kernel
theorem group4_ok : group4.all Group.check = true := by decide +kernel
theorem group5_ok : group5.all Group.check = true := by decide +kernel
theorem group6_ok : group6.all Group.check = true := by decide +kernel
theorem group7_ok : group7.all Group.check = true := by decide +kernel
theorem group8_ok : group8.all Group.check = true := by decide +kernel
theorem group9_ok : group9.all Group.check = true := by decide +kernel
theorem group10_ok : group10.all Group.check = true := by decide +kernel
theorem group11_ok : group11.all Group.check = true := by decide +kernel
theorem group12_ok : group12.all Group.check = true := by decide +kernel
theorem group13_ok : group13.all Group.check = true := by decide +kernel
theorem group14_ok : group14.all Group.check = true := by decide +kernel
theorem group15_ok : group15.all Group.check = true := by decide +kernel
theorem group16_ok : group16.all Group.check = true := by decide +kernel
theorem group17_ok : group17.all Group.check = true := by decide +kernel
theorem group18_ok : group18.all Group.check = true := by decide +kernel
theorem group19_ok : group19.all Group.check = true := by decide +kernel
theorem group20_ok : group20.all Group.check = true := by decide +kernel
theorem group21_ok : group21.all Group.check = true := by decide +kernel
theorem group22_ok : group22.all Group.check = true := by decide +kernel
theorem group23_ok : group23.all Group.check = true := by decide +kernel
theorem group24_ok : group24.all Group.check = true := by decide +kernel
theorem group25_ok : group25.all Group.check = true := by decide +kernel
theorem group26_ok : group26.all Group.check = true := by decide +kernel
theorem group27_ok : group27.all Group.check = true := by decide +kernel
theorem group28_ok : group28.all Group.check = true := by decide +kernel
theorem group29_ok : group29.all Group.check = true := by decide +kernel
theorem group30_ok : group30.all Group.check = true := by decide +kernel
theorem group31_ok : group31.all Group.check = true := by decide +kernel
theorem group32_ok : group32.all Group.check = true := by decide +kernel
theorem group33_ok : group33.all Group.check = true := by decide +kernel
theorem group34_ok : group34.all Group.check = true := by decide +kernel
theorem group35_ok : group35.all Group.check = true := by decide +kernel
theorem group36_ok : group36.all Group.check = true := by decide +kernel
theorem group37_ok : group37.all Group.check = true := by decide +kernel
theorem group38_ok : group38.all Group.check = true := by decide +kernel
theorem group39_ok : group39.all Group.check = true := by decide +kernel
theorem group40_ok : group40.all Group.check = true := by decide +kernel
theorem group41_ok : group41.all Group.check = true := by decide +kernel
theorem group42_ok : group42.all Group.check = true := by decide +kernel
theorem group43_ok : group43.all Group.check = true := by decide +kernel
theorem group44_ok : group44.all Group.check = true := by decide +kernel

theorem all_ok : groups.all Group.check = true := by
  unfold groups
  simp only [List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    Bool.true_and,group0_ok,group1_ok,group2_ok,group3_ok,group4_ok,group5_ok,group6_ok,group7_ok,group8_ok,group9_ok,group10_ok,group11_ok,group12_ok,group13_ok,group14_ok,group15_ok,group16_ok,group17_ok,group18_ok,group19_ok,group20_ok,group21_ok,group22_ok,group23_ok,group24_ok,group25_ok,group26_ok,group27_ok,group28_ok,group29_ok,group30_ok,group31_ok,group32_ok,group33_ok,group34_ok,group35_ok,group36_ok,group37_ok,group38_ok,group39_ok,group40_ok,group41_ok,group42_ok,group43_ok,group44_ok]

theorem full_size : (groups.map (fun g => g.codes.length)).sum = 10468 := by decide +kernel

theorem retained_size : retained.length = 2385 := by
  unfold retained Group.rows
  rw [List.length_flatMap]
  simp only [List.length_map]
  decide +kernel

variable {K : Type} [Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}
    {H : T.Pairing} {e : MatchRow}

theorem inclusion (q : NormalizedPair P i j) (he : e ∈ allMatches) (hv : e.Valid H) :
    ∃ n, (n,e,(List.finRange 12).map T.sync) ∈ retained :=
  cleared positions all_ok q he hv

#print axioms all_ok
#print axioms full_size
#print axioms retained_size
#print axioms inclusion
end Circles.Space.Retained.Sync
