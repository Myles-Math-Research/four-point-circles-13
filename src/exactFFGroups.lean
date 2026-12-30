-- SPDX-License-Identifier: MIT
import exactFFPart0
import exactFFPart1
import exactFFPart2
import exactFFPart3
import exactFFPart4
import exactFFPart5
import exactFFPart6
namespace Circles.FreeFree
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def groups : List Batch := [pair00,pair02,pair07,pair09,pair11,pair13,pair15,pair16,pair18,pair22,pair27,pair29,pair33,pair35,pair36,pair38,pair44,pair55,pair56,pair58,pair66,pair68,pair77,pair79,pair88,pair99]
theorem checked : ∀ b ∈ groups, b.ok := by
  intro b hb
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pair00_ok
  · exact pair02_ok
  · exact pair07_ok
  · exact pair09_ok
  · exact pair11_ok
  · exact pair13_ok
  · exact pair15_ok
  · exact pair16_ok
  · exact pair18_ok
  · exact pair22_ok
  · exact pair27_ok
  · exact pair29_ok
  · exact pair33_ok
  · exact pair35_ok
  · exact pair36_ok
  · exact pair38_ok
  · exact pair44_ok
  · exact pair55_ok
  · exact pair56_ok
  · exact pair58_ok
  · exact pair66_ok
  · exact pair68_ok
  · exact pair77_ok
  · exact pair79_ok
  · exact pair88_ok
  · exact pair99_ok
#print axioms checked
end Circles.FreeFree
