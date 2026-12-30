/- SPDX-License-Identifier: MIT
   Two actual rows from the full certificate file. These sample checks
   use kernel reduction. The remaining rows are run by globalReplay.lean. -/
import globalPack
namespace Circles.GlobalPack
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

-- Row 1421 of the ASCII-sorted distinct inputs.
def tightInput : Family := [2059, 163, 579, 15, 297, 537, 281, 225, 705, 897, 113, 305, 2193, 785, 325, 202, 330, 394, 90, 154, 282, 450, 2370, 2578, 210, 338, 402, 294, 150, 2632, 456, 216, 344, 408, 736, 2496, 816, 464, 172, 2596, 2244, 212, 2324]
def tightCert : Cert := (.cover [[2193], [325], [2578], [294], [2632], [172], [2596], [2324], [2059, 15], [163, 225], [579, 705], [736], [897, 785], [537, 281], [297, 305], [113], [816], [2244, 2496], [2370, 330, 450, 338], [150, 212, 210], [202, 90, 154, 216], [394, 282, 402, 408], [456, 344, 464]])
theorem tightUpper : Bounded tightInput 23 :=
  sound (z:=tightCert) (by decide +kernel)
#print axioms tightUpper

-- Row 12283 of the ASCII-sorted distinct inputs.
def splitInput : Family := [777, 1065, 105, 1097, 2577, 1105, 1035, 75, 1043, 579, 1091, 45, 533, 293, 549, 1121, 2584, 2136, 360, 1128, 2632, 3600, 2352, 2570, 330, 586, 1098, 3090, 562, 3586, 526, 1038, 278, 1046, 2070, 774, 1542, 2566, 102, 1314, 834, 1602, 540, 92, 1068, 588, 1556, 2580, 2132, 3332, 804, 1572, 2628, 3616]
def splitCert : Cert := (.branch 586 (.cover [[777], [2352], [562], [102], [1314], [3332], [293, 804, 549], [45, 1068, 1065], [360, 330], [278, 774], [834, 579, 1602], [1572, 3616], [105, 1128, 1121, 1097], [1105, 1043, 1091], [75, 1035, 1098], [1038, 1046, 1542], [3090, 3586, 3600], [2577, 533, 2580], [1556, 540], [2070, 2566], [526, 2570], [2584, 2136, 2632], [92, 588], [2132, 2628]]) (.cover [[777], [2352], [562], [102], [1314], [3332], [360, 105, 1128], [293, 45, 549], [804, 774], [278, 2070, 1046], [2136, 92, 2132], [2628, 2566, 2580], [2577, 533], [2584, 540], [3090, 1043], [1105, 1091, 1121, 1097], [1065, 1035], [1038, 1068], [3600, 3586, 3616], [1542, 1556, 1572]]))
theorem splitUpper : Bounded splitInput 24 :=
  sound (z:=splitCert) (by decide +kernel)
#print axioms splitUpper

def tightPacking : Family := [2193,325,2578,294,2632,172,2596,2324,2059,163,579,736,897,537,297,113,816,2244,2370,150,202,282,464]

/-- Sharp in the relaxation only. No geometric realization is asserted. -/
theorem tightLower : ¬ Bounded tightInput 22 := by
  intro h
  have hs : tightPacking.all (fun t => tightInput.contains t) = true := by decide +kernel
  have hm : tightPacking ⊆ tightInput := by
    intro x hx
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hs x hx)
  have ft : feasible tightPacking := by unfold feasible; decide +kernel
  have bound := h tightPacking hm ft
  exact (by decide : ¬tightPacking.length ≤ 22) bound

#print axioms tightLower

end Circles.GlobalPack

