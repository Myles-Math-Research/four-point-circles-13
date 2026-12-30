/- SPDX-License-Identifier: MIT
Direct kernel checks for one rejected and one admitted direction bijection
on the same two marked charts. The admitted one is the first row of fd.
-/
import globalValidation

namespace Circles.Space.Retained.FD
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def A : Mark := (.c18_4701,1)
private def B : Mark := (.c18_1673,5)
private def s : List Nat := [0,2,3,5,4,1]
private def bad : List Nat := [0,1,2,3,4,5]
private def rs := (profiles[1]'(by decide)).2
private def headRow := fd[0]'(by decide)

theorem blocked_sample :
    blocked (matrix B) B.1.modulus bad rs = true := by decide +kernel
theorem alive_sample :
    blocked (matrix B) B.1.modulus s rs = false := by decide +kernel
theorem inverse_sample :
    approve A B s (pair (matrix B) B.1.modulus s 3) headRow = true := by decide +kernel
theorem bad_inverse :
    approve A B s (pair (matrix B) B.1.modulus s 3) {headRow with U := [1]} = false :=
  by decide +kernel

#print axioms blocked_sample
#print axioms alive_sample
#print axioms inverse_sample
#print axioms bad_inverse
end Circles.Space.Retained.FD

