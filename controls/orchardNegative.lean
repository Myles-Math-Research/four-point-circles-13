-- SPDX-License-Identifier: MIT
-- Small mutation tests, independent of the coverage theorems.
import orchardPrefix19_5
namespace Orchard.Stage.Negative
open Orchard.Orbit
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

def badCap : Certificate :=
  (graph19_0.1,graph19_0.2.1,graph19_0.2.2.1,graph19_0.2.2.2 + 1)

theorem cap_rejected : valid 9 badCap = false := by decide +kernel

def firstCode : Nat := 946091304816120697410874543177728
def test (w : List Nat) : Bool :=
  allSteps graph19_5.1 kids19_5_0
    ((starPaths graph19_5.1 s19_5_1 0xba8765432109 10).take 1) w

theorem original : test [firstCode] = true := by decide +kernel
theorem wrongInverse : test [firstCode ^^^ (1 <<< 62)] = false := by decide +kernel
theorem missing : test [] = false := by decide +kernel

#print axioms cap_rejected
#print axioms wrongInverse
end Orchard.Stage.Negative

