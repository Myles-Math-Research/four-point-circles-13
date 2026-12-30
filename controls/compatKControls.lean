/- SPDX-License-Identifier: MIT
   One clean row and deliberately changed rows. The controls themselves
   run through the kernel without invoking any fast-check module. -/
import compatDDPure
namespace Circles.Space.Retained.DD.PureControls
open Circles.P5

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def A : Mark := (.c18_1673,0)
def atRoot := atFour A 0 1 2 3
def inv : Z × Z := ((-1,9,2,0,0),(5,0,0,0,0))
def changed : Z × Z := ((-1,9,2,0,0),(6,0,0,0,0))
def e : MatchRow := ⟨A,A,[0,1,2,3,4,5,6],[0,1],[1],[-1,1,-2,1]⟩
def Q := evaluate A atRoot inv

theorem tag_tests : (KTag.clear (label 78) (label 78),
    KTag.clear (label 78) (label 75)) = (false,true) := by decide +kernel

theorem entry_tests : (A.1.idCheck A.2 (0,1,2,3,78),
    A.1.idCheck A.2 (0,1,2,3,75)) = (true,false) := by decide +kernel

theorem parameter_tests : (leftOK A Q,leftOK A (evaluate A atRoot changed)) =
    (true,false) := by decide +kernel

theorem row_tests : (rightOK A Q e,rightOK A Q {e with U := [1,1]},
    rightOK A Q {e with V := []},rightOK A Q {e with g := [-2,1,-2,1]}) =
    (true,false,false,false) := by decide +kernel

open Signature

theorem alteredTotal : (allow e0 e0,allow e0 (e0.1,e0.2.1+1,e0.2.2)) =
    (true,false) := by decide +kernel

theorem omitted : ¬ slide expand shortlist [] 0 1 0 0 := by decide +kernel

theorem changedLabel :
    localKey [(0,1,2,3,78)] 0 ≠ localKey [(0,1,2,3,75)] 0 := by decide +kernel

theorem changedPoint :
    localKey [(0,1,2,3,78)] 0 ≠ localKey [(1,2,3,4,78)] 0 := by decide +kernel

#print axioms alteredTotal
#print axioms omitted
#print axioms changedLabel
#print axioms changedPoint
#print axioms tag_tests
#print axioms entry_tests
#print axioms parameter_tests
#print axioms row_tests
end Circles.Space.Retained.DD.PureControls



