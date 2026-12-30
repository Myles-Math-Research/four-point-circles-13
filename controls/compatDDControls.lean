/- SPDX-License-Identifier: MIT
   One clean row and deliberately changed rows. The controls themselves
   run through the kernel without invoking the native replay. -/
import compatDD
namespace Circles.Space.Retained.DD.Controls
open Circles.P5

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def A : Mark := (.c18_1673,0)
def atRoot := atFour A 0 1 2 3
def inv : Z × Z := ((-1,9,2,0,0),(5,0,0,0,0))
def changed : Z × Z := ((-1,9,2,0,0),(6,0,0,0,0))
def e : MatchRow := ⟨A,A,[0,1,2,3,4,5,6],[0,1],[1],[-1,1,-2,1]⟩
def Q := evaluate A atRoot inv

theorem tag_tests : (separate (label 78) (label 78),
    separate (label 78) (label 75)) = (false,true) := by decide +kernel

theorem entry_tests : (A.1.idCheck A.2 (0,1,2,3,78),
    A.1.idCheck A.2 (0,1,2,3,75)) = (true,false) := by decide +kernel

theorem parameter_tests : (leftOK A Q,leftOK A (evaluate A atRoot changed)) =
    (true,false) := by decide +kernel

theorem row_tests : (rightOK A Q e,rightOK A Q {e with U := [1,1]},
    rightOK A Q {e with V := []},rightOK A Q {e with g := [-2,1,-2,1]}) =
    (true,false,false,false) := by decide +kernel

#print axioms tag_tests
#print axioms entry_tests
#print axioms parameter_tests
#print axioms row_tests
end Circles.Space.Retained.DD.Controls

