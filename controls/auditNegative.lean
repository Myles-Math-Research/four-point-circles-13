-- SPDX-License-Identifier: MIT
import auditScreen
namespace Audit.Screen.Negative
def algebra (coeff : Nat) : Entry :=
  (0x67957848947b38a35628b26a24523717a15914613b09a06805b034012,
   .alg 0xa091791548806b2723b4b051361435f52400123412340 0x20020000 coeff
     [0x80000138a,0x830001578])
def signs (len : Nat) : Entry :=
  (0x78a59a56847946b38b36727b26924523a19b16a148135089057034012,
   .sign len 0x78a0259a015680b56809568014790664b0564b0146b0946b0183b0583b0238b0938b026370427b0827b03629056290142506245062450323a0791b0491b0319b0619b0416a0331508315021350a135091350813506809158091308915089130571a0571805716057133041630412034190341703415102360123a01234)
set_option maxHeartbeats 4000000
theorem controls :
    valid 19 (algebra 1) = true ∧
    valid 19 (algebra 0) = false ∧
    valid 19 (algebra 2) = false ∧
    valid 19 (signs 50) = true ∧
    valid 19 (signs 49) = false ∧
    valid 19 ((signs 50).1,(algebra 1).2) = false := by
  decide +kernel
#print axioms controls
end Audit.Screen.Negative
