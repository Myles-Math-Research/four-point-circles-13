-- SPDX-License-Identifier: MIT
-- Concrete malformed inputs rejected by the ordinary kernel checkers.
import classifyTerm19_6
import classifyKernelA0
import classifyValidBase

namespace Classify.Rejection
open Classify.Twelve Classify.Twenty Classify.Twenty.Kernel
open Classify.Pack.Term Orchard.Orbit Orchard.Stage
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

-- Increasing triples with a repeated edge.
theorem repeatedPair : Keys.Kernel.good 0 [(0,1,2),(0,1,3)] = false := by decide +kernel

-- Remove the first of four required witnesses for this normalized prefix.
theorem missingWitness :
    allChecked (paths back (fill accA0) accA0) [38627577610657,5829268685189,17994363949650] = false :=
  by decide +kernel

-- Toggle the first bit of the supplied inverse. All listed path indices
-- and permutation images are unchanged.
theorem damagedInverse :
    checkAll 19 reps19_6 (ends graph19_6.1 s19_6_0 [x23,x21,x22,x26,x27,x30,x33,x34,x35,x39,x41,x42,x45,x46,x47,x48,x51,x52,x53,x56,x57,x60])
      [897601266618025242805405420765184,
       946031570604878959687483233927168,
       897603330959217134008240874078208,
       946034113563812236567050488905729,
       946034113563812236567050488905728,
       946031570604878959687483233927169,
       946033020129367918289296434659328,
       897606125348747875175719852720128,
       946029254036194871840793474367488,
       946028160601750553760948493221889,
       897598617335015215849947586510848,
       946030703560683830640515748200449,
       897604674867979703523992293490688,
       946028160601750553760948493221888,
       897599559942977028908867350315008,
       946029254036194871840793474367489,
       946030703560683830640515748200448,
       946033020129367918289296434659329] = false :=
  by decide +kernel

#print axioms repeatedPair
#print axioms missingWitness
#print axioms damagedInverse
end Classify.Rejection
