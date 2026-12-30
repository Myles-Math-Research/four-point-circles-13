/- SPDX-License-Identifier: MIT
   Small independent import and rejection tests for the large-integer check. -/
import exactReduced

namespace Circles.TwoCenters.Kernel
example : allReduced = true := reduced_table

-- Factor (1 + T) is present, even after dropping initial zero coefficients.
example : acceptsCode [1,1] (pack [0,0,1,1]) = true := by decide +kernel
example : acceptsCode [1,1] (pack [0,0,1,2]) = false := by decide +kernel
example : acceptsCode [-1,1] (pack [0,0,1,1]) = false := by decide +kernel
example : acceptsCode [0,1] (pack [0,0,1,1]) = false := by decide +kernel

-- A collision at the chosen integer base must fail the coefficient guard.
example : val [-(base:Int),1] = 0 := by decide +kernel
example : acceptsCode [] (pack [-(base:Int),1]) = false := by decide +kernel
example : acceptsCode [1,1] (pack [-(base:Int),1]) = false := by decide +kernel
example : Witness.zero [] [-(base:Int),1] = false := by decide +kernel
example : acceptsCode [] (pack [0,0,0]) = true := by decide +kernel

-- An extra trailing zero in g makes the degree guard conservative.
example : acceptsCode [1,1,0] (pack [1,1]) = false := by decide +kernel
example : Witness.zero [1,1,0] [1,1] = true := by decide +kernel

#print axioms Circles.TwoCenters.Kernel.reduced_table
end Circles.TwoCenters.Kernel
