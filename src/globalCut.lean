/- SPDX-License-Identifier: MIT
Groups of right frames excluded simultaneously by the same free model.
-/
import globalSymCheck
namespace Circles.Space.Retained.FD.Sym

abbrev Slice := Mark × Nat × List Frame

def sliceOK (d : Slice) : Bool :=
  let B := d.1
  let w := ((rows[d.2.1]?).map weights).getD []
  d.2.2.all fun f => reject B.1.modulus (matrix B) f w

def ValidSlices (d : List Slice) := ∀ e ∈ d, sliceOK e = true

end Circles.Space.Retained.FD.Sym

