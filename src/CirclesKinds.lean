/- SPDX-License-Identifier: MIT -/
import searchCases
namespace Circles.Space.Retained

/-- These are the four models for which Model.condition is True. -/
def Model.free : Model → Bool
  | .c18_4701 | .c18_9772 | .c19_488 | .c19_491 => true
  | _ => false

end Circles.Space.Retained
