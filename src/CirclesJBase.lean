/- SPDX-License-Identifier: MIT -/
import compatRecover
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

variable {K : Type} [Field K]

def jratio (n d : K) := (n^2 - n*d + d^2)^3 / (n*d*(n-d))^2

def Model.jval (m : Model) (r : V) (t : K) (a b c d : Nat) : K :=
  jratio (m.br r t d a * m.br r t c b) (m.br r t d b * m.br r t c a)

end Circles.Space.Retained
