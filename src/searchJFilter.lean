/- SPDX-License-Identifier: MIT -/
import searchOrders
import compatJData

namespace Circles.Space.Retained
open Classify.Twelve

def JAgree (a b : Model × V) (sigma : List Nat) : Prop :=
  ∀ q ∈ a.1.ids a.2, ∀ p ∈ b.1.ids b.2,
    List.Perm [sigma[q.1]?.getD 0,sigma[q.2.1]?.getD 0,
      sigma[q.2.2.1]?.getD 0,sigma[q.2.2.2.1]?.getD 0]
      [p.1,p.2.1,p.2.2.1,p.2.2.2.1] → q.2.2.2.2 = p.2.2.2.2

end Circles.Space.Retained

