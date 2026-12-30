/- SPDX-License-Identifier: MIT -/
import searchJProof

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

namespace Discrete

deriving instance DecidableEq for Model

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem replay : allPairs = candidates := by native_decide

end Discrete

theorem Twins.Pairing.in_candidates {K : Type} [Field K] {P : Idx → Vec K}
    {i j : Idx} {T : Twins P i j} (H : T.Pairing)
    (hc : Reduction.Compatible H) (hord : T.ordered)
    (hl : T.left.m.free = false) (hr : T.right.m.free = false)
    (hb : IdBounds) (hs : IdSound K) :
    ((T.left.m,T.left.root),(T.right.m,T.right.root),H.sigma) ∈ candidates := by
  rw [← Discrete.replay]
  exact Discrete.membership (mark_mem hl T.left.mem) (mark_mem hr T.right.mem)
    hord H.order_mem (H.agree_of_ids hc hb hs)

#print axioms Discrete.replay
#print axioms Twins.Pairing.in_candidates
end Circles.Space.Retained

