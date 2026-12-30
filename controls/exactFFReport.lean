/- SPDX-License-Identifier: MIT
  Kernel counts and direct application of the two-free-model branch. -/
import exactFF
namespace Circles.FreeFree
open Lean.Grind Space Space.Retained

set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

theorem census :
    groups.length = 26 ∧
    (groups.map (fun b => b.rows.length)).sum = 3960 ∧
    ff.length = 111 ∧
    (ff.filter (fun r => r.g.isEmpty)).length = 37 ∧
    (ff.filter (fun r => !r.g.isEmpty)).length = 74 ∧
    (ff.all (fun r => decide (r.g.length ≤ 5))) = true := by
  decide +kernel

theorem small :
    (groups.all (fun b => b.rows.all (fun r =>
      decide (r.2.terms.length ≤ 2 ∧ r.2.rightPow ≤ 4 ∧ r.2.leftPow ≤ 1)))) = true := by
  decide +kernel

theorem verified {K : Type} [Field K] [IsCharP K 0]
    {P : Idx → Vec K} {i j : Idx} {T : Twins P i j} (H : T.Pairing)
    (hc : Reduction.Compatible H) (ho : T.ordered)
    (hl : T.left.m.free = true) (hr : T.right.m.free = true) :
    ∃ r ∈ ff, r.a = (T.left.m,T.left.root) ∧ r.b = (T.right.m,T.right.root) ∧
      (∀ s, r.sigma[s.val]? = some (H.perm s).val) ∧ ev r.V T.right.param ≠ 0 ∧
      T.left.param * ev r.V T.right.param = ev r.U T.right.param ∧
      ev r.g T.right.param = 0 :=
  complete H hc ho hl hr

#print axioms census
#print axioms small
#print axioms verified
end Circles.FreeFree
