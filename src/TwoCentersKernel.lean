/- SPDX-License-Identifier: MIT
   A uniform bound for two centers of valence at least eighteen.
   All numerical evaluation hypotheses are explicit in this module. -/
import TwoCentersSafe
import searchPackTable
import sourcesModTable

namespace Circles.TwoCenters.Kernel
open Lean.Grind Space Space.Retained Space.Buckets Classify.Twelve

variable {K : Type} [Field K] [IsCharP K 0]

theorem remainder (hr : allReduced = true)
    (hf : Coarse.census 51 = true) (hg : Pack.Replayed) :
    Sync.Remaining K 53 := by
  intro P i j T H e n h hv hm
  have q := original_replay H h hv
  have a := good_of_all hr hm
  let s := (List.finRange 12).map T.sync
  let Q := inferred e T
  have eq : Sync.value s = T.sync := funext (Sync.coordinate T)
  have hz : ∀ t, eligible e s t = true → zeroRow Q t →
      zeroRow ((atIndex n).out T.right.param (Sync.value s)) t := by
    unfold eligible
    rw [eq]
    exact Reduced.propagate a hv q
  have bound : e.a.1.level + e.b.1.level +
      count (fun r => eligible e s (row r) = true ∧
        Events.single near (fun j => zeroRow Q (row j)) r) ≤ 53 + e.a.1.joint e.a.2 := by
    cases t : (atIndex n).fixed with
    | true =>
      obtain ⟨hc,ht,_⟩ := Reduced.specialize a t hv.2.2.2.2.2 (Sync.value s)
      exact Nat.le_trans (Coarse.checked hf hm t hc ht hz) (Nat.add_le_add_right (by decide : 51 ≤ 53) _)
    | false =>
      have hu : e.b.1.admissible T.right.param := by rw [hv.2.1]; exact T.right.allowed
      exact Pack.checkedFreeKernel hg hm t hu hz
  unfold eligible at bound
  rw [eq,hv.1,hv.2.1] at bound
  have anchors := T.tail_count h (labels_ok i T.left.labels) rfl
    (labels_ext i T.left.labels) q.det (Nat.le_refl _)
  rw [← q.count h]
  unfold Q at bound
  dsimp only at bound
  exact Nat.le_of_add_le_add_right (Nat.le_trans anchors bound)

#print axioms remainder
end Circles.TwoCenters.Kernel
