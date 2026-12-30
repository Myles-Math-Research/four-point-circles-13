/- SPDX-License-Identifier: MIT
   A valid family attaining an upper bound contains every qualifying circle. -/
import EllipseDegrees

namespace Circles.Ellipse.Degrees

variable {K : Type} [Coord K] {m : Nat}
    {x : Fin 13 → Point K} {c : Fin m → Circle K}

/-- Use the universal upper bound to exclude any omitted qualifying circle. -/
theorem exhaustive (bound : Upper K m) (valid : Valid x c) (d : Circle K)
    (hr : d.rsq ≠ 0) (hc : count (fun i => On (x i) d) = 4) :
    ∃ j, c j = d := by
  apply Classical.byContradiction
  intro absent
  let more : Fin (m+1) → Circle K := Fin.cases d c
  have larger : Valid x more := by
    refine ⟨valid.1, ?_, ?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun _ => rfl
      · exact fun h => (absent ⟨_, h.symm⟩).elim
      · exact fun h => (absent ⟨_, h⟩).elim
      · exact fun h => congrArg Fin.succ (valid.2.1 _ _ h)
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hr, hc⟩
      | succ j => exact valid.2.2 j
  exact Nat.not_succ_le_self m (bound _ x more larger)

#print axioms exhaustive
end Circles.Ellipse.Degrees
