import compatLedger
import searchRows

namespace Circles.Masks
open Lean.Grind

theorem compatible_neighbors : Masks.near = Space.near := rfl

theorem plane_bound {K : Type} [Field K] (P : Fin 13 → Space.Vec K)
    (H : Space.noLines P)
    (cover : Listed (fun r => Space.zeroRow P (Space.row r))) :
    count (fun r => Space.exactRow P (Space.row r)) ≤ 53 := by
  rw [Space.count715 P H, ← compatible_neighbors]
  exact listed_bound _ cover

#print axioms plane_bound
end Circles.Masks
