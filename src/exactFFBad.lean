/- SPDX-License-Identifier: MIT
  Nonvanishing polynomials shared by every root of a free model. -/
import CirclesTable
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve Audit.Rows

def Model.bad : Model → List Int
  | .c18_4701 => [0,1,6,16,25,24,14,4]
  | .c18_9772 | .c19_491 => [0,-2,-5,0,5,2]
  | .c19_488 => [0,4,14,24,25,16,6,1]
  | _ => [1]

set_option synthInstance.maxSize 4096
local instance appDec (T : List Tri) (a b c : V) :
    Decidable (Orchard.Appears T a b c) := by
  change Decidable ((a,b,c) ∈ T ∨ (b,a,c) ∈ T ∨ (a,c,b) ∈ T ∨
    (c,a,b) ∈ T ∨ (b,c,a) ∈ T ∨ (c,b,a) ∈ T)
  infer_instance
local instance dec3 (a b c : V) : Decidable (distinct3 a b c) := by
  unfold distinct3; infer_instance

variable {K : Type} [Field K] {m : Model} {t : K}

def det (m : Model) (t : K) (i j k : V) :=
  d3 (m.points t i) (m.points t j) (m.points t k)

private theorem ne (h : m.admissible t) (i j k : V)
    (ht : distinct3 i j k)
    (hx : ¬ (Orchard.Appears m.table i j k ∨ (i ∈ m.extra ∧ j ∈ m.extra ∧ k ∈ m.extra))) :
    det m t i j k ≠ 0 := fun e => hx ((h.2 i j k ht).mp e)

set_option maxHeartbeats 1500000
theorem Model.free_bad_ne (hf : m.free = true) (h : m.admissible t) :
    ev m.bad t ≠ 0 := by
  cases m <;> first | contradiction | skip
  case c18_4701 =>
    have h0 := ne h 8 10 11 (by decide +kernel) (by decide +kernel)
    have eq : det .c18_4701 t 8 10 11 =
        -(t^3) * ev Model.c18_4701.bad t := by
      simp [det,Model.points,C18_4701.table,Model.bad,d3,d2,ev,show (8:V).val=8 from rfl,show (10:V).val=10 from rfl,show (11:V).val=11 from rfl]
      grind
    grind
  case c18_9772 =>
    have h0 := ne h 0 6 9 (by decide +kernel) (by decide +kernel)
    have h1 := ne h 9 10 11 (by decide +kernel) (by decide +kernel)
    have eq : det .c18_9772 t 0 6 9 * det .c18_9772 t 9 10 11 =
        4*(1+t) * ev Model.c18_9772.bad t := by
      simp [det,Model.points,C18_9772.table,Model.bad,d3,d2,ev,show (6:V).val=6 from rfl,show (9:V).val=9 from rfl,show (10:V).val=10 from rfl,show (11:V).val=11 from rfl]
      grind
    grind
  case c19_488 =>
    have h0 := ne h 0 1 9 (by decide +kernel) (by decide +kernel)
    have h1 := ne h 4 9 10 (by decide +kernel) (by decide +kernel)
    have eq : det .c19_488 t 0 1 9 * det .c19_488 t 4 9 10 =
        -(t^4) * ev Model.c19_488.bad t := by
      simp [det,Model.points,C19_488.table,Model.bad,d3,d2,ev,show (9:V).val=9 from rfl,show (4:V).val=4 from rfl,show (10:V).val=10 from rfl]
      grind
    grind
  case c19_491 =>
    have h0 := ne h 0 5 8 (by decide +kernel) (by decide +kernel)
    have h1 := ne h 1 4 6 (by decide +kernel) (by decide +kernel)
    have h2 := ne h 2 3 7 (by decide +kernel) (by decide +kernel)
    have eq : det .c19_491 t 0 5 8 * det .c19_491 t 1 4 6 * det .c19_491 t 2 3 7 =
        -1 * ev Model.c19_491.bad t := by
      simp [det,Model.points,C19_491.table,Model.bad,d3,d2,ev,show (5:V).val=5 from rfl,show (8:V).val=8 from rfl,show (4:V).val=4 from rfl,show (6:V).val=6 from rfl,show (3:V).val=3 from rfl,show (7:V).val=7 from rfl]
      grind
    grind

#print axioms Model.free_bad_ne
end Circles.Space.Retained
