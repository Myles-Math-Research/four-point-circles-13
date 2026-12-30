/- SPDX-License-Identifier: MIT -/
import compatRawIdentity
namespace Circles.Space.Retained.KId
open Classify.Twelve
set_option maxRecDepth 24000

def part (m : Model) (r : V) (i n : Nat) :=
  (((m.ids r).drop i).take n).all (m.idCheck r)

def chart (m : Model) := (List.finRange 12).all fun r =>
  (m.ids r).all (m.idCheck r)

theorem cat {m : Model} {r : V} {i k l : Nat}
    (h : part m r i k = true) (h' : part m r (i+k) l = true) :
    part m r i (k+l) = true := by
  unfold part at *
  rw [List.take_add,List.drop_drop,List.all_append,h,h']
  rfl

theorem row {m : Model} {r : V} {n : Nat} (h : part m r 0 n = true)
    (hn : (m.ids r).length ≤ n) : (m.ids r).all (m.idCheck r) = true := by
  unfold part at h
  rw [List.drop_zero,List.take_of_length_le hn] at h
  exact h

theorem slots : List.finRange 12 = [0,1,2,3,4,5,6,7,8,9,10,11] := by decide +kernel

end Circles.Space.Retained.KId

