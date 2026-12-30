/- SPDX-License-Identifier: MIT
Only ten size patterns of left directions are needed. The partition into
frames is independent of every coordinate value.
-/
import globalGroups

namespace Circles.Space.Retained.FD.Sym
open Lean.Grind

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def groups (k : Nat) := tables[k]?.getD []

def sizes (A : Mark) := A.1.sizes A.2

def pattern (k : Nat) : List Nat :=
  match (sizes (markOf k)).length with
  | 6 => [1,2,2,2,2,2]
  | 7 => [1,1,1,2,2,2,2]
  | 8 => [1,1,1,1,1,2,2,2]
  | _ => []

def inputFrame (k : Nat) := ((rows[k]?).map frame).getD (0,0,0,[])

def recognizes (k : Nat) (s : List Nat) (g : Group) :=
  classified (inputFrame k) s == g.1 && g.2.contains s

def tableOK (k : Nat) :=
  (orders (sizes (markOf k)) (pattern k)).all fun s => (groups k).any (recognizes k s)

def shapesOK (k : Nat) := (marks false).all fun B =>
  sizes B == pattern k || (orders (sizes (markOf k)) (sizes B)).isEmpty

theorem shape_table : (List.range rows.length).all shapesOK = true := by decide +kernel

private theorem t0 : tableOK 0 = true := by decide +kernel
private theorem t1 : tableOK 1 = true := by decide +kernel
private theorem t2 : tableOK 2 = true := by decide +kernel
private theorem t3 : tableOK 3 = true := by decide +kernel
private def l4 := orders (sizes (markOf 4)) (pattern 4)
private def p4 (s : List Nat) := (groups 4).any (recognizes 4 s)
private theorem q0 : ((l4.drop 0).take 60).all p4 = true := by decide +kernel
private theorem q1 : ((l4.drop 60).take 60).all p4 = true := by decide +kernel
private theorem q2 : ((l4.drop 120).take 60).all p4 = true := by decide +kernel
private theorem q3 : ((l4.drop 180).take 60).all p4 = true := by decide +kernel
private theorem q4 : ((l4.drop 240).take 60).all p4 = true := by decide +kernel
private theorem q5 : ((l4.drop 300).take 60).all p4 = true := by decide +kernel
private theorem q6 : ((l4.drop 360).take 60).all p4 = true := by decide +kernel
private theorem q7 : ((l4.drop 420).take 60).all p4 = true := by decide +kernel
private theorem q8 : ((l4.drop 480).take 60).all p4 = true := by decide +kernel
private theorem q9 : ((l4.drop 540).take 60).all p4 = true := by decide +kernel
private theorem q10 : ((l4.drop 600).take 60).all p4 = true := by decide +kernel
private theorem q11 : ((l4.drop 660).take 60).all p4 = true := by decide +kernel

private theorem chain (n : Nat) (h : ((l4.drop n).take 60).all p4 = true)
    (hr : (l4.drop (n+60)).all p4 = true) : (l4.drop n).all p4 = true := by
  have z := List.take_append_drop 60 (l4.drop n)
  have q := congrArg (fun x => x.all p4) z
  simp only [List.all_append,List.drop_drop,h,hr,Bool.and_self] at q
  exact q.symm

private theorem t4 : tableOK 4 = true := by
  exact chain 0 q0 (chain 60 q1 (chain 120 q2 (chain 180 q3 (chain 240 q4 (chain 300 q5 (chain 360 q6 (chain 420 q7 (chain 480 q8 (chain 540 q9 (chain 600 q10 (chain 660 q11 (by decide +kernel))))))))))))
private theorem t5 : tableOK 5 = true := by decide +kernel
private theorem t6 : tableOK 6 = true := by decide +kernel
private theorem t7 : tableOK 7 = true := by decide +kernel
private theorem t8 : tableOK 8 = true := by decide +kernel
private theorem t9 : tableOK 9 = true := by decide +kernel

theorem tables_checked : (List.range rows.length).all tableOK = true := by
  change [0,1,2,3,4,5,6,7,8,9].all tableOK = true
  simp [t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]

theorem grouped_order {k : Nat} {B : Mark} {s : List Nat}
    (hk : k < rows.length) (hb : B ∈ marks false)
    (hs : s ∈ orders (sizes (markOf k)) (sizes B)) :
    sizes B = pattern k ∧ ∃ g ∈ groups k, classified (inputFrame k) s = g.1 ∧ s ∈ g.2 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp shape_table _ (List.mem_range.mpr hk)) _ hb
  have he : sizes B = pattern k := by
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact beq_iff_eq.mp h
    · rw [List.isEmpty_iff.mp h] at hs
      contradiction
  rw [he] at hs
  obtain ⟨g,hg,ok⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp tables_checked _ (List.mem_range.mpr hk)) _ hs)
  simp only [recognizes,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ok
  exact ⟨he,g,hg,ok⟩

#print axioms grouped_order
end Circles.Space.Retained.FD.Sym

