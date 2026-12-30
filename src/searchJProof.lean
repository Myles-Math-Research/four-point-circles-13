/- SPDX-License-Identifier: MIT -/
import searchMarks
import searchJCases
import CirclesJAgree

namespace Circles.Space.Retained.Discrete
open Lean.Grind Classify.Twelve

abbrev Tag := Model × V
abbrev Pair := Tag × Tag × List Nat

def bits (a b c d : Nat) := ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d) : Nat)

def indexed (R : List JRow) : List (Nat × JRow) :=
  R.map fun p => (bits p.1 p.2.1 p.2.2.1 p.2.2.2.1,p)

/-- The four-bit value is a lookup hint. Before rejecting a permutation the
    checker checks the actual four-image list, so correctness is independent
    of any injectivity or completeness property of the hints. -/
def keepRow (R : List (Nat × JRow)) (s : List Nat) (q : JRow) : Bool :=
  let a := s[q.1]?.getD 0
  let b := s[q.2.1]?.getD 0
  let c := s[q.2.2.1]?.getD 0
  let d := s[q.2.2.2.1]?.getD 0
  let k := bits a b c d
  R.all fun t =>
    t.1 != k || q.2.2.2.2 == t.2.2.2.2.2 ||
      !(decide (List.Perm [a,b,c,d] [t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1]))

def pairs (a b : Tag) : List Pair :=
  if a.1.key a.2 ≤ b.1.key b.2 then
    let R := indexed (b.1.ids b.2)
    let L := a.1.ids a.2
    let O := orders (a.1.sizes a.2) (b.1.sizes b.2)
    (O.filter fun s => L.all (keepRow R s)).map fun s => (a,b,s)
  else []

def allPairs : List Pair :=
  (marks false).flatMap fun a => (marks false).flatMap fun b => pairs a b

theorem checked {a b : Tag} {s : List Nat} (h : JAgree a b s) (q : JRow)
    (hq : q ∈ a.1.ids a.2) :
    keepRow (indexed (b.1.ids b.2)) s q = true := by
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  have ha := h q hq p hp
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,beq_iff_eq]
  by_cases he : q.2.2.2.2 = p.2.2.2.2
  · exact Or.inl (Or.inr he)
  · exact Or.inr (fun g => he (ha g))

theorem membership {a b : Tag} {s : List Nat}
    (ha : a ∈ marks false) (hb : b ∈ marks false)
    (ho : a.1.key a.2 ≤ b.1.key b.2)
    (hs : s ∈ orders (a.1.sizes a.2) (b.1.sizes b.2)) (hj : JAgree a b s) :
    (a,b,s) ∈ allPairs := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  rw [pairs,ite_eq_left ho]
  exact List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs,List.all_eq_true.mpr (checked hj)⟩,rfl⟩

#print axioms membership
end Circles.Space.Retained.Discrete

