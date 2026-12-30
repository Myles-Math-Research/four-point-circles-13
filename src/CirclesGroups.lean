/- SPDX-License-Identifier: MIT -/
import CirclesClash

namespace Circles.Space.Retained.Sync
open Lean.Grind Classify.Twelve

structure Group where
  idx : Nat
  pos : Nat
  codes : List Nat
  kept : List (List V)

def Group.row (g : Group) : MatchRow :=
  allMatches[g.pos]?.getD ⟨(.c18_4701,0),(.c18_4701,0),[],[],[],[]⟩

def Group.rows (g : Group) : List (Nat × MatchRow × List V) :=
  g.kept.map (fun L => (g.idx,g.row,L))

def Group.check (g : Group) := verify g.row (all g.row) g.codes g.kept

variable {K : Type} [Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}
    {H : T.Pairing} {e : MatchRow}

theorem group_for {gs : List Group} (hp : (gs.map Group.pos).mergeSort =
    List.range allMatches.length) (he : e ∈ allMatches) : ∃ g ∈ gs, g.row = e := by
  obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem he
  have en : n ∈ List.range allMatches.length := List.mem_range.mpr hn
  rw [← hp] at en
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).subset en)
  subst n
  refine ⟨g,hg,?_⟩
  unfold Group.row
  rw [List.getElem?_eq_getElem hn]
  rfl

theorem cleared {gs : List Group}
    (hp : (gs.map Group.pos).mergeSort = List.range allMatches.length)
    (hc : gs.all Group.check = true) (q : NormalizedPair P i j)
    (he : e ∈ allMatches) (hv : e.Valid H) :
    ∃ n, (n,e,(List.finRange 12).map T.sync) ∈ gs.flatMap Group.rows := by
  obtain ⟨g,hg,rfl⟩ := group_for hp he
  have ok := List.all_eq_true.mp hc g hg
  have hy := survivor q hv ok (realized he hv)
  exact ⟨g.idx,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨_,hy,rfl⟩⟩⟩

#print axioms group_for
#print axioms cleared
end Circles.Space.Retained.Sync
