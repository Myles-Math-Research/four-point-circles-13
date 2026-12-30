-- SPDX-License-Identifier: MIT
import classifyPack
namespace Orchard.Quick
open Classify.Twelve Classify.Twenty Classify.Pack
open Orchard.Orbit (G Iso)

def options (g : G) (e : Edge) : List (Nat × Triple) :=
  vs.filterMap fun k =>
    let t := ordered e.1 e.2 k
    if (sides t).all (avail g) then some (tag t,t) else none

def panel (g : G) (L : List Edge) : Panel :=
  (L.filter (avail g)).map fun e => (flag e,options g e)

def fastView (g : G) (ord : Nat) := panel g (sequence ord)

theorem ready {xs : List Triple} {f : V → V} {g : G}
    (hp : Packing xs) (iso : Iso g (leave xs) f) (L : List Edge) :
    Prepared xs f (panel g L) := by
  intro r hr
  obtain ⟨⟨i,j⟩,he,rfl⟩ := List.mem_map.mp hr
  obtain ⟨t,ht,hm⟩ := slot_live hp iso _ (List.mem_filter.mp he).2
  have hh : (i,j) ∈ footprint t := by rw [ordinary_foot ht.1]; exact hm
  refine ⟨t,ht,?_,tag_hit hh⟩
  have valid := (List.mem_filter.mp (choice_live hp iso ht)).2
  obtain ⟨k,_,eq⟩ := recover ht hh
  apply List.mem_filterMap.mpr
  exact ⟨k,List.mem_finRange _, by simp [← eq,valid]⟩

#print axioms ready
end Orchard.Quick

