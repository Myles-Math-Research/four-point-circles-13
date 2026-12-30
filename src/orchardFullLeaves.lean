-- SPDX-License-Identifier: MIT
import orchardMass
import orchardLeaves18
import orchardLeaves19
import classifyParity
namespace Orchard.Orbit
open Classify.Twelve
open Classify.Parity

theorem all_odd (e : Nat) (g : G) (s : g.Sublist pairs) (h : Good e g) :
    g ∈ oddGraphs e :=
  (odd_mem _ _).mpr ⟨s,h.1,h.2.2.2⟩

theorem cover18 {xs : List Triple} (pk : Packing xs) (hn : xs.length = 18) :
    ∃ t ∈ leaves18, ∃ p : V → V, Iso t.1 (leave xs) p := by
  have m := packing_mem pk
  rw [hn] at m
  have h : check 12 (oddGraphs 12).length leaves18 = true := by
    rw [counts.2.2]
    exact checked18
  exact coverage h (all_odd 12) _ m

theorem cover19 {xs : List Triple} (pk : Packing xs) (hn : xs.length = 19) :
    ∃ t ∈ leaves19, ∃ p : V → V, Iso t.1 (leave xs) p := by
  have m := packing_mem pk
  rw [hn] at m
  have h : check 9 (oddGraphs 9).length leaves19 = true := by
    rw [counts.2.1]
    exact checked19
  exact coverage h (all_odd 9) _ m

#print axioms cover18
#print axioms cover19
end Orchard.Orbit

