/- SPDX-License-Identifier: MIT -/
import searchCases

namespace Circles.Space.Retained
open Classify.Twelve

def fetch (p : List V) (r : V) : V := p[r.val]?.getD r

def sort3 (a b c : V) : Tri :=
  if a < b then
    if b < c then (a,b,c) else if a < c then (a,c,b) else (c,a,b)
  else
    if a < c then (b,a,c) else if b < c then (b,c,a) else (c,b,a)

def preserves (T : List Tri) (p : List V) : Bool :=
  decide (((List.finRange 12).map (fetch p)).Nodup) &&
  T.all fun t => T.contains (sort3 (fetch p t.1) (fetch p t.2.1) (fetch p t.2.2))

def checkMoves (T : List Tri) (R : List V) (M : List (List V)) : Bool :=
  (M.all (preserves T)) && (List.finRange 12).all (fun r =>
    R.contains r || M.any fun p => R.any fun s => fetch p s == r)

def moves (T : List Tri) (R : List V) : Prop :=
  ∀ r : V, ∃ s ∈ R, ∃ g : V → V, g s = r ∧ Function.Injective g ∧
    ∀ a b c, (a,b,c) ∈ T → _root_.Orchard.Appears T (g a) (g b) (g c)

theorem preserves_sound {T : List Tri} {p : List V} (h : preserves T p = true) :
    Function.Injective (fetch p) ∧
      ∀ a b c, (a,b,c) ∈ T → _root_.Orchard.Appears T (fetch p a) (fetch p b) (fetch p c) := by
  obtain ⟨hn,hc⟩ := Bool.and_eq_true _ _ |>.mp h
  have hd := of_decide_eq_true hn
  constructor
  · intro u v he
    have hu : u.val < ((List.finRange 12).map (fetch p)).length := by simp
    have hv : v.val < ((List.finRange 12).map (fetch p)).length := by simp
    have hh := @List.Nodup.getElem_inj _ _ _ _ hd hu hv
    apply Fin.ext
    apply hh.mp
    simpa using he
  · intro a b c ht
    have e := List.contains_iff_mem.mp (List.all_eq_true.mp hc _ ht)
    simp only at e
    unfold sort3 at e
    unfold _root_.Orchard.Appears
    split at e <;> split at e <;> first | grind | split at e <;> grind

theorem checkMoves_sound {T : List Tri} {R : List V} {M : List (List V)}
    (h : checkMoves T R M = true) : moves T R := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp h
  intro r
  have e := List.all_eq_true.mp hb r (List.mem_finRange r)
  rcases (Bool.or_eq_true _ _).mp e with e|e
  · exact ⟨r,List.contains_iff_mem.mp e,id,rfl,fun _ _ h => h,fun _ _ _ h => Or.inl h⟩
  · obtain ⟨p,hp,he⟩ := List.any_eq_true.mp e
    obtain ⟨s,hs,hh⟩ := List.any_eq_true.mp he
    exact ⟨s,hs,fetch p,eq_of_beq hh,preserves_sound (List.all_eq_true.mp ha p hp)⟩

#print axioms checkMoves_sound
end Circles.Space.Retained

