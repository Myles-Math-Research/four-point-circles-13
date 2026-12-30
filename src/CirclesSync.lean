/- SPDX-License-Identifier: MIT -/
import CirclesTableAudit

namespace Circles.Space.Retained.Sync
open Lean.Grind Classify.Twelve

def perms : Nat → List V → List (List V)
  | 0, _ => [[]]
  | n+1, L => L.flatMap fun x => (perms n (L.erase x)).map (x :: ·)

theorem perm_mem {X Y : List V} (h : X.Perm Y) : X ∈ perms Y.length Y := by
  rw [← h.length_eq]
  induction X generalizing Y with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    rw [List.length_cons,perms]
    have e := h.erase x
    rw [List.erase_cons_head] at e
    exact List.mem_flatMap.mpr ⟨x,h.subset List.mem_cons_self,List.mem_map.mpr ⟨xs,ih e,rfl⟩⟩

def choices : List (List V) → List (List V)
  | [] => [[]]
  | b :: bs => (perms b.length b).flatMap (fun x => (choices bs).map (x ++ ·))

theorem choices_mem {L R : List (List V)} (he : L.length = R.length)
    (h : ∀ k (hl : k < L.length) (hr : k < R.length), L[k].Perm R[k]) :
    L.flatten ∈ choices R := by
  induction L generalizing R with
  | nil =>
    have er : R=[] := List.eq_nil_of_length_eq_zero he.symm
    rw [er]
    exact List.mem_cons_self
  | cons a as ih =>
    cases R with
    | nil => simp at he
    | cons b bs =>
      have e : as.length = bs.length := Nat.succ.inj he
      have tail := ih e (fun k hl hr => h (k+1) (Nat.succ_lt_succ hl) (Nat.succ_lt_succ hr))
      exact List.mem_flatMap.mpr ⟨a,perm_mem (h 0 (by simp) (by simp)),
        List.mem_map.mpr ⟨as.flatten,tail,rfl⟩⟩

def original (e : MatchRow) := (e.a.1.blocks e.a.2).flatten

def aligned (e : MatchRow) :=
  e.sigma.map (fun n => (e.b.1.blocks e.b.2)[n]?.getD [])

def expansion (e : MatchRow) (ys : List V) : List V :=
  (List.finRange 12).map (fun x => if x = e.a.2 then e.b.2
    else ys[(original e).idxOf x]?.getD 0)

def all (e : MatchRow) := (choices (aligned e)).map (expansion e)

def value (xs : List V) (x : V) := xs[x.val]?.getD 0

variable {K : Type} [Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}
    {H : T.Pairing} {e : MatchRow}

theorem realized (he : e ∈ allMatches) (hv : e.Valid H) :
    (List.finRange 12).map T.sync ∈ all e := by
  have eq := MatchRow.same_sigma he hv
  have sep := hv.1
  have right := hv.2.1
  have mem : (original e).map T.sync ∈ choices (aligned e) := by
    unfold original aligned
    rw [List.map_flatten,sep,right,eq]
    refine choices_mem (by simp [Twins.Pairing.sigma]) ?_
    intro k hl hr
    have hk : k < (T.left.m.blocks T.left.root).length := by simpa using hl
    have hs : H.sigma[k]? = some (H.perm ⟨k,hk⟩).val := H.sigma_at ⟨k,hk⟩
    have hk' : k < H.sigma.length := by simpa using hr
    rw [List.getElem?_eq_getElem hk'] at hs
    simp only [List.getElem_map,Option.some.inj hs,List.getElem?_eq_getElem (H.perm ⟨k,hk⟩).isLt]
    exact H.permutation ⟨k,hk⟩
  refine List.mem_map.mpr ⟨_,mem,?_⟩
  unfold expansion
  apply List.map_congr_left
  intro x _
  rw [sep,right]
  by_cases hx : x=T.left.root
  · subst x
    simp only [ite_true,T.anchor]
  · have h : x ∈ original e := by
      unfold original
      rw [sep]
      exact (T.left.m.enumerated T.left.root).2.1 x (Ne.symm hx)
    have k := List.idxOf_lt_length_of_mem h
    simp only [ite_eq_right hx,List.getElem?_map,List.getElem?_eq_getElem k,
               Option.map_some,List.getElem_idxOf k,Option.getD_some]

theorem coordinate (T : Twins P i j) (x : V) :
    value ((List.finRange 12).map T.sync) x = T.sync x := by
  simp [value]

#print axioms realized
#print axioms coordinate
end Circles.Space.Retained.Sync
