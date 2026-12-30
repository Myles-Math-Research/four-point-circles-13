/- SPDX-License-Identifier: MIT -/
import CirclesTable

namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve

def ordersAux (B : List Nat) : List Nat → List Nat → List (List Nat)
  | [], _ => [[]]
  | x::xs, todo => todo.flatMap fun y =>
      if B[y]? = some x then
        (ordersAux B xs (todo.erase y)).map (fun z => y::z)
      else []

/-- All size-preserving bijections, in lexicographic order of the images. -/
def orders (A B : List Nat) : List (List Nat) :=
  if A.length = B.length then ordersAux B A (List.range B.length) else []

theorem ordersAux_mem {B : List Nat} {A todo L : List Nat} (h : L.Nodup)
    (hs : L ⊆ todo) (he : L.map (fun i => B[i]?) = A.map some) :
    L ∈ ordersAux B A todo := by
  induction L generalizing A todo with
  | nil =>
    cases A with
    | nil => exact List.mem_cons_self
    | cons => simp at he
  | cons y ys ih =>
    cases A with
    | nil => simp at he
    | cons x xs =>
      simp only [List.map_cons,List.cons.injEq] at he
      have hn := List.nodup_cons.mp h
      have sub : ys ⊆ todo.erase y := by
        intro z hz
        have ne : z ≠ y := fun h => hn.1 (h ▸ hz)
        exact (List.mem_erase_of_ne ne).mpr (hs (List.mem_cons_of_mem _ hz))
      rw [ordersAux]
      apply List.mem_flatMap.mpr
      refine ⟨y,hs List.mem_cons_self,?_⟩
      rw [ite_eq_left he.1]
      exact List.mem_map.mpr ⟨ys,ih hn.2 sub he.2,rfl⟩

theorem order_mem {n m : Nat} (A B : List Nat) (ha : A.length=n) (hb : B.length=m)
    (f : Fin n → Fin m) (hi : Function.Injective f) (ho : Function.Surjective f)
    (hs : ∀ s, A[s.val]? = B[(f s).val]?) :
    ((List.finRange n).map fun s => (f s).val) ∈ orders A B := by
  have hn : ((List.finRange n).map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun _ e => by grind [Function.Injective])
      (List.nodup_finRange n))
  have hp : ((List.finRange n).map f).Perm (List.finRange m) := by
    apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange m)).mpr
    intro t
    obtain ⟨s,he⟩ := ho t
    exact ⟨fun _ => List.mem_finRange t, fun _ => List.mem_map.mpr ⟨s,List.mem_finRange _,he⟩⟩
  have eq : n=m := by simpa using hp.length_eq
  rw [orders,ite_eq_left (ha.trans (eq.trans hb.symm))]
  apply ordersAux_mem
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h e => h (hi (Fin.ext e))) (List.nodup_finRange n)
  · intro i h
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (by rw [hb]; exact (f s).isLt)
  · rw [List.map_map]
    apply List.ext_getElem (by simp [ha])
    intro i h₁ h₂
    have hn : i<n := by simpa using h₁
    have h := hs ⟨i,hn⟩
    simp only [List.getElem_map,List.getElem_finRange,Function.comp_apply]
    exact h.symm.trans (List.getElem?_eq_getElem (by omega))

def Model.sizes (m : Model) (r : V) : List Nat := (m.blocks r).map List.length

variable {K : Type} [Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}

theorem Twins.Pairing.order_mem (H : T.Pairing) :
    H.sigma ∈ orders (T.left.m.sizes T.left.root) (T.right.m.sizes T.right.root) := by
  apply Retained.order_mem _ _ (List.length_map _) (List.length_map _) H.perm H.inj H.onto
  intro s
  simp only [Model.sizes,List.getElem?_map,List.getElem?_eq_getElem s.isLt,
    List.getElem?_eq_getElem (H.perm s).isLt,Option.map_some]
  exact congrArg some (H.length s)

theorem Twins.Pairing.sigma_at (H : T.Pairing) (s : T.left.Slot) :
    H.sigma[s.val]? = some (H.perm s).val := by
  simp [sigma,List.getElem?_eq_getElem s.isLt]

#print axioms order_mem
#print axioms Twins.Pairing.order_mem
end Circles.Space.Retained

