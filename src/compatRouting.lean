/- SPDX-License-Identifier: MIT -/
import compatSignature
import compatJDecidable
namespace Circles.Space.Retained.Signature
open Lean.Grind Classify.Twelve

abbrev Entry := Mark × Nat × List Nat
def paint (m : Mark) := (List.range (m.1.blocks m.2).length).map fun i =>
  ((m.1.sizes m.2)[i]?).getD 0 + 10*localKey (m.1.ids m.2) i
def repr (m : Mark) : Entry := (m,total (m.1.ids m.2),paint m)
def allow (a b : Entry) : Bool := a.2.1 == b.2.1 && decide (a.1.1.key a.1.2 ≤ b.1.1.key b.1.2)
def search (U W : List Entry) : List (Entry × Entry) :=
  U.flatMap fun a => (W.filter (allow a)).map fun b => (a,b)
def expand (z : Entry × Entry) : List Discrete.Pair :=
  let a := z.1.1
  let b := z.2.1
  let R := Discrete.indexed (b.1.ids b.2)
  let L := a.1.ids a.2
  ((orders z.1.2.2 z.2.2.2).filter fun s => L.all (Discrete.keepRow R s)).map fun s => (a,b,s)

theorem search_mem {a b : Mark} {s : List Nat} (ha : a ∈ marks false) (hb : b ∈ marks false)
    (ho : a.1.key a.2 ≤ b.1.key b.2)
    (ht : total (a.1.ids a.2) = total (b.1.ids b.2))
    (hp : s ∈ orders (paint a) (paint b)) (hj : JAgree a b s) :
    (a,b,s) ∈ (search ((marks false).map repr) ((marks false).map repr)).flatMap expand := by
  have hm : allow (repr a) (repr b) = true := Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr ht,decide_eq_true ho⟩
  apply List.mem_flatMap.mpr
  refine ⟨(repr a,repr b),List.mem_flatMap.mpr ⟨repr a,List.mem_map_of_mem ha,?_⟩,?_⟩
  · exact List.mem_map.mpr ⟨repr b,List.mem_filter.mpr ⟨List.mem_map_of_mem hb,hm⟩,rfl⟩
  · exact List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hp,List.all_eq_true.mpr
      (Discrete.checked hj)⟩,rfl⟩

theorem length_eq {A B : List Nat} {s : List Nat} (h : s ∈ orders A B) :
    A.length=B.length := by
  by_cases he : A.length=B.length
  · exact he
  · simp [orders,he] at h

variable {K : Type} [Field K] {P : Idx → Vec K} {i j : Idx} {T : Twins P i j}

theorem search_result (H : T.Pairing)
    (hc : Reduction.Compatible H) (ho : T.ordered)
    (ha : T.left.m.free = false) (hb : T.right.m.free = false)
    (bound : IdBounds) (sound : IdSound K) :
    ((T.left.m,T.left.root),(T.right.m,T.right.root),H.sigma) ∈
      (search ((marks false).map repr) ((marks false).map repr)).flatMap expand := by
  have hj := H.agree_of_ids hc bound sound
  have left := mark_mem ha T.left.mem
  have right := mark_mem hb T.right.mem
  have hl : (T.left.m.ids T.left.root).map coords = rows (T.left.m.blocks T.left.root).length :=
    cover left
  have hr : (T.right.m.ids T.right.root).map coords = rows (T.right.m.blocks T.right.root).length :=
    cover right
  have he : (T.left.m.blocks T.left.root).length = (T.right.m.blocks T.right.root).length := by
    simpa [Model.sizes] using length_eq H.order_mem
  rw [← he] at hr
  let f := fun a : Nat => H.sigma[a]?.getD 0
  have hf (s : T.left.Slot) : f s.val = (H.perm s).val := by simp [f,H.sigma_at]
  have hi : Inject (T.left.m.blocks T.left.root).length f := by
    intro a ha b hb eq
    exact congrArg Fin.val (H.inj (Fin.ext ((hf ⟨a,ha⟩).symm.trans (eq.trans (hf ⟨b,hb⟩)))))
  have hv : Valid (T.left.m.blocks T.left.root).length f := by
    intro a ha
    have e := hf ⟨a,ha⟩
    change f a = _ at e
    rw [he,e]
    exact (H.perm ⟨a,ha⟩).isLt
  have hp := perm hl hr hi hv hj
  refine search_mem left right ho (total_eq hp) ?_ hj
  apply Retained.order_mem _ _ (by simp [paint]) (by simp [paint]) H.perm H.inj H.onto
  intro s
  have eq := local_eq hl hi hp s.isLt
  rw [hf] at eq
  simp only [paint,List.getElem?_map,List.getElem?_eq_getElem (by simpa using s.isLt :
      s.val < (List.range (T.left.m.blocks T.left.root).length).length),
    List.getElem?_eq_getElem (by simpa using (H.perm s).isLt :
      (H.perm s).val < (List.range (T.right.m.blocks T.right.root).length).length),
    List.getElem_range,Option.map_some,eq,Model.sizes,
    List.getElem?_eq_getElem s.isLt,List.getElem?_eq_getElem (H.perm s).isLt]
  exact congrArg (fun n => some (n + 10 * localKey (T.right.m.ids T.right.root) (H.perm s).val)) (H.length s)

#print axioms search_result
end Circles.Space.Retained.Signature
