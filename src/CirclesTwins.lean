/- SPDX-License-Identifier: MIT -/
import searchAligned
import CirclesBlocks
import compatRecover

/- Pass from two marked models of one spatial arrangement to a bijection
   on their direction blocks. Block representatives need not match. -/
namespace Circles.Space.Retained
open Lean.Grind Classify.Twelve
open Circles.ExactNormalize (det3 rep vol vol_eq rep_vol)
open Ratios Directions

variable {K : Type} [Field K] {P : Idx → Vec K} {i j : Idx}
    {pr : Vec K → Space.Triple K}

namespace Marked
variable (A : Marked P i j pr)

abbrev Slot := A.m.Dir A.root
def bag (s : A.Slot) := (A.m.blocks A.root)[s.val]
def point (s : A.Slot) := A.m.pivot A.root s.val

theorem hits (s : A.Slot) : A.point s ∈ A.bag s := by
  have h := ((A.m.enumerated A.root).2.2 _ (List.getElem_mem s.isLt)).1
  unfold point Model.pivot bag
  rw [List.getElem?_eq_getElem s.isLt]
  change ((A.m.blocks A.root)[s.val]).headD 0 ∈ (A.m.blocks A.root)[s.val]
  revert h
  generalize (A.m.blocks A.root)[s.val] = L
  cases L <;> simp

theorem nodup (s : A.Slot) : (A.bag s).Nodup :=
  (List.pairwise_flatten.mp (A.m.enumerated A.root).1).1 _ (List.getElem_mem s.isLt)

theorem not_root {s : A.Slot} {x : V} (h : x ∈ A.bag s) : x ≠ A.root :=
  (Model.through A.allowed.2 s.isLt h).1.symm

theorem has {x : V} (h : x ≠ A.root) : ∃ s : A.Slot, x ∈ A.bag s := by
  obtain ⟨a,ha,he⟩ := A.m.contains h.symm
  exact ⟨⟨a,ha⟩,he⟩

theorem unique {x : V} {s t : A.Slot} (u : x ∈ A.bag s) (v : x ∈ A.bag t) : s = t := by
  apply Fin.ext
  apply (Model.same_group A.allowed.2 s.isLt t.isLt u v).mp
  simp only [d3,d2]
  grind

theorem has_iff {s : A.Slot} {x : V} (h : x ∈ A.bag s) (y : V) :
    y ∈ A.bag s ↔ y ≠ A.root ∧ d3 (A.pt A.root) (A.pt x) (A.pt y) = 0 := by
  constructor
  · intro hy
    exact ⟨A.not_root hy,(Model.same_group A.allowed.2 s.isLt s.isLt h hy).mpr rfl⟩
  · rintro ⟨hy,e⟩
    obtain ⟨t,ht⟩ := A.has hy
    have eq := (Model.same_group A.allowed.2 s.isLt t.isLt h ht).mp e
    have st : s=t := Fin.ext eq
    rw [st]
    exact ht

theorem original (u v : V) :
    d3 (A.pt A.root) (A.pt u) (A.pt v) = 0 ↔
    d3 (pr (P j)) (pr (P (A.labels.index u))) (pr (P (A.labels.index v))) = 0 := by
  have c : change (fun x => pr (P (A.labels.index x))) A.pt A.mat :=
    ⟨A.mat_ne,fun x => ⟨_,A.scale_ne x,A.image x⟩⟩
  have hh := c.same_lines A.root u v
  rw [A.opposite] at hh
  exact hh

end Marked

namespace Twins
variable (T : Twins P i j)

theorem sync_ne {x : V} : T.sync x ≠ T.right.root ↔ x ≠ T.left.root := by
  rw [← T.anchor]
  exact ⟨fun h e => h (congrArg T.sync e),fun h e => h (T.inj e)⟩

theorem left_axis (h : NormalizedPair P i j) (x y : V) :
    d3 (T.left.pt T.left.root) (T.left.pt x) (T.left.pt y) = 0 ↔
    d4 (P (T.left.labels.index x)) (P (T.left.labels.index y)) (P j) (P i) = 0 := by
  rw [T.left.original,h.centerA,h.centerB,d4_ba]
  simp only [dropA,b,d3,d2,direction]; grind

theorem right_axis (h : NormalizedPair P i j) (x y : V) :
    d3 (T.right.pt T.right.root) (T.right.pt x) (T.right.pt y) = 0 ↔
    d4 (P (T.right.labels.index x)) (P (T.right.labels.index y)) (P j) (P i) = 0 := by
  rw [T.right.original,h.centerA,h.centerB,d4_ba]
  simp only [dropB,a,d3,d2,direction]; grind

theorem line (h : NormalizedPair P i j) (x y : V) (hx : x ≠ T.left.root) (hy : y ≠ T.left.root) :
    d3 (T.left.pt T.left.root) (T.left.pt x) (T.left.pt y) = 0 ↔
    d3 (T.right.pt T.right.root) (T.right.pt (T.sync x)) (T.right.pt (T.sync y)) = 0 := by
  rw [T.left_axis h,T.right_axis h,T.agree x hx,T.agree y hy]

theorem slot_exists (h : NormalizedPair P i j) (s : T.left.Slot) :
    ∃ t : T.right.Slot, ∀ y, y ∈ T.left.bag s ↔ T.sync y ∈ T.right.bag t := by
  have hp := T.left.hits s
  have hn := T.left.not_root hp
  obtain ⟨t,ht⟩ := T.right.has (T.sync_ne.mpr hn)
  refine ⟨t,?_⟩
  intro y
  rw [T.left.has_iff hp,T.right.has_iff ht,T.sync_ne]
  exact and_congr_right (fun hy => T.line h _ y hn hy)

structure Pairing where
  perm : T.left.Slot → T.right.Slot
  inj : Function.Injective perm
  onto : Function.Surjective perm
  maps : ∀ s y, y ∈ T.left.bag s ↔ T.sync y ∈ T.right.bag (perm s)

theorem pairing (h : NormalizedPair P i j) : Nonempty T.Pairing := by
  obtain ⟨f,hf⟩ := Classical.skolem.mp (T.slot_exists h)
  refine ⟨⟨f,?_,?_,hf⟩⟩
  · intro u v eq
    have hu := T.left.hits u
    have a := (hf u _).mp hu
    rw [eq] at a
    exact T.left.unique hu ((hf v _).mpr a)
  · intro v
    obtain ⟨x,hx⟩ := onto_finite T.inj (T.right.point v)
    have hv : T.sync x ∈ T.right.bag v := hx.symm ▸ T.right.hits v
    obtain ⟨s,hs⟩ := T.left.has (T.sync_ne.mp (T.right.not_root hv))
    exact ⟨s,T.right.unique ((hf s _).mp hs) hv⟩

variable {T}
theorem Pairing.permutation (H : T.Pairing) (s : T.left.Slot) :
    ((T.left.bag s).map T.sync).Perm (T.right.bag (H.perm s)) := by
  have hnd : ((T.left.bag s).map T.sync).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp
      (fun e he => e (T.inj he)) (T.left.nodup s))
  apply (List.perm_ext_iff_of_nodup hnd (T.right.nodup _)).mpr
  intro y
  obtain ⟨x,rfl⟩ := onto_finite T.inj y
  rw [← H.maps,List.mem_map]
  exact ⟨fun ⟨z,hz,e⟩ => T.inj e ▸ hz,fun hx => ⟨_,hx,rfl⟩⟩

theorem Pairing.length (H : T.Pairing) (s : T.left.Slot) :
    (T.left.bag s).length = (T.right.bag (H.perm s)).length := by
  rw [← (H.permutation s).length_eq,List.length_map]

#print axioms pairing
#print axioms Pairing.permutation
end Twins
end Circles.Space.Retained

namespace Circles.Space.Retained.Twins
open Lean.Grind Classify.Twelve
open Circles.ExactNormalize (det3 rep vol vol_eq rep_vol)
open Ratios Directions

variable {K : Type} [Field K] {P : Idx → Vec K} {i j : Idx}
variable (T : Twins P i j)

def leftView : View K T.left.Slot i j where
  idx k := T.left.labels.index (T.left.point k)
  avoid k := ⟨T.left.labels.mem _,T.left.ne (T.left.not_root (T.left.hits k))⟩
  mat := T.left.mat
  mat_ne := T.left.mat_ne
  s := T.left.scale T.left.root
  s_ne := T.left.scale_ne _
  t k := T.left.scale (T.left.point k)
  t_ne _ := T.left.scale_ne _

variable {T}
namespace Pairing
variable (H : T.Pairing)

def rightView : View K T.left.Slot i j where
  idx k := T.right.labels.index (T.right.point (H.perm k))
  avoid k := ⟨T.right.ne (T.right.not_root (T.right.hits (H.perm k))),T.right.labels.mem _⟩
  mat := T.right.mat
  mat_ne := T.right.mat_ne
  s := T.right.scale T.right.root
  s_ne := T.right.scale_ne _
  t k := T.right.scale (T.right.point (H.perm k))
  t_ne _ := T.right.scale_ne _

theorem linked (h : NormalizedPair P i j) : Aligned P T.leftView H.rightView := by
  intro k
  have hx := T.left.hits k
  have hy := (H.maps k _).mp hx
  have hz := (T.right.has_iff hy _).mp (T.right.hits (H.perm k))
  have e := (T.right_axis h _ _).mp hz.2
  rw [T.agree _ (T.left.not_root hx)] at e
  exact e

def rightTable (x y : T.left.Slot) : K :=
  T.right.m.br T.right.root T.right.param (H.perm x).val (H.perm y).val

theorem frame (h : NormalizedPair P i j) :
    Projective (T.left.m.rays T.left.root T.left.param) H.rightTable := by
  have ea : T.leftView.root = T.left.pt T.left.root := by
    unfold Marked.pt
    rw [T.left.image,T.left.opposite,h.centerB]
    rfl
  have eb : H.rightView.root = T.right.pt T.right.root := by
    unfold Marked.pt
    rw [T.right.image,T.right.opposite,h.centerA]
    rfl
  have va (x : T.left.Slot) : T.leftView.fromA P x = T.left.pt (T.left.point x) :=
    (T.left.image _).symm
  have vb (x : T.left.Slot) : H.rightView.fromB P x = T.right.pt (T.right.point (H.perm x)) :=
    (T.right.image _).symm
  have left : T.leftView.leftB P = T.left.m.rays T.left.root T.left.param := by
    funext x y
    simp only [View.leftB,bracket,ea,va,vol_eq]
    rfl
  have right : H.rightView.rightB P = H.rightTable := by
    funext x y
    simp only [View.rightB,bracket,eb,vb,vol_eq]
    rfl
  rw [← left,← right]
  exact (aligned h (H.linked h)).1

theorem forced [IsCharP K 0] (h : NormalizedPair P i j) :
    (T.left.m.formula T.left.root).get (T.left.m.query T.left.root H.rightTable) =
       T.left.param ∧ T.left.m.testPair T.left.root H.rightTable :=
  Model.forced T.left.allowed (H.frame h)

#print axioms linked
#print axioms frame
#print axioms forced
end Pairing
end Circles.Space.Retained.Twins

namespace Circles.Space.Retained.Twins.Pairing
open Lean.Grind Classify.Twelve Ratios
variable {K : Type} [Field K] {P : Idx → Vec K} {i j : Idx}
    {T : Twins P i j} (H : T.Pairing)

private theorem change_index {I J : Type} {A B : I → I → K} (p : Projective A B)
    (g : J → I) : Projective (fun x y => A (g x) (g y)) (fun x y => B (g x) (g y)) :=
  ⟨fun _ _ => p.zero_iff _ _,fun _ _ _ _ => p.sameXY _ _ _ _⟩

theorem reverse [IsCharP K 0] (h : NormalizedPair P i j) :
    ∃ g : T.right.Slot → T.left.Slot,
      (∀ y, H.perm (g y) = y) ∧ (∀ x, g (H.perm x) = x) ∧
      let B := fun x y => T.left.m.rays T.left.root T.left.param (g x) (g y)
      (T.right.m.formula T.right.root).get (T.right.m.query T.right.root B) =
        T.right.param ∧ T.right.m.testPair T.right.root B := by
  have ex (y : T.right.Slot) := H.onto y
  obtain ⟨g,hg⟩ := Classical.skolem.mp ex
  refine ⟨g,hg,fun x => H.inj (hg (H.perm x)),?_⟩
  have p := change_index (H.frame h).symm g
  have e : (fun x y => H.rightTable (g x) (g y)) =
      T.right.m.rays T.right.root T.right.param := by
    funext x y
    unfold rightTable
    rw [hg,hg]
    rfl
  rw [e] at p
  exact Model.forced T.right.allowed p

#print axioms reverse
end Circles.Space.Retained.Twins.Pairing
