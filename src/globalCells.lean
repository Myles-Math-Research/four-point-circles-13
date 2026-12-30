/- SPDX-License-Identifier: MIT
A cell is one discrete right chart paired with one marked free chart.
Every order is covered by one checked exclusion, or by one surviving
order for which the original direction test has already succeeded.
-/
import globalPartition

namespace Circles.Space.Retained.FD.Sym
open Lean.Grind

abbrev Cell := (Mark × Nat) × List Slice × List Bundle

def excludes (B : Mark) (k : Nat) (f : Frame) (e : Slice) :=
  sameMark e.1 B && e.2.1 == k && e.2.2.contains f

def includes (B : Mark) (k : Nat) (s : List Nat) (e : Bundle) :=
  sameMark e.1 B && e.2.1 == k && e.2.2.contains s

def scan (u : Cell) := (groups u.1.2).all fun g =>
  u.2.1.any (excludes u.1.1 u.1.2 g.1) ||
    g.2.all (fun s => u.2.2.any (includes u.1.1 u.1.2 s))

def ValidCell (u : Cell) : Prop :=
  ValidSlices u.2.1 ∧ ValidBundles u.2.2 ∧ scan u = true

def schedule : List (Mark × Nat) :=
  (marks false).flatMap fun B =>
    ((List.range rows.length).filter fun k => sizes B == pattern k).map (fun k => (B,k))

variable {K : Type} [Field K] [IsCharP K 0] {P : Idx → Vec K} {i j : Idx}
    {T : Twins P i j} {H : T.Pairing}

theorem not_excluded (hc : Reduction.Compatible H) (hd : T.right.m.free = false)
    {k : Nat} (hk : k < rows.length) (he : markOf k = left T)
    {l : List Slice} (hl : ValidSlices l) :
    l.any (excludes (right T) k (classified (inputFrame k) H.sigma)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨⟨B,b,f⟩,hm,hq⟩ := List.any_eq_true.mp h
  simp only [excludes,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hq
  obtain ⟨⟨hB,hb⟩,hw⟩ := hq
  have eq := same_iff hB
  subst B b
  have q := List.all_eq_true.mp (hl _ hm) _ hw
  simp only [markOf,List.getElem?_eq_getElem hk,Option.map_some,Option.getD_some] at he
  simp only [inputFrame,List.getElem?_eq_getElem hk,Option.map_some,Option.getD_some] at q
  have bad := frame_reject hc hd (List.getElem_mem hk) he
  exact Bool.noConfusion (bad.symm.trans q)

theorem included {B : Mark} {k : Nat} {s : List Nat}
    {l : List Bundle} (hl : ValidBundles l) (h : l.any (includes B k s) = true) :
    accepted B k s = true := by
  obtain ⟨⟨C,b,f⟩,hm,hq⟩ := List.any_eq_true.mp h
  simp only [includes,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hq
  obtain ⟨⟨hC,hb⟩,hw⟩ := hq
  have eq := same_iff hC
  subst C b
  exact List.all_eq_true.mp (hl _ hm) _ hw

theorem run_cell (hc : Reduction.Compatible H) (hf : T.left.m.free = true)
    (hd : T.right.m.free = false) {k : Nat}
    (hk : k < rows.length) (he : markOf k = left T)
    {g : Group} (hg : g ∈ groups k) (hfr : classified (inputFrame k) H.sigma = g.1)
    (hσ : H.sigma ∈ g.2) {u : Cell} (hu : ValidCell u) (key : u.1 = (right T,k)) :
    ∃ e ∈ fd, e.Valid H := by
  obtain ⟨⟨B,b⟩,l,r⟩ := u
  obtain ⟨hB,hb⟩ := Prod.mk.inj key
  subst B b
  obtain ⟨hl,hr,ok⟩ := hu
  have h := List.all_eq_true.mp ok _ hg
  have bad := not_excluded hc hd hk he hl
  rw [hfr] at bad
  have q := (Bool.or_eq_true_iff.mp h).resolve_left (by exact fun e => Bool.noConfusion (bad.symm.trans e))
  exact accepted_sound hc hf hd hk he (included hr (List.all_eq_true.mp q _ hσ))

theorem assembled (u : List Cell)
    (all : ∀ z ∈ u, ValidCell z) (keys : u.map Prod.fst = schedule) :
    Branch fd K true false := by
  intro P i j T H hc _ hf hd
  have hleft : left T ∈ rows.map Prod.fst := by
    rw [first_marks]
    exact mark_mem hf T.left.mem
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hleft
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp hr
  have hA : markOf k = left T := by
    simp only [markOf,List.getElem?_eq_getElem hk,Option.map_some,Option.getD_some,eq,he]
  have hb : right T ∈ marks false := mark_mem hd T.right.mem
  have hσ : H.sigma ∈ orders (sizes (markOf k)) (sizes (right T)) := by
    rw [hA]
    exact H.order_mem
  obtain ⟨hs,g,hg,hfr,hp⟩ := grouped_order hk hb hσ
  have key : (right T,k) ∈ u.map Prod.fst := by
    rw [keys]
    apply List.mem_flatMap.mpr
    refine ⟨right T,hb,List.mem_map.mpr ⟨k,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hk,beq_iff_eq.mpr hs⟩
  obtain ⟨z,hz,heq⟩ := List.mem_map.mp key
  exact run_cell hc hf hd hk hA hg hfr hp (all _ hz) heq

#print axioms assembled
end Circles.Space.Retained.FD.Sym

