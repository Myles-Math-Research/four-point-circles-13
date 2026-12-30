import OMAReductions.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H4_R1
import Mathlib.Algebra.Order.Archimedean.Real.Basic
/- SPDX-License-Identifier: MIT -/

/- Six possible stars for this leave, with their case split. -/
namespace NineteenStars
def H1 : Prop :=
  let V := Fin 12
  ∀ T : List (V × V × V), T.length = 19 →
  (∀ i j k, (i,j,k) ∈ T → i<j ∧ j<k) →
  let U := T.flatMap fun (i,j,k) => [(i,j),(i,k),(j,k)]
  U.Nodup →
  (∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 1 ∧
    ∀ i j : V, i < j → ((0x3200600c020200000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
      (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) →
  ∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 1 ∧
    (∀ i j : V, i < j → ((0x3200600c020200000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
      (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) ∧
    ∃ s ∈ ([0x8b15b27b34b,0x5b14b28b37b,0x8b17b23b45b,0x5b13b28b47b,0x8b15b23b47b,0x8b17b25b34b] : List Nat), ∀ a : Nat, a < 4 →
      let d := fun c : Nat => u (Fin.ofNat 12 ((s >>> (12*a+c))%16))
      let x := d 8
      let y := d 4
      let z := d 0
      (x,y,z) ∈ T ∨ (y,x,z) ∈ T ∨ (x,z,y) ∈ T ∨ (z,x,y) ∈ T ∨ (y,z,x) ∈ T ∨ (z,y,x) ∈ T
def H2 : Prop :=
  let V := Fin 12
  ∀ p : V → ℝ × ℝ × ℝ,
  (∀ i j, i ≠ j → ∀ r : ℝ, p i ≠ (r*(p j).1,r*(p j).2.1,r*(p j).2.2)) →
  let D := fun (a b c : ℝ × ℝ × ℝ) =>
    (a.2.1*b.2.2-a.2.2*b.2.1)*c.1+(a.2.2*b.1-a.1*b.2.2)*c.2.1+(a.1*b.2.1-a.2.1*b.1)*c.2.2
  let E := fun i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, D (p i) (p j) (p l) = 0 ↔ l=i ∨ l=j ∨ l=k
  ∀ T : List (V × V × V), T.length = 19 →
  (∀ i j k, (i,j,k) ∈ T ↔ i<j ∧ j<k ∧ E i j k) →
  let U := T.flatMap fun (i,j,k) => [(i,j),(i,k),(j,k)]
  U.Nodup →
  (∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 1 ∧
    (∀ i j : V, i < j → ((0x3200600c020200000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
      (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) ∧
    ∃ s ∈ ([0x8b15b27b34b] : List Nat), ∀ a : Nat, a < 4 →
      let d := fun c : Nat => u (Fin.ofNat 12 ((s >>> (12*a+c))%16))
      let x := d 8
      let y := d 4
      let z := d 0
      (x,y,z) ∈ T ∨ (y,x,z) ∈ T ∨ (x,z,y) ∈ T ∨ (z,x,y) ∈ T ∨ (y,z,x) ∈ T ∨ (z,y,x) ∈ T) →
  ∃ r ∈ ([0x69a67858947b37a35634828b25724617914513b12a08a05b049023016] : List Nat), ∃ f : V → V, Function.Injective f ∧
  ∀ a : Nat, a < 19 →
    let d := fun b : Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
    E (d 8) (d 4) (d 0)
def H3 : Prop :=
  let V := Fin 12
  ∀ p : V → ℝ × ℝ × ℝ,
  (∀ i j, i ≠ j → ∀ r : ℝ, p i ≠ (r*(p j).1,r*(p j).2.1,r*(p j).2.2)) →
  let D := fun (a b c : ℝ × ℝ × ℝ) =>
    (a.2.1*b.2.2-a.2.2*b.2.1)*c.1+(a.2.2*b.1-a.1*b.2.2)*c.2.1+(a.1*b.2.1-a.2.1*b.1)*c.2.2
  let E := fun i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, D (p i) (p j) (p l) = 0 ↔ l=i ∨ l=j ∨ l=k
  ∀ T : List (V × V × V), T.length = 19 →
  (∀ i j k, (i,j,k) ∈ T ↔ i<j ∧ j<k ∧ E i j k) →
  let U := T.flatMap fun (i,j,k) => [(i,j),(i,k),(j,k)]
  U.Nodup →
  (∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 1 ∧
    (∀ i j : V, i < j → ((0x3200600c020200000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
      (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) ∧
    ∃ s ∈ ([0x5b14b28b37b,0x8b17b23b45b] : List Nat), ∀ a : Nat, a < 4 →
      let d := fun c : Nat => u (Fin.ofNat 12 ((s >>> (12*a+c))%16))
      let x := d 8
      let y := d 4
      let z := d 0
      (x,y,z) ∈ T ∨ (y,x,z) ∈ T ∨ (x,z,y) ∈ T ∨ (z,x,y) ∈ T ∨ (y,z,x) ∈ T ∨ (z,y,x) ∈ T) →
  ∃ r ∈ ([0x69a67858947b37a35634828b25724617914513b12a08a05b049023016] : List Nat), ∃ f : V → V, Function.Injective f ∧
  ∀ a : Nat, a < 19 →
    let d := fun b : Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
    E (d 8) (d 4) (d 0)
def H4 : Prop :=
  let V := Fin 12
  ∀ p : V → ℝ × ℝ × ℝ,
  (∀ i j, i ≠ j → ∀ r : ℝ, p i ≠ (r*(p j).1,r*(p j).2.1,r*(p j).2.2)) →
  let D := fun (a b c : ℝ × ℝ × ℝ) =>
    (a.2.1*b.2.2-a.2.2*b.2.1)*c.1+(a.2.2*b.1-a.1*b.2.2)*c.2.1+(a.1*b.2.1-a.2.1*b.1)*c.2.2
  let E := fun i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, D (p i) (p j) (p l) = 0 ↔ l=i ∨ l=j ∨ l=k
  ∀ T : List (V × V × V), T.length = 19 →
  (∀ i j k, (i,j,k) ∈ T ↔ i<j ∧ j<k ∧ E i j k) →
  let U := T.flatMap fun (i,j,k) => [(i,j),(i,k),(j,k)]
  U.Nodup →
  (∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 1 ∧
    (∀ i j : V, i < j → ((0x3200600c020200000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
      (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) ∧
    ∃ s ∈ ([0x5b13b28b47b,0x8b15b23b47b,0x8b17b25b34b] : List Nat), ∀ a : Nat, a < 4 →
      let d := fun c : Nat => u (Fin.ofNat 12 ((s >>> (12*a+c))%16))
      let x := d 8
      let y := d 4
      let z := d 0
      (x,y,z) ∈ T ∨ (y,x,z) ∈ T ∨ (x,z,y) ∈ T ∨ (z,x,y) ∈ T ∨ (y,z,x) ∈ T ∨ (z,y,x) ∈ T) →
  ∃ r ∈ ([0x69a67858947b37a35634828b25724617914513b12a08a05b049023016] : List Nat), ∃ f : V → V, Function.Injective f ∧
  ∀ a : Nat, a < 19 →
    let d := fun b : Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
    E (d 8) (d 4) (d 0)
theorem combine : H1 → H2 → H3 → H4 → OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 p np D E T size shape U disj old
  have sorted : ∀ i j k, (i,j,k) ∈ T → i<j ∧ j<k := by
    intro i j k hk
    exact ⟨((shape i j k).mp hk).1, ((shape i j k).mp hk).2.1⟩
  obtain ⟨u,hu,b,hb,graph,s,hs,inputs⟩ := h1 T size sorted disj old
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h2 p np T size shape disj ⟨u,hu,b,hb,graph,0x8b15b27b34b,by decide +kernel,inputs⟩
  · exact h3 p np T size shape disj ⟨u,hu,b,hb,graph,0x5b14b28b37b,by decide +kernel,inputs⟩
  · exact h3 p np T size shape disj ⟨u,hu,b,hb,graph,0x8b17b23b45b,by decide +kernel,inputs⟩
  · exact h4 p np T size shape disj ⟨u,hu,b,hb,graph,0x5b13b28b47b,by decide +kernel,inputs⟩
  · exact h4 p np T size shape disj ⟨u,hu,b,hb,graph,0x8b15b23b47b,by decide +kernel,inputs⟩
  · exact h4 p np T size shape disj ⟨u,hu,b,hb,graph,0x8b17b25b34b,by decide +kernel,inputs⟩
end NineteenStars

/- Shared packing and elimination lemmas. -/
namespace Classify.Twelve
abbrev V := Fin 12
abbrev Edge := V × V
abbrev Triple := V × V × V
def vs := List.finRange 12
def pairs := vs.flatMap fun i => (vs.filter fun j => i < j).map fun j => (i,j)
def blocks := vs.flatMap fun i =>
  (vs.filter fun j => i < j).flatMap fun j =>
    (vs.filter fun k => j < k).map fun k => (i,j,k)
def sides (b : Triple) : List Edge :=
  [(b.1,b.2.1),(b.1,b.2.2),(b.2.1,b.2.2)]
def touches (v : V) (e : Edge) : Bool := decide (e.1 = v ∨ e.2 = v)
def degree (v : V) (G : List Edge) := (G.filter (touches v)).length
def used (xs : List Triple) := xs.flatMap sides
def Packing (xs : List Triple) := xs ⊆ blocks ∧ (used xs).Nodup
def leave (xs : List Triple) := pairs.filter fun e => ! (used xs).contains e
def complement (G : List Edge) := pairs.filter fun e => ! G.contains e
theorem mem_pairs (i j : V) : (i,j) ∈ pairs ↔ i < j := by
  simp [pairs, vs, List.mem_finRange]
theorem mem_blocks (i j k : V) : (i,j,k) ∈ blocks ↔ i < j ∧ j < k := by
  solve
  | simp [blocks, vs, List.mem_finRange]
  | simp [blocks, vs, List.mem_finRange]
    constructor
    · rintro ⟨a,b,hab,c,hbc,rfl,rfl,rfl⟩
      exact ⟨hab,hbc⟩
    · rintro ⟨h1,h2⟩
      exact ⟨i,j,h1,k,h2,rfl,rfl,rfl⟩
theorem used_subset {xs : List Triple} (h : xs ⊆ blocks) : used xs ⊆ pairs := by
  intro e he
  obtain ⟨⟨i,j,k⟩, ht, ha⟩ := List.mem_flatMap.mp he
  obtain ⟨h1,h2⟩ := (mem_blocks i j k).mp (h ht)
  simp [sides] at ha
  rcases ha with rfl | rfl | rfl
  · exact (mem_pairs _ _).mpr h1
  · exact (mem_pairs _ _).mpr (Fin.lt_trans h1 h2)
  · exact (mem_pairs _ _).mpr h2
end Classify.Twelve
namespace Orchard
abbrev V := Fin 12
abbrev Triple := V × V × V
def Appears (xs : List Triple) (a b c : V) : Prop :=
  (a,b,c) ∈ xs ∨ (b,a,c) ∈ xs ∨ (a,c,b) ∈ xs ∨
  (c,a,b) ∈ xs ∨ (b,c,a) ∈ xs ∨ (c,b,a) ∈ xs
open Classify.Twelve hiding Triple V
variable {xs : List Triple} {a b c d : V}
theorem appe_flip (h : Appears xs a b c) : Appears xs b a c := by
  unfold Appears at *
  grind
theorem appe_swap (h : Appears xs a b c) : Appears xs a c b := by
  unfold Appears at *
  grind
def edge (a b : V) : Edge := if a < b then (a,b) else (b,a)
theorem appe_info (hp : Packing xs) (h : Appears xs a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∃ t ∈ xs, edge a b ∈ sides t ∧
      t.1.val + t.2.1.val + t.2.2.val = a.val+b.val+c.val := by
  rcases h with h|h|h|h|h|h
  all_goals
    obtain ⟨l,r⟩ := (mem_blocks _ _ _).mp (hp.1 h)
    have right := Fin.lt_trans l r
    have n1 := Fin.ne_of_lt l
    have n2 := Fin.ne_of_lt r
    have n3 := Fin.ne_of_lt right
    refine ⟨by grind, by grind, by grind, _, h, ?_, by simp only <;> omega⟩
    simp only [edge, sides, List.mem_cons, List.not_mem_nil, or_false]
    split <;> simp_all only [Prod.mk.injEq] <;> grind
theorem unique_incident {i j : Triple} {e : Edge} (hp : Packing xs)
    (hi : i ∈ xs) (hj : j ∈ xs) (ei : e ∈ sides i) (ej : e ∈ sides j) : i = j := by
  have nodup := hp.2
  clear hp
  induction xs with
  | nil => simp at hi
  | cons u tail ih =>
    change (sides u ++ used tail).Nodup at nodup
    obtain ⟨_,hn,hs⟩ := List.nodup_append.mp nodup
    rcases List.mem_cons.mp hi with rfl | h1 <;>
      rcases List.mem_cons.mp hj with rfl | h2
    · rfl
    · exact (hs _ ei _ (List.mem_flatMap.mpr ⟨_,h2,ej⟩) rfl).elim
    · exact (hs _ ej _ (List.mem_flatMap.mpr ⟨_,h1,ei⟩) rfl).elim
    · exact ih h1 h2 hn
theorem appe_unique (hp : Packing xs) (h : Appears xs a b c)
    (k : Appears xs a b d) : c = d := by
  obtain ⟨_,_,_,i,hi,ei,si⟩ := appe_info hp h
  obtain ⟨_,_,_,j,hj,ej,sj⟩ := appe_info hp k
  have e := unique_incident hp hi hj ei ej
  subst j
  apply Fin.ext
  exact Nat.add_left_cancel (si.symm.trans sj)
theorem appe_used (hp : Packing xs) (h : Appears xs a b c) : edge a b ∈ used xs := by
  obtain ⟨_,_,_,i,hi,ei,_⟩ := appe_info hp h
  exact List.mem_flatMap.mpr ⟨_,hi,ei⟩
theorem used_appe (h : edge a b ∈ used xs) : ∃ c, Appears xs a b c := by
  obtain ⟨⟨i,j,k⟩,ht,he⟩ := List.mem_flatMap.mp h
  unfold edge at he
  split at he <;> simp [sides] at he <;> rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    first
    | exact ⟨_,Or.inl ht⟩
    | exact ⟨_,Or.inr (Or.inl ht)⟩
    | exact ⟨_,Or.inr (Or.inr (Or.inl ht))⟩
    | exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inl ht)))⟩
    | exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))⟩
    | exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht))))⟩
theorem edge_flip (u v : V) : edge u v = edge v u := by
  unfold edge
  split <;> split <;> grind
theorem edge_lt (u v : V) (h : u ≠ v) : edge u v ∈ pairs := by
  unfold edge
  split <;> rw [mem_pairs] <;> grind
theorem no_appe (hp : Packing xs)
    (hm : edge a b ∈ leave xs) : ¬ Appears xs a b c := by
  intro h
  have z := (List.mem_filter.mp hm).2
  have ha := appe_used hp h
  simp [ha] at z
end Orchard
namespace Orchard.Orbit
open Classify.Twelve
abbrev G := List Edge
abbrev Certificate := G × List V × Nat × Nat
def connected (g : G) (x y : V) : Bool :=
  g.contains (x,y) || g.contains (y,x)
structure Iso (g h : G) (p : V → V) : Prop where
  inj : Function.Injective p
  onto : Function.Surjective p
  adj : ∀ x y, connected g x y = connected h (p x) (p y)
def edgeMap (p : V → V) (e : Edge) : Edge :=
  if p e.1 < p e.2 then (p e.1,p e.2) else (p e.2,p e.1)
def canon (g : G) := pairs.filter g.contains
theorem edge_order (p : V → V) (e : Edge) (u v : V) :
    (edgeMap p e = (u,v) ∨ edgeMap p e = (v,u)) ↔
    ((p e.1=u ∧ p e.2=v) ∨ (p e.1=v ∧ p e.2=u)) := by
  unfold edgeMap
  split <;> simp only [Prod.mk.injEq] <;> grind
theorem connected_map (g : G) (p : V → V) (hp : Function.Injective p) (u v : V) :
    connected g u v = connected (g.map (edgeMap p)) (p u) (p v) := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    have a := edge_order p e (p u) (p v)
    obtain ⟨x,y⟩ := e
    simp only [hp.eq_iff] at a
    rw [Bool.eq_iff_iff] at ih ⊢
    unfold connected at *
    simp only [List.map_cons,List.contains_cons, Bool.or_eq_true,
      beq_iff_eq, Prod.mk.injEq] at *
    grind
end Orchard.Orbit
namespace Classify.Twenty
open Classify.Twelve
open Orchard hiding Triple V
def U := blocks ++ pairs.map (fun e => (e.1,e.1,e.2))
def footprint (t : Triple) :=
  if t.1 = t.2.1 then [(t.1,t.1),(t.1,t.2.2),(t.2.2,t.2.2)] else sides t
def slots := vs.flatMap fun a => (vs.filter fun b => a≤b).map fun b => (a,b)
def flag (e : Edge) : Nat := 2^(e.1.val*12+e.2.val)
def tag (t : Triple) := ((footprint t).map flag).foldr (· ||| ·) 0
def fill (ts : List Triple) := (ts.map tag).foldr (· ||| ·) 0
abbrev Panel := List (Nat × List (Nat × Triple))
def table : Panel :=
  slots.map fun e => (flag e, (U.filter (fun t => (footprint t).contains e)).map (fun t => (tag t,t)))
def paths : Panel → Nat → List Triple → List (List Triple)
  | [],_,acc => [acc]
  | (bit,opts)::rs,m,acc =>
    if m &&& bit != 0 then paths rs m acc
    else opts.flatMap fun (code,t) =>
       if m &&& code == 0 then paths rs (m ||| code) (t :: acc) else []
/- A row (a,a,b) denotes an uncovered pair a<b. Its footprint contains
   the edge (a,b) and the two required unmatched-vertex slots (a,a),(b,b).
   Ordinary rows are the triples with three distinct increasing labels. -/
def holds (xs : List Triple) (f : V → V) (t : Triple) : Prop :=
  if t.1 = t.2.1 then edge (f t.1) (f t.2.2) ∈ leave xs
  else Appears xs (f t.1) (f t.2.1) (f t.2.2)
variable {xs : List Triple} {f : V → V} {a b c d : V}
theorem same_length_subset {α : Type} [DecidableEq α] {X Y : List α}
    (h : X.Nodup) (hs : X ⊆ Y) (he : X.length = Y.length) : X.Perm Y := by
  induction X generalizing Y with
  | nil => rw [List.eq_nil_of_length_eq_zero he.symm]
  | cons x xs ih =>
    have hy : x ∈ Y := hs List.mem_cons_self
    have hn := List.nodup_cons.mp h
    have ht : xs ⊆ Y.erase x := by
      intro z hz
      have ne : z ≠ x := by intro eq; subst z; exact hn.1 hz
      exact (List.mem_erase_of_ne ne).mpr (hs (List.mem_cons_of_mem _ hz))
    have hr : xs.length = (Y.erase x).length := by
      rw [List.length_erase_of_mem hy, ← he]
      simp
    exact (List.Perm.cons x (ih hn.2 ht hr)).trans (List.perm_cons_erase hy).symm
theorem onto {n : Nat} {f : Fin n → Fin n} (h : Function.Injective f) :
    Function.Surjective f := by
  have hn : ((List.finRange n).map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun _ ne => by grind [Function.Injective])
      (List.nodup_finRange n))
  have hs : ((List.finRange n).map f) ⊆ List.finRange n := fun _ _ => List.mem_finRange _
  have hp := same_length_subset hn hs (List.length_map _)
  intro z
  obtain ⟨x,_,hx⟩ := List.mem_map.mp (hp.symm.subset (List.mem_finRange z))
  exact ⟨x,hx⟩
def ordered (i j k : V) := if k<i then (k,i,j) else if j<k then (i,j,k) else (i,k,j)
def slotID (e : Edge) := e.1.val*12+e.2.val
theorem slotID_inj (i j : Edge) (h : slotID i = slotID j) : i = j := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  change a.val*12+b.val = c.val*12+d.val at h
  have ac : a=c := by apply Fin.ext; omega
  have bd : b=d := by apply Fin.ext; omega
  rw [ac,bd]
theorem bit_mem (L : List Edge) (n : Nat) :
    ((L.map flag).foldr (· ||| ·) 0).testBit n = true ↔ ∃ e ∈ L, slotID e = n := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,ih]
    simp [flag,slotID,Nat.testBit_two_pow]
theorem tag_hit {e : Edge} {t : Triple} (he : e ∈ footprint t) :
    tag t &&& flag e ≠ 0 := by
  intro h
  have hm : (tag t).testBit (slotID e) = true := (bit_mem _ _).mpr ⟨e,he,rfl⟩
  have hb := congrArg (fun m : Nat => m.testBit (slotID e)) h
  simp only [Nat.testBit_and,hm] at hb
  simp [flag,slotID] at hb
theorem free_fill (A : List Triple) (c : Nat) :
    fill A &&& c = 0 ↔ ∀ t ∈ A, tag t &&& c = 0 := by
  induction A with
  | nil => simp [fill]
  | cons a A ih =>
    change (tag a ||| fill A) &&& c = 0 ↔ _
    rw [Nat.and_or_distrib_right,Nat.or_eq_zero_iff,ih,List.forall_mem_cons]
def Fits (xs : List Triple) (f : V → V) (L : List Triple) : Prop :=
  ∀ t ∈ L, t ∈ U ∧ holds xs f t
def sort3 (a b c : V) := if a<b then ordered a b c else ordered b a c
def ordinary (L : List Triple) := L.filter (fun t => t.1 != t.2.1)
theorem transfer {L : List Triple} (hl : Fits xs f L)
    (h : (a,b,c) ∈ ordinary L) : Appears xs (f a) (f b) (f c) := by
  obtain ⟨hm,ha⟩ := List.mem_filter.mp h
  have he : a≠b := by simpa using ha
  simpa [holds,he] using (hl _ hm).2
theorem transfer_ord {L : List Triple} (hl : Fits xs f L)
    (h : ordered a b c ∈ ordinary L) : Appears xs (f a) (f b) (f c) := by
  unfold ordered at h
  split at h
  · exact appe_swap (appe_flip (transfer hl h))
  split at h
  · exact transfer hl h
  · exact appe_swap (transfer hl h)
theorem transfer_sorted {L : List Triple} (hl : Fits xs f L)
    (h : sort3 a b c ∈ ordinary L) : Appears xs (f a) (f b) (f c) := by
  unfold sort3 at h
  split at h
  · exact transfer_ord hl h
  · exact appe_flip (transfer_ord hl h)
end Classify.Twenty
namespace Classify.Keys
open Orchard
def digit (x : Nat) : V := Fin.ofNat 12 (x % 16)
def triple (x : Nat) : Triple :=
  (digit (x >>> 8), digit (x >>> 4), digit x)
def unpack {α : Type} (f : Nat → α) (bits : Nat) : Nat → Nat → List α
  | 0, _ => []
  | k+1, x => f x :: unpack f bits k (x >>> bits)
def row (n key : Nat) := unpack triple 12 n key
end Classify.Keys
/-! Given an isomorphism of the leave, reduce a packing to a finite
    set of triangle decompositions of the complementary graph. -/
namespace Classify.Pack
open Classify.Twelve Classify.Twenty
open Orchard hiding V Triple
open Orchard.Orbit (Iso connected G)
variable {g : G} {xs : List Triple} {f : V → V} {i j k : V} {s t : Triple}
def avail (g : G) (e : Edge) : Bool :=
  decide (e.1 < e.2) && !connected g e.1 e.2
def choices (g : G) : List Triple :=
  blocks.filter fun t => (sides t).all (avail g)
/-- Order the available pairs by a supplied vertex order.
    Soundness also holds with a repeated or truncated order. -/
def sequence (ord : Nat) : List Edge :=
  let p := fun i : V => Keys.digit (ord >>> (4*i.val))
  pairs.map fun (i,j) => edge (p i) (p j)
def view (g : G) (ord : Nat) : Panel :=
  let C := choices g
  ((sequence ord).filter (avail g)).map fun e =>
    (flag e,(C.filter fun t => (sides t).contains e).map fun t => (tag t,t))
def live (xs : List Triple) (f : V → V) (t : Triple) :=
  t ∈ blocks ∧ Appears xs (f t.1) (f t.2.1) (f t.2.2)
theorem ordinary_foot (ht : t ∈ blocks) : footprint t = sides t := by
  obtain ⟨a,b,c⟩ := t
  have ab := Fin.ne_of_lt ((mem_blocks _ _ _).mp ht).1
  simp [footprint,ab]
theorem live_fits (ht : live xs f t) : t ∈ U ∧ holds xs f t := by
  obtain ⟨a,b,c⟩ := t
  have ab := Fin.ne_of_lt ((mem_blocks _ _ _).mp ht.1).1
  exact ⟨List.mem_append_left _ ht.1, by simpa [holds,ab] using ht.2⟩
theorem available_true (hp : Packing xs) (iso : Iso g (leave xs) f)
    (ij : i<j) (a : Appears xs (f i) (f j) (f k)) :
    avail g (i,j) = true := by
  have hab : edge (f i) (f j) ∉ leave xs := fun h => no_appe hp h a
  have hba : edge (f j) (f i) ∉ leave xs := by rw [edge_flip]; exact hab
  have away {a b : V} (h : edge a b ∉ leave xs) : (a,b) ∉ leave xs := by
    intro e
    have lt := (mem_pairs _ _).mp (List.mem_filter.mp e).1
    exact h (by simpa [edge,lt])
  simp only [avail, iso.adj]
  simp [ij,connected,away hab,away hba]
theorem choice_live (hp : Packing xs) (iso : Iso g (leave xs) f) (a : live xs f t) :
    t ∈ choices g := by
  obtain ⟨i,j,k⟩ := t
  obtain ⟨ij,jk⟩ := (mem_blocks _ _ _).mp a.1
  have h : Appears xs (f i) (f j) (f k) := a.2
  apply List.mem_filter.mpr
  refine ⟨a.1,?_⟩
  simp [sides,available_true hp iso ij h,
    available_true hp iso (Fin.lt_trans ij jk) (appe_swap h),
    available_true hp iso jk (appe_swap (appe_flip h))]
theorem slot_live (hp : Packing xs) (iso : Iso g (leave xs) f)
    (e : Edge) (he : avail g e = true) :
    ∃ t, live xs f t ∧ e ∈ sides t := by
  obtain ⟨i,j⟩ := e
  have hij : i<j ∧ connected (leave xs) (f i) (f j) = false := by
    simpa [avail,iso.adj] using he
  have neq : i≠j := Fin.ne_of_lt hij.1
  have pair : edge (f i) (f j) ∈ used xs := by
    apply Classical.byContradiction
    intro hm
    have ne : f i ≠ f j := fun h => neq (iso.inj h)
    have miss : edge (f i) (f j) ∈ leave xs :=
      List.mem_filter.mpr ⟨edge_lt _ _ ne, by simp [hm]⟩
    have hc := hij.2
    unfold edge at miss
    split at miss <;> simp [connected,miss] at hc
  obtain ⟨c,hc⟩ := used_appe pair
  obtain ⟨k,rfl⟩ := iso.onto c
  obtain ⟨_,ni,nj,_⟩ := appe_info hp hc
  have ki : k ≠ i := fun e => ni (congrArg f e.symm)
  have kj : k ≠ j := fun e => nj (congrArg f e.symm)
  rcases Fin.lt_or_le k i with h|h
  · exact ⟨(k,i,j), ⟨(mem_blocks _ _ _).mpr ⟨h,hij.1⟩,appe_flip (appe_swap hc)⟩,by simp [sides]⟩
  rcases Fin.lt_or_le j k with h'|h'
  · exact ⟨(i,j,k), ⟨(mem_blocks _ _ _).mpr ⟨hij.1,h'⟩,hc⟩,by simp [sides]⟩
  · exact ⟨(i,k,j), ⟨(mem_blocks _ _ _).mpr ⟨by grind,by grind⟩,appe_swap hc⟩,by simp [sides]⟩
theorem recover (a : live xs f t) (m : (i,j) ∈ footprint t) :
    ∃ k, Appears xs (f i) (f j) (f k) ∧ t = ordered i j k := by
  rw [ordinary_foot a.1] at m
  obtain ⟨u,v,w⟩ := t
  obtain ⟨uv,vw⟩ := (mem_blocks _ _ _).mp a.1
  have h : Appears xs (f u) (f v) (f w) := a.2
  simp [sides] at m
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨w,h,by unfold ordered; split <;> grind⟩
  · exact ⟨v,appe_swap h,by unfold ordered; split <;> grind⟩
  · exact ⟨u,appe_swap (appe_flip h),by unfold ordered; split <;> grind⟩
theorem live_disjoint (hp : Packing xs) (hf : Function.Injective f)
    (a : live xs f s) (b : live xs f t) (ne : s≠t) : tag s &&& tag t = 0 := by
  apply Nat.eq_of_testBit_eq
  intro n
  simp only [Nat.testBit_and,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro hx
  obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨⟨i,j⟩,ha,ia⟩ := (bit_mem _ _).mp hs
  obtain ⟨e,hb,ib⟩ := (bit_mem _ _).mp ht
  rw [slotID_inj e _ (ib.trans ia.symm)] at hb
  obtain ⟨u,hu,eu⟩ := recover a ha
  obtain ⟨v,hv,ev⟩ := recover b hb
  have same := hf (appe_unique hp hu hv)
  exact ne (eu.trans (by rw [same]; exact ev.symm))
def Prepared (xs : List Triple) (f : V → V) (P : Panel) :=
  ∀ r ∈ P, ∃ t, live xs f t ∧ (tag t,t) ∈ r.2 ∧ tag t &&& r.1 ≠ 0
theorem prepared (hp : Packing xs) (iso : Iso g (leave xs) f) (ord : Nat) :
    Prepared xs f (view g ord) := by
  intro r hr
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  obtain ⟨t,la,et⟩ := slot_live hp iso e (List.mem_filter.mp he).2
  refine ⟨t,la,?_,tag_hit (by rw [ordinary_foot la.1]; exact et)⟩
  exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨choice_live hp iso la,List.contains_iff_mem.mpr et⟩,rfl⟩
theorem live_path (hp : Packing xs) (hf : Function.Injective f)
    (P : Panel) (hP : Prepared xs f P) (A : List Triple) (ha : ∀ a∈A, live xs f a) :
    ∃ L ∈ paths P (fill A) A, Fits xs f L := by
  induction P generalizing A with
  | nil => exact ⟨A,List.mem_cons_self,fun _ hm => live_fits (ha _ hm)⟩
  | cons r rs ih =>
    obtain ⟨bit,opts⟩ := r
    obtain ⟨t,pt,mt,ht⟩ := hP _ List.mem_cons_self
    have sub : Prepared xs f rs := fun _ hm => hP _ (List.mem_cons_of_mem _ hm)
    rw [paths]
    split
    · exact ih sub A ha
    rename_i free
    have avail' : fill A &&& tag t = 0 := by
      apply (free_fill _ _).mpr
      intro b hb
      have ne : b ≠ t := by
        intro same
        subst b
        have hh : fill A &&& bit = 0 := by simpa using free
        exact ht ((free_fill _ _).mp hh _ hb)
      exact live_disjoint hp hf (ha b hb) pt ne
    obtain ⟨C,hc,hh⟩ := ih sub (t::A) (List.forall_mem_cons.mpr ⟨pt,ha⟩)
    refine ⟨C,List.mem_flatMap.mpr ⟨(tag t,t),mt,?_⟩,hh⟩
    change C ∈ (if fill A &&& tag t == 0 then paths rs (fill A ||| tag t) (t::A) else [])
    rw [if_pos (by simp [avail']),Nat.or_comm]
    exact hc
end Classify.Pack
namespace Classify.Pack
open Classify.Twelve Classify.Twenty
open Orchard hiding V Triple
open Orchard.Orbit (Iso G)
def Match (xs : List Triple) (m : Nat) (keys : List Nat) : Prop :=
  ∃ key ∈ keys, ∃ f : V → V, Function.Injective f ∧
    ∀ a b c, (a,b,c) ∈ Keys.row m key → Appears xs (f a) (f b) (f c)
def Covers (m : Nat) (keys : List Nat) : Prop :=
  ∀ xs, Packing xs → xs.length=m → Match xs m keys
def Checked (g : G) (m : Nat) (keys : List Nat) : Prop :=
  ∀ xs, Packing xs → ∀ f : V → V, Iso g (leave xs) f → Match xs m keys
end Classify.Pack
namespace Orchard.Stage
open Classify.Twelve Classify.Pack
open Orchard.Orbit (Iso G)
def Remainder (g : G) (A : List Classify.Twelve.Triple) (m : Nat) (keys : List Nat) : Prop :=
  ∀ xs, Packing xs → ∀ f : Classify.Twelve.V → Classify.Twelve.V, Iso g (leave xs) f →
    (∀ t ∈ A, live xs f t) → Match xs m keys
theorem finish {g : G} {m : Nat} {keys : List Nat} (h : Remainder g [] m keys) :
    Checked g m keys := fun xs pk f iso => h xs pk f iso (by simp)
end Orchard.Stage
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
end Orchard.Quick
namespace Orchard.Stage
open Classify.Twelve Classify.Twenty Classify.Pack
open Orchard.Orbit (G Iso edgeMap connected connected_map)
variable {g : G} {xs A B C : List Triple} {f p : V → V} {m : Nat} {keys : List Nat}
/-- A small certificate for an automorphism of the current leave. -/
def bits (g : G) := (g.map flag).foldr (· ||| ·) 0
def gauge (g : G) (p : V → V) := bits (g.map (edgeMap p))
/-- Verifying the supplied left inverse on the twelve positions is enough. -/
def invCheck (p q : V → V) := vs.all fun i => q (p i) == i
theorem inv_inj {q : V → V} (h : invCheck p q = true) : Function.Injective p := by
  have H (i : V) : q (p i) = i := beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange _))
  intro i j he
  exact (H i).symm.trans ((congrArg q he).trans (H j))
def permutation (n : Nat) (i : V) : V :=
  Classify.Keys.digit (n >>> (4*i.val))
def autoTest (g : G) (p q : V → V) : Bool := invCheck p q && gauge g p == gauge g id
theorem bits_mem (g : G) (e : Edge) : (bits g).testBit (slotID e) = true ↔ e ∈ g := by
  rw [bits,bit_mem]
  constructor
  · rintro ⟨i,hi,eq⟩
    exact slotID_inj i e eq ▸ hi
  · exact fun h => ⟨e,h,rfl⟩
theorem automorphism {q : V → V} (h : autoTest g p q = true) : Iso g g p := by
  obtain ⟨hi,hm⟩ := Bool.and_eq_true_iff.mp h
  have hf := inv_inj hi
  refine ⟨hf,onto hf,?_⟩
  intro x y
  have hx := connected_map g p hf x y
  have hy := connected_map g id (fun _ _ h => h) (p x) (p y)
  change connected g (p x) (p y) = connected (g.map (edgeMap id)) (p x) (p y) at hy
  refine hx.trans (Eq.trans ?_ hy.symm)
  rw [Bool.eq_iff_iff]
  have he : bits (g.map (edgeMap p)) = bits (g.map (edgeMap id)) := beq_iff_eq.mp hm
  simp only [connected,Bool.or_eq_true,List.contains_iff_mem,← bits_mem,he]
def transported (C B : List Triple) (p : V → V) : Bool :=
  B.all fun (a,b,c) => decide (a<b ∧ b<c) && (ordinary C).contains (sort3 (p a) (p b) (p c))
theorem valid_transfer (h : transported C B p = true) (fit : Fits xs f C) :
    ∀ t ∈ B, live xs (f ∘ p) t := by
  rintro ⟨a,b,c⟩ ht
  have hb := List.all_eq_true.mp h (a,b,c) ht
  obtain ⟨lt,hit⟩ := Bool.and_eq_true_iff.mp hb
  exact ⟨(mem_blocks _ _ _).mpr (of_decide_eq_true lt),
    transfer_sorted (a := p a) (b := p b) (c := p c) fit (List.contains_iff_mem.mp hit)⟩
def move (g : G) (C B : List Triple) (p q : V → V) :=
  autoTest g p q && transported C B p
theorem use_move {q : V → V} (fit : Fits xs f C) (iso : Iso g (leave xs) f)
    (h : move g C B p q = true) (hp : Packing xs) (rem : Remainder g B m keys) :
    Match xs m keys := by
  obtain ⟨ha,ht⟩ := Bool.and_eq_true_iff.mp h
  have H := automorphism ha
  apply rem xs hp (f ∘ p) _ (valid_transfer ht fit)
  refine ⟨iso.inj.comp H.inj,iso.onto.comp H.onto,?_⟩
  intro x y
  exact (H.adj _ _).trans (iso.adj _ _)
def step (g : G) (targets : List (List Triple)) (C : List Triple) (n : Nat) : Bool :=
  match targets[n % 16384]? with
  | none => false
  | some B => move g C B (permutation (n >>> 14)) (permutation (n >>> 62))
def allSteps (g : G) (targets : List (List Triple)) : List (List Triple) → List Nat → Bool
  | [],[] => true
  | C::Cs,n::ns => step g targets C n && allSteps g targets Cs ns
  | _,_ => false
theorem accepted {cs T : List (List Triple)} {w : List Nat}
    (h : allSteps g T cs w = true) (hc : C ∈ cs) :
    ∃ B ∈ T, ∃ p q : V → V, move g C B p q = true := by
  induction cs generalizing w with
  | nil => contradiction
  | cons D ds ih =>
    cases w with
    | nil => contradiction
    | cons n ns =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hc with rfl|h'
      · unfold step at a
        split at a
        · contradiction
        next B hm => exact ⟨B,List.mem_of_getElem? hm,_,_,a⟩
      · exact ih b h'
theorem joinSteps {T cs ds : List (List Triple)} {us vs : List Nat}
    (a : allSteps g T cs us = true) (b : allSteps g T ds vs = true) :
    allSteps g T (cs ++ ds) (us ++ vs) = true := by
  induction cs generalizing us with
  | nil =>
    cases us with
    | nil => exact b
    | cons n ns => contradiction
  | cons c cs ih =>
    cases us with
    | nil => contradiction
    | cons n ns =>
      rw [allSteps,Bool.and_eq_true_iff] at a
      rw [List.cons_append,List.cons_append,allSteps,a.1,ih a.2]
      rfl
theorem divide {T cs : List (List Triple)} {w : List Nat} (n : Nat)
    (a : allSteps g T (cs.take n) (w.take n) = true)
    (b : allSteps g T (cs.drop n) (w.drop n) = true) :
    allSteps g T cs w = true := by
  simpa only [List.take_append_drop] using joinSteps a b
def starPaths (g : G) (A : List Triple) (ord slots : Nat) :=
  paths ((Quick.fastView g ord).take slots) (fill A) A
theorem reduce {T : List (List Triple)} (ord slots : Nat) (w : List Nat)
    (h : allSteps g T (starPaths g A ord slots) w = true)
    (children : ∀ B ∈ T, Remainder g B m keys) :
    Remainder g A m keys := by
  intro xs hp f iso ha
  have prep : Prepared xs f ((Quick.fastView g ord).take slots) := by
    intro row hr
    exact Quick.ready hp iso (sequence ord) _ (List.mem_of_mem_take hr)
  obtain ⟨C,hc,hf⟩ := live_path hp iso.inj _ prep _ ha
  obtain ⟨B,hb,p,q,hm⟩ := accepted h hc
  exact use_move hf iso hm hp (children _ hb)
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage (Remainder)
open Orchard.Orbit (G Iso connected)
abbrev Slot := Nat × List (Nat × Triple)
def full (e : Edge) : Slot :=
  (flag e, (vs.filter fun k => decide (k≠e.1 ∧ k≠e.2)).map fun k => let t := ordered e.1 e.2 k; (tag t,t))
structure Entry where
  e : Edge
  data : Slot
  correct : full e = data
def grid (g : G) (es : List Entry) : Panel :=
  (es.filter (fun z => avail g z.e)).map Entry.data
def banned (g : G) : Nat := (g.map flag).foldr (· ||| ·) 0
def start (g : G) (A : List Triple) := banned g ||| fill A
def ends (g : G) (A : List Triple) (es : List Entry) := paths (grid g es) (start g A) A
variable {g : G} {xs A : List Triple} {f : V → V} {t : Triple}
  {m : Nat} {keys : List Nat}
theorem ready_grid (hp : Packing xs) (iso : Iso g (leave xs) f) (es : List Entry) :
    Prepared xs f (grid g es) := by
  intro r hr
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
  obtain ⟨t,ht,et⟩ := slot_live hp iso z.e (List.mem_filter.mp hz).2
  rw [← z.correct]
  refine ⟨t,ht,?_,tag_hit (by rw [ordinary_foot ht.1]; exact et)⟩
  have eh : z.e ∈ footprint t := by rw [ordinary_foot ht.1]; exact et
  obtain ⟨k,hk,eq⟩ := recover (i := z.e.1) (j := z.e.2) ht eh
  obtain ⟨_,l,r,_⟩ := Orchard.appe_info hp hk
  have hn : k≠z.e.1 ∧ k≠z.e.2 :=
    ⟨fun v => l (congrArg f v.symm),fun v => r (congrArg f v.symm)⟩
  exact List.mem_map.mpr ⟨k, List.mem_filter.mpr
    ⟨List.mem_finRange _,decide_eq_true hn⟩, by rw [eq]⟩
theorem ban_free (hp : Packing xs) (iso : Iso g (leave xs) f)
    (a : live xs f t) : banned g &&& tag t = 0 := by
  apply Nat.eq_of_testBit_eq
  intro n
  simp only [Nat.testBit_and,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro hx
  obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨⟨i,j⟩,ha,ia⟩ := (bit_mem _ _).mp hs
  obtain ⟨e,hb,ib⟩ := (bit_mem _ _).mp ht
  rw [slotID_inj e _ (ib.trans ia.symm),ordinary_foot a.1] at hb
  have z := List.all_eq_true.mp (List.mem_filter.mp (choice_live hp iso a)).2 _ hb
  simp [avail,connected,ha] at z
theorem extend (hp : Packing xs) (iso : Iso g (leave xs) f)
    (P : Panel) (hP : Prepared xs f P) (A : List Triple) (ha : ∀ a∈A, live xs f a) :
    ∃ L ∈ paths P (start g A) A, ∀ t∈L, live xs f t := by
  induction P generalizing A with
  | nil => exact ⟨A,List.mem_cons_self,ha⟩
  | cons r rs ih =>
    obtain ⟨bit,opts⟩ := r
    obtain ⟨t,pt,mt,ht⟩ := hP _ List.mem_cons_self
    have sub : Prepared xs f rs := fun _ hm => hP _ (List.mem_cons_of_mem _ hm)
    rw [paths]
    split
    · exact ih sub A ha
    rename_i free
    have af : start g A &&& tag t = 0 := by
      rw [start,Nat.and_or_distrib_right,Nat.or_eq_zero_iff]
      refine ⟨ban_free hp iso pt, (free_fill _ _).mpr ?_⟩
      intro b hb
      have ne : b ≠ t := by
        intro same
        subst b
        have hh : fill A &&& bit = 0 := by
          have clear : start g A &&& bit = 0 := by simpa using free
          rw [start,Nat.and_or_distrib_right,Nat.or_eq_zero_iff] at clear
          exact clear.2
        exact ht ((free_fill _ _).mp hh _ hb)
      exact live_disjoint hp iso.inj (ha b hb) pt ne
    obtain ⟨C,hc,hh⟩ := ih sub (t::A) (List.forall_mem_cons.mpr ⟨pt,ha⟩)
    refine ⟨C,List.mem_flatMap.mpr ⟨(tag t,t),mt,?_⟩,hh⟩
    change C ∈ (if start g A &&& tag t == 0 then paths rs (start g A ||| tag t) (t::A) else [])
    rw [if_pos (by simp [af]),start,Nat.or_assoc,Nat.or_comm (fill A)]
    exact hc
theorem split_at (es : List Entry)
    (hs : ∀ B ∈ ends g A es, Remainder g B m keys) :
    Remainder g A m keys := by
  intro xs hp f iso ha
  obtain ⟨B,hb,ok⟩ := extend hp iso _ (ready_grid hp iso es) _ ha
  exact hs B hb xs hp f iso ok
end Classify.Pack.Term
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage (Remainder permutation invCheck inv_inj)
open Orchard.Orbit (G)
def id3 (t : Triple) := t.1.val*256+t.2.1.val*16+t.2.2.val
theorem id3_inj {a b : Triple} (h : id3 a = id3 b) : a = b := by
  obtain ⟨i,j,k⟩ := a
  obtain ⟨i',j',k'⟩ := b
  change i.val*256+j.val*16+k.val = i'.val*256+j'.val*16+k'.val at h
  have e₁ : i = i' := by apply Fin.ext; omega
  have e₂ : j = j' := by apply Fin.ext; omega
  have e₃ : k = k' := by apply Fin.ext; omega
  rw [e₁,e₂,e₃]
def index3 (C : List Triple) := (C.map (fun t => 2^(id3 t))).foldr (· ||| ·) 0
theorem mem3 (C : List Triple) (x : Triple) :
    (index3 C).testBit (id3 x) = true ↔ x ∈ C := by
  induction C with
  | nil => simp [index3]
  | cons t C ih =>
    change (2^(id3 t) ||| index3 C).testBit (id3 x) = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    simp only [Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · rintro (h|h)
      · left
        exact id3_inj (by grind)
      · exact Or.inr h
    · rintro (rfl|h)
      · simp
      · exact Or.inr h
def hit (m : Nat) (rows : List Nat) (C : List Triple) (n : Nat) : Bool :=
  match rows[n%16384]? with
  | none => false
  | some k =>
    let p := permutation (n >>> 14)
    let mask := index3 (ordinary C)
    invCheck p (permutation (n >>> 62)) &&
      (Keys.row m k).all fun (a,b,c) => mask.testBit (id3 (sort3 (p a) (p b) (p c)))
def checkAll (m : Nat) (rows : List Nat) : List (List Triple) → List Nat → Bool
  | [],[] => true
  | C::Cs,n::ns => hit m rows C n && checkAll m rows Cs ns
  | _,_ => false
variable {m : Nat} {rows keys : List Nat} {Cs : List (List Triple)} {w : List Nat}
  {A C xs : List Triple} {g : G} {f : V → V}
theorem hit_ok (hf : Function.Injective f) (fit : Fits xs f C)
    {n : Nat} (h : hit m rows C n = true) : Match xs m rows := by
  unfold hit at h
  split at h
  · contradiction
  next k hk =>
    obtain ⟨hi,hh⟩ := Bool.and_eq_true_iff.mp h
    let p := permutation (n >>> 14)
    refine ⟨k,List.mem_of_getElem? hk,f ∘ p,hf.comp (inv_inj hi),?_⟩
    intro a b c hb
    have ok := List.all_eq_true.mp hh (a,b,c) hb
    exact transfer_sorted (f := f) (a := p a) (b := p b) (c := p c) fit ((mem3 _ _).mp ok)
theorem get_hit (h : checkAll m rows Cs w = true) (hc : C ∈ Cs) :
    ∃ n, hit m rows C n = true := by
  induction Cs generalizing w with
  | nil => contradiction
  | cons t ts ih =>
    cases w with
    | nil => contradiction
    | cons n ns =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hc with rfl|hx
      · exact ⟨n,a⟩
      · exact ih b hx
theorem close (rows : List Nat) (es : List Entry) (w : List Nat)
    (sub : rows ⊆ keys) (h : checkAll m rows (ends g A es) w = true) :
    Remainder g A m keys := by
  intro xs hp f iso ha
  obtain ⟨C,hc,hl⟩ := extend hp iso _ (ready_grid hp iso es) _ ha
  obtain ⟨_,hh⟩ := get_hit h hc
  have fit : Fits xs f C := fun t ht => live_fits (hl t ht)
  obtain ⟨k,hk,hh⟩ := hit_ok iso.inj fit hh
  exact ⟨k,sub hk,hh⟩
end Classify.Pack.Term
namespace Classify.Keys.Kernel
open Classify.Twelve Classify.Twenty
def bits (t : Triple) := ((sides t).map flag).foldr (· ||| ·) 0
def good : Nat → List Triple → Bool
  | _,[] => true
  | m,t::ts =>
    decide (t.1<t.2.1 ∧ t.2.1<t.2.2) &&
    (bits t &&& m == 0) && good (m ||| bits t) ts
theorem good_sound {xs : List Triple} {m : Nat} (h : good m xs = true) :
    Packing xs ∧ ∀ e ∈ used xs, m.testBit (slotID e) = false := by
  induction xs generalizing m with
  | nil => simp [Packing,used]
  | cons t ts ih =>
    obtain ⟨a,b,c⟩ := t
    obtain ⟨hf,hs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hor,hd⟩ := Bool.and_eq_true_iff.mp hf
    obtain ⟨⟨hsub,hnd⟩,hfree⟩ := ih hs
    have ord : a<b ∧ b<c := of_decide_eq_true hor
    have nt : (sides (a,b,c)).Nodup := by
      simp [sides]
      grind
    have hit (e : Edge) (he : e ∈ sides (a,b,c)) :
        (bits (a,b,c)).testBit (slotID e) = true :=
      (bit_mem _ _).mpr ⟨e,he,rfl⟩
    have hzero : bits (a,b,c) &&& m = 0 := beq_iff_eq.mp hd
    refine ⟨⟨List.cons_subset.mpr ⟨(mem_blocks _ _ _).mpr ord,hsub⟩,?_⟩,?_⟩
    · change (sides (a,b,c) ++ used ts).Nodup
      refine List.nodup_append.mpr ⟨nt,hnd,?_⟩
      intro e he e' ht eq
      subst e'
      have hz := hfree e ht
      simp [Nat.testBit_or,hit e he] at hz
    · intro e he
      rcases List.mem_append.mp he with ha|hb
      · have hz := congrArg (fun n : Nat => n.testBit (slotID e)) hzero
        simpa [Nat.testBit_and,hit e ha] using hz
      · have hz := hfree e hb
        simp only [Nat.testBit_or,Bool.or_eq_false_iff] at hz
        exact hz.1
def passes (n : Nat) (keys : List Nat) := keys.all fun k => good 0 (row n k)
theorem sound {n : Nat} {keys : List Nat} (h : passes n keys = true) :
    ∀ k ∈ keys, Packing (row n k) :=
  fun k hk => (good_sound (List.all_eq_true.mp h k hk)).1
theorem join {n : Nat} {xs : List Nat} {xss : List (List Nat)}
    (a : passes n xs = true) (b : passes n xss.flatten = true) :
    passes n (xs::xss).flatten = true := by
  unfold passes at *
  rw [List.flatten_cons,List.all_append,a,b]
  rfl
end Classify.Keys.Kernel
namespace Classify.Keys.Kernel
theorem divide {n : Nat} {xs : List Nat} (i : Nat)
    (a : passes n (xs.take i) = true) (b : passes n (xs.drop i) = true) :
    passes n xs = true := by
  have h : passes n (xs.take i ++ xs.drop i) = true := by
    unfold passes at *
    rw [List.all_append,a,b]
    rfl
  simpa using h
theorem row_length (m k : Nat) : (row m k).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ n ih =>
    change (triple k :: row n (k >>> 12)).length = _
    rw [List.length_cons,ih]
end Classify.Keys.Kernel
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def x0 : Entry := ⟨(0, 1),(2,[(16390, (0, 1, 2)), (32778, (0, 1, 3)), (65554, (0, 1, 4)), (131106, (0, 1, 5)), (262210, (0, 1, 6)), (524418, (0, 1, 7)), (1048834, (0, 1, 8)), (2097666, (0, 1, 9)), (4195330, (0, 1, 10)), (8390658, (0, 1, 11))]),by decide +kernel⟩
def x1 : Entry := ⟨(0, 2),(4,[(16390, (0, 1, 2)), (134217740, (0, 2, 3)), (268435476, (0, 2, 4)), (536870948, (0, 2, 5)), (1073741892, (0, 2, 6)), (2147483780, (0, 2, 7)), (4294967556, (0, 2, 8)), (8589935108, (0, 2, 9)), (17179870212, (0, 2, 10)), (34359740420, (0, 2, 11))]),by decide +kernel⟩
def x2 : Entry := ⟨(0, 3),(8,[(32778, (0, 1, 3)), (134217740, (0, 2, 3)), (1099511627800, (0, 3, 4)), (2199023255592, (0, 3, 5)), (4398046511176, (0, 3, 6)), (8796093022344, (0, 3, 7)), (17592186044680, (0, 3, 8)), (35184372089352, (0, 3, 9)), (70368744178696, (0, 3, 10)), (140737488357384, (0, 3, 11))]),by decide +kernel⟩
def x3 : Entry := ⟨(0, 4),(16,[(65554, (0, 1, 4)), (268435476, (0, 2, 4)), (1099511627800, (0, 3, 4)), (9007199254741040, (0, 4, 5)), (18014398509482064, (0, 4, 6)), (36028797018964112, (0, 4, 7)), (72057594037928208, (0, 4, 8)), (144115188075856400, (0, 4, 9)), (288230376151712784, (0, 4, 10)), (576460752303425552, (0, 4, 11))]),by decide +kernel⟩
def x4 : Entry := ⟨(0, 5),(32,[(131106, (0, 1, 5)), (536870948, (0, 2, 5)), (2199023255592, (0, 3, 5)), (9007199254741040, (0, 4, 5)), (73786976294838206560, (0, 5, 6)), (147573952589676413088, (0, 5, 7)), (295147905179352826144, (0, 5, 8)), (590295810358705652256, (0, 5, 9)), (1180591620717411304480, (0, 5, 10)), (2361183241434822608928, (0, 5, 11))]),by decide +kernel⟩
def x5 : Entry := ⟨(0, 6),(64,[(262210, (0, 1, 6)), (1073741892, (0, 2, 6)), (4398046511176, (0, 3, 6)), (18014398509482064, (0, 4, 6)), (73786976294838206560, (0, 5, 6)), (604462909807314587353280, (0, 6, 7)), (1208925819614629174706496, (0, 6, 8)), (2417851639229258349412928, (0, 6, 9)), (4835703278458516698825792, (0, 6, 10)), (9671406556917033397651520, (0, 6, 11))]),by decide +kernel⟩
def x6 : Entry := ⟨(0, 7),(128,[(524418, (0, 1, 7)), (2147483780, (0, 2, 7)), (8796093022344, (0, 3, 7)), (36028797018964112, (0, 4, 7)), (147573952589676413088, (0, 5, 7)), (604462909807314587353280, (0, 6, 7)), (4951760157141521099596497280, (0, 7, 8)), (9903520314283042199192994432, (0, 7, 9)), (19807040628566084398385988736, (0, 7, 10)), (39614081257132168796771977344, (0, 7, 11))]),by decide +kernel⟩
def x7 : Entry := ⟨(0, 8),(256,[(1048834, (0, 1, 8)), (4294967556, (0, 2, 8)), (17592186044680, (0, 3, 8)), (72057594037928208, (0, 4, 8)), (295147905179352826144, (0, 5, 8)), (1208925819614629174706496, (0, 6, 8)), (4951760157141521099596497280, (0, 7, 8)), (40564819207303340847894502572800, (0, 8, 9)), (81129638414606681695789005145344, (0, 8, 10)), (162259276829213363391578010290432, (0, 8, 11))]),by decide +kernel⟩
def x8 : Entry := ⟨(0, 9),(512,[(2097666, (0, 1, 9)), (8589935108, (0, 2, 9)), (35184372089352, (0, 3, 9)), (144115188075856400, (0, 4, 9)), (590295810358705652256, (0, 5, 9)), (2417851639229258349412928, (0, 6, 9)), (9903520314283042199192994432, (0, 7, 9)), (40564819207303340847894502572800, (0, 8, 9)), (332306998946228968225951765070087680, (0, 9, 10)), (664613997892457936451903530140174848, (0, 9, 11))]),by decide +kernel⟩
def x9 : Entry := ⟨(0, 10),(1024,[(4195330, (0, 1, 10)), (17179870212, (0, 2, 10)), (70368744178696, (0, 3, 10)), (288230376151712784, (0, 4, 10)), (1180591620717411304480, (0, 5, 10)), (4835703278458516698825792, (0, 6, 10)), (19807040628566084398385988736, (0, 7, 10)), (81129638414606681695789005145344, (0, 8, 10)), (332306998946228968225951765070087680, (0, 9, 10)), (2722258935367507707706996859454145694720, (0, 10, 11))]),by decide +kernel⟩
def x10 : Entry := ⟨(0, 11),(2048,[(8390658, (0, 1, 11)), (34359740420, (0, 2, 11)), (140737488357384, (0, 3, 11)), (576460752303425552, (0, 4, 11)), (2361183241434822608928, (0, 5, 11)), (9671406556917033397651520, (0, 6, 11)), (39614081257132168796771977344, (0, 7, 11)), (162259276829213363391578010290432, (0, 8, 11)), (664613997892457936451903530140174848, (0, 9, 11)), (2722258935367507707706996859454145694720, (0, 10, 11))]),by decide +kernel⟩
def x11 : Entry := ⟨(1, 2),(16384,[(16390, (0, 1, 2)), (134266880, (1, 2, 3)), (268517376, (1, 2, 4)), (537018368, (1, 2, 5)), (1074020352, (1, 2, 6)), (2148024320, (1, 2, 7)), (4296032256, (1, 2, 8)), (8592048128, (1, 2, 9)), (17184079872, (1, 2, 10)), (34368143360, (1, 2, 11))]),by decide +kernel⟩
def x12 : Entry := ⟨(1, 3),(32768,[(32778, (0, 1, 3)), (134266880, (1, 2, 3)), (1099511726080, (1, 3, 4)), (2199023419392, (1, 3, 5)), (4398046806016, (1, 3, 6)), (8796093579264, (1, 3, 7)), (17592187125760, (1, 3, 8)), (35184374218752, (1, 3, 9)), (70368748404736, (1, 3, 10)), (140737496776704, (1, 3, 11))]),by decide +kernel⟩
def x13 : Entry := ⟨(1, 4),(65536,[(65554, (0, 1, 4)), (268517376, (1, 2, 4)), (1099511726080, (1, 3, 4)), (9007199254937600, (1, 4, 5)), (18014398509809664, (1, 4, 6)), (36028797019553792, (1, 4, 7)), (72057594039042048, (1, 4, 8)), (144115188078018560, (1, 4, 9)), (288230376155971584, (1, 4, 10)), (576460752311877632, (1, 4, 11))]),by decide +kernel⟩
def x14 : Entry := ⟨(1, 5),(131072,[(131106, (0, 1, 5)), (537018368, (1, 2, 5)), (2199023419392, (1, 3, 5)), (9007199254937600, (1, 4, 5)), (73786976294838599680, (1, 5, 6)), (147573952589677068288, (1, 5, 7)), (295147905179354005504, (1, 5, 8)), (590295810358707879936, (1, 5, 9)), (1180591620717415628800, (1, 5, 10)), (2361183241434831126528, (1, 5, 11))]),by decide +kernel⟩
def x15 : Entry := ⟨(1, 6),(262144,[(262210, (0, 1, 6)), (1074020352, (1, 2, 6)), (4398046806016, (1, 3, 6)), (18014398509809664, (1, 4, 6)), (73786976294838599680, (1, 5, 6)), (604462909807314588139520, (1, 6, 7)), (1208925819614629176016896, (1, 6, 8)), (2417851639229258351771648, (1, 6, 9)), (4835703278458516703281152, (1, 6, 10)), (9671406556917033406300160, (1, 6, 11))]),by decide +kernel⟩
def x16 : Entry := ⟨(1, 7),(524288,[(524418, (0, 1, 7)), (2148024320, (1, 2, 7)), (8796093579264, (1, 3, 7)), (36028797019553792, (1, 4, 7)), (147573952589677068288, (1, 5, 7)), (604462909807314588139520, (1, 6, 7)), (4951760157141521099598069760, (1, 7, 8)), (9903520314283042199195615232, (1, 7, 9)), (19807040628566084398390706176, (1, 7, 10)), (39614081257132168796780888064, (1, 7, 11))]),by decide +kernel⟩
def x17 : Entry := ⟨(1, 8),(1048576,[(1048834, (0, 1, 8)), (4296032256, (1, 2, 8)), (17592187125760, (1, 3, 8)), (72057594039042048, (1, 4, 8)), (295147905179354005504, (1, 5, 8)), (1208925819614629176016896, (1, 6, 8)), (4951760157141521099598069760, (1, 7, 8)), (40564819207303340847894505717760, (1, 8, 9)), (81129638414606681695789010386944, (1, 8, 10)), (162259276829213363391578019725312, (1, 8, 11))]),by decide +kernel⟩
def x18 : Entry := ⟨(1, 9),(2097152,[(2097666, (0, 1, 9)), (8592048128, (1, 2, 9)), (35184374218752, (1, 3, 9)), (144115188078018560, (1, 4, 9)), (590295810358707879936, (1, 5, 9)), (2417851639229258351771648, (1, 6, 9)), (9903520314283042199195615232, (1, 7, 9)), (40564819207303340847894505717760, (1, 8, 9)), (332306998946228968225951765076377600, (1, 9, 10)), (664613997892457936451903530150658048, (1, 9, 11))]),by decide +kernel⟩
def x19 : Entry := ⟨(1, 10),(4194304,[(4195330, (0, 1, 10)), (17184079872, (1, 2, 10)), (70368748404736, (1, 3, 10)), (288230376155971584, (1, 4, 10)), (1180591620717415628800, (1, 5, 10)), (4835703278458516703281152, (1, 6, 10)), (19807040628566084398390706176, (1, 7, 10)), (81129638414606681695789010386944, (1, 8, 10)), (332306998946228968225951765076377600, (1, 9, 10)), (2722258935367507707706996859454158274560, (1, 10, 11))]),by decide +kernel⟩
def x20 : Entry := ⟨(1, 11),(8388608,[(8390658, (0, 1, 11)), (34368143360, (1, 2, 11)), (140737496776704, (1, 3, 11)), (576460752311877632, (1, 4, 11)), (2361183241434831126528, (1, 5, 11)), (9671406556917033406300160, (1, 6, 11)), (39614081257132168796780888064, (1, 7, 11)), (162259276829213363391578019725312, (1, 8, 11)), (664613997892457936451903530150658048, (1, 9, 11)), (2722258935367507707706996859454158274560, (1, 10, 11))]),by decide +kernel⟩
def x21 : Entry := ⟨(2, 3),(134217728,[(134217740, (0, 2, 3)), (134266880, (1, 2, 3)), (1099914280960, (2, 3, 4)), (2199694344192, (2, 3, 5)), (4399254470656, (2, 3, 6)), (8798374723584, (2, 3, 7)), (17596615229440, (2, 3, 8)), (35193096241152, (2, 3, 9)), (70386058264576, (2, 3, 10)), (140771982311424, (2, 3, 11))]),by decide +kernel⟩
def x22 : Entry := ⟨(2, 4),(268435456,[(268435476, (0, 2, 4)), (268517376, (1, 2, 4)), (1099914280960, (2, 3, 4)), (9007200060047360, (2, 4, 5)), (18014399851659264, (2, 4, 6)), (36028799434883072, (2, 4, 7)), (72057598601330688, (2, 4, 8)), (144115196934225920, (2, 4, 9)), (288230393600016384, (2, 4, 10)), (576460786931597312, (2, 4, 11))]),by decide +kernel⟩
def x23 : Entry := ⟨(2, 5),(536870912,[(536870948, (0, 2, 5)), (537018368, (1, 2, 5)), (2199694344192, (2, 3, 5)), (9007200060047360, (2, 4, 5)), (73786976296448819200, (2, 5, 6)), (147573952592360767488, (2, 5, 7)), (295147905184184664064, (2, 5, 8)), (590295810367832457216, (2, 5, 9)), (1180591620735128043520, (2, 5, 10)), (2361183241469719216128, (2, 5, 11))]),by decide +kernel⟩
def x24 : Entry := ⟨(2, 6),(1073741824,[(1073741892, (0, 2, 6)), (1074020352, (1, 2, 6)), (4399254470656, (2, 3, 6)), (18014399851659264, (2, 4, 6)), (73786976296448819200, (2, 5, 6)), (604462909807317808578560, (2, 6, 7)), (1208925819614634543415296, (2, 6, 8)), (2417851639229268013088768, (2, 6, 9)), (4835703278458534952435712, (2, 6, 10)), (9671406556917068831129600, (2, 6, 11))]),by decide +kernel⟩
def x25 : Entry := ⟨(2, 7),(2147483648,[(2147483780, (0, 2, 7)), (2148024320, (1, 2, 7)), (8798374723584, (2, 3, 7)), (36028799434883072, (2, 4, 7)), (147573952592360767488, (2, 5, 7)), (604462909807317808578560, (2, 6, 7)), (4951760157141521106038947840, (2, 7, 8)), (9903520314283042209930412032, (2, 7, 9)), (19807040628566084417713340416, (2, 7, 10)), (39614081257132168833279197184, (2, 7, 11))]),by decide +kernel⟩
def x26 : Entry := ⟨(2, 8),(4294967296,[(4294967556, (0, 2, 8)), (4296032256, (1, 2, 8)), (17596615229440, (2, 3, 8)), (72057598601330688, (2, 4, 8)), (295147905184184664064, (2, 5, 8)), (1208925819614634543415296, (2, 6, 8)), (4951760157141521106038947840, (2, 7, 8)), (40564819207303340847907387473920, (2, 8, 9)), (81129638414606681695810479980544, (2, 8, 10)), (162259276829213363391616664993792, (2, 8, 11))]),by decide +kernel⟩
def x27 : Entry := ⟨(2, 9),(8589934592,[(8589935108, (0, 2, 9)), (8592048128, (1, 2, 9)), (35193096241152, (2, 3, 9)), (144115196934225920, (2, 4, 9)), (590295810367832457216, (2, 5, 9)), (2417851639229268013088768, (2, 6, 9)), (9903520314283042209930412032, (2, 7, 9)), (40564819207303340847907387473920, (2, 8, 9)), (332306998946228968225951790839889920, (2, 9, 10)), (664613997892457936451903573089845248, (2, 9, 11))]),by decide +kernel⟩
def x28 : Entry := ⟨(2, 10),(17179869184,[(17179870212, (0, 2, 10)), (17184079872, (1, 2, 10)), (70386058264576, (2, 3, 10)), (288230393600016384, (2, 4, 10)), (1180591620735128043520, (2, 5, 10)), (4835703278458534952435712, (2, 6, 10)), (19807040628566084417713340416, (2, 7, 10)), (81129638414606681695810479980544, (2, 8, 10)), (332306998946228968225951790839889920, (2, 9, 10)), (2722258935367507707706996859505685299200, (2, 10, 11))]),by decide +kernel⟩
def x29 : Entry := ⟨(2, 11),(34359738368,[(34359740420, (0, 2, 11)), (34368143360, (1, 2, 11)), (140771982311424, (2, 3, 11)), (576460786931597312, (2, 4, 11)), (2361183241469719216128, (2, 5, 11)), (9671406556917068831129600, (2, 6, 11)), (39614081257132168833279197184, (2, 7, 11)), (162259276829213363391616664993792, (2, 8, 11)), (664613997892457936451903573089845248, (2, 9, 11)), (2722258935367507707706996859505685299200, (2, 10, 11))]),by decide +kernel⟩
def x30 : Entry := ⟨(3, 4),(1099511627776,[(1099511627800, (0, 3, 4)), (1099511726080, (1, 3, 4)), (1099914280960, (2, 3, 4)), (9010497789624320, (3, 4, 5)), (18019896067620864, (3, 4, 6)), (36038692623613952, (3, 4, 7)), (72076285735600128, (3, 4, 8)), (144151471959572480, (3, 4, 9)), (288301844407517184, (3, 4, 10)), (576602589303406592, (3, 4, 11))]),by decide +kernel⟩
def x31 : Entry := ⟨(3, 5),(2199023255552,[(2199023255592, (0, 3, 5)), (2199023419392, (1, 3, 5)), (2199694344192, (2, 3, 5)), (9010497789624320, (3, 4, 5)), (73786982891907973120, (3, 5, 6)), (147573963584792690688, (3, 5, 7)), (295147924970562125824, (3, 5, 8)), (590295847742100996096, (3, 5, 9)), (1180591693285178736640, (3, 5, 10)), (2361183384371334217728, (3, 5, 11))]),by decide +kernel⟩
def x32 : Entry := ⟨(3, 6),(4398046511104,[(4398046511176, (0, 3, 6)), (4398046806016, (1, 3, 6)), (4399254470656, (2, 3, 6)), (18019896067620864, (3, 4, 6)), (73786982891907973120, (3, 5, 6)), (604462909820508726886400, (3, 6, 7)), (1208925819636619407261696, (3, 6, 8)), (2417851639268840768012288, (3, 6, 9)), (4835703278533283489513472, (3, 6, 10)), (9671406557062168932515840, (3, 6, 11))]),by decide +kernel⟩
def x33 : Entry := ⟨(3, 7),(8796093022208,[(8796093022344, (0, 3, 7)), (8796093579264, (1, 3, 7)), (8798374723584, (2, 3, 7)), (36038692623613952, (3, 4, 7)), (147573963584792690688, (3, 5, 7)), (604462909820508726886400, (3, 6, 7)), (4951760157141547487875563520, (3, 7, 8)), (9903520314283086179658104832, (3, 7, 9)), (19807040628566163563223187456, (3, 7, 10)), (39614081257132318330353352704, (3, 7, 11))]),by decide +kernel⟩
def x34 : Entry := ⟨(3, 8),(17592186044416,[(17592186044680, (0, 3, 8)), (17592187125760, (1, 3, 8)), (17596615229440, (2, 3, 8)), (72076285735600128, (3, 4, 8)), (295147924970562125824, (3, 5, 8)), (1208925819636619407261696, (3, 6, 8)), (4951760157141547487875563520, (3, 7, 8)), (40564819207303340900671060705280, (3, 8, 9)), (81129638414606681783749935366144, (3, 8, 10)), (162259276829213363549907684687872, (3, 8, 11))]),by decide +kernel⟩
def x35 : Entry := ⟨(3, 9),(35184372088832,[(35184372089352, (0, 3, 9)), (35184374218752, (1, 3, 9)), (35193096241152, (2, 3, 9)), (144151471959572480, (3, 4, 9)), (590295847742100996096, (3, 5, 9)), (2417851639268840768012288, (3, 6, 9)), (9903520314283086179658104832, (3, 7, 9)), (40564819207303340900671060705280, (3, 8, 9)), (332306998946228968226057318186352640, (3, 9, 10)), (664613997892457936452079452000616448, (3, 9, 11))]),by decide +kernel⟩
def x36 : Entry := ⟨(3, 10),(70368744177664,[(70368744178696, (0, 3, 10)), (70368748404736, (1, 3, 10)), (70386058264576, (2, 3, 10)), (288301844407517184, (3, 4, 10)), (1180591693285178736640, (3, 5, 10)), (4835703278533283489513472, (3, 6, 10)), (19807040628566163563223187456, (3, 7, 10)), (81129638414606681783749935366144, (3, 8, 10)), (332306998946228968226057318186352640, (3, 9, 10)), (2722258935367507707706997070560378224640, (3, 10, 11))]),by decide +kernel⟩
def x37 : Entry := ⟨(3, 11),(140737488355328,[(140737488357384, (0, 3, 11)), (140737496776704, (1, 3, 11)), (140771982311424, (2, 3, 11)), (576602589303406592, (3, 4, 11)), (2361183384371334217728, (3, 5, 11)), (9671406557062168932515840, (3, 6, 11)), (39614081257132318330353352704, (3, 7, 11)), (162259276829213363549907684687872, (3, 8, 11)), (664613997892457936452079452000616448, (3, 9, 11)), (2722258935367507707706997070560378224640, (3, 10, 11))]),by decide +kernel⟩
def x38 : Entry := ⟨(4, 5),(9007199254740992,[(9007199254741040, (0, 4, 5)), (9007199254937600, (1, 4, 5)), (9007200060047360, (2, 4, 5)), (9010497789624320, (3, 4, 5)), (73813997892602429440, (4, 5, 6)), (147618988585950117888, (4, 5, 7)), (295228969972645494784, (4, 5, 8)), (590448932746036248576, (4, 5, 9)), (1180888858292817756160, (4, 5, 10)), (2361768709386380771328, (4, 5, 11))]),by decide +kernel⟩
def x39 : Entry := ⟨(4, 6),(18014398509481984,[(18014398509482064, (0, 4, 6)), (18014398509809664, (1, 4, 6)), (18014399851659264, (2, 4, 6)), (18019896067620864, (3, 4, 6)), (73813997892602429440, (4, 5, 6)), (604462963850510115799040, (4, 6, 7)), (1208925909686621722116096, (4, 6, 8)), (2417851801358844934750208, (4, 6, 9)), (4835703584703291360018432, (4, 6, 10)), (9671407151392184210554880, (4, 6, 11))]),by decide +kernel⟩
def x40 : Entry := ⟨(4, 7),(36028797018963968,[(36028797018964112, (0, 4, 7)), (36028797019553792, (1, 4, 7)), (36028799434883072, (2, 4, 7)), (36038692623613952, (3, 4, 7)), (147618988585950117888, (4, 5, 7)), (604462963850510115799040, (4, 6, 7)), (4951760157249607490653388800, (4, 7, 8)), (9903520314463186184287813632, (4, 7, 9)), (19807040628890343571556663296, (4, 7, 10)), (39614081257744658346094362624, (4, 7, 11))]),by decide +kernel⟩
def x41 : Entry := ⟨(4, 8),(72057594037927936,[(72057594037928208, (0, 4, 8)), (72057594039042048, (1, 4, 8)), (72057598601330688, (2, 4, 8)), (72076285735600128, (3, 4, 8)), (295228969972645494784, (4, 5, 8)), (1208925909686621722116096, (4, 6, 8)), (4951760157249607490653388800, (4, 7, 8)), (40564819207303557020676616355840, (4, 8, 9)), (81129638414607041983759194783744, (4, 8, 10)), (162259276829214011909924351639552, (4, 8, 11))]),by decide +kernel⟩
def x42 : Entry := ⟨(4, 9),(144115188075855872,[(144115188075856400, (0, 4, 9)), (144115188078018560, (1, 4, 9)), (144115196934225920, (2, 4, 9)), (144151471959572480, (3, 4, 9)), (590448932746036248576, (4, 5, 9)), (2417851801358844934750208, (4, 6, 9)), (9903520314463186184287813632, (4, 7, 9)), (40564819207303557020676616355840, (4, 8, 9)), (332306998946228968658297329297653760, (4, 9, 10)), (664613997892457937172479470519451648, (4, 9, 11))]),by decide +kernel⟩
def x43 : Entry := ⟨(4, 10),(288230376151711744,[(288230376151712784, (0, 4, 10)), (288230376155971584, (1, 4, 10)), (288230393600016384, (2, 4, 10)), (288301844407517184, (3, 4, 10)), (1180888858292817756160, (4, 5, 10)), (4835703584703291360018432, (4, 6, 10)), (19807040628890343571556663296, (4, 7, 10)), (81129638414607041983759194783744, (4, 8, 10)), (332306998946228968658297329297653760, (4, 9, 10)), (2722258935367507707707861550582600826880, (4, 10, 11))]),by decide +kernel⟩
def x44 : Entry := ⟨(4, 11),(576460752303423488,[(576460752303425552, (0, 4, 11)), (576460752311877632, (1, 4, 11)), (576460786931597312, (2, 4, 11)), (576602589303406592, (3, 4, 11)), (2361768709386380771328, (4, 5, 11)), (9671407151392184210554880, (4, 6, 11)), (39614081257744658346094362624, (4, 7, 11)), (162259276829214011909924351639552, (4, 8, 11)), (664613997892457937172479470519451648, (4, 9, 11)), (2722258935367507707707861550582600826880, (4, 10, 11))]),by decide +kernel⟩
def x45 : Entry := ⟨(5, 6),(73786976294838206464,[(73786976294838206560, (0, 5, 6)), (73786976294838599680, (1, 5, 6)), (73786976296448819200, (2, 5, 6)), (73786982891907973120, (3, 5, 6)), (73813997892602429440, (4, 5, 6)), (604684270736199101972480, (5, 6, 7)), (1209294754496103365738496, (5, 6, 8)), (2418515722015911893270528, (5, 6, 9)), (4836957657055528948334592, (5, 6, 10)), (9673841527134763058462720, (5, 6, 11))]),by decide +kernel⟩
def x46 : Entry := ⟨(5, 7),(147573952589676412928,[(147573952589676413088, (0, 5, 7)), (147573952589677068288, (1, 5, 7)), (147573952592360767488, (2, 5, 7)), (147573963584792690688, (3, 5, 7)), (147618988585950117888, (4, 5, 7)), (604684270736199101972480, (5, 6, 7)), (4951760599863378868625735680, (5, 7, 8)), (9903521052152805147575058432, (5, 7, 9)), (19807041956731657705473703936, (5, 7, 10)), (39614083765889362821270994944, (5, 7, 11))]),by decide +kernel⟩
def x47 : Entry := ⟨(5, 8),(295147905179352825856,[(295147905179352826144, (0, 5, 8)), (295147905179354005504, (1, 5, 8)), (295147905184184664064, (2, 5, 8)), (295147924970562125824, (3, 5, 8)), (295228969972645494784, (4, 5, 8)), (1209294754496103365738496, (5, 6, 8)), (4951760599863378868625735680, (5, 7, 8)), (40564819208188784563432561049600, (5, 8, 9)), (81129638416082421221685769273344, (5, 8, 10)), (162259276831869694538192185720832, (5, 8, 11))]),by decide +kernel⟩
def x48 : Entry := ⟨(5, 9),(590295810358705651712,[(590295810358705652256, (0, 5, 9)), (590295810358707879936, (1, 5, 9)), (590295810367832457216, (2, 5, 9)), (590295847742100996096, (3, 5, 9)), (590448932746036248576, (4, 5, 9)), (2418515722015911893270528, (5, 6, 9)), (9903521052152805147575058432, (5, 7, 9)), (40564819208188784563432561049600, (5, 8, 9)), (332306998946230739113382841187041280, (5, 9, 10)), (664613997892460887930955323668430848, (5, 9, 11))]),by decide +kernel⟩
def x49 : Entry := ⟨(5, 10),(1180591620717411303424,[(1180591620717411304480, (0, 5, 10)), (1180591620717415628800, (1, 5, 10)), (1180591620735128043520, (2, 5, 10)), (1180591693285178736640, (3, 5, 10)), (1180888858292817756160, (4, 5, 10)), (4836957657055528948334592, (5, 6, 10)), (19807041956731657705473703936, (5, 7, 10)), (81129638416082421221685769273344, (5, 8, 10)), (332306998946230739113382841187041280, (5, 9, 10)), (2722258935367507711248771721606379601920, (5, 10, 11))]),by decide +kernel⟩
def x50 : Entry := ⟨(5, 11),(2361183241434822606848,[(2361183241434822608928, (0, 5, 11)), (2361183241434831126528, (1, 5, 11)), (2361183241469719216128, (2, 5, 11)), (2361183384371334217728, (3, 5, 11)), (2361768709386380771328, (4, 5, 11)), (9673841527134763058462720, (5, 6, 11)), (39614083765889362821270994944, (5, 7, 11)), (162259276831869694538192185720832, (5, 8, 11)), (664613997892460887930955323668430848, (5, 9, 11)), (2722258935367507711248771721606379601920, (5, 10, 11))]),by decide +kernel⟩
def x51 : Entry := ⟨(6, 7),(604462909807314587353088,[(604462909807314587353280, (0, 6, 7)), (604462909807314588139520, (1, 6, 7)), (604462909807317808578560, (2, 6, 7)), (604462909820508726886400, (3, 6, 7)), (604462963850510115799040, (4, 6, 7)), (604684270736199101972480, (5, 6, 7)), (4953573545870943043358556160, (6, 7, 8)), (9906542628832078772129759232, (6, 7, 9)), (19812480794754350229672165376, (6, 7, 10)), (39624357126598893144756977664, (6, 7, 11))]),by decide +kernel⟩
def x52 : Entry := ⟨(6, 8),(1208925819614629174706176,[(1208925819614629174706496, (0, 6, 8)), (1208925819614629176016896, (1, 6, 8)), (1208925819614634543415296, (2, 6, 8)), (1208925819636619407261696, (3, 6, 8)), (1208925909686621722116096, (4, 6, 8)), (1209294754496103365738496, (5, 6, 8)), (4953573545870943043358556160, (6, 7, 8)), (40564822834080799691782026690560, (6, 8, 9)), (81129644459235779768934878674944, (6, 8, 10)), (162259287709545739923240582643712, (6, 8, 11))]),by decide +kernel⟩
def x53 : Entry := ⟨(6, 9),(2417851639229258349412352,[(2417851639229258349412928, (0, 6, 9)), (2417851639229258351771648, (1, 6, 9)), (2417851639229268013088768, (2, 6, 9)), (2417851639268840768012288, (3, 6, 9)), (2417851801358844934750208, (4, 6, 9)), (2418515722015911893270528, (5, 6, 9)), (9906542628832078772129759232, (6, 7, 9)), (40564822834080799691782026690560, (6, 8, 9)), (332306998953482523143639540118323200, (6, 9, 10)), (664613997904547194648049821887234048, (6, 9, 11))]),by decide +kernel⟩
def x54 : Entry := ⟨(6, 10),(4835703278458516698824704,[(4835703278458516698825792, (0, 6, 10)), (4835703278458516703281152, (1, 6, 10)), (4835703278458534952435712, (2, 6, 10)), (4835703278533283489513472, (3, 6, 10)), (4835703584703291360018432, (4, 6, 10)), (4836957657055528948334592, (5, 6, 10)), (19812480794754350229672165376, (6, 7, 10)), (81129644459235779768934878674944, (6, 8, 10)), (332306998953482523143639540118323200, (6, 9, 10)), (2722258935367522214816832235004242165760, (6, 10, 11))]),by decide +kernel⟩
def x55 : Entry := ⟨(6, 11),(9671406556917033397649408,[(9671406556917033397651520, (0, 6, 11)), (9671406556917033406300160, (1, 6, 11)), (9671406556917068831129600, (2, 6, 11)), (9671406557062168932515840, (3, 6, 11)), (9671407151392184210554880, (4, 6, 11)), (9673841527134763058462720, (5, 6, 11)), (39624357126598893144756977664, (6, 7, 11)), (162259287709545739923240582643712, (6, 8, 11)), (664613997904547194648049821887234048, (6, 9, 11)), (2722258935367522214816832235004242165760, (6, 10, 11))]),by decide +kernel⟩
def x56 : Entry := ⟨(7, 8),(4951760157141521099596496896,[(4951760157141521099596497280, (0, 7, 8)), (4951760157141521099598069760, (1, 7, 8)), (4951760157141521106038947840, (2, 7, 8)), (4951760157141547487875563520, (3, 7, 8)), (4951760157249607490653388800, (4, 7, 8)), (4951760599863378868625735680, (5, 7, 8)), (4953573545870943043358556160, (6, 7, 8)), (40579674487774765411193292062720, (7, 8, 9)), (81154397215392389301286987628544, (7, 8, 10)), (162303842670627637081474378760192, (7, 8, 11))]),by decide +kernel⟩
def x57 : Entry := ⟨(7, 9),(9903520314283042199192993792,[(9903520314283042199192994432, (0, 7, 9)), (9903520314283042199195615232, (1, 7, 9)), (9903520314283042209930412032, (2, 7, 9)), (9903520314283086179658104832, (3, 7, 9)), (9903520314463186184287813632, (4, 7, 9)), (9903521052152805147575058432, (5, 7, 9)), (9906542628832078772129759232, (6, 7, 9)), (40579674487774765411193292062720, (7, 8, 9)), (332307028656789911075078362649067520, (7, 9, 10)), (664614047410059507867114526105141248, (7, 9, 11))]),by decide +kernel⟩
def x58 : Entry := ⟨(7, 10),(19807040628566084398385987584,[(19807040628566084398385988736, (0, 7, 10)), (19807040628566084398390706176, (1, 7, 10)), (19807040628566084417713340416, (2, 7, 10)), (19807040628566163563223187456, (3, 7, 10)), (19807040628890343571556663296, (4, 7, 10)), (19807041956731657705473703936, (5, 7, 10)), (19812480794754350229672165376, (6, 7, 10)), (81154397215392389301286987628544, (7, 8, 10)), (332307028656789911075078362649067520, (7, 9, 10)), (2722258935426928829592695112649303654400, (7, 10, 11))]),by decide +kernel⟩
def x59 : Entry := ⟨(7, 11),(39614081257132168796771975168,[(39614081257132168796771977344, (0, 7, 11)), (39614081257132168796780888064, (1, 7, 11)), (39614081257132168833279197184, (2, 7, 11)), (39614081257132318330353352704, (3, 7, 11)), (39614081257744658346094362624, (4, 7, 11)), (39614083765889362821270994944, (5, 7, 11)), (39624357126598893144756977664, (6, 7, 11)), (162303842670627637081474378760192, (7, 8, 11)), (664614047410059507867114526105141248, (7, 9, 11)), (2722258935426928829592695112649303654400, (7, 10, 11))]),by decide +kernel⟩
def x60 : Entry := ⟨(8, 9),(40564819207303340847894502572032,[(40564819207303340847894502572800, (0, 8, 9)), (40564819207303340847894505717760, (1, 8, 9)), (40564819207303340847907387473920, (2, 8, 9)), (40564819207303340900671060705280, (3, 8, 9)), (40564819207303557020676616355840, (4, 8, 9)), (40564819208188784563432561049600, (5, 8, 9)), (40564822834080799691782026690560, (6, 8, 9)), (40579674487774765411193292062720, (7, 8, 9)), (332428693403850878248495448577802240, (8, 9, 10)), (664816821988494453156143002653032448, (8, 9, 11))]),by decide +kernel⟩
def x61 : Entry := ⟨(8, 10),(81129638414606681695789005144064,[(81129638414606681695789005145344, (0, 8, 10)), (81129638414606681695789010386944, (1, 8, 10)), (81129638414606681695810479980544, (2, 8, 10)), (81129638414606681783749935366144, (3, 8, 10)), (81129638414607041983759194783744, (4, 8, 10)), (81129638416082421221685769273344, (5, 8, 10)), (81129644459235779768934878674944, (6, 8, 10)), (81154397215392389301286987628544, (7, 8, 10)), (332428693403850878248495448577802240, (8, 9, 10)), (2722259178756422951527041946821161123840, (8, 10, 11))]),by decide +kernel⟩
def x62 : Entry := ⟨(8, 11),(162259276829213363391578010288128,[(162259276829213363391578010290432, (0, 8, 11)), (162259276829213363391578019725312, (1, 8, 11)), (162259276829213363391616664993792, (2, 8, 11)), (162259276829213363549907684687872, (3, 8, 11)), (162259276829214011909924351639552, (4, 8, 11)), (162259276831869694538192185720832, (5, 8, 11)), (162259287709545739923240582643712, (6, 8, 11)), (162303842670627637081474378760192, (7, 8, 11)), (664816821988494453156143002653032448, (8, 9, 11)), (2722259178756422951527041946821161123840, (8, 10, 11))]),by decide +kernel⟩
def x63 : Entry := ⟨(9, 10),(332306998946228968225951765070086144,[(332306998946228968225951765070087680, (0, 9, 10)), (332306998946228968225951765076377600, (1, 9, 10)), (332306998946228968225951790839889920, (2, 9, 10)), (332306998946228968226057318186352640, (3, 9, 10)), (332306998946228968658297329297653760, (4, 9, 10)), (332306998946230739113382841187041280, (5, 9, 10)), (332306998953482523143639540118323200, (6, 9, 10)), (332307028656789911075078362649067520, (7, 9, 10)), (332428693403850878248495448577802240, (8, 9, 10)), (2723255856364346394611674714749355950080, (9, 10, 11))]),by decide +kernel⟩
def x64 : Entry := ⟨(9, 11),(664613997892457936451903530140172288,[(664613997892457936451903530140174848, (0, 9, 11)), (664613997892457936451903530150658048, (1, 9, 11)), (664613997892457936451903573089845248, (2, 9, 11)), (664613997892457936452079452000616448, (3, 9, 11)), (664613997892457937172479470519451648, (4, 9, 11)), (664613997892460887930955323668430848, (5, 9, 11)), (664613997904547194648049821887234048, (6, 9, 11)), (664614047410059507867114526105141248, (7, 9, 11)), (664816821988494453156143002653032448, (8, 9, 11)), (2723255856364346394611674714749355950080, (9, 10, 11))]),by decide +kernel⟩
def x65 : Entry := ⟨(10, 11),(2722258935367507707706996859454145691648,[(2722258935367507707706996859454145694720, (0, 10, 11)), (2722258935367507707706996859454158274560, (1, 10, 11)), (2722258935367507707706996859505685299200, (2, 10, 11)), (2722258935367507707706997070560378224640, (3, 10, 11)), (2722258935367507707707861550582600826880, (4, 10, 11)), (2722258935367507711248771721606379601920, (5, 10, 11)), (2722258935367522214816832235004242165760, (6, 10, 11)), (2722258935426928829592695112649303654400, (7, 10, 11)), (2722259178756422951527041946821161123840, (8, 10, 11)), (2723255856364346394611674714749355950080, (9, 10, 11))]),by decide +kernel⟩
end Classify.Pack.Term
namespace Classify.Site
open Classify.Twelve
open Orchard.Orbit (G Iso connected)
def indexed (g : G) (z b : Nat) : Bool :=
  (vs.all fun i => !connected g i i) && pairs.all fun (i,j) =>
    connected g i j == z.testBit (66*b+j.val*(j.val-1)/2+i.val)
def omission (xs : List Triple) (u : V → V) (z b : Nat) : Prop :=
  ∀ i j : V, i<j → (z.testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
    (u i,u j) ∉ used xs ∧ (u j,u i) ∉ used xs)
theorem connected_symm (g : G) (i j : V) : connected g i j = connected g j i := by
  simp [connected,Bool.or_comm]
theorem leave_lt {xs : List Triple} (hp : Packing xs) {i j : V} (lt : i<j) :
    connected (leave xs) i j = true ↔ (i,j) ∉ used xs ∧ (j,i) ∉ used xs := by
  have nlt : ¬j<i := fun e => Fin.lt_irrefl _ (Fin.lt_trans e lt)
  have h : (j,i) ∉ used xs := fun e => nlt ((mem_pairs _ _).mp (used_subset hp.1 e))
  simp [connected,leave,mem_pairs,lt,nlt,h]
theorem leave_conn {xs : List Triple} (hp : Packing xs) {i j : V} (ne : i≠j) :
    connected (leave xs) i j = true ↔ (i,j) ∉ used xs ∧ (j,i) ∉ used xs := by
  rcases Fin.lt_or_le i j with h|h
  · exact leave_lt hp h
  have h' : j < i := by grind
  rw [connected_symm,leave_lt hp h',and_comm]
theorem iso_of_code {xs : List Triple} {g : G} {z b : Nat} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u) (he : omission xs u z b)
    (ok : indexed g z b = true) : Iso g (leave xs) u := by
  obtain ⟨diag,off⟩ := Bool.and_eq_true_iff.mp ok
  have base (i j : V) (lt : i<j) :
      connected g i j = connected (leave xs) (u i) (u j) := by
    have q := List.all_eq_true.mp off (i,j) ((mem_pairs _ _).mpr lt)
    have e : connected g i j = z.testBit (66*b+j.val*(j.val-1)/2+i.val) := beq_iff_eq.mp q
    rw [e,Bool.eq_iff_iff,he i j lt,leave_conn hp (fun h => (Fin.ne_of_lt lt) (hu h))]
  refine ⟨hu,Classify.Twenty.onto hu,?_⟩
  intro i j
  by_cases eq : i=j
  · subst j
    have e : connected g i i = false := by
      simpa using List.all_eq_true.mp diag i (List.mem_finRange i)
    rw [e]
    simp [connected,leave,mem_pairs]
  rcases Fin.lt_or_le i j with h|h
  · exact base i j h
  rw [connected_symm,connected_symm (leave xs)]
  exact base j i (by grind)
theorem by_index {xs : List Triple} {g : G} {z b m : Nat}
    {u : V → V} {keys : List Nat}
    (hp : Packing xs) (hu : Function.Injective u) (he : omission xs u z b)
    (cov : Pack.Checked g m keys) (ok : indexed g z b = true) :
    Pack.Match xs m keys :=
  cov xs hp u (iso_of_code hp hu he ok)
theorem pos_mem (k a m : Nat) (ha : a < m) :
    Keys.triple (k >>> (12*a)) ∈ Keys.row m k := by
  induction m generalizing a k with
  | zero => omega
  | succ m ih =>
    change _ ∈ Keys.triple k :: Keys.row m (k >>> 12)
    cases a with
    | zero => simp
    | succ a =>
      apply List.mem_cons_of_mem
      have h := ih (k >>> 12) a (by omega)
      rw [← Nat.shiftRight_add] at h
      rw [show 12*(a+1)=12+12*a by omega]
      exact h
end Classify.Site

namespace Audit
open Lean.Grind

variable {K : Type} [Lean.Grind.Field K]
abbrev V (K : Type) := K × K × K
def scale (t : K) (a : V K) : V K := (t*a.1, t*a.2.1, t*a.2.2)
def add (p q : V K) : V K := (p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)
def cross (a b : V K) : V K :=
  (a.2.1*b.2.2 - a.2.2*b.2.1, a.2.2*b.1 - a.1*b.2.2, a.1*b.2.1 - a.2.1*b.1)
def dot (a b : V K) : K := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def det (a b c : V K) : K := dot (cross a b) c
def lin (a b c x : V K) : V K := add (add (scale x.1 a) (scale x.2.1 b)) (scale x.2.2 c)
def adj (a b c p : V K) : V K := (det p b c, det a p c, det a b p)
def diag (r x : V K) : V K := (r.1*x.1,r.2.1*x.2.1,r.2.2*x.2.2)
def e₁ : V K := (1,0,0)
def e₂ : V K := (0,1,0)
def e₃ : V K := (0,0,1)
def ones : V K := (1,1,1)
def eqv (a b : V K) : Prop := ∃ t : K, t ≠ 0 ∧ a = scale t b

def Projective (f : V K → V K) : Prop :=
  ∃ x y z : V K, det x y z ≠ 0 ∧ ∀ p, f p = lin x y z p

/-- The normalized frame preserves all determinants up to a single nonzero scalar. -/
def FrameClaim : Prop := ∀ (a b c d : V K),
    det a b c ≠ 0 → det d b c ≠ 0 → det a d c ≠ 0 → det a b d ≠ 0 →
    ∃ (f : V K → V K) (t : K), t ≠ 0 ∧
      (∀ p q r, det (f p) (f q) (f r) = t * det p q r) ∧
      Projective f ∧ eqv (f a) e₁ ∧ eqv (f b) e₂ ∧ eqv (f c) e₃ ∧ eqv (f d) ones

/-- One new point on a prescribed exact line uses a nonzero scalar. -/
def FreeClaim : Prop := ∀ (a b c p : V K),
    det a b c ≠ 0 → det p b c ≠ 0 → det a p c ≠ 0 → det a b p = 0 →
    ∃ u : K, u ≠ 0 ∧ eqv (add a (scale u b)) p

/-- Two prescribed exact lines determine the new point uniquely up to scale. -/
def MeetClaim : Prop := ∀ (a b c d p : V K),
    det a b c ≠ 0 → det c d a ≠ 0 → det c p a ≠ 0 →
    det a b p = 0 → det c d p = 0 →
    eqv (cross (cross a b) (cross c d)) p

theorem det_scale (a b c : V K) (u v w : K) :
    det (scale u a) (scale v b) (scale w c) = u*v*w*det a b c := by
  simp only [det,cross,dot,scale]
  grind

theorem det_diag (a b c r : V K) :
    det (diag r a) (diag r b) (diag r c) = r.1*r.2.1*r.2.2*det a b c := by
  simp only [det,cross,dot,diag]
  grind

theorem det_lin (a b c x y z : V K) :
    det (lin a b c x) (lin a b c y) (lin a b c z) = det a b c*det x y z := by
  simp only [det,cross,dot,lin,add,scale]
  grind

theorem cramer (a b c p : V K) :
    lin a b c (adj a b c p) = scale (det a b c) p := by
  apply Prod.ext
  · simp only [det,cross,dot,adj,lin,add,scale]
    grind
  · apply Prod.ext <;> simp only [det,cross,dot,adj,lin,add,scale] <;> grind

theorem det_adj (a b c x y z : V K) (h : det a b c ≠ 0) :
    det (adj a b c x) (adj a b c y) (adj a b c z) =
      det a b c * det a b c * det x y z := by
  have e := det_lin a b c (adj a b c x) (adj a b c y) (adj a b c z)
  rw [cramer,cramer,cramer,det_scale] at e
  grind

private theorem adj_left (a b c : V K) : adj a b c a = (det a b c,0,0) := by
  simp only [adj,Prod.mk.injEq,det,dot,cross]
  grind

private theorem adj_mid (a b c : V K) : adj a b c b = (0,det a b c,0) := by
  simp only [adj,Prod.mk.injEq,det,dot,cross]
  grind

private theorem adj_right (a b c : V K) : adj a b c c = (0,0,det a b c) := by
  simp only [adj,Prod.mk.injEq,det,dot,cross]
  grind

theorem adj_linear (a b c r p : V K) :
    diag r (adj a b c p) = lin (diag r (adj a b c e₁))
      (diag r (adj a b c e₂)) (diag r (adj a b c e₃)) p := by
  simp only [adj,det,dot,cross,diag,lin,e₁,e₂,e₃,scale,add,Prod.mk.injEq]
  grind

theorem frame : FrameClaim (K := K) := by
  intro a b c d h hx hy hz
  let m := det a b c
  let r : V K := ((det d b c)⁻¹,(det a d c)⁻¹,(det a b d)⁻¹)
  have h₁ := Lean.Grind.Field.inv_mul_cancel hx
  have h₂ := Lean.Grind.Field.inv_mul_cancel hy
  have h₃ := Lean.Grind.Field.inv_mul_cancel hz
  refine ⟨fun x => diag r (adj a b c x), r.1*r.2.1*r.2.2*(m*m), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [r,m]
    grind
  · intro x y z
    rw [det_diag, det_adj _ _ _ _ _ _ h]
    unfold m
    grind
  · refine ⟨_,_,_,?_, adj_linear a b c r⟩
    rw [det_diag,det_adj _ _ _ _ _ _ h]
    have hz' : det (e₁ : V K) e₂ e₃ = 1 := by
      simp only [e₁,e₂,e₃,det,dot,cross]
      grind
    rw [hz']
    simp only [r]
    grind
  · refine ⟨r.1*m,?_,?_⟩
    · simp only [r,m]
      grind
    simp only [adj_left]
    simp only [diag, e₁, scale, m, Prod.mk.injEq]
    grind
  · refine ⟨r.2.1*m,?_,?_⟩
    · simp only [r,m]
      grind
    simp only [adj_mid]
    simp only [diag, e₂, scale, m, Prod.mk.injEq]
    grind
  · refine ⟨r.2.2*m,?_,?_⟩
    · simp only [r,m]
      grind
    simp only [adj_right]
    simp only [diag, e₃, scale, m, Prod.mk.injEq]
    grind
  · refine ⟨1,?_,?_⟩
    · grind
    simp only [diag, r, adj, ones, scale, Prod.mk.injEq]
    grind

theorem free : FreeClaim (K := K) := by
  intro a b c p h hx hy hz
  have e := cramer a b c p
  have hi := Lean.Grind.Field.inv_mul_cancel hx
  refine ⟨(det p b c)⁻¹ * det a p c, by grind, (det p b c)⁻¹ * det a b c, by grind, ?_⟩
  simp only [lin,adj,add,scale,Prod.mk.injEq] at e ⊢
  grind

theorem meet_identity (a b c d : V K) :
    cross (cross a b) (cross c d) =
      add (scale (det a b d) c) (scale (-det a b c) d) := by
  simp only [cross,det,dot,add,scale,Prod.mk.injEq]
  grind

theorem det_lin_last (a b c d f : V K) (u v w : K) :
    det a b (add (add (scale u c) (scale v d)) (scale w f)) =
      u * det a b c + v * det a b d + w * det a b f := by
  simp only [det,cross,dot,scale,add]
  grind

theorem det_scale_last (a b c : V K) (u : K) :
    det a b (scale u c) = u * det a b c := by
  simp only [det,cross,dot,scale]
  grind

theorem meet : MeetClaim (K := K) := by
  intro a b c d p h hx hy hp hq
  have e := cramer c d a p
  have z := congrArg (det a b) e
  simp only [lin,adj,det_lin_last,det_scale_last] at z
  have hi := Lean.Grind.Field.inv_mul_cancel hy
  refine ⟨-det a b c * det c d a * (det c p a)⁻¹, by grind, ?_⟩
  rw [meet_identity]
  simp only [lin,adj,add,scale,Prod.mk.injEq] at e ⊢
  grind

variable {I : Type} [DecidableEq I]

inductive Step (I : Type) where
  | line (i a b witness : I)
  | meet (i a b c d : I)

def Step.out : Step I → I
  | .line i _ _ _ | .meet i _ _ _ _ => i

def Step.cost : Step I → Nat
  | .line .. => 1
  | .meet .. => 0

def Step.supply (op : Step I) (u : K) (q : I → V K) : V K :=
  match op with
  | .line _ a b _ => add (q a) (scale u (q b))
  | .meet _ a b c d => cross (cross (q a) (q b)) (cross (q c) (q d))

def Step.write (op : Step I) (u : K) (q : I → V K) (i : I) : V K :=
  if i = op.out then op.supply u q else q i

def Step.legal (P : I → V K) (S : List I) : Step I → Prop
  | .line i a b c =>
    a ∈ S ∧ b ∈ S ∧
    det (P a) (P b) (P c) ≠ 0 ∧ det (P i) (P b) (P c) ≠ 0 ∧
    det (P a) (P i) (P c) ≠ 0 ∧ det (P a) (P b) (P i) = 0
  | .meet i a b c d =>
    a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧
    det (P a) (P b) (P c) ≠ 0 ∧ det (P c) (P d) (P a) ≠ 0 ∧
    det (P c) (P i) (P a) ≠ 0 ∧ det (P a) (P b) (P i) = 0 ∧
    det (P c) (P d) (P i) = 0

def legal (P : I → V K) : List I → List (Step I) → Prop
  | S, [] => ∀ i, i ∈ S
  | S, op::ops => op.legal P S ∧ legal P (op.out::S) ops

def run (q : I → V K) (us : List K) : List (Step I) → I → V K
  | [] => q
  | op::ops => run (op.write (us.headD 1) q) (us.drop op.cost) ops

def start (a b c : I) (i : I) : V K :=
  if i=a then e₁ else if i=b then e₂ else if i=c then e₃ else ones

def preserves (f : V K → V K) : Prop :=
  ∀ x y z, det (f x) (f y) (f z) = 0 ↔ det x y z = 0

def represents (q P : I → V K) (f : V K → V K) (S : List I) : Prop :=
  ∀ i, i ∈ S → eqv (q i) (f (P i))

/-- For every legal chart the scalar count is exactly the number of line steps.
Every prescribed and absent collinearity is preserved by the reconstructed rows. -/
def Reconstruction : Prop := ∀ (P : I → V K) (a b c d : I) (ops : List (Step I)),
    [a,b,c,d].Nodup →
    det (P a) (P b) (P c) ≠ 0 → det (P d) (P b) (P c) ≠ 0 →
    det (P a) (P d) (P c) ≠ 0 → det (P a) (P b) (P d) ≠ 0 →
    legal P [a,b,c,d] ops →
    ∃ us : List K, us.length = (ops.map Step.cost).sum ∧ (∀ v ∈ us, v ≠ 0) ∧
      let q := run (start a b c) us ops
      (∀ i j l, det (q i) (q j) (q l) = 0 ↔ det (P i) (P j) (P l) = 0) ∧
      ∃ f : V K → V K, Projective f ∧ preserves f ∧ ∀ i, eqv (q i) (f (P i))

theorem eqv.refl (x : V K) : eqv x x := by
  refine ⟨1,by grind,?_⟩
  apply Prod.ext
  · simp only [scale]
    grind
  · apply Prod.ext <;> simp only [scale] <;> grind

theorem eqv.symm {x y : V K} (h : eqv x y) : eqv y x := by
  obtain ⟨t,ht,rfl⟩ := h
  have hi := Lean.Grind.Field.inv_mul_cancel ht
  refine ⟨t⁻¹,by grind,?_⟩
  apply Prod.ext
  · simp only [scale]
    grind
  · apply Prod.ext <;> simp only [scale] <;> grind

theorem eqv.det_iff {a b c x y z : V K} {f : V K → V K}
    (hf : preserves f) (ha : eqv a (f x)) (hb : eqv b (f y)) (hc : eqv c (f z)) :
    det a b c = 0 ↔ det x y z = 0 := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  obtain ⟨w,hw,rfl⟩ := hc
  rw [det_scale, ← hf x y z]
  grind

omit [DecidableEq I] in
theorem one_step {P q : I → V K} {f : V K → V K} {S : List I} {op : Step I}
    (hf : preserves f) (hq : represents q P f S) (h : op.legal P S) :
    ∃ u : K, u ≠ 0 ∧ eqv (op.supply u q) (f (P op.out)) := by
  cases op with
  | line i a b c =>
    obtain ⟨aS,bS,h₁,h₂,h₃,h₄⟩ := h
    have ha := hq a aS
    have hb := hq b bS
    have hc := eqv.refl (f (P c))
    have hi := eqv.refl (f (P i))
    exact free _ _ _ _ (mt (eqv.det_iff hf ha hb hc).mp h₁)
      (mt (eqv.det_iff hf hi hb hc).mp h₂) (mt (eqv.det_iff hf ha hi hc).mp h₃)
      ((eqv.det_iff hf ha hb hi).mpr h₄)
  | meet i a b c d =>
    obtain ⟨aS,bS,cS,dS,h₁,h₂,h₃,h₄,h₅⟩ := h
    have ha := hq a aS
    have hb := hq b bS
    have hc := hq c cS
    have hd := hq d dS
    have hi := eqv.refl (f (P i))
    exact ⟨1,by grind,meet _ _ _ _ _ (mt (eqv.det_iff hf ha hb hc).mp h₁)
      (mt (eqv.det_iff hf hc hd ha).mp h₂) (mt (eqv.det_iff hf hc hi ha).mp h₃)
      ((eqv.det_iff hf ha hb hi).mpr h₄) ((eqv.det_iff hf hc hd hi).mpr h₅)⟩
theorem run_steps {P q : I → V K} {f : V K → V K} {S : List I}
    (hf : preserves f) (hq : represents q P f S)
    (ops : List (Step I)) (h : legal P S ops) :
    ∃ us : List K, us.length = (ops.map Step.cost).sum ∧ (∀ v ∈ us, v ≠ 0) ∧
      ∀ i, eqv (run q us ops i) (f (P i)) := by
  induction ops generalizing S q with
  | nil => exact ⟨[],rfl,fun _ hv => (List.not_mem_nil hv).elim,fun i => hq i (h i)⟩
  | cons op ops ih =>
    obtain ⟨ho,ht⟩ := h
    obtain ⟨u,hu,he⟩ := one_step hf hq ho
    have hr : represents (op.write u q) P f (op.out::S) := by
      intro i hi
      by_cases hio : i = op.out
      · subst i
        simpa [Step.write] using he
      · rw [Step.write, if_neg hio]
        exact hq i ((List.mem_cons.mp hi).resolve_left hio)
    obtain ⟨us,hL,hU,hQ⟩ := ih hr ht
    cases op with
    | line i a b c =>
      refine ⟨u::us,?_,?_,?_⟩
      · simp only [List.map_cons,List.sum_cons,List.length_cons,Step.cost]
        omega
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hu
        · exact hU v hv
      · exact hQ
    | meet i a b c d =>
      refine ⟨us,?_,hU,?_⟩
      · simp only [List.map_cons,List.sum_cons,Step.cost,Nat.zero_add,hL]
      · exact hQ

theorem reconstruct : Reconstruction (I:=I) (K:=K) := by
  intro P a b c d ops hd h₁ h₂ h₃ h₄ ho
  obtain ⟨f,t,ht,he,hpr,ha,hb,hc,hw⟩ := frame _ _ _ _ h₁ h₂ h₃ h₄
  have hf : preserves f := by
    intro x y z
    rw [he]
    clear he
    grind
  have hq : represents (start a b c) P f [a,b,c,d] := by
    simp at hd
    intro i hi
    simp at hi
    rcases hi with rfl | rfl | rfl | rfl
    · simpa [start] using ha.symm
    · simpa [start,Ne.symm hd.1.1] using hb.symm
    · simpa [start,Ne.symm hd.1.2.1,Ne.symm hd.2.1.1] using hc.symm
    · simpa [start,Ne.symm hd.1.2.2,Ne.symm hd.2.1.2,Ne.symm hd.2.2] using hw.symm
  obtain ⟨us,hl,hu,hr⟩ := run_steps hf hq ops ho
  exact ⟨us,hl,hu,fun i j k => eqv.det_iff hf (hr i) (hr j) (hr k),f,hpr,hf,hr⟩

end Audit

namespace Orchard

abbrev Row := V × V × V × V × V
def basis (n : Nat) := (1 : Nat) <<< n

def parity (s : Nat → Bool) (m : Nat) : Nat → Bool
  | 0 => false
  | n+1 => xor (parity s m n) (m.testBit n && s n)

theorem basis_bit (n i : Nat) : (basis n).testBit i = decide (n=i) := by
  unfold basis
  rw [Nat.testBit_shiftLeft]
  by_cases q : n=i
  · subst i
    rw [Nat.sub_self, decide_eq_true (Nat.le_refl n), decide_eq_true (Eq.refl n)]
    rfl
  · by_cases h : n ≤ i
    · obtain ⟨j,hj⟩ : ∃ j, i-n=j+1 := ⟨i-n-1, by omega⟩
      rw [hj, Nat.testBit_succ, show 1 / 2 = 0 by rfl, Nat.zero_testBit]
      simp [q]
    · simp [h,q]

theorem parity_basis (s : Nat → Bool) (n k : Nat) :
    parity s (basis n) k = if n < k then s n else false := by
  induction k with
  | zero => rw [parity, if_neg (Nat.not_lt_zero n)]
  | succ k ih =>
    rw [parity, ih, basis_bit]
    by_cases h : n=k
    · subst n; simp
    · have e : n<k+1 ↔ n<k := by omega
      simp [h,e]

theorem parity_xor (s : Nat → Bool) (a b k : Nat) :
    parity s (a ^^^ b) k = xor (parity s a k) (parity s b k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [parity, parity, parity, ih, Nat.testBit_xor]
    cases parity s a k <;> cases parity s b k <;> cases a.testBit k <;>
      cases b.testBit k <;> cases s k <;> rfl

theorem parity_zero (s : Nat → Bool) (k : Nat) : parity s 0 k = false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [parity, ih, Nat.zero_testBit]; rfl

def idx (a b c : V) := 1 + 144*a.val + 12*b.val + c.val

def slot (n : Nat) : V := ⟨n % 12, Nat.mod_lt n (by decide)⟩

def extend (w : V → V → V → Bool) (n : Nat) : Bool :=
  if n = 0 then true else w (slot ((n-1)/144)) (slot ((n-1)/12)) (slot (n-1))

theorem ext_idx (w : V → V → V → Bool) (a b c : V) :
    extend w (idx a b c) = w a b c := by
  unfold extend idx slot
  rw [if_neg (by omega)]
  congr 1 <;> apply Fin.ext <;> simp only <;> omega

def eval (w : V → V → V → Bool) (m : Nat) := parity (extend w) m 1729

theorem eval_basis (w : V → V → V → Bool) (a b c : V) :
    eval w (basis (idx a b c)) = w a b c := by
  unfold eval
  rw [parity_basis, if_pos (show idx a b c < 1729 by unfold idx; omega), ext_idx]

theorem eval_one (w : V → V → V → Bool) : eval w (basis 0) = true := by
  unfold eval
  rw [parity_basis, if_pos (by decide : 0<1729)]
  rfl

theorem eval_xor (w : V → V → V → Bool) (a b : Nat) :
    eval w (a ^^^ b) = xor (eval w a) (eval w b) := parity_xor _ _ _ _

def atom (a b c : V) : Nat :=
  if a < b then
    if b < c then basis (idx a b c)
    else if a < c then basis 0 ^^^ basis (idx a c b)
    else basis (idx c a b)
  else
    if a < c then basis 0 ^^^ basis (idx b a c)
    else if b < c then basis (idx b c a)
    else basis 0 ^^^ basis (idx c b a)

def validRow (T : List Triple) (r : Row) : Prop :=
  let (a,b,c,i,j) := r
  ((a,b,c) ∈ T ∨ (b,a,c) ∈ T) ∧ a≠c ∧
    ¬(i=a ∨ i=b ∨ i=c) ∧ ¬(j=a ∨ j=b ∨ j=c)

instance (T : List Triple) (r : Row) : Decidable (validRow T r) := by
  change Decidable (((r.1,r.2.1,r.2.2.1) ∈ T ∨ (r.2.1,r.1,r.2.2.1) ∈ T) ∧ r.1≠r.2.2.1 ∧
    ¬(r.2.2.2.1=r.1 ∨ r.2.2.2.1=r.2.1 ∨ r.2.2.2.1=r.2.2.1) ∧ ¬(r.2.2.2.2=r.1 ∨ r.2.2.2.2=r.2.1 ∨ r.2.2.2.2=r.2.2.1))
  infer_instance

def row (r : Row) : Nat :=
  let (a,b,c,i,j) := r
  (atom a b i ^^^ atom a c j) ^^^ (atom a b j ^^^ atom a c i)

def total : List Row → Nat
  | [] => 0
  | r :: rs => row r ^^^ total rs

def check (T : List Triple) (rs : List Row) : Bool :=
  rs.all (fun r => decide (validRow T r)) && (total rs == basis 0)

end Orchard



namespace Audit.Bridge
open Lean.Grind

abbrev I := Fin 12
abbrev Row := I × I × I

variable {K : Type} [Lean.Grind.Field K]

def exactOn (P : I → Audit.V K) (T : List Row) : Prop :=
  ∀ a b c, Orchard.Appears T a b c →
    ∀ i, det (P a) (P b) (P i) = 0 ↔ i=a ∨ i=b ∨ i=c

def outside (T : List Row) (a b i c : I) : Prop :=
  Orchard.Appears T a b i ∧ c ≠ a ∧ c ≠ b ∧ c ≠ i

def supported (T : List Row) (S : List I) : Step I → Prop
  | .line i a b c => a ∈ S ∧ b ∈ S ∧ outside T a b i c
  | .meet i a b c d => a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧
                        outside T a b i c ∧ outside T c d i a

def plan (T : List Row) : List I → List (Step I) → Prop
  | S, [] => ∀ i, i ∈ S
  | S, op::ops => supported T S op ∧ plan T (op.out::S) ops

theorem out_info {P : I → Audit.V K} {T : List Row} {a b i c : I}
    (hp : exactOn P T) (h : outside T a b i c) :
    det (P a) (P b) (P c) ≠ 0 ∧ det (P i) (P b) (P c) ≠ 0 ∧
    det (P a) (P i) (P c) ≠ 0 ∧ det (P a) (P b) (P i) = 0 := by
  obtain ⟨hh,h1,h2,h3⟩ := h
  have hu : Orchard.Appears T i b a := by unfold Orchard.Appears at hh ⊢; grind
  have hv : Orchard.Appears T a i b := by unfold Orchard.Appears at hh ⊢; grind
  rw [Ne,Ne,Ne,hp a b i hh c,hp i b a hu c,hp a i b hv c,hp a b i hh i]
  grind

theorem plan_legal {P : I → Audit.V K} {T : List Row}
    (hp : exactOn P T) {S : List I} {ops : List (Step I)}
    (h : plan T S ops) : legal P S ops := by
  induction ops generalizing S with
  | nil => exact h
  | cons op ops ih =>
    obtain ⟨hs,ht⟩ := h
    refine ⟨?_,ih ht⟩
    cases op with
    | line i a b c =>
      obtain ⟨aS,bS,he⟩ := hs
      exact ⟨aS,bS,out_info hp he⟩
    | meet i a b c d =>
      obtain ⟨aS,bS,cS,dS,hu,hv⟩ := hs
      obtain ⟨u₁,_,_,u₄⟩ := out_info hp hu
      obtain ⟨v₁,_,v₃,v₄⟩ := out_info hp hv
      exact ⟨aS,bS,cS,dS,u₁,v₁,v₃,u₄,v₄⟩

def Base (T : List Row) (a b c d : I) : Prop :=
  ∃ i, [a,b,c,d,i].Nodup ∧ Orchard.Appears T a b i ∧ Orchard.Appears T c d i

theorem base_info {P : I → Audit.V K} {T : List Row}
    (hp : exactOn P T) {a b c d : I} (h : Base T a b c d) :
    [a,b,c,d].Nodup ∧ det (P a) (P b) (P c) ≠ 0 ∧
    det (P d) (P b) (P c) ≠ 0 ∧ det (P a) (P d) (P c) ≠ 0 ∧
    det (P a) (P b) (P d) ≠ 0 := by
  obtain ⟨i,hN,h₁,h₂⟩ := h
  simp at hN
  have hd : det (P d) (P b) (P c) = det (P c) (P d) (P b) := by
    simp only [det,dot,cross]
    grind
  have ha : det (P a) (P d) (P c) = -det (P c) (P d) (P a) := by
    simp only [det,dot,cross]
    grind
  have hx := (out_info hp (c:=a) (a:=c) (b:=d) (i:=i) ⟨h₂,by grind⟩).1
  have hy := (out_info hp (c:=b) (a:=c) (b:=d) (i:=i) ⟨h₂,by grind⟩).1
  refine ⟨by simp; grind,(out_info hp (c:=c) (a:=a) (b:=b) (i:=i) ⟨h₁,by grind⟩).1,?_,?_,
    (out_info hp (c:=d) (a:=a) (b:=b) (i:=i) ⟨h₁,by grind⟩).1⟩
  · rw [hd]
    exact hy
  · rw [ha]
    grind

theorem from_packing3 {T : List Row} {p : I → V K}
    (hex : exactOn p T) {a b c d : I} {ops : List (Step I)}
    (hb : Base T a b c d) (hs : plan T [a,b,c,d] ops) :
    ∃ us : List K, us.length = (ops.map Step.cost).sum ∧ (∀ v ∈ us, v ≠ 0) ∧
      let q := run (start a b c) us ops
      ∀ i j l, det (q i) (q j) (q l) = 0 ↔ det (p i) (p j) (p l) = 0 := by
  obtain ⟨hn,h₁,h₂,h₃,h₄⟩ := base_info hex hb
  obtain ⟨us,hl,hu,he,_⟩ :=
    reconstruct _ _ _ _ _ _ hn h₁ h₂ h₃ h₄ (plan_legal hex hs)
  exact ⟨us,hl,hu,he⟩
end Audit.Bridge

namespace Audit.Cert
open Lean.Grind Audit.Bridge Lean.Grind.CommRing

abbrev Point := V Poly
abbrev Points := I → Point
def X := Poly.ofMon (.mult ⟨0,1⟩ .unit)
def Y := Poly.ofMon (.mult ⟨1,1⟩ .unit)
def ctx {K : Type} (x y : K) : Context K := .branch 1 (.leaf x) (.leaf y)
def sub (a b : Poly) := a.combine (b.mulConst (-1))
def addP (a b : Point) : Point :=
  (a.1.combine b.1,a.2.1.combine b.2.1,a.2.2.combine b.2.2)
def scaleP (u : Poly) (a : Point) : Point :=
  (u.mul a.1,u.mul a.2.1,u.mul a.2.2)
def crossP (a b : Point) : Point :=
  (sub (a.2.1.mul b.2.2) (a.2.2.mul b.2.1),
   sub (a.2.2.mul b.1) (a.1.mul b.2.2),
   sub (a.1.mul b.2.1) (a.2.1.mul b.1))
def dotP (a b : Point) : Poly :=
  ((a.1.mul b.1).combine (a.2.1.mul b.2.1)).combine (a.2.2.mul b.2.2)
def detP (a b c : Point) := dotP (crossP a b) c
def startP (a b c : I) (i : I) : Point :=
  if i=a then (.num 1,.num 0,.num 0) else
  if i=b then (.num 0,.num 1,.num 0) else
  if i=c then (.num 0,.num 0,.num 1) else (.num 1,.num 1,.num 1)
def supplyP (op : Step I) (u : Poly) (q : Points) : Point :=
  match op with
  | .line _ a b _ => addP (q a) (scaleP u (q b))
  | .meet _ a b c d => crossP (crossP (q a) (q b)) (crossP (q c) (q d))
def writeP (op : Step I) (u : Poly) (q : Points) (i : I) :=
  if i=op.out then supplyP op u q else q i
def runP (q : Points) (us : List Poly) : List (Step I) → Points
  | [] => q
  | op::ops => runP (writeP op (us.headD (.num 1)) q) (us.drop op.cost) ops

variable {K : Type} [Lean.Grind.Field K] (C : Context K)
def eval (a : Point) : V K :=
  (a.1.denote C,a.2.1.denote C,a.2.2.denote C)

theorem one : (Poly.num 1).denote C = 1 := by
  simp [Poly.denote]
  grind
theorem zero : (Poly.num 0).denote C = 0 := by
  simp [Poly.denote]
  grind
theorem evalX (x y : K) : X.denote (ctx x y) = x := by
  simp [X,Poly.denote_ofMon,Mon.denote,Power.denote,ctx]
  change x * 1 = x
  grind
theorem evalY (x y : K) : Y.denote (ctx x y) = y := by
  simp [Y,Poly.denote_ofMon,Mon.denote,Power.denote,ctx]
  change y * 1 = y
  grind
theorem evalSub (a b : Poly) : (sub a b).denote C = a.denote C - b.denote C := by
  simp only [sub,Poly.denote_combine,Poly.denote_mulConst]
  grind
theorem evalAdd (a b : Point) : eval C (addP a b) = add (eval C a) (eval C b) := by
  simp only [eval,addP,add,Poly.denote_combine]
theorem evalScale (u : Poly) (a : Point) :
    eval C (scaleP u a) = scale (u.denote C) (eval C a) := by
  simp only [eval,scaleP,scale,Poly.denote_mul]
theorem evalCross (a b : Point) :
    eval C (crossP a b) = cross (eval C a) (eval C b) := by
  simp only [eval,crossP,cross,evalSub,Poly.denote_mul]
theorem evalDot (a b : Point) :
    (dotP a b).denote C = dot (eval C a) (eval C b) := by
  simp only [eval,dotP,dot,Poly.denote_combine,Poly.denote_mul]
theorem evalDet (a b c : Point) :
    (detP a b c).denote C = det (eval C a) (eval C b) (eval C c) := by
  rw [detP,evalDot,evalCross,det]
theorem evalStart (a b c : I) : eval C ∘ (startP a b c) = start a b c := by
  funext i
  simp only [Function.comp_apply,startP,start]
  split <;> try split
  all_goals try split
  all_goals simp only [eval,zero,one,e₁,e₂,e₃,ones]
theorem evalSupply (op : Step I) (u : Poly) (q : Points) :
    eval C (supplyP op u q) = op.supply (u.denote C) (eval C ∘ q) := by
  cases op <;> simp only [supplyP,Step.supply,evalAdd,evalScale,evalCross,Function.comp_apply]
theorem evalWrite (op : Step I) (u : Poly) (q : Points) :
    eval C ∘ writeP op u q = op.write (u.denote C) (eval C ∘ q) := by
  funext i
  simp only [writeP,Function.comp_apply,Step.write]
  split <;> simp only [evalSupply]
theorem evalRun (q : Points) (us : List Poly) (ops : List (Step I)) :
    eval C ∘ runP q us ops =
      run (eval C ∘ q) (us.map (Poly.denote C)) ops := by
  induction ops generalizing q us with
  | nil => rfl
  | cons op ops ih =>
    rw [runP,ih,evalWrite,run,List.map_drop]
    cases us <;> simp only [List.headD,List.map_nil,List.map_cons,one]

def zeroTest : Poly → Bool
  | .num 0 => true
  | _ => false
theorem isZero_sound (p : Poly) (h : zeroTest p = true) : p.denote C = 0 := by
  cases p with
  | num z =>
    have : z = 0 := by cases z with
                       | ofNat i => cases i <;> first | rfl | contradiction
                       | negSucc i => contradiction
    subst z
    exact zero _
  | add _ _ _ => contradiction
abbrev Target := Option (I × I × I × I)
def validTarget (T : List Row) : Target → Bool
  | none => true
  | some (a,b,c,i) => decide ((a,b,c) ∈ T ∧ i≠a ∧ i≠b ∧ i≠c)
def target (q : Points) : Target → Poly
  | none => .num 1
  | some (a,b,_,i) => detP (q a) (q b) (q i)

abbrev Weight := Row × Poly
def validWeight (T : List Row) (h : Weight) := decide (h.1 ∈ T)
def weighted (q : Points) : List Weight → Poly
  | [] => .num 0
  | ((a,b,c),p)::r => (p.mul (detP (q a) (q b) (q c))).combine (weighted q r)

theorem target_ne {q : Points} {T : List Row}
    (h : exactOn (eval C ∘ q) T) (t : Target) (ht : validTarget T t = true) :
    (target q t).denote C ≠ 0 := by
  cases t with
  | none => rw [target, one]; grind
  | some t =>
    obtain ⟨a,b,c,i⟩ := t
    obtain ⟨hm,ha,hb,hc⟩ := _root_.of_decide_eq_true ht
    rw [target,evalDet]
    intro hz
    exact (h a b c (.inl hm) i).mp hz |>.elim ha (fun e => e.elim hb hc)
theorem weighted_zero {q : Points} {T : List Row}
    (h : exactOn (eval C ∘ q) T) (w : List Weight)
    (hw : w.all (validWeight T) = true) :
    (weighted q w).denote C = 0 := by
  induction w with
  | nil => exact zero _
  | cons hd tl ih =>
    obtain ⟨⟨a,b,c⟩,p⟩ := hd
    rw [List.all_cons,Bool.and_eq_true_iff] at hw
    have hm : (a,b,c) ∈ T := _root_.of_decide_eq_true hw.1
    have he : det (eval C (q a)) (eval C (q b)) (eval C (q c)) = 0 :=
      (h a b c (.inl hm) c).mpr (.inr (.inr rfl))
    rw [weighted,Poly.denote_combine,Poly.denote_mul,evalDet,he,ih hw.2]
    grind


set_option synthInstance.maxSize 4096 in
local instance appDec (T : List Row) (a b c : I) :
    Decidable (Orchard.Appears T a b c) := by
  change Decidable ((a,b,c) ∈ T ∨ (b,a,c) ∈ T ∨ (a,c,b) ∈ T ∨
    (c,a,b) ∈ T ∨ (b,c,a) ∈ T ∨ (c,b,a) ∈ T)
  infer_instance

local instance outDec (T : List Row) (a b i c : I) :
    Decidable (outside T a b i c) := by
  unfold outside
  infer_instance

local instance suppDec (T : List Row) (S : List I) (op : Step I) :
    Decidable (supported T S op) := by
  cases op <;> unfold supported <;> infer_instance


def planOK (T : List Row) (S : List I) : List (Step I) → Bool
  | [] => decide (∀ i : I, i ∈ S)
  | op :: ops => decide (supported T S op) && planOK T (op.out::S) ops

theorem planOK_valid (T : List Row) (S : List I) (ops : List (Step I))
    (h : planOK T S ops = true) : plan T S ops := by
  induction ops generalizing S with
  | nil => rw [plan]; exact _root_.of_decide_eq_true h
  | cons op ops ih =>
    rw [planOK,Bool.and_eq_true_iff] at h
    exact ⟨_root_.of_decide_eq_true h.1,ih _ h.2⟩

structure Cert where
  a : I
  b : I
  c : I
  d : I
  o : I
  ops : List (Step I)
  two : Bool
  targetRow : Target
  coeff : Nat
  xp : Nat
  yp : Nat
  weights : List Weight

def Cert.params (f : Cert) : List Poly := if f.two then [X,Y] else [X]
def Cert.points (f : Cert) := runP (startP f.a f.b f.c) f.params f.ops
def Cert.scale (f : Cert) := ((X.pow f.xp).mul (Y.pow f.yp)).mulConst f.coeff
def Cert.valid (f : Cert) (T : List Row) : Bool :=
  decide ([f.a,f.b,f.c,f.d,f.o].Nodup ∧ Orchard.Appears T f.a f.b f.o ∧
    Orchard.Appears T f.c f.d f.o) &&
  planOK T [f.a,f.b,f.c,f.d] f.ops &&
  (f.params.length == (f.ops.map Step.cost).sum) &&
  validTarget T f.targetRow && (f.coeff != 0) && f.weights.all (validWeight T) &&
  zeroTest (sub (f.scale.mul (target f.points f.targetRow)) (weighted f.points f.weights))

theorem pow_ne {x : K} (hx : x ≠ 0) (n : Nat) : x^n ≠ 0 := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero]; grind
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ]; grind

theorem scale_ne [Lean.Grind.IsCharP K 0] (x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (f : Cert) (hc : f.coeff ≠ 0) : f.scale.denote (ctx x y) ≠ 0 := by
  have hi : (Poly.num f.coeff).denote (ctx x y) ≠ 0 := by
    rw [Poly.denote,Ne,Lean.Grind.IsCharP.intCast_eq_zero_iff 0]
    simpa using hc
  rw [Poly.denote] at hi
  have hx' := pow_ne hx f.xp
  have hy' := pow_ne hy f.yp
  rw [Cert.scale,Poly.denote_mulConst,Poly.denote_mul,
      Poly.denote_pow,Poly.denote_pow,evalX,evalY]
  grind

theorem parameters (f : Cert) (us : List K) (hl : us.length = f.params.length)
    (hu : ∀ u ∈ us, u ≠ 0) :
    ∃ x y : K, x ≠ 0 ∧ y ≠ 0 ∧ f.params.map (Poly.denote (ctx x y)) = us := by
  cases e : f.two with
  | false =>
    simp [Cert.params,e] at hl
    cases us with
    | nil => contradiction
    | cons x xs =>
      have ht : xs = [] := by simpa using hl
      subst xs
      exact ⟨x,1,hu x (by simp),by grind,by simp [Cert.params,e,evalX]⟩
  | true =>
    simp [Cert.params,e] at hl
    cases us with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil => simp at hl
      | cons y ys =>
        have ht : ys = [] := by simpa using hl
        subst ys
        exact ⟨x,y,hu x (by simp),hu y (by simp),by simp [Cert.params,e,evalX,evalY]⟩

theorem zeroBad {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (e : a*b-0=0) : False := by grind

theorem reject [Lean.Grind.IsCharP K 0] {T : List Row} (f : Cert) (h : f.valid T = true)
    (p : I → V K) (he : exactOn p T) : False := by
  simp only [Cert.valid,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨hb,hp⟩,hl⟩,ht⟩,hc⟩,hw⟩,hz⟩ := h
  have H : Base T f.a f.b f.c f.d := ⟨f.o,hb⟩
  obtain ⟨us,hlen,hu,hZ⟩ := from_packing3 he H (planOK_valid _ _ _ hp)
  obtain ⟨x,y,hx,hy,hus⟩ := parameters f us (hlen.trans hl.symm) hu
  have hex : exactOn (eval (ctx x y) ∘ f.points) T := by
    rw [Cert.points,evalRun,evalStart,hus]
    intro a b c hm i
    rw [hZ]
    exact he a b c hm i
  have h₁ := target_ne _ hex _ ht
  have h₂ := weighted_zero _ hex _ hw
  have h₃ := scale_ne x y hx hy f hc
  have bad := isZero_sound (ctx x y) _ hz
  rw [evalSub,Poly.denote_mul,h₂] at bad
  exact zeroBad h₃ h₁ bad

end Audit.Cert

namespace Audit.Cert
open Lean.Grind Lean.Grind.CommRing Audit.Bridge
open Classify.Keys (digit triple unpack)
def operation (n : Nat) : Step I :=
  if (n >>> 16) % 16 = 15 then
    .line (digit (n >>> 12)) (digit (n >>> 8)) (digit (n >>> 4)) (digit n)
  else
    .meet (digit (n >>> 16)) (digit (n >>> 12)) (digit (n >>> 8))
      (digit (n >>> 4)) (digit n)
def readTarget (n : Nat) : Target :=
  if n % 65536 = 0 then none
  else some (digit (n >>> 12),digit (n >>> 8),digit (n >>> 4),digit n)
def term (bits n : Nat) : Poly :=
  let z : Int := (n >>> 13) % (2^bits)
  let s := if (n >>> 12) % 2 = 0 then z else -z
  ((X.pow ((n >>> 6) % 64)).mul (Y.pow (n % 64))).mulConst s
def sumWeights (bits : Nat) : Nat → Nat → Poly
  | 0, _ => .num 0
  | k+1, n => (term bits n).combine (sumWeights bits k (n >>> (bits+13)))
def weight (bits n : Nat) : Weight :=
  (triple n,sumWeights bits ((n >>> 12) % 1024) (n >>> 22))
abbrev Record := Nat × Nat × Nat × Nat × List Nat
def decode (r : Record) : Cert :=
  let frame := r.2.1
  let data := r.2.2.1
  { a := digit (frame >>> 16), b := digit (frame >>> 12), c := digit (frame >>> 8)
    d := digit (frame >>> 4), o := digit frame
    ops := unpack operation 20 8 (frame >>> 20)
    two := ((data >>> 16) % 2 == 1), targetRow := readTarget data
    coeff := r.2.2.2.1, xp := (data >>> 17) % 64, yp := (data >>> 23) % 64
    weights := r.2.2.2.2.map (weight (data >>> 29)) }
def valid (n : Nat) (r : Record) :=
  (decode r).valid (Classify.Keys.row n r.1)
def Reject (n : Nat) (key : Nat) : Prop :=
  ∀ (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (p : I → V K),
    exactOn p (Classify.Keys.row n key) → False

theorem batch {n : Nat} {cases : List Record} (h : cases.all (valid n) = true) :
    ∀ k ∈ cases.map Prod.fst, Reject n k := by
  intro k hk K _ _ p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
  exact reject (decode r) (List.all_eq_true.mp h r hr) p hp
end Audit.Cert

namespace Audit.Screen
open Lean.Grind Audit.Bridge
open Orchard (eval atom eval_basis eval_one eval_xor parity_zero row validRow total)
open Classify.Keys (digit unpack)

structure Sign (K : Type) [Lean.Grind.Field K] where
  bit : K → Bool
  neg : ∀ x y, x ≠ 0 → x + y = 0 → bit y = !(bit x)
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → bit (x*y) = xor (bit x) (bit y)

variable {K : Type} [Lean.Grind.Field K]

theorem det_rev (a b c : V K) : det a b c + det b a c = 0 := by
  simp only [det,cross,dot]
  grind
theorem det_rev2 (a b c : V K) : det a b c + det a c b = 0 := by
  simp only [det,cross,dot]
  grind
theorem product (a b c i j : V K) (h : det a b c = 0) :
    det a b i * det a c j = det a b j * det a c i := by
  have e : det a b i * det a c j - det a b j * det a c i =
      det a b c * det a i j := by
    simp only [det,cross,dot]
    grind
  rw [h] at e
  grind

def orient (s : Sign K) (p : I → V K) (a b c : I) :=
  s.bit (det (p a) (p b) (p c))

theorem opposite (s : Sign K) {x y : K} (nz : x ≠ 0) (e : x+y=0) :
    y ≠ 0 ∧ s.bit y = !(s.bit x) := by
  exact ⟨by grind, s.neg _ _ nz e⟩

theorem atom_sound (s : Sign K) (p : I → V K) (a b c : I)
    (hn : det (p a) (p b) (p c) ≠ 0) :
    eval (orient s p) (atom a b c) = orient s p a b c := by
  obtain ⟨h1,e1⟩ := opposite s hn (det_rev _ _ _)
  obtain ⟨h2,e2⟩ := opposite s hn (det_rev2 _ _ _)
  obtain ⟨h3,e3⟩ := opposite s h1 (det_rev2 _ _ _)
  obtain ⟨_,e4⟩ := opposite s h2 (det_rev _ _ _)
  obtain ⟨_,e5⟩ := opposite s h3 (det_rev _ _ _)
  unfold atom
  split <;> split <;> try split
  all_goals simp only [eval_xor, eval_basis, eval_one, orient, e1,e2,e3,e4,e5,
    Bool.true_xor, Bool.not_not]

theorem row_sound (s : Sign K) {p : I → V K} {T : List Row}
    (h : exactOn p T) (r : Orchard.Row) (hr : validRow T r) :
    eval (orient s p) (row r) = false := by
  obtain ⟨a,b,c,i,j⟩ := r
  obtain ⟨ht,_,hi,hj⟩ := hr
  have h1 : Orchard.Appears T a b c := by unfold Orchard.Appears; grind
  have h2 : Orchard.Appears T a c b := by unfold Orchard.Appears; grind
  have hai := mt (h a b c h1 i).mp hi
  have haj := mt (h a b c h1 j).mp hj
  have hci := mt (h a c b h2 i).mp (by grind)
  have hcj := mt (h a c b h2 j).mp (by grind)
  have prod := product _ _ _ (p i) (p j) ((h a b c h1 c).mpr (.inr (.inr rfl)))
  change eval _ ((atom a b i ^^^ atom a c j) ^^^ (atom a b j ^^^ atom a c i)) = false
  rw [eval_xor, eval_xor, eval_xor, atom_sound _ _ _ _ _ hai, atom_sound _ _ _ _ _ hcj,
      atom_sound _ _ _ _ _ haj, atom_sound _ _ _ _ _ hci]
  unfold orient
  rw [← s.mul _ _ hai hcj, ← s.mul _ _ haj hci, prod, Bool.xor_self]

theorem impossible {p : I → V K} {T : List Row} (s : Sign K) (h : exactOn p T)
    (rs : List Orchard.Row) (good : Orchard.check T rs = true) : False := by
  simp only [Orchard.check, Bool.and_eq_true_iff, beq_iff_eq] at good
  obtain ⟨ok,z⟩ := good
  have sound (u : List Orchard.Row) (hu : ∀ r ∈ u, decide (validRow T r) = true) :
      eval (orient s p) (total u) = false := by
    induction u with
    | nil => exact parity_zero _ _
    | cons r t ih =>
      have hr := _root_.of_decide_eq_true (hu r List.mem_cons_self)
      rw [total, eval_xor, row_sound s h r hr,
        ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))]
      rfl
  have bad := sound rs (List.all_eq_true.mp ok)
  rw [z, eval_one] at bad
  contradiction

def Eliminate (n : Nat) (keys remain : List Nat) : Prop :=
  ∀ k ∈ keys, ∀ (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0], Sign K →
    ∀ p : I → V K, exactOn p (Classify.Keys.row n k) → k ∈ remain

theorem empty {n : Nat} {remain : List Nat} : Eliminate n [] remain := by
  intro k hk
  contradiction

theorem step {n : Nat} {remain xs : List Nat} {ys : List (List Nat)}
    (A : Eliminate n xs remain) (B : Eliminate n ys.flatten remain) :
    Eliminate n (xs::ys).flatten remain := by
  intro k hk
  rw [List.flatten_cons,List.mem_append] at hk
  exact hk.elim (A k) (B k)

end Audit.Screen
-- SPDX-License-Identifier: MIT
-- Local staging code, to be combined with the projective lemmas.
namespace Audit.Short
open Lean.Grind Audit.Bridge Audit.Screen

/-- The zeroth outside label and the eight comparison labels. -/
def slot (t : Row) (i : Nat) : I :=
  let u := if i < t.1.val then i else i+1
  let v := if u < t.2.1.val then u else u+1
  Fin.ofNat 12 (if v < t.2.2.val then v else v+1)

def chosen (t : Row) (m : Nat) : List Orchard.Row :=
  (List.range 16).filterMap fun j =>
    if m.testBit j then
      let a := if j < 8 then t.1 else t.2.1
      let b := if j < 8 then t.2.1 else t.1
      some (a,b,t.2.2,slot t 0,slot t (j%8+1))
    else none

def rows : List Row → Nat → List Orchard.Row
  | [],_ => []
  | t::ts,m => chosen t m ++ rows ts (m >>> 16)

inductive Piece where
  | s (payload : Nat)
  | a (frame data coeff : Nat) (weights : List Nat)
  | k

abbrev Pair := Nat × Piece

def valid (n : Nat) : Pair → Bool
  | (key,.s v) =>
    let T := Classify.Keys.row n key
    Orchard.check T (rows T v)
  | (key,.a a b c w) => Cert.valid n (key,a,b,c,w)
  | (_, .k) => true

def kept : Pair → Bool
  | (_, .k) => true
  | _ => false

theorem checked {n : Nat} {keys remain : List Nat} (entries : List Pair)
    (h : entries.all (valid n) = true)
    (hk : entries.map Prod.fst = keys)
    (hr : (entries.filter kept).all (fun e => remain.contains e.1) = true) :
    Eliminate n keys remain := by
  subst keys
  intro key hx K _ _ s p hp
  obtain ⟨⟨key,b⟩,hv,rfl⟩ := List.mem_map.mp hx
  have good := List.all_eq_true.mp h _ hv
  cases b with
  | s v => exact False.elim (impossible s hp (rows _ v) good)
  | a a b c w => exact False.elim (Cert.reject (Cert.decode (key,a,b,c,w)) good p hp)
  | k => exact List.contains_iff_mem.mp (List.all_eq_true.mp hr _
       (List.mem_filter.mpr ⟨hv,rfl⟩))

def good (n : Nat) (remain : List Nat) (A : List Pair) : Bool :=
  A.all (valid n) && (A.filter kept).all (fun e => remain.contains e.1)
theorem merge {n : Nat} {R : List Nat} {A B : List Pair}
    (ha : good n R A = true) (hb : good n R B = true) : good n R (A++B) = true := by
  simp only [good, Bool.and_eq_true_iff, List.all_append, List.filter_append] at *
  exact ⟨⟨ha.1,hb.1⟩,ha.2,hb.2⟩
theorem finish {n : Nat} {keys R : List Nat} (E : List Pair)
    (h : good n R E = true) (hk : E.map Prod.fst = keys) : Eliminate n keys R := by
  rw [good,Bool.and_eq_true_iff] at h
  exact checked E h.1 hk h.2
end Audit.Short
namespace Audit.Products
open Lean.Grind Lean.Grind.CommRing Audit.Bridge Audit.Cert

def product (q : Points) : List Target → Poly
  | [] => .num 1
  | r::L => (target q r).mul (product q L)

variable {K : Type} [Lean.Grind.Field K]

theorem nonvanishing (C : Context K) {q : Points} {T : List Row}
    (h : exactOn (eval C ∘ q) T) (L : List Target)
    (valid : L.all (validTarget T) = true) : (product q L).denote C ≠ 0 := by
  induction L with
  | nil =>
    rw [product,one]
    grind
  | cons r L ih =>
    rw [List.all_cons,Bool.and_eq_true_iff] at valid
    have h₁ := target_ne C h r valid.1
    have h₂ := ih valid.2
    rw [product,Poly.denote_mul]
    grind

set_option synthInstance.maxSize 4096 in
local instance appDec (T : List Row) (a b c : I) :
    Decidable (Orchard.Appears T a b c) := by
  change Decidable ((a,b,c) ∈ T ∨ (b,a,c) ∈ T ∨ (a,c,b) ∈ T ∨
    (c,a,b) ∈ T ∨ (b,c,a) ∈ T ∨ (c,b,a) ∈ T)
  infer_instance

/-- Check an identity
    c X^a Y^b ∏ targetᵢ = ∑ hⱼ detⱼ.
    Each target is one or a prescribed nonzero outside-point determinant. -/
def verify (f : Audit.Cert.Cert) (T : List Row) (L : List Target) : Bool :=
  decide ([f.a,f.b,f.c,f.d,f.o].Nodup ∧ Orchard.Appears T f.a f.b f.o ∧
    Orchard.Appears T f.c f.d f.o) &&
  planOK T [f.a,f.b,f.c,f.d] f.ops &&
  (f.params.length == (f.ops.map Step.cost).sum) &&
  (f.targetRow::L).all (validTarget T) && (f.coeff != 0) && f.weights.all (validWeight T) &&
  zeroTest (sub (f.scale.mul (product f.points (f.targetRow::L)))
       (weighted f.points f.weights))

theorem reject [Lean.Grind.IsCharP K 0] {T : List Row} (f : Audit.Cert.Cert) (L : List Target)
    (h : verify f T L = true) (p : I → V K) (he : exactOn p T) : False := by
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨hb,hp⟩,hl⟩,ht⟩,hc⟩,hw⟩,hz⟩ := h
  have H : Base T f.a f.b f.c f.d := ⟨f.o,hb⟩
  obtain ⟨us,hlen,hu,hZ⟩ := from_packing3 he H (planOK_valid _ _ _ hp)
  obtain ⟨x,y,hx,hy,hus⟩ := parameters f us (hlen.trans hl.symm) hu
  have hex : exactOn (eval (ctx x y) ∘ f.points) T := by
    rw [Audit.Cert.Cert.points,evalRun,evalStart,hus]
    intro a b c hm i
    rw [hZ]
    exact he a b c hm i
  have h₁ := nonvanishing _ hex _ ht
  have h₂ := weighted_zero _ hex _ hw
  have h₃ := scale_ne x y hx hy f hc
  have bad := isZero_sound (ctx x y) _ hz
  rw [evalSub,Poly.denote_mul,h₂] at bad
  exact zeroBad h₃ h₁ bad

abbrev Entry := Record × List Nat
def check (n : Nat) (r : Entry) :=
  verify (decode r.1) (Classify.Keys.row n r.1.1) (r.2.map readTarget)

theorem batch {n : Nat} {cases : List Entry} (h : cases.all (check n) = true) :
    ∀ k ∈ cases.map (fun r => r.1.1), Audit.Cert.Reject n k := by
  intro k hk K _ _ p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
  exact reject (decode r.1) _ (List.all_eq_true.mp h r hr) p hp

def entries19 : List Entry := [
  -- packing 19, line 224
  ((0x78969a56847b45935734828b26723a17a14613b12508a05b036024019,0xb0513a08178345672635f3601f6140512940192419240,0x20813485,1,[0x2041c1000247b,0xc10001789]), [0x69ab]),
  -- packing 19, line 499
  ((0x9ab58947945636935734827826a23b17a16814b12508a06705b024013,0xa0817936478162770635f64505b012b14230132413240,0x400023b6,4,[0x14000019ab]), [0x05b8, 0x14ba])]

def keys19 := entries19.map (fun r => r.1.1)
theorem size19 : keys19.length = 2 ∧ keys19.Nodup := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem verified19 : entries19.all (check 19) = true := by decide +kernel
theorem banned19 : ∀ k ∈ keys19, Audit.Cert.Reject 19 k := batch verified19

end Audit.Products
namespace Audit.Screen
open Lean.Grind Audit.Bridge

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

-- Negative-sign bit, matching Circles.Main.negBit in Circles.lean.
noncomputable def bit (x : K) : Bool := @decide (x < 0) (Classical.propDecidable _)
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] in
private theorem neg (x : K) : bit x = true ↔ x < 0 := @decide_eq_true_iff _ (Classical.propDecidable _)

private theorem pos (x : K) (h : 0 < x) : bit x = false := by
  have e := neg x
  grind

private theorem mult (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    bit (x*y) = xor (bit x) (bit y) := by
  by_cases hx' : 0 < x
  · rw [pos _ hx']
    by_cases hy' : 0 < y
    · rw [pos _ hy',pos _ (Lean.Grind.OrderedRing.mul_pos hx' hy')]; rfl
    · have h := Lean.Grind.OrderedRing.mul_pos hx' (show 0 < -y by grind)
      rw [(neg _).mpr (show y < 0 by grind),(neg _).mpr (show x*y < 0 by grind)]
      rfl
  · rw [(neg _).mpr (show x < 0 by grind)]
    by_cases hy' : 0 < y
    · have h := Lean.Grind.OrderedRing.mul_pos (show 0 < -x by grind) hy'
      rw [pos _ hy',(neg _).mpr (show x*y < 0 by grind)]
      rfl
    · have h := Lean.Grind.OrderedRing.mul_pos (show 0 < -x by grind) (show 0 < -y by grind)
      rw [(neg _).mpr (show y < 0 by grind),pos _ (show 0 < x*y by grind)]
      rfl

noncomputable def orderedSign : Sign K :=
  ⟨bit,by
    intro x y hx he
    have h₁ := neg x
    have h₂ := neg y
    grind,mult⟩

def conclusion (K : Type) [Lean.Grind.Field K] (n : Nat) (allKeys retained : List Nat) : Prop :=
  ∀ k ∈ allKeys, ∀ p : I → V K, exactOn p (Classify.Keys.row n k) → k ∈ retained
theorem finish19 (keys retained R : List Nat) (h : Eliminate 19 keys R)
    (cov : R.all (fun k => (retained ++ Products.keys19).contains k) = true)
    (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 19 keys retained := by
  intro k hk p hp
  have h₀ := h k hk K orderedSign p hp
  have hh := List.contains_iff_mem.mp (List.all_eq_true.mp cov k h₀)
  rcases List.mem_append.mp hh with ht|ht
  · exact ht
  · exact False.elim (Products.banned19 k ht K p hp)
end Audit.Screen
namespace Audit.Link
open Lean.Grind Audit.Bridge
open Orchard (Appears appe_flip appe_swap)
open Classify.Twelve (Packing used sides pairs leave mem_blocks mem_pairs)
open Classify.Twenty (same_length_subset onto)
variable {K : Type} [Lean.Grind.Field K] {p : I → V K} {T : List Row}
def Nonprop (p : I → V K) : Prop :=
  ∀ i j, i ≠ j → ∀ r, p i ≠ scale r (p j)
def E (p : I → V K) (i j k : I) : Prop :=
  i≠j ∧ i≠k ∧ j≠k ∧ ∀ l, det (p i) (p j) (p l) = 0 ↔ l=i ∨ l=j ∨ l=k

theorem through (np : Nonprop p) {a b c d : I} (ab : a ≠ b)
    (ch : det (p a) (p b) (p c) = 0)
    (dh : det (p a) (p b) (p d) = 0) : det (p a) (p c) (p d) = 0 := by
  apply Classical.byContradiction
  intro nd
  have hc : det (p a) (p c) (p b) = 0 := by
    have := Audit.Screen.det_rev2 (p a) (p b) (p c)
    grind
  have h := cramer (p a) (p c) (p d) (p b)
  unfold adj at h
  rw [dh,hc] at h
  apply np b a ab.symm (det (p b) (p c) (p d) / det (p a) (p c) (p d))
  simp only [lin,add,scale,Prod.mk.injEq] at h
  apply Prod.ext
  · change _ = _ * _
    grind
  · apply Prod.ext <;> change _ = _ * _ <;> grind

theorem flip {a b c : I} (h : E p a b c) : E p b a c := by
  obtain ⟨x,y,z,f⟩ := h
  refine ⟨x.symm,z,y,?_⟩
  intro l
  have := Audit.Screen.det_rev (p a) (p b) (p l)
  specialize f l
  grind

theorem swap (np : Nonprop p) {a b c : I} (h : E p a b c) : E p a c b := by
  obtain ⟨x,y,z,f⟩ := h
  refine ⟨y,x,z.symm,?_⟩
  have he := (f c).mpr (Or.inr (Or.inr rfl))
  have hc : det (p a) (p c) (p b) = 0 := by
    have := Audit.Screen.det_rev2 (p a) (p b) (p c)
    grind
  intro l
  constructor
  · intro h
    have := (f l).mp (through np y hc h)
    grind
  · intro h
    exact through np x he ((f l).mpr (by grind))

theorem appears (np : Nonprop p)
    (h : ∀ i j k, (i,j,k) ∈ T ↔ i<j ∧ j<k ∧ E p i j k)
    (a b c : I) : Appears T a b c ↔ E p a b c := by
  constructor
  · intro hm
    rcases hm with h₀|h₀|h₀|h₀|h₀|h₀
    · exact ((h _ _ _).mp h₀).2.2
    · exact flip ((h _ _ _).mp h₀).2.2
    · exact swap np ((h _ _ _).mp h₀).2.2
    · exact swap np (flip ((h _ _ _).mp h₀).2.2)
    · exact flip (swap np ((h _ _ _).mp h₀).2.2)
    · exact flip (swap np (flip ((h _ _ _).mp h₀).2.2))
  · intro he
    have hab := he.1
    have hac := he.2.1
    have hbc := he.2.2.1
    have s := swap np he
    have r := flip he
    have u := flip s
    have v := swap np r
    have w := flip v
    unfold Appears
    rw [h,h,h,h,h,h]
    grind

theorem pullback {f : I → I} {A : List Row}
    (he : ∀ a b c, Appears T a b c ↔ E p a b c)
    (hf : Function.Injective f) (hm : ∀ a b c, (a,b,c) ∈ A → Appears T (f a) (f b) (f c)) :
    exactOn (p ∘ f) A := by
  intro a b c h i
  have u : Appears T (f a) (f b) (f c) := by
    rcases h with h|h|h|h|h|h <;> have v := hm _ _ _ h <;> unfold Appears at v ⊢ <;> grind
  simpa only [Function.comp_apply,hf.eq_iff] using ((he _ _ _).mp u).2.2.2 (f i)
end Audit.Link
namespace Classify.Site
open Lean.Grind Classify.Twelve Audit.Link

variable {K : Type} [Lean.Grind.Field K]

def Survives (p : V → Audit.V K) (m : Nat) (keys : List Nat) : Prop :=
  ∃ r ∈ keys, ∃ f : V → V, Function.Injective f ∧
  ∀ a : Nat, a < m →
    let d := fun b : Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
    E p (d 8) (d 4) (d 0)

theorem result {p : V → Audit.V K} {T : List Triple} {m : Nat}
    {keys kept total : List Nat}
    (np : Nonprop p)
    (shape : ∀ i j k, (i,j,k) ∈ T ↔ i<j ∧ j<k ∧ E p i j k)
    (sz : T.length=m)
    (hm : Pack.Match T m keys)
    (screen : Audit.Screen.conclusion K m keys kept)
    (sub : kept ⊆ total) : Survives p m total := by
  obtain ⟨k,hk,f,hf,hs⟩ := hm
  have ha := appears np shape
  refine ⟨k,sub (screen k hk _ (pullback ha hf hs)),f,hf,?_⟩
  intro a lt
  have h := pos_mem k a m lt
  have v := (ha _ _ _).mp (hs _ _ _ h)
  simpa only [Keys.triple,Keys.digit,← Nat.shiftRight_add,Nat.add_zero] using v

theorem to_packing {T : List Triple} (p : V → Audit.V K)
    (shape : ∀ i j k, (i,j,k) ∈ T ↔ i<j ∧ j<k ∧ E p i j k)
    (disj : (used T).Nodup) : Packing T := by
  refine ⟨?_,disj⟩
  rintro ⟨i,j,k⟩ ht
  obtain ⟨a,b,_⟩ := (shape _ _ _).mp ht
  exact (mem_blocks _ _ _).mpr ⟨a,b⟩

end Classify.Site
namespace Orchard.Orbit
def graph19_1 : Certificate := ([(0,7),(1,8),(2,9),(3,9),(4,10),(5,10),(6,11),(9,11),(10,11)],[6,11,9,10,2,3,4,5,0,7,1,8],357892,64)
end Orchard.Orbit

/- Cover by the six stars. -/
namespace Orchard.Stage
open Orchard.Orbit
def s19_1_674 : List Triple := Classify.Keys.row 4 0x8b17b25b34b
def s19_1_689 : List Triple := Classify.Keys.row 4 0x8b17b23b45b
def s19_1_717 : List Triple := Classify.Keys.row 4 0x8b15b27b34b
def s19_1_737 : List Triple := Classify.Keys.row 4 0x8b15b23b47b
def s19_1_781 : List Triple := Classify.Keys.row 4 0x5b14b28b37b
def s19_1_811 : List Triple := Classify.Keys.row 4 0x5b13b28b47b
def s19_1_812 : List Triple := Classify.Keys.row 0 0x0
def kids19_1_159 : List (List Triple) := [s19_1_674,s19_1_689,s19_1_717,s19_1_737,s19_1_781,s19_1_811]
private def maps19_1_159 : List Nat := [946013222715799936298399142248449,946013222715799936298399142248451,946013218182328112743523630972931,946013218182328112743523630972928,946013222698091061987637909782530,946124637301073343824196846501890,946013222715799936298399142248448,946013218164619238432762398507010,946124632767601520269321335226370,946013222715799936298399142248450,946013218182328112743523630972930,941259522729214707534295537287171,946124637318782218134958078967810,946124632785310394580082567692290,941259522711505833223518261608451,941389506432855445893019951546371,946004552584376522542180770889732,946004557117848346097056282165252,946143201885968851102248045232130,946133298347844236621697844789253,946124632785310394580082567692292,946143206419440674657123556507650,946133302881316060176573356064773,946124637318782218134958078967812,946004557135557220407817514631170,946004552602085396852942003355650,941379602894730831412453707890691,941389506415146571582242675867651,946004552602085396852942003355652,946004557135557220407817514631172,946143201868259976791486812766210,946133298365553110932459077255173,946124632767601520269321335226372,946143206401731800346362324041730,946133302899024934487334588530693,946124637301073343824196846501892,946004557117848346097056282165250,946004552584376522542180770889730,941379602912439705723230983569411,945994649081669657144947917324290,946013218182328112743523630972932,946151867448502692682068440383493,945994649063960782834186684858370,946013218164619238432762398507012,946151867466211566992829672849413,946143206419440674657123556507651,946151867448502692682068440383492,946151867466211566992829672849412,946133298365553110932459077255171,946133298347844236621697844789250,946133298365553110932459077255170,945994653615141480699823428599810,946013222715799936298399142248452,946151871981974516236943951659013,945994653597432606389062196133890,946013222698091061987637909782532,941232283497132837717706570334213,946143201885968851102248045232131,946151871981974516236943951659012,941232283497132837717706570334212,946133302899024934487334588530691,946133302881316060176573356064770,946133302899024934487334588530690,945985988034898764347446919036930,945985983501426940792571407761410,941398171995389287472824303484931,945985988017189890036685686571010,945985983483718066481810175295490,941398172013098161783601579163651,946151867466211566992829672849411,946151867448502692682068440383490,946151867466211566992829672849410,945985983483718066481810175295491,946151871981974516236943951659010,941232283497132837717706570334210,941232283497132837717706570334209,946151867466211566992829672849408,941232283497132837717706570334208]
private theorem pass19_1_159LLL : allSteps graph19_1.1 kids19_1_159 (List.take 9 (List.take 19 (List.take 39 (starPaths graph19_1.1 s19_1_812 0xa9876543210b 8)))) (List.take 9 (List.take 19 (List.take 39 maps19_1_159))) = true := by decide +kernel
private theorem pass19_1_159LLR : allSteps graph19_1.1 kids19_1_159 (List.drop 9 (List.take 19 (List.take 39 (starPaths graph19_1.1 s19_1_812 0xa9876543210b 8)))) (List.drop 9 (List.take 19 (List.take 39 maps19_1_159))) = true := by decide +kernel
private theorem pass19_1_159LL : allSteps graph19_1.1 kids19_1_159 (List.take 19 (List.take 39 (starPaths graph19_1.1 s19_1_812 0xa9876543210b 8))) (List.take 19 (List.take 39 maps19_1_159)) = true := divide 9 pass19_1_159LLL pass19_1_159LLR
private theorem pass19_1_159LRL : allSteps graph19_1.1 kids19_1_159 (List.take 10 (List.drop 19 (List.take 39 (starPaths graph19_1.1 s19_1_812 0xa9876543210b 8)))) (List.take 10 (List.drop 19 (List.take 39 maps19_1_159))) = true := by decide +kernel
private theorem pass19_1_159LRR : allSteps graph19_1.1 kids19_1_159 (List.drop 10 (List.drop 19 (List.take 39 (starPaths graph19_1.1 s19_1_812 0xa9876543210b 8)))) (List.drop 10 (List.drop 19 (List.take 39 maps19_1_159))) = true := by decide +kernel
private theorem pass19_1_159LR : allSteps graph19_1.1 kids19_1_159 (List.drop 19 (List.take 39 (starPaths graph19_1.1 s19_1_812 0xa9876543210b 8))) (List.drop 19 (List.take 39 maps19_1_159)) = true := divide 10 pass19_1_159LRL pass19_1_159LRR
private theorem pass19_1_159L : allSteps graph19_1.1 kids19_1_159 (List.take 39 (starPaths graph19_1.1 s19_1_812 0xa9876543210b 8)) (List.take 39 maps19_1_159) = true := divide 19 pass19_1_159LL pass19_1_159LR
private theorem pass19_1_159RLL : allSteps graph19_1.1 kids19_1_159 (List.take 9 (List.take 19 (List.drop 39 (starPaths graph19_1.1 s19_1_812 0xa9876543210b 8)))) (List.take 9 (List.take 19 (List.drop 39 maps19_1_159))) = true := by decide +kernel
private theorem pass19_1_159RLR : allSteps graph19_1.1 kids19_1_159 (List.drop 9 (List.take 19 (List.drop 39 (starPaths graph19_1.1 s19_1_812 0xa9876543210b 8)))) (List.drop 9 (List.take 19 (List.drop 39 maps19_1_159))) = true := by decide +kernel
private theorem pass19_1_159RL : allSteps graph19_1.1 kids19_1_159 (List.take 19 (List.drop 39 (starPaths graph19_1.1 s19_1_812 0xa9876543210b 8))) (List.take 19 (List.drop 39 maps19_1_159)) = true := divide 9 pass19_1_159RLL pass19_1_159RLR
private theorem pass19_1_159RRL : allSteps graph19_1.1 kids19_1_159 (List.take 10 (List.drop 19 (List.drop 39 (starPaths graph19_1.1 s19_1_812 0xa9876543210b 8)))) (List.take 10 (List.drop 19 (List.drop 39 maps19_1_159))) = true := by decide +kernel
private theorem pass19_1_159RRR : allSteps graph19_1.1 kids19_1_159 (List.drop 10 (List.drop 19 (List.drop 39 (starPaths graph19_1.1 s19_1_812 0xa9876543210b 8)))) (List.drop 10 (List.drop 19 (List.drop 39 maps19_1_159))) = true := by decide +kernel
private theorem pass19_1_159RR : allSteps graph19_1.1 kids19_1_159 (List.drop 19 (List.drop 39 (starPaths graph19_1.1 s19_1_812 0xa9876543210b 8))) (List.drop 19 (List.drop 39 maps19_1_159)) = true := divide 10 pass19_1_159RRL pass19_1_159RRR
private theorem pass19_1_159R : allSteps graph19_1.1 kids19_1_159 (List.drop 39 (starPaths graph19_1.1 s19_1_812 0xa9876543210b 8)) (List.drop 39 maps19_1_159) = true := divide 19 pass19_1_159RL pass19_1_159RR
private theorem pass19_1_159 : allSteps graph19_1.1 kids19_1_159 (starPaths graph19_1.1 s19_1_812 0xa9876543210b 8) maps19_1_159 = true := divide 39 pass19_1_159L pass19_1_159R
end Orchard.Stage
namespace Proof
open Orchard.Orbit Orchard.Stage Classify.Site Classify.Twelve Classify.Pack

def stars : List Nat := [0x8b15b27b34b,0x5b14b28b37b,0x8b17b23b45b,0x5b13b28b47b,0x8b15b23b47b,0x8b17b25b34b]
theorem firstStar {B : List Triple} (h : B ∈ kids19_1_159) :
    ∃ s ∈ stars, B = Classify.Keys.row 4 s := by
  simp only [kids19_1_159,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0x8b17b25b34b,by decide +kernel,rfl⟩
  · exact ⟨0x8b17b23b45b,by decide +kernel,rfl⟩
  · exact ⟨0x8b15b27b34b,by decide +kernel,rfl⟩
  · exact ⟨0x8b15b23b47b,by decide +kernel,rfl⟩
  · exact ⟨0x5b14b28b37b,by decide +kernel,rfl⟩
  · exact ⟨0x5b13b28b47b,by decide +kernel,rfl⟩

theorem code_ok : indexed graph19_1.1 0x3200600c020200000 0 = true := by decide +kernel

theorem forget {T : List Triple} {g : G} {f : V → V} {z : Nat}
    (pk : Packing T) (iso : Iso g (leave T) f)
    (ok : indexed g z 0 = true) : omission T f z 0 := by
  intro i j lt
  have ch := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (i,j) ((mem_pairs _ _).mpr lt)
  have e : connected g i j = z.testBit (66*0+j.val*(j.val-1)/2+i.val) := beq_iff_eq.mp ch
  rw [← e,iso.adj]
  exact leave_conn pk (fun eq => Fin.ne_of_lt lt (iso.inj eq))
end Proof

section
open Orchard.Orbit Orchard.Stage Classify.Site Classify.Twelve Classify.Pack
theorem NineteenStars.part1 : NineteenStars.H1 := by
  intro T size sorted U nd old
  have pk : Packing T := by
    refine ⟨?_,nd⟩
    rintro ⟨i,j,k⟩ h
    exact (mem_blocks _ _ _).mpr (sorted i j k h)
  obtain ⟨u,hu,b,hb,hg⟩ := old
  have : b = 0 := by omega
  subst b
  have iso := iso_of_code pk hu hg Proof.code_ok
  have prep : Prepared T u ((Orchard.Quick.fastView graph19_1.1 0xa9876543210b).take 8) := by
    intro r hr
    exact Orchard.Quick.ready pk iso (sequence 0xa9876543210b) _ (List.mem_of_mem_take hr)
  obtain ⟨C,hc,fit⟩ := live_path pk hu _ prep [] (by simp)
  obtain ⟨B,hB,p,q,H⟩ := Orchard.Stage.accepted pass19_1_159 hc
  obtain ⟨ha,ht⟩ := Bool.and_eq_true_iff.mp H
  have aut := automorphism ha
  have live' := valid_transfer ht fit
  have ih : Iso graph19_1.1 (leave T) (u ∘ p) :=
    ⟨iso.inj.comp aut.inj,iso.onto.comp aut.onto,fun i j => (aut.adj i j).trans (iso.adj _ _)⟩
  obtain ⟨s,hs,rfl⟩ := Proof.firstStar hB
  refine ⟨u ∘ p,ih.inj,0,by decide,Proof.forget pk ih Proof.code_ok,s,hs,?_⟩
  intro a h
  have e := (live' _ (pos_mem s a 4 h)).2
  simpa only [Orchard.Appears,Classify.Keys.triple,Classify.Keys.digit,← Nat.shiftRight_add,
    Nat.add_zero,Nat.shiftRight_zero] using e
end

/- The first star. -/
namespace Orchard.Stage
def s19_1_91 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a169268367456
def s19_1_92 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a169268356467
def s19_1_93 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a169256368467
def s19_1_94 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a169256367468
def s19_1_95 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a169246368567
def s19_1_96 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a169246367568
def s19_1_97 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a169246356678
def s19_1_98 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a169236468567
def s19_1_99 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a169236467568
def s19_1_100 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a169236456678
def s19_1_101 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a167268356469
def s19_1_102 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a167256368469
def s19_1_103 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a167246368569
def s19_1_104 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06a167246356689019023045
def s19_1_105 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06a167246356689014023059
def s19_1_106 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06a167246356689013025049
def s19_1_107 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a167236469568
def s19_1_108 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a167236468569
def s19_1_109 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06a167236456689019024035
def s19_1_110 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06a167236456689013025049
def s19_1_111 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06a167236456689013024059
def s19_1_112 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06a167236456689012035049
def s19_1_113 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a146268367569
def s19_1_114 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a146268356679
def s19_1_115 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a146256368679
def s19_1_116 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06a146256367689019024035
def s19_1_117 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06a146256367689019023045
def s19_1_118 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06a146256367689013024059
def s19_1_119 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06a146256367689012035049
def s19_1_120 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a146236569678
def s19_1_121 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a146236568679
def s19_1_122 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a146236567689
def s19_1_123 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a136268469567
def s19_1_124 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a136268467569
def s19_1_125 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a136268456679
def s19_1_126 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a136256469678
def s19_1_127 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a136256468679
def s19_1_128 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06a136256467689019024035
def s19_1_129 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06a136256467689019023045
def s19_1_130 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06a136256467689014023059
def s19_1_131 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06a136256467689012035049
def s19_1_132 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a136246569678
def s19_1_133 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a136246568679
def s19_1_134 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a136246567689
def s19_1_135 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a126368469567
def s19_1_136 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a126368467569
def s19_1_137 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a126368456679
def s19_1_138 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a126367469568
def s19_1_139 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a126367468569
def s19_1_140 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a126356469678
def s19_1_141 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a126356468679
def s19_1_142 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916a268367456
def s19_1_143 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916a268356467
def s19_1_144 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916a256368467
def s19_1_145 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916a256367468
def s19_1_146 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916a246368567
def s19_1_147 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916a246367568
def s19_1_148 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916a246356678
def s19_1_149 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916a236468567
def s19_1_150 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916a236467568
def s19_1_151 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916a236456678
def s19_1_152 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916726a368456
def s19_1_153 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916726a356468
def s19_1_154 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916726836a456
def s19_1_155 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916725636a468
def s19_1_156 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916724636a568
def s19_1_157 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06916724635668a01a023045
def s19_1_158 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06916724635668a01402503a
def s19_1_159 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06916724635668a01302a045
def s19_1_160 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06916724635668a01203a045
def s19_1_161 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06916723645668a01a024035
def s19_1_162 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06916723645668a01402a035
def s19_1_163 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06916723645668a01402503a
def s19_1_164 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06914626a368567
def s19_1_165 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06914626a367568
def s19_1_166 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06914626a356678
def s19_1_167 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06914626836a567
def s19_1_168 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06914626835667a
def s19_1_169 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06914625636a678
def s19_1_170 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06914625636867a
def s19_1_171 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06914625636768a01a024035
def s19_1_172 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06914625636768a01a023045
def s19_1_173 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06914625636768a01302a045
def s19_1_174 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06914625636768a01203a045
def s19_1_175 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06914623656867a
def s19_1_176 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06914623656768a
def s19_1_177 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06913626a468567
def s19_1_178 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06913626a467568
def s19_1_179 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06913626a456678
def s19_1_180 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06913626845667a
def s19_1_181 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06913625646867a
def s19_1_182 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06913625646768a01a024035
def s19_1_183 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06913625646768a01a023045
def s19_1_184 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06913625646768a01402a035
def s19_1_185 : List Triple := Classify.Keys.row 12 0x8b15b27b34b06913625646768a01203a045
def s19_1_186 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06913624656867a
def s19_1_187 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06913624656768a
def s19_1_188 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06912636a468567
def s19_1_189 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06912636a467568
def s19_1_190 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06912636a456678
def s19_1_191 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06912636845667a
def s19_1_192 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06912635646867a
def s19_1_193 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05616a268367469
def s19_1_194 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05616a246368679
def s19_1_195 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05616a236469678
def s19_1_196 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05616a236468679
def s19_1_197 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05616926a368467
def s19_1_198 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05616926a367468
def s19_1_199 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05616926836a467
def s19_1_200 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05616924636a678
def s19_1_201 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05616924636867a
def s19_1_202 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05616923646867a
def s19_1_203 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05616726a368469
def s19_1_204 : List Triple := Classify.Keys.row 12 0x8b15b27b34b05616726836a46901402309a
def s19_1_205 : List Triple := Classify.Keys.row 12 0x8b15b27b34b05616726836a46901302409a
def s19_1_206 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05616724636869a
def s19_1_207 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05616723646869a
def s19_1_208 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05614626a368679
def s19_1_209 : List Triple := Classify.Keys.row 12 0x8b15b27b34b05614626836769a01a023049
def s19_1_210 : List Triple := Classify.Keys.row 12 0x8b15b27b34b05614626836769a01902403a
def s19_1_211 : List Triple := Classify.Keys.row 12 0x8b15b27b34b05614626836769a01302a049
def s19_1_212 : List Triple := Classify.Keys.row 12 0x8b15b27b34b05614626836769a01203a049
def s19_1_213 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05614623667869a
def s19_1_214 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05613626a469678
def s19_1_215 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05613626a468679
def s19_1_216 : List Triple := Classify.Keys.row 12 0x8b15b27b34b05613626846769a01a023049
def s19_1_217 : List Triple := Classify.Keys.row 12 0x8b15b27b34b05613626846769a01902403a
def s19_1_218 : List Triple := Classify.Keys.row 12 0x8b15b27b34b05613626846769a01203a049
def s19_1_219 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05613624667869a
def s19_1_220 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05612636a469678
def s19_1_221 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05612636a468679
def s19_1_222 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05612636846967a
def s19_1_223 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05612636846769a
def s19_1_224 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05612636746869a
def s19_1_225 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04616a25636867901902a035
def s19_1_226 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04616a25636867901302a059
def s19_1_227 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04616a25636867901203a059
def s19_1_228 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04616a25636867901203509a
def s19_1_229 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04616a236569678
def s19_1_230 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04616a236568679
def s19_1_231 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04616926a368567
def s19_1_232 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04616926a367568
def s19_1_233 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04616926a356678
def s19_1_234 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04616925636a678
def s19_1_235 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04616925636867a01a023059
def s19_1_236 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04616925636867a01302a059
def s19_1_237 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04616925636867a01203a059
def s19_1_238 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04616925636867a01203509a
def s19_1_239 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04616923656867a
def s19_1_240 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04616726a36856901902503a
def s19_1_241 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04616726a36856901302509a
def s19_1_242 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04616726a36856901203509a
def s19_1_243 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04616725636869a01a023059
def s19_1_244 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04616725636869a01902a035
def s19_1_245 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04616725636869a01302a059
def s19_1_246 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04616725636869a01203a059
def s19_1_247 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04616723656869a
def s19_1_248 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04613626a569678
def s19_1_249 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04613626a568679
def s19_1_250 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04613625667869a
def s19_1_251 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04612636a569678
def s19_1_252 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04612636a568679
def s19_1_253 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04612636856769a01a023059
def s19_1_254 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04612636856769a01902a035
def s19_1_255 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04612636856769a01902503a
def s19_1_256 : List Triple := Classify.Keys.row 12 0x8b15b27b34b04612636856769a01302a059
def s19_1_257 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04612636756869a
def s19_1_258 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04612635667869a
def s19_1_259 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03616a256469678
def s19_1_260 : List Triple := Classify.Keys.row 12 0x8b15b27b34b03616a25646867901902a045
def s19_1_261 : List Triple := Classify.Keys.row 12 0x8b15b27b34b03616a25646867901402a059
def s19_1_262 : List Triple := Classify.Keys.row 12 0x8b15b27b34b03616a25646867901204509a
def s19_1_263 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03616a246569678
def s19_1_264 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03616a246568679
def s19_1_265 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03616926a468567
def s19_1_266 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03616926a467568
def s19_1_267 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03616926a456678
def s19_1_268 : List Triple := Classify.Keys.row 12 0x8b15b27b34b03616925646867a01a024059
def s19_1_269 : List Triple := Classify.Keys.row 12 0x8b15b27b34b03616925646867a01402a059
def s19_1_270 : List Triple := Classify.Keys.row 12 0x8b15b27b34b03616925646867a01204509a
def s19_1_271 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03616924656867a
def s19_1_272 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03616726a469568
def s19_1_273 : List Triple := Classify.Keys.row 12 0x8b15b27b34b03616726a46856901a025049
def s19_1_274 : List Triple := Classify.Keys.row 12 0x8b15b27b34b03616726a46856901402509a
def s19_1_275 : List Triple := Classify.Keys.row 12 0x8b15b27b34b03616726a46856901204509a
def s19_1_276 : List Triple := Classify.Keys.row 12 0x8b15b27b34b03616725646869a01a024059
def s19_1_277 : List Triple := Classify.Keys.row 12 0x8b15b27b34b03616725646869a01902a045
def s19_1_278 : List Triple := Classify.Keys.row 12 0x8b15b27b34b03616725646869a01402a059
def s19_1_279 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03616724656869a
def s19_1_280 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03614626a569678
def s19_1_281 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03614626a568679
def s19_1_282 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03614625667869a
def s19_1_283 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03612646956867a
def s19_1_284 : List Triple := Classify.Keys.row 12 0x8b15b27b34b03612646856769a01a025049
def s19_1_285 : List Triple := Classify.Keys.row 12 0x8b15b27b34b03612646856769a01a024059
def s19_1_286 : List Triple := Classify.Keys.row 12 0x8b15b27b34b03612646856769a01902a045
def s19_1_287 : List Triple := Classify.Keys.row 12 0x8b15b27b34b03612646856769a01402a059
def s19_1_288 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03612646756869a
def s19_1_289 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03612645667869a
def s19_1_290 : List Triple := Classify.Keys.row 9 0x8b15b27b34b02616a367469568
def s19_1_291 : List Triple := Classify.Keys.row 9 0x8b15b27b34b02616a356469678
def s19_1_292 : List Triple := Classify.Keys.row 9 0x8b15b27b34b02616936a467568
def s19_1_293 : List Triple := Classify.Keys.row 9 0x8b15b27b34b02616936a456678
def s19_1_294 : List Triple := Classify.Keys.row 12 0x8b15b27b34b02616736a46956801403509a
def s19_1_295 : List Triple := Classify.Keys.row 12 0x8b15b27b34b02616736a46956801304509a
def s19_1_296 : List Triple := Classify.Keys.row 9 0x8b15b27b34b02614636a569678
def s19_1_297 : List Triple := Classify.Keys.row 12 0x8b15b27b34b02614636756869a01a035049
def s19_1_298 : List Triple := Classify.Keys.row 12 0x8b15b27b34b02614636756869a01903a045
def s19_1_299 : List Triple := Classify.Keys.row 9 0x8b15b27b34b02614635667869a
def s19_1_300 : List Triple := Classify.Keys.row 12 0x8b15b27b34b02613646756869a01a035049
def s19_1_301 : List Triple := Classify.Keys.row 12 0x8b15b27b34b02613646756869a01903a045
def s19_1_302 : List Triple := Classify.Keys.row 12 0x8b15b27b34b02613646756869a01403a059
def s19_1_303 : List Triple := Classify.Keys.row 9 0x8b15b27b34b02613645667869a
def s19_1_304 : List Triple := Classify.Keys.row 9 0x8b15b27b34b01626a356469678
def s19_1_305 : List Triple := Classify.Keys.row 12 0x8b15b27b34b01625636a46967802403509a
def s19_1_306 : List Triple := Classify.Keys.row 12 0x8b15b27b34b01625636a46967802304509a
def s19_1_307 : List Triple := Classify.Keys.row 12 0x8b15b27b34b01624635667869a02503a049
def s19_1_308 : List Triple := Classify.Keys.row 12 0x8b15b27b34b01623645667869a02a035049
def s19_1_309 : List Triple := Classify.Keys.row 12 0x8b15b27b34b01623645667869a02503a049
def s19_1_310 : List Triple := Classify.Keys.row 12 0x8b15b27b34b01623645667869a02403a059
def s19_1_690 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a167246356689
def s19_1_691 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a167236456689
def s19_1_692 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a146256367689
def s19_1_693 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06a136256467689
def s19_1_694 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916724635668a
def s19_1_695 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06916723645668a
def s19_1_696 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06914625636768a
def s19_1_697 : List Triple := Classify.Keys.row 9 0x8b15b27b34b06913625646768a
def s19_1_698 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05616726836a469
def s19_1_699 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05614626836769a
def s19_1_700 : List Triple := Classify.Keys.row 9 0x8b15b27b34b05613626846769a
def s19_1_701 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04616a256368679
def s19_1_702 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04616925636867a
def s19_1_703 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04616726a368569
def s19_1_704 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04616725636869a
def s19_1_705 : List Triple := Classify.Keys.row 9 0x8b15b27b34b04612636856769a
def s19_1_706 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03616a256468679
def s19_1_707 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03616925646867a
def s19_1_708 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03616726a468569
def s19_1_709 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03616725646869a
def s19_1_710 : List Triple := Classify.Keys.row 9 0x8b15b27b34b03612646856769a
def s19_1_711 : List Triple := Classify.Keys.row 9 0x8b15b27b34b02616736a469568
def s19_1_712 : List Triple := Classify.Keys.row 9 0x8b15b27b34b02614636756869a
def s19_1_713 : List Triple := Classify.Keys.row 9 0x8b15b27b34b02613646756869a
def s19_1_714 : List Triple := Classify.Keys.row 9 0x8b15b27b34b01625636a469678
def s19_1_715 : List Triple := Classify.Keys.row 9 0x8b15b27b34b01624635667869a
def s19_1_716 : List Triple := Classify.Keys.row 9 0x8b15b27b34b01623645667869a
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids19_1_37 : List (List Triple) := [s19_1_104,s19_1_105,s19_1_106]
private def maps19_1_37 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_38 : List (List Triple) := [s19_1_109,s19_1_110,s19_1_111,s19_1_112]
private def maps19_1_38 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_39 : List (List Triple) := [s19_1_116,s19_1_117,s19_1_118,s19_1_119]
private def maps19_1_39 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_40 : List (List Triple) := [s19_1_128,s19_1_129,s19_1_130,s19_1_131]
private def maps19_1_40 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_41 : List (List Triple) := [s19_1_157,s19_1_158,s19_1_159,s19_1_160]
private def maps19_1_41 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_42 : List (List Triple) := [s19_1_161,s19_1_162,s19_1_163]
private def maps19_1_42 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_43 : List (List Triple) := [s19_1_171,s19_1_172,s19_1_173,s19_1_174]
private def maps19_1_43 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_44 : List (List Triple) := [s19_1_182,s19_1_183,s19_1_184,s19_1_185]
private def maps19_1_44 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_45 : List (List Triple) := [s19_1_204,s19_1_205]
private def maps19_1_45 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_46 : List (List Triple) := [s19_1_209,s19_1_210,s19_1_211,s19_1_212]
private def maps19_1_46 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_47 : List (List Triple) := [s19_1_216,s19_1_217,s19_1_218]
private def maps19_1_47 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_48 : List (List Triple) := [s19_1_225,s19_1_226,s19_1_227,s19_1_228]
private def maps19_1_48 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_49 : List (List Triple) := [s19_1_235,s19_1_236,s19_1_237,s19_1_238]
private def maps19_1_49 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_50 : List (List Triple) := [s19_1_240,s19_1_241,s19_1_242]
private def maps19_1_50 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_51 : List (List Triple) := [s19_1_243,s19_1_244,s19_1_245,s19_1_246]
private def maps19_1_51 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_52 : List (List Triple) := [s19_1_253,s19_1_254,s19_1_255,s19_1_256]
private def maps19_1_52 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_53 : List (List Triple) := [s19_1_260,s19_1_261,s19_1_262]
private def maps19_1_53 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_54 : List (List Triple) := [s19_1_268,s19_1_269,s19_1_270]
private def maps19_1_54 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_55 : List (List Triple) := [s19_1_273,s19_1_274,s19_1_275]
private def maps19_1_55 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_56 : List (List Triple) := [s19_1_276,s19_1_277,s19_1_278]
private def maps19_1_56 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_57 : List (List Triple) := [s19_1_284,s19_1_285,s19_1_286,s19_1_287]
private def maps19_1_57 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_58 : List (List Triple) := [s19_1_294,s19_1_295]
private def maps19_1_58 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_59 : List (List Triple) := [s19_1_297,s19_1_298]
private def maps19_1_59 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_60 : List (List Triple) := [s19_1_300,s19_1_301,s19_1_302]
private def maps19_1_60 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_61 : List (List Triple) := [s19_1_305,s19_1_306]
private def maps19_1_61 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_62 : List (List Triple) := [s19_1_307]
private def maps19_1_62 : List Nat := [946151871999683390547705184124928]
def kids19_1_63 : List (List Triple) := [s19_1_308,s19_1_309,s19_1_310]
private def maps19_1_63 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_64 : List (List Triple) := [s19_1_91,s19_1_92,s19_1_93,s19_1_94,s19_1_95,s19_1_96,s19_1_97,s19_1_98,s19_1_99,s19_1_100,s19_1_101,s19_1_102,s19_1_103,s19_1_690,s19_1_107,s19_1_108,s19_1_691,s19_1_113,s19_1_114,s19_1_115,s19_1_692,s19_1_120,s19_1_121,s19_1_122,s19_1_123,s19_1_124,s19_1_125,s19_1_126,s19_1_127,s19_1_693,s19_1_132,s19_1_133,s19_1_134,s19_1_135,s19_1_136,s19_1_137,s19_1_138,s19_1_139,s19_1_140,s19_1_141,s19_1_142,s19_1_143,s19_1_144,s19_1_145,s19_1_146,s19_1_147,s19_1_148,s19_1_149,s19_1_150,s19_1_151,s19_1_152,s19_1_153,s19_1_154,s19_1_155,s19_1_156,s19_1_694,s19_1_695,s19_1_164,s19_1_165,s19_1_166,s19_1_167,s19_1_168,s19_1_169,s19_1_170,s19_1_696,s19_1_175,s19_1_176,s19_1_177,s19_1_178,s19_1_179,s19_1_180,s19_1_181,s19_1_697,s19_1_186,s19_1_187,s19_1_188,s19_1_189,s19_1_190,s19_1_191,s19_1_192,s19_1_193,s19_1_194,s19_1_195,s19_1_196,s19_1_197,s19_1_198,s19_1_199,s19_1_200,s19_1_201,s19_1_202,s19_1_203,s19_1_698,s19_1_206,s19_1_207,s19_1_208,s19_1_699,s19_1_213,s19_1_214,s19_1_215,s19_1_700,s19_1_219,s19_1_220,s19_1_221,s19_1_222,s19_1_223,s19_1_224,s19_1_701,s19_1_229,s19_1_230,s19_1_231,s19_1_232,s19_1_233,s19_1_234,s19_1_702,s19_1_239,s19_1_703,s19_1_704,s19_1_247,s19_1_248,s19_1_249,s19_1_250,s19_1_251,s19_1_252,s19_1_705,s19_1_257,s19_1_258,s19_1_259,s19_1_706,s19_1_263,s19_1_264,s19_1_265,s19_1_266,s19_1_267,s19_1_707,s19_1_271,s19_1_272,s19_1_708,s19_1_709,s19_1_279,s19_1_280,s19_1_281,s19_1_282,s19_1_283,s19_1_710,s19_1_288,s19_1_289,s19_1_290,s19_1_291,s19_1_292,s19_1_293,s19_1_711,s19_1_296,s19_1_712,s19_1_299,s19_1_713,s19_1_303,s19_1_304,s19_1_714,s19_1_715,s19_1_716]
private def sub19_1_64b1 : List Triple := Classify.Keys.row 5 0x8b15b27b34b016
private def maps19_1_64b1 : List Nat := [941232283497132837717706570334367,941232283497132837717706570334257,941232283497132837717706570334217,941232283497132837717706570334363,941232283497132837717706570334277,941232283497132837717706570334353,941232283497132837717706570334340,941232283497132837717706570334285,941232283497132837717706570334357,941232283497132837717706570334366,941232283497132837717706570334254,941232283497132837717706570334214,941232283497132837717706570334361,941232283497132837717706570334267,941232283497132837717706570334333,941232283497132837717706570334319,941232283497132837717706570334246,941232283497132837717706570334355,941232283497132837717706570334364,941232283497132837717706570334349,941232283497132837717706570334270,941232283497132837717706570334328,941232283497132837717706570334320,941232283497132837717706570334235,941232283497132837717706570334334,941232283497132837717706570334365,941232283497132837717706570334308,941232283497132837717706570334295,941232283497132837717706570334304,941232283497132837717706570334290,941232283497132837717706570334305,941232283497132837717706570334309,941232283497132837717706570334238,941232283497132837717706570334336,946151871999683390547705184125084,941232283497132837717706570334229,941232283497132837717706570334347,941232283497132837717706570334359,941232283497132837717706570334315,941232283497132837717706570334326,941232283497132837717706570334329]
private def sub19_1_64b2 : List Triple := Classify.Keys.row 5 0x8b15b27b34b026
private def maps19_1_64b2 : List Nat := [946151871999683390547705184125083,941232283497132837717706570334256,941232283497132837717706570334216,941232283497132837717706570334362,941232283497132837717706570334276,941232283497132837717706570334352,941232283497132837717706570334339,941232283497132837717706570334284,941232283497132837717706570334356,946151871999683390547705184125081,941232283497132837717706570334253,941232283497132837717706570334213,941232283497132837717706570334360,941232283497132837717706570334266,941232283497132837717706570334332,941232283497132837717706570334318,941232283497132837717706570334244,941232283497132837717706570334354,946151871999683390547705184125079,941232283497132837717706570334346,941232283497132837717706570334262,941232283497132837717706570334325,941232283497132837717706570334222,941232283497132837717706570334343,941232283497132837717706570334358,941232283497132837717706570334281,941232283497132837717706570334342,941232283497132837717706570334273,941232283497132837717706570334322,946151871999683390547705184125077,946151871999683390547705184125076,941232283497132837717706570334350,941232283497132837717706570334239,941232283497132837717706570334337,946151871999683390547705184125075,941232283497132837717706570334230,941232283497132837717706570334348,946151871999683390547705184125074,941232283497132837717706570334316,941232283497132837717706570334327,941232283497132837717706570334330]
private def sub19_1_64b3 : List Triple := Classify.Keys.row 5 0x8b15b27b34b036
private def maps19_1_64b3 : List Nat := [946151871999683390547705184125073,941232283497132837717706570334255,941232283497132837717706570334215,946151871999683390547705184125072,941232283497132837717706570334275,941232283497132837717706570334351,941232283497132837717706570334338,941232283497132837717706570334283,946151871999683390547705184125070,946151871999683390547705184125069,941232283497132837717706570334251,941232283497132837717706570334211,941232283497132837717706570334313,941232283497132837717706570334293,941232283497132837717706570334245,946151871999683390547705184125068,946151871999683390547705184125067,946151871999683390547705184125066,941232283497132837717706570334259,941232283497132837717706570334345,941232283497132837717706570334261,941232283497132837717706570334301,941232283497132837717706570334223,941232283497132837717706570334344,946151871999683390547705184125063,941232283497132837717706570334287,946151871999683390547705184125062,941232283497132837717706570334279,941232283497132837717706570334341,941232283497132837717706570334297,946151871999683390547705184125060,946151871999683390547705184125059,946151871999683390547705184125058,941232283497132837717706570334247,946151871999683390547705184125057,946151871999683390547705184125056,941232283497132837717706570334236,941232283497132837717706570334335,946151871999683390547705184125054,941232283497132837717706570334291,941232283497132837717706570334306,941232283497132837717706570334310]
private def sub19_1_64b4 : List Triple := Classify.Keys.row 5 0x8b15b27b34b046
private def maps19_1_64b4 : List Nat := [946151871999683390547705184125053,941232283497132837717706570334252,941232283497132837717706570334212,946151871999683390547705184125052,941232283497132837717706570334265,941232283497132837717706570334331,941232283497132837717706570334317,941232283497132837717706570334241,946151871999683390547705184125050,946151871999683390547705184125049,946151871999683390547705184125048,941232283497132837717706570334250,941232283497132837717706570334210,941232283497132837717706570334312,941232283497132837717706570334292,941232283497132837717706570334242,946151871999683390547705184125047,946151871999683390547705184125046,946151871999683390547705184125045,941232283497132837717706570334258,941232283497132837717706570334324,941232283497132837717706570334219,941232283497132837717706570334300,941232283497132837717706570334298,941232283497132837717706570334220,941232283497132837717706570334323,941232283497132837717706570334286,946151871999683390547705184125042,941232283497132837717706570334271,941232283497132837717706570334321,946151871999683390547705184125040,941232283497132837717706570334296,941232283497132837717706570334311,946151871999683390547705184125039,946151871999683390547705184125038,946151871999683390547705184125037,941232283497132837717706570334243,946151871999683390547705184125036,946151871999683390547705184125035,941232283497132837717706570334227,941232283497132837717706570334314,941232283497132837717706570334289,941232283497132837717706570334302]
private def sub19_1_64b5 : List Triple := Classify.Keys.row 5 0x8b15b27b34b056
private def maps19_1_64b5 : List Nat := [946151871999683390547705184125033,941232283497132837717706570334268,946151871999683390547705184125032,946151871999683390547705184125031,941232283497132837717706570334232,946151871999683390547705184125030,946151871999683390547705184125029,946151871999683390547705184125028,941232283497132837717706570334249,941232283497132837717706570334209,941232283497132837717706570334307,941232283497132837717706570334294,941232283497132837717706570334233,946151871999683390547705184125026,946151871999683390547705184125025,946151871999683390547705184125024,941232283497132837717706570334248,941232283497132837717706570334208,941232283497132837717706570334303,941232283497132837717706570334288,941232283497132837717706570334225,946151871999683390547705184125022,946151871999683390547705184125021,941232283497132837717706570334260,946151871999683390547705184125020,941232283497132837717706570334218,941232283497132837717706570334299,946151871999683390547705184125018,941232283497132837717706570334278,946151871999683390547705184125017,941232283497132837717706570334269,946151871999683390547705184125016,946151871999683390547705184125015,946151871999683390547705184125014,946151871999683390547705184125013,946151871999683390547705184125012,941232283497132837717706570334234,946151871999683390547705184125011,946151871999683390547705184125010,941232283497132837717706570334226,946151871999683390547705184125009,946151871999683390547705184125008]
private def sub19_1_64b9 : List Triple := Classify.Keys.row 5 0x8b15b27b34b069
private def maps19_1_64b9 : List Nat := [941232283497132837717706570334282,946151871999683390547705184125007,941232283497132837717706570334274,946151871999683390547705184125006,946151871999683390547705184125005,946151871999683390547705184125004,946151871999683390547705184125003,946151871999683390547705184125002,946151871999683390547705184125001,941232283497132837717706570334280,946151871999683390547705184124999,946151871999683390547705184124998,946151871999683390547705184124997,946151871999683390547705184124996,946151871999683390547705184124995,946151871999683390547705184124994,946151871999683390547705184124993,941232283497132837717706570334272,946151871999683390547705184124991,946151871999683390547705184124990,946151871999683390547705184124989,946151871999683390547705184124988,946151871999683390547705184124987,946151871999683390547705184124986,946151871999683390547705184124985,941232283497132837717706570334264,941232283497132837717706570334263,946151871999683390547705184124982,946151871999683390547705184124981,946151871999683390547705184124980,946151871999683390547705184124979,946151871999683390547705184124978,946151871999683390547705184124977,946151871999683390547705184124976,946151871999683390547705184124975,946151871999683390547705184124974,946151871999683390547705184124973,946151871999683390547705184124972,946151871999683390547705184124971,946151871999683390547705184124970,946151871999683390547705184124969,946151871999683390547705184124968]
private def sub19_1_64b10 : List Triple := Classify.Keys.row 5 0x8b15b27b34b06a
private def maps19_1_64b10 : List Nat := [941232283497132837717706570334240,946151871999683390547705184124967,946151871999683390547705184124966,941232283497132837717706570334231,946151871999683390547705184124965,946151871999683390547705184124964,946151871999683390547705184124963,946151871999683390547705184124962,946151871999683390547705184124961,946151871999683390547705184124960,946151871999683390547705184124959,946151871999683390547705184124958,941232283497132837717706570334237,946151871999683390547705184124956,946151871999683390547705184124955,946151871999683390547705184124954,946151871999683390547705184124953,946151871999683390547705184124952,946151871999683390547705184124951,946151871999683390547705184124950,946151871999683390547705184124949,941232283497132837717706570334228,946151871999683390547705184124947,946151871999683390547705184124946,946151871999683390547705184124945,941232283497132837717706570334224,946151871999683390547705184124943,946151871999683390547705184124942,941232283497132837717706570334221,946151871999683390547705184124940,946151871999683390547705184124939,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
private def first19_1_64 : List (List Triple) := [sub19_1_64b1,sub19_1_64b2,sub19_1_64b3,sub19_1_64b4,sub19_1_64b5,sub19_1_64b9,sub19_1_64b10]
private def id19_1_64 : List Nat := [946151871999683390547705184124928,946151871999683390547705184124929,946151871999683390547705184124930,946151871999683390547705184124931,946151871999683390547705184124932,946151871999683390547705184124933,946151871999683390547705184124934]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_37 : allSteps graph19_1.1 kids19_1_37 (starPaths graph19_1.1 s19_1_690 0xba9876543210 10) maps19_1_37 = true := by decide +kernel
  theorem branch19_1_37 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_37, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_690 m keys :=
    reduce 0xba9876543210 10 maps19_1_37 pass19_1_37 h
  private theorem pass19_1_38 : allSteps graph19_1.1 kids19_1_38 (starPaths graph19_1.1 s19_1_691 0xba9876543210 10) maps19_1_38 = true := by decide +kernel
  theorem branch19_1_38 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_38, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_691 m keys :=
    reduce 0xba9876543210 10 maps19_1_38 pass19_1_38 h
  private theorem pass19_1_39 : allSteps graph19_1.1 kids19_1_39 (starPaths graph19_1.1 s19_1_692 0xba9876543210 10) maps19_1_39 = true := by decide +kernel
  theorem branch19_1_39 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_39, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_692 m keys :=
    reduce 0xba9876543210 10 maps19_1_39 pass19_1_39 h
  private theorem pass19_1_40 : allSteps graph19_1.1 kids19_1_40 (starPaths graph19_1.1 s19_1_693 0xba9876543210 10) maps19_1_40 = true := by decide +kernel
  theorem branch19_1_40 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_40, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_693 m keys :=
    reduce 0xba9876543210 10 maps19_1_40 pass19_1_40 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_41 : allSteps graph19_1.1 kids19_1_41 (starPaths graph19_1.1 s19_1_694 0xba9876543210 10) maps19_1_41 = true := by decide +kernel
  theorem branch19_1_41 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_41, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_694 m keys :=
    reduce 0xba9876543210 10 maps19_1_41 pass19_1_41 h
  private theorem pass19_1_42 : allSteps graph19_1.1 kids19_1_42 (starPaths graph19_1.1 s19_1_695 0xba9876543210 10) maps19_1_42 = true := by decide +kernel
  theorem branch19_1_42 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_42, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_695 m keys :=
    reduce 0xba9876543210 10 maps19_1_42 pass19_1_42 h
  private theorem pass19_1_43 : allSteps graph19_1.1 kids19_1_43 (starPaths graph19_1.1 s19_1_696 0xba9876543210 10) maps19_1_43 = true := by decide +kernel
  theorem branch19_1_43 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_43, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_696 m keys :=
    reduce 0xba9876543210 10 maps19_1_43 pass19_1_43 h
  private theorem pass19_1_44 : allSteps graph19_1.1 kids19_1_44 (starPaths graph19_1.1 s19_1_697 0xba9876543210 10) maps19_1_44 = true := by decide +kernel
  theorem branch19_1_44 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_44, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_697 m keys :=
    reduce 0xba9876543210 10 maps19_1_44 pass19_1_44 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_45 : allSteps graph19_1.1 kids19_1_45 (starPaths graph19_1.1 s19_1_698 0xba9876543210 10) maps19_1_45 = true := by decide +kernel
  theorem branch19_1_45 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_45, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_698 m keys :=
    reduce 0xba9876543210 10 maps19_1_45 pass19_1_45 h
  private theorem pass19_1_46 : allSteps graph19_1.1 kids19_1_46 (starPaths graph19_1.1 s19_1_699 0xba9876543210 10) maps19_1_46 = true := by decide +kernel
  theorem branch19_1_46 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_46, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_699 m keys :=
    reduce 0xba9876543210 10 maps19_1_46 pass19_1_46 h
  private theorem pass19_1_47 : allSteps graph19_1.1 kids19_1_47 (starPaths graph19_1.1 s19_1_700 0xba9876543210 10) maps19_1_47 = true := by decide +kernel
  theorem branch19_1_47 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_47, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_700 m keys :=
    reduce 0xba9876543210 10 maps19_1_47 pass19_1_47 h
  private theorem pass19_1_48 : allSteps graph19_1.1 kids19_1_48 (starPaths graph19_1.1 s19_1_701 0xba9876543210 10) maps19_1_48 = true := by decide +kernel
  theorem branch19_1_48 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_48, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_701 m keys :=
    reduce 0xba9876543210 10 maps19_1_48 pass19_1_48 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_49 : allSteps graph19_1.1 kids19_1_49 (starPaths graph19_1.1 s19_1_702 0xba9876543210 10) maps19_1_49 = true := by decide +kernel
  theorem branch19_1_49 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_49, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_702 m keys :=
    reduce 0xba9876543210 10 maps19_1_49 pass19_1_49 h
  private theorem pass19_1_50 : allSteps graph19_1.1 kids19_1_50 (starPaths graph19_1.1 s19_1_703 0xba9876543210 10) maps19_1_50 = true := by decide +kernel
  theorem branch19_1_50 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_50, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_703 m keys :=
    reduce 0xba9876543210 10 maps19_1_50 pass19_1_50 h
  private theorem pass19_1_51 : allSteps graph19_1.1 kids19_1_51 (starPaths graph19_1.1 s19_1_704 0xba9876543210 10) maps19_1_51 = true := by decide +kernel
  theorem branch19_1_51 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_51, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_704 m keys :=
    reduce 0xba9876543210 10 maps19_1_51 pass19_1_51 h
  private theorem pass19_1_52 : allSteps graph19_1.1 kids19_1_52 (starPaths graph19_1.1 s19_1_705 0xba9876543210 10) maps19_1_52 = true := by decide +kernel
  theorem branch19_1_52 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_52, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_705 m keys :=
    reduce 0xba9876543210 10 maps19_1_52 pass19_1_52 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_53 : allSteps graph19_1.1 kids19_1_53 (starPaths graph19_1.1 s19_1_706 0xba9876543210 10) maps19_1_53 = true := by decide +kernel
  theorem branch19_1_53 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_53, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_706 m keys :=
    reduce 0xba9876543210 10 maps19_1_53 pass19_1_53 h
  private theorem pass19_1_54 : allSteps graph19_1.1 kids19_1_54 (starPaths graph19_1.1 s19_1_707 0xba9876543210 10) maps19_1_54 = true := by decide +kernel
  theorem branch19_1_54 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_54, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_707 m keys :=
    reduce 0xba9876543210 10 maps19_1_54 pass19_1_54 h
  private theorem pass19_1_55 : allSteps graph19_1.1 kids19_1_55 (starPaths graph19_1.1 s19_1_708 0xba9876543210 10) maps19_1_55 = true := by decide +kernel
  theorem branch19_1_55 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_55, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_708 m keys :=
    reduce 0xba9876543210 10 maps19_1_55 pass19_1_55 h
  private theorem pass19_1_56 : allSteps graph19_1.1 kids19_1_56 (starPaths graph19_1.1 s19_1_709 0xba9876543210 10) maps19_1_56 = true := by decide +kernel
  theorem branch19_1_56 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_56, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_709 m keys :=
    reduce 0xba9876543210 10 maps19_1_56 pass19_1_56 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_57 : allSteps graph19_1.1 kids19_1_57 (starPaths graph19_1.1 s19_1_710 0xba9876543210 10) maps19_1_57 = true := by decide +kernel
  theorem branch19_1_57 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_57, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_710 m keys :=
    reduce 0xba9876543210 10 maps19_1_57 pass19_1_57 h
  private theorem pass19_1_58 : allSteps graph19_1.1 kids19_1_58 (starPaths graph19_1.1 s19_1_711 0xba9876543210 10) maps19_1_58 = true := by decide +kernel
  theorem branch19_1_58 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_58, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_711 m keys :=
    reduce 0xba9876543210 10 maps19_1_58 pass19_1_58 h
  private theorem pass19_1_59 : allSteps graph19_1.1 kids19_1_59 (starPaths graph19_1.1 s19_1_712 0xba9876543210 10) maps19_1_59 = true := by decide +kernel
  theorem branch19_1_59 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_59, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_712 m keys :=
    reduce 0xba9876543210 10 maps19_1_59 pass19_1_59 h
  private theorem pass19_1_60 : allSteps graph19_1.1 kids19_1_60 (starPaths graph19_1.1 s19_1_713 0xba9876543210 10) maps19_1_60 = true := by decide +kernel
  theorem branch19_1_60 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_60, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_713 m keys :=
    reduce 0xba9876543210 10 maps19_1_60 pass19_1_60 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_61 : allSteps graph19_1.1 kids19_1_61 (starPaths graph19_1.1 s19_1_714 0xba9876543210 10) maps19_1_61 = true := by decide +kernel
  theorem branch19_1_61 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_61, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_714 m keys :=
    reduce 0xba9876543210 10 maps19_1_61 pass19_1_61 h
  private theorem pass19_1_62 : allSteps graph19_1.1 kids19_1_62 (starPaths graph19_1.1 s19_1_715 0xba9876543210 10) maps19_1_62 = true := by decide +kernel
  theorem branch19_1_62 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_62, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_715 m keys :=
    reduce 0xba9876543210 10 maps19_1_62 pass19_1_62 h
  private theorem pass19_1_63 : allSteps graph19_1.1 kids19_1_63 (starPaths graph19_1.1 s19_1_716 0xba9876543210 10) maps19_1_63 = true := by decide +kernel
  theorem branch19_1_63 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_63, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_716 m keys :=
    reduce 0xba9876543210 10 maps19_1_63 pass19_1_63 h
  private theorem pass19_1_64b1LL : allSteps graph19_1.1 kids19_1_64 (List.take 10 (List.take 20 (starPaths graph19_1.1 sub19_1_64b1 0xba9875432106 10))) (List.take 10 (List.take 20 maps19_1_64b1)) = true := by decide +kernel
  private theorem pass19_1_64b1LR : allSteps graph19_1.1 kids19_1_64 (List.drop 10 (List.take 20 (starPaths graph19_1.1 sub19_1_64b1 0xba9875432106 10))) (List.drop 10 (List.take 20 maps19_1_64b1)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_64b1L : allSteps graph19_1.1 kids19_1_64 (List.take 20 (starPaths graph19_1.1 sub19_1_64b1 0xba9875432106 10)) (List.take 20 maps19_1_64b1) = true := divide 10 pass19_1_64b1LL pass19_1_64b1LR
  private theorem pass19_1_64b1RL : allSteps graph19_1.1 kids19_1_64 (List.take 10 (List.drop 20 (starPaths graph19_1.1 sub19_1_64b1 0xba9875432106 10))) (List.take 10 (List.drop 20 maps19_1_64b1)) = true := by decide +kernel
  private theorem pass19_1_64b1RR : allSteps graph19_1.1 kids19_1_64 (List.drop 10 (List.drop 20 (starPaths graph19_1.1 sub19_1_64b1 0xba9875432106 10))) (List.drop 10 (List.drop 20 maps19_1_64b1)) = true := by decide +kernel
  private theorem pass19_1_64b1R : allSteps graph19_1.1 kids19_1_64 (List.drop 20 (starPaths graph19_1.1 sub19_1_64b1 0xba9875432106 10)) (List.drop 20 maps19_1_64b1) = true := divide 10 pass19_1_64b1RL pass19_1_64b1RR
  private theorem pass19_1_64b1 : allSteps graph19_1.1 kids19_1_64 (starPaths graph19_1.1 sub19_1_64b1 0xba9875432106 10) maps19_1_64b1 = true := divide 20 pass19_1_64b1L pass19_1_64b1R
  private theorem pass19_1_64b2LL : allSteps graph19_1.1 kids19_1_64 (List.take 10 (List.take 20 (starPaths graph19_1.1 sub19_1_64b2 0xba9875432106 10))) (List.take 10 (List.take 20 maps19_1_64b2)) = true := by decide +kernel
  private theorem pass19_1_64b2LR : allSteps graph19_1.1 kids19_1_64 (List.drop 10 (List.take 20 (starPaths graph19_1.1 sub19_1_64b2 0xba9875432106 10))) (List.drop 10 (List.take 20 maps19_1_64b2)) = true := by decide +kernel
  private theorem pass19_1_64b2L : allSteps graph19_1.1 kids19_1_64 (List.take 20 (starPaths graph19_1.1 sub19_1_64b2 0xba9875432106 10)) (List.take 20 maps19_1_64b2) = true := divide 10 pass19_1_64b2LL pass19_1_64b2LR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_64b2RL : allSteps graph19_1.1 kids19_1_64 (List.take 10 (List.drop 20 (starPaths graph19_1.1 sub19_1_64b2 0xba9875432106 10))) (List.take 10 (List.drop 20 maps19_1_64b2)) = true := by decide +kernel
  private theorem pass19_1_64b2RR : allSteps graph19_1.1 kids19_1_64 (List.drop 10 (List.drop 20 (starPaths graph19_1.1 sub19_1_64b2 0xba9875432106 10))) (List.drop 10 (List.drop 20 maps19_1_64b2)) = true := by decide +kernel
  private theorem pass19_1_64b2R : allSteps graph19_1.1 kids19_1_64 (List.drop 20 (starPaths graph19_1.1 sub19_1_64b2 0xba9875432106 10)) (List.drop 20 maps19_1_64b2) = true := divide 10 pass19_1_64b2RL pass19_1_64b2RR
  private theorem pass19_1_64b2 : allSteps graph19_1.1 kids19_1_64 (starPaths graph19_1.1 sub19_1_64b2 0xba9875432106 10) maps19_1_64b2 = true := divide 20 pass19_1_64b2L pass19_1_64b2R
  private theorem pass19_1_64b3LL : allSteps graph19_1.1 kids19_1_64 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_64b3 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_64b3)) = true := by decide +kernel
  private theorem pass19_1_64b3LR : allSteps graph19_1.1 kids19_1_64 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_64b3 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_64b3)) = true := by decide +kernel
  private theorem pass19_1_64b3L : allSteps graph19_1.1 kids19_1_64 (List.take 21 (starPaths graph19_1.1 sub19_1_64b3 0xba9875432106 10)) (List.take 21 maps19_1_64b3) = true := divide 10 pass19_1_64b3LL pass19_1_64b3LR
  private theorem pass19_1_64b3RL : allSteps graph19_1.1 kids19_1_64 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_64b3 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_64b3)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_64b3RR : allSteps graph19_1.1 kids19_1_64 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_64b3 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_64b3)) = true := by decide +kernel
  private theorem pass19_1_64b3R : allSteps graph19_1.1 kids19_1_64 (List.drop 21 (starPaths graph19_1.1 sub19_1_64b3 0xba9875432106 10)) (List.drop 21 maps19_1_64b3) = true := divide 10 pass19_1_64b3RL pass19_1_64b3RR
  private theorem pass19_1_64b3 : allSteps graph19_1.1 kids19_1_64 (starPaths graph19_1.1 sub19_1_64b3 0xba9875432106 10) maps19_1_64b3 = true := divide 21 pass19_1_64b3L pass19_1_64b3R
  private theorem pass19_1_64b4LL : allSteps graph19_1.1 kids19_1_64 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_64b4 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_64b4)) = true := by decide +kernel
  private theorem pass19_1_64b4LR : allSteps graph19_1.1 kids19_1_64 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_64b4 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_64b4)) = true := by decide +kernel
  private theorem pass19_1_64b4L : allSteps graph19_1.1 kids19_1_64 (List.take 21 (starPaths graph19_1.1 sub19_1_64b4 0xba9875432106 10)) (List.take 21 maps19_1_64b4) = true := divide 10 pass19_1_64b4LL pass19_1_64b4LR
  private theorem pass19_1_64b4RL : allSteps graph19_1.1 kids19_1_64 (List.take 11 (List.drop 21 (starPaths graph19_1.1 sub19_1_64b4 0xba9875432106 10))) (List.take 11 (List.drop 21 maps19_1_64b4)) = true := by decide +kernel
  private theorem pass19_1_64b4RR : allSteps graph19_1.1 kids19_1_64 (List.drop 11 (List.drop 21 (starPaths graph19_1.1 sub19_1_64b4 0xba9875432106 10))) (List.drop 11 (List.drop 21 maps19_1_64b4)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_64b4R : allSteps graph19_1.1 kids19_1_64 (List.drop 21 (starPaths graph19_1.1 sub19_1_64b4 0xba9875432106 10)) (List.drop 21 maps19_1_64b4) = true := divide 11 pass19_1_64b4RL pass19_1_64b4RR
  private theorem pass19_1_64b4 : allSteps graph19_1.1 kids19_1_64 (starPaths graph19_1.1 sub19_1_64b4 0xba9875432106 10) maps19_1_64b4 = true := divide 21 pass19_1_64b4L pass19_1_64b4R
  private theorem pass19_1_64b5LL : allSteps graph19_1.1 kids19_1_64 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_64b5 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_64b5)) = true := by decide +kernel
  private theorem pass19_1_64b5LR : allSteps graph19_1.1 kids19_1_64 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_64b5 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_64b5)) = true := by decide +kernel
  private theorem pass19_1_64b5L : allSteps graph19_1.1 kids19_1_64 (List.take 21 (starPaths graph19_1.1 sub19_1_64b5 0xba9875432106 10)) (List.take 21 maps19_1_64b5) = true := divide 10 pass19_1_64b5LL pass19_1_64b5LR
  private theorem pass19_1_64b5RL : allSteps graph19_1.1 kids19_1_64 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_64b5 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_64b5)) = true := by decide +kernel
  private theorem pass19_1_64b5RR : allSteps graph19_1.1 kids19_1_64 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_64b5 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_64b5)) = true := by decide +kernel
  private theorem pass19_1_64b5R : allSteps graph19_1.1 kids19_1_64 (List.drop 21 (starPaths graph19_1.1 sub19_1_64b5 0xba9875432106 10)) (List.drop 21 maps19_1_64b5) = true := divide 10 pass19_1_64b5RL pass19_1_64b5RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_64b5 : allSteps graph19_1.1 kids19_1_64 (starPaths graph19_1.1 sub19_1_64b5 0xba9875432106 10) maps19_1_64b5 = true := divide 21 pass19_1_64b5L pass19_1_64b5R
  private theorem pass19_1_64b9LL : allSteps graph19_1.1 kids19_1_64 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_64b9 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_64b9)) = true := by decide +kernel
  private theorem pass19_1_64b9LR : allSteps graph19_1.1 kids19_1_64 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_64b9 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_64b9)) = true := by decide +kernel
  private theorem pass19_1_64b9L : allSteps graph19_1.1 kids19_1_64 (List.take 21 (starPaths graph19_1.1 sub19_1_64b9 0xba9875432106 10)) (List.take 21 maps19_1_64b9) = true := divide 10 pass19_1_64b9LL pass19_1_64b9LR
  private theorem pass19_1_64b9RL : allSteps graph19_1.1 kids19_1_64 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_64b9 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_64b9)) = true := by decide +kernel
  private theorem pass19_1_64b9RR : allSteps graph19_1.1 kids19_1_64 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_64b9 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_64b9)) = true := by decide +kernel
  private theorem pass19_1_64b9R : allSteps graph19_1.1 kids19_1_64 (List.drop 21 (starPaths graph19_1.1 sub19_1_64b9 0xba9875432106 10)) (List.drop 21 maps19_1_64b9) = true := divide 10 pass19_1_64b9RL pass19_1_64b9RR
  private theorem pass19_1_64b9 : allSteps graph19_1.1 kids19_1_64 (starPaths graph19_1.1 sub19_1_64b9 0xba9875432106 10) maps19_1_64b9 = true := divide 21 pass19_1_64b9L pass19_1_64b9R
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_64b10LL : allSteps graph19_1.1 kids19_1_64 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_64b10 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_64b10)) = true := by decide +kernel
  private theorem pass19_1_64b10LR : allSteps graph19_1.1 kids19_1_64 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_64b10 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_64b10)) = true := by decide +kernel
  private theorem pass19_1_64b10L : allSteps graph19_1.1 kids19_1_64 (List.take 21 (starPaths graph19_1.1 sub19_1_64b10 0xba9875432106 10)) (List.take 21 maps19_1_64b10) = true := divide 10 pass19_1_64b10LL pass19_1_64b10LR
  private theorem pass19_1_64b10RL : allSteps graph19_1.1 kids19_1_64 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_64b10 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_64b10)) = true := by decide +kernel
  private theorem pass19_1_64b10RR : allSteps graph19_1.1 kids19_1_64 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_64b10 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_64b10)) = true := by decide +kernel
  private theorem pass19_1_64b10R : allSteps graph19_1.1 kids19_1_64 (List.drop 21 (starPaths graph19_1.1 sub19_1_64b10 0xba9875432106 10)) (List.drop 21 maps19_1_64b10) = true := divide 10 pass19_1_64b10RL pass19_1_64b10RR
  private theorem pass19_1_64b10 : allSteps graph19_1.1 kids19_1_64 (starPaths graph19_1.1 sub19_1_64b10 0xba9875432106 10) maps19_1_64b10 = true := divide 21 pass19_1_64b10L pass19_1_64b10R
  private theorem front19_1_64 : allSteps graph19_1.1 first19_1_64 (starPaths graph19_1.1 s19_1_717 0xba9875432106 1) id19_1_64 = true := by decide +kernel
  theorem branch19_1_64 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_64, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_717 m keys :=
    by apply reduce 0xba9875432106 1 id19_1_64 front19_1_64
       unfold first19_1_64
       exact List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_64b1 pass19_1_64b1 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_64b2 pass19_1_64b2 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_64b3 pass19_1_64b3 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_64b4 pass19_1_64b4 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_64b5 pass19_1_64b5 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_64b9 pass19_1_64b9 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_64b10 pass19_1_64b10 h,(by simp)⟩⟩⟩⟩⟩⟩⟩
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps19_1g2 : List Nat := [0x68957946745838a37b27826a24b23517a15b14913609a08b056034012,0x78a68957945836734b28b26a24723517b15614913a09a05b046038012,0x78a68957946735834b27b25624823a16a15b14913709a08b045036012,0x68a67958945737834b28b27a24623517b15614913a09a05b048036012,0x67958946845738a37b27826a24b23517a15b14913609a08b056034012,0x78957b46945837a36828a26724b23516a15914713b09a08b056034012,0x78957b56846937a34828a26724b23516a15914713b09a08b045036012,0x78957b46945838a36727a26824b23516a15914713b09a08b056034012,0x78968a46945737b35827a25b24823616715914b13a09a08b056034012,0x78968a46945737b35826725b24823a17a15914b13609a08b056034012,0x68967a57847938b34528a25624b23717b15914613a09a05b048036012,0x68957b47945837836a28a26724b23517a15914613b09a08b056034012,0x68957b47945838a36727826a24b23517a15914613b09a08b056034012,0x78a67948945738b35626a25824b23717b15914613a09a06805b034012,0x78a67948945736835b27b25824623a16a15914b13709a08b056034012,0x68a67948945737835b27b25824623a17a15914b13609a08b056034012,0x68a67948945737b35827825b24623a17a15914b13609a08b056034012,0x78b67948945738a35626a25824b23717a15914613b09a06805b034012,0x78b67948945736a35828a25624b23717a15914613b09a06805b034012,0x78a58947946836735b27b26a24523816915714b13a09a08b056034012,0x78a57956848936734b28b26a24723517b16914513a09a05b046038012,0x78a57948946738b35626a25824b23717b16914513a09a06805b034012,0x78968a46745937b35827a25b24823616915714b13a09a08b056034012,0x68a58956747937834b28b27a24623517b16914513a09a05b048036012,0x78967a46845937b35828a25724b23616915b14713a09a08b056034012,0x78967a46845937b35828a25b24723616915714b13a09a08b056034012,0x67a58947946837835b28a27b24523616915714b13a09a08b056034012,0x67a57956848937834b28a27b24623516915b14713a09a08b045036012,0x68a57948947b36735827825b24623a17a16914513b09a08b056034012,0x58957b47946838a36727826a24b23517a16914513b09a08b056034012,0x78b57948946738a35626a25824b23717a16914513b09a06805b034012,0x58957b47946837836a28a26724b23517a16914513b09a08b056034012,0x78b57948946736a35828a25624b23717a16914513b09a06805b034012,0x67857948947b36a35828a25b24623717a16914513b09a08b056034012,0x78a56948946736835734b27b26a25817915b13a12409a08b045023016,0x68967a47845937b35828a25724b23617915b14613a09a08b056034012,0x78a58946945737b36826725b24823a17916a14b13509a08b056034012,0x78a58947b46936835726725b24823a17916a14513b09a08b056034012,0x68957846745938a37b27a25b24823617916a14b13509a08b056034012,0x58957b47846938a36727a26824b23517916a14513b09a08b056034012,0x78b58956746938a34727a26824b23517916a14513b09a05b048036012,0x67858946945738a37b27a25b24823617916a14b13509a08b056034012,0x67858947b46938a35727a25b24823617916a14513b09a08b056034012,0x78b56948946738a35727a25824b23617916a14513b09a06805b034012,0x58957b47846937a36828a26724b23517916a14513b09a08b056034012,0x78b56948946737a35828a25724b23617916a14513b09a06805b034012,0x78956946745837a36834b28b26a25719a17b13512408a05b049023016,0x78956746945838a37b27a26824b23519a15b14713608b06a059034012,0x78957b46945838a36727a26824b23519a15614713b08b06a059034012,0x78956846945738a37b27a25b24823619a16714b13508b06a059034012,0x78956847b46938a35727a25b24823619a16714513b08b06a059034012,0x78957b46945837a36828a26724b23519a15614713b08b06a059034012,0x78a68957b47935634826a25824b23719a16714513b08b05904603a012,0x78a68947945637b35826725b24823a19a15714b13608b06a059034012,0x68957847945638a37b27a25b24823619a16714b13508b06a059034012,0x67957848945638a37b27a26824b23519a15b14713608b06a059034012,0x78a67948945736835b27b25824623a19a15614b13708b06a059034012,0x78a67948945637b35826825724b23a19a15b14713608b06a059034012,0x78a67948945637b35826825b24723a19a15714b13608b06a059034012,0x78b58947946837a35626a25724b23819a16714513b08a06905b034012,0x58956747946838b37a27826a24b23519a17b14513608a06905b034012,0x57956848946738b37a27826a24b23519a17b14513608a06905b034012,0x78b58947946836a35727a25624b23819a16714513b08a06905b034012,0x78b68a56947935734827a25824b23619a16714513b08905b04603a012,0x78a56947946838b35726725824b23a19a17b14513608906a05b034012,0x78b57946945838a36727a26824b23519a15614713b08906a05b034012,0x78b56947946838a35727a25824b23619a16714513b08906a05b034012,0x78b56947945838a36727a26824b23519a15714613b08906a05b034012,0x57956847846938b37a28a26724b23519a17b14513608906a05b034012,0x78b57946945837a36828a26724b23519a15614713b08906a05b034012,0x78b56947946837a35828a25724b23619a16714513b08906a05b034012,0x57856947946838b37a28a26724b23519a17b14513608906a05b034012,0x78b56947945837a36828a26724b23519a15714613b08906a05b034012,0x78969a56745838b34727a26824b23517b15914613a08a05b049036012,0x78969a46745836835734b28b27a25617b15913a12408a05b049023016,0x78969a46845736735834b28b27a25617b15913a12408a05b049023016,0x78b69a58946737a35634826825724b17914513b12a08a05b049023016,0x78969a47b45836835728a26725b23417a15614913b08b05904603a012,0x78969a57b45836834728a26724b23517a15614913b08b05904603a012,0x78a69a56848945737b34626725b23817914b13512a08b05903a024016,0x78b69a57945836834728a26724b23517a15614913b08905b04603a012,0x78b69a57946745836834b28a25623717a14913512b08905b03a024016,0x79a58946845738b36727826a24b23517b15614913a08a06905b034012,0x79a67857b48935834628a25624b23716a15914713b08b06904503a012,0x79a56848945738b36727826a24b23517b15914613a08a06905b034012,0x79a67848945738b35626a25824b23717b15914613a08a06905b034012,0x79a57848945637b36828a26724b23516915b14713a08b06a059034012,0x79a67848945637b35828a25724b23616915b14713a08b06a059034012,0x79a56848946737835b28a27b24523616915714b13a08b06a059034012,0x79a67848945637b35828a25b24723616915714b13a08b06a059034012,0x89a78b67945735634826a25824b23717a15914613b06805b04903a012,0x89a78b67945835634726a25724b23817a15914613b06805b04903a012,0x89a78b57946735634826a25824b23717a16914513b06805b04903a012,0x89a78b56946735734827a25824b23617916a14513b06805b04903a012,0x89a67947b45836835727825b24623a17a15614913b08b06a059034012,0x89a67857b47935634826a25824b23717a16914513b08b05904603a012,0x89a67847945637b35827a25b24823616915714b13a08b06a059034012,0x89a67847945837b35627a25b24623816915714b13a08b06a059034012,0x89a56747945837b36827825b24623a17a16914b13508b06a059034012,0x89a67846945737b35827a25b24823617915614b13a08b06a059034012,0x89a67857b47935634826a25824b23717a15914613b08b06904503a012]
theorem sub19_1g2 : reps19_1g2 ⊆ reps19_1g2 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_91 : Remainder graph19_1.1 s19_1_91 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x11,x12,x13,x16,x21,x31,x34,x40,x41,x46,x57,x60] [941232288030604661272566038396963,946151871981974516236943951659094] sub19_1g2 (by decide +kernel)
  theorem end19_1_92 : Remainder graph19_1.1 s19_1_92 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x12,x13,x16,x21,x22,x33,x34,x38,x41,x46,x57,x60] [946151867448502692682068440383586,941250852597791293778077165928451] sub19_1g2 (by decide +kernel)
  theorem end19_1_93 : Remainder graph19_1.1 s19_1_93 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x11,x12,x13,x22,x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_94 : Remainder graph19_1.1 s19_1_94 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x11,x12,x13,x21,x22,x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_95 : Remainder graph19_1.1 s19_1_95 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x11,x12,x13,x21,x23,x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_96 : Remainder graph19_1.1 s19_1_96 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x11,x12,x13,x21,x23,x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_97 : Remainder graph19_1.1 s19_1_97 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x12,x13,x21,x23,x33,x34,x38,x41,x46,x57,x60] [946151867448502692682068440383585,941398171995389287472824303485011] sub19_1g2 (by decide +kernel)
  theorem end19_1_98 : Remainder graph19_1.1 s19_1_98 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x12,x13,x16,x22,x23,x26,x31,x33,x47,x57] [946151867466211566992829672849496] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_99 : Remainder graph19_1.1 s19_1_99 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x12,x13,x16,x26,x31,x34] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_100 : Remainder graph19_1.1 s19_1_100 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x12,x13,x16,x22,x23,x26,x31,x33,x34,x41,x46,x47,x57,x60] [946151871981974516236943951659095,946151867448502692682068440383577,946151867448502692682068440383584] sub19_1g2 (by decide +kernel)
  theorem end19_1_101 : Remainder graph19_1.1 s19_1_101 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x12,x13,x23] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_102 : Remainder graph19_1.1 s19_1_102 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x3,x11,x12,x13,x26,x31,x40,x47,x57] [941250857131263117332936633991181] sub19_1g2 (by decide +kernel)
  theorem end19_1_103 : Remainder graph19_1.1 s19_1_103 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x3,x11,x12,x13] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_104 : Remainder graph19_1.1 s19_1_104 19 reps19_1g2 :=
    close reps19_1g2 [x13] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_105 : Remainder graph19_1.1 s19_1_105 19 reps19_1g2 :=
    close reps19_1g2 [x11,x12] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_106 : Remainder graph19_1.1 s19_1_106 19 reps19_1g2 :=
    close reps19_1g2 [x13] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_107 : Remainder graph19_1.1 s19_1_107 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x12,x13] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_108 : Remainder graph19_1.1 s19_1_108 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x12,x13,x18,x26,x31,x33,x34,x38,x56] [946151867448502692682068440383537] sub19_1g2 (by decide +kernel)
  theorem end19_1_109 : Remainder graph19_1.1 s19_1_109 19 reps19_1g2 :=
    close reps19_1g2 [x13] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_110 : Remainder graph19_1.1 s19_1_110 19 reps19_1g2 :=
    close reps19_1g2 [x13,x18,x26,x31,x33,x34,x40,x48] [946151867448502692682068440383542] sub19_1g2 (by decide +kernel)
  theorem end19_1_111 : Remainder graph19_1.1 s19_1_111 19 reps19_1g2 :=
    close reps19_1g2 [x11,x13,x23,x31,x34,x40,x57] [941232288048313535583343314075702] sub19_1g2 (by decide +kernel)
  theorem end19_1_112 : Remainder graph19_1.1 s19_1_112 19 reps19_1g2 :=
    close reps19_1g2 [x13] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_113 : Remainder graph19_1.1 s19_1_113 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x3,x11,x12,x16,x21,x23] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_114 : Remainder graph19_1.1 s19_1_114 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x12,x16,x22] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_115 : Remainder graph19_1.1 s19_1_115 19 reps19_1g2 :=
    close reps19_1g2 [x16,x0,x1,x2,x3,x4,x11,x12,x18,x21,x22,x26,x31,x33,x38,x47,x56] [946151867466211566992829672849464] sub19_1g2 (by decide +kernel)
  theorem end19_1_116 : Remainder graph19_1.1 s19_1_116 19 reps19_1g2 :=
    close reps19_1g2 [x16,x11,x26,x34] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_117 : Remainder graph19_1.1 s19_1_117 19 reps19_1g2 :=
    close reps19_1g2 [x11,x12] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_118 : Remainder graph19_1.1 s19_1_118 19 reps19_1g2 :=
    close reps19_1g2 [x11,x18,x21,x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_119 : Remainder graph19_1.1 s19_1_119 19 reps19_1g2 :=
    close reps19_1g2 [x12,x18,x21,x22] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_120 : Remainder graph19_1.1 s19_1_120 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x12,x16,x18,x22,x23,x26,x31,x33,x34,x38,x41,x57,x60] [946151867448502692682068440383587,946124637301073343824196846501951] sub19_1g2 (by decide +kernel)
  theorem end19_1_121 : Remainder graph19_1.1 s19_1_121 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x12,x16,x18,x22,x23,x26,x34] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_122 : Remainder graph19_1.1 s19_1_122 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x12,x16,x18,x22,x23,x26,x31,x33,x34,x38,x40,x57] [941232288048313535583343314075701] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_123 : Remainder graph19_1.1 s19_1_123 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x13,x16,x21,x22,x23,x31,x33,x40,x60] [941232288030604661272566038396928] sub19_1g2 (by decide +kernel)
  theorem end19_1_124 : Remainder graph19_1.1 s19_1_124 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x13,x16,x23] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_125 : Remainder graph19_1.1 s19_1_125 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x13,x16,x18,x21,x22] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_126 : Remainder graph19_1.1 s19_1_126 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x13,x16,x21,x22,x26,x31,x33,x34,x38,x46,x47,x57,x60] [941398171995389287472824303485028,941389506415146571582242675867665,941389506415146571582242675867738,941389506415146571582242675867739] sub19_1g2 (by decide +kernel)
  theorem end19_1_127 : Remainder graph19_1.1 s19_1_127 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x13,x16,x18,x21,x22,x26,x31,x33,x34,x38,x46,x60] [941232283497132837717706570334210] sub19_1g2 (by decide +kernel)
  theorem end19_1_128 : Remainder graph19_1.1 s19_1_128 19 reps19_1g2 :=
    close reps19_1g2 [x13] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_129 : Remainder graph19_1.1 s19_1_129 19 reps19_1g2 :=
    close reps19_1g2 [x42] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_130 : Remainder graph19_1.1 s19_1_130 19 reps19_1g2 :=
    close reps19_1g2 [x42] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_131 : Remainder graph19_1.1 s19_1_131 19 reps19_1g2 :=
    close reps19_1g2 [x13] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_132 : Remainder graph19_1.1 s19_1_132 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x13,x18,x21,x23,x31,x33,x34,x41,x57] [941389506415146571582242675867666] sub19_1g2 (by decide +kernel)
  theorem end19_1_133 : Remainder graph19_1.1 s19_1_133 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x13,x16,x18,x21,x23] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_134 : Remainder graph19_1.1 s19_1_134 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x11,x13,x16,x18,x21,x23,x31,x33,x38] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_135 : Remainder graph19_1.1 s19_1_135 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x3,x12,x13,x16,x18,x21,x22,x23,x26,x31,x33,x38,x56] [946151871981974516236943951659055] sub19_1g2 (by decide +kernel)
  theorem end19_1_136 : Remainder graph19_1.1 s19_1_136 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x3,x12,x13] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_137 : Remainder graph19_1.1 s19_1_137 19 reps19_1g2 :=
    close reps19_1g2 [x22,x0,x1,x2,x3,x4,x12,x13,x16,x18,x21,x23,x26,x31,x33,x40,x41,x46,x47,x56,x60] [946151871981974516236943951659063,946151871981974516236943951659065,941232288048313535583343314075686,946151867448502692682068440383546] sub19_1g2 (by decide +kernel)
  theorem end19_1_138 : Remainder graph19_1.1 s19_1_138 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x3,x12,x13,x16,x18,x21,x22,x23,x26,x31,x34] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_139 : Remainder graph19_1.1 s19_1_139 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x3,x12,x13,x18,x21,x22,x23] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_140 : Remainder graph19_1.1 s19_1_140 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x12,x13,x16,x18,x21,x22,x23,x26,x33,x34] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_141 : Remainder graph19_1.1 s19_1_141 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x4,x12,x13,x16,x18,x21,x22,x23,x26,x33,x34,x38,x60] [945985983483718066481810175295516] sub19_1g2 (by decide +kernel)
  theorem end19_1_142 : Remainder graph19_1.1 s19_1_142 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x16,x22] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_143 : Remainder graph19_1.1 s19_1_143 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x2,x3,x11,x12,x13,x16,x21,x22] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_144 : Remainder graph19_1.1 s19_1_144 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x2,x3,x11,x12,x13,x16,x21,x22,x33,x38,x46,x60] [941232283514841712028483846012943] sub19_1g2 (by decide +kernel)
  theorem end19_1_145 : Remainder graph19_1.1 s19_1_145 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x2,x3,x11,x12,x16,x21,x22,x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_146 : Remainder graph19_1.1 s19_1_146 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x12,x13,x16,x21,x23,x26,x31,x33,x38,x40,x47,x57,x60] [941232288048313535583343314075664,941250857131263117332936633991178] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_147 : Remainder graph19_1.1 s19_1_147 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x12,x16,x23,x26,x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_148 : Remainder graph19_1.1 s19_1_148 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x12,x13,x16,x21,x23,x26,x33] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_149 : Remainder graph19_1.1 s19_1_149 19 reps19_1g2 :=
    close reps19_1g2 [x9,x0,x1,x2,x3,x11,x12,x13,x16,x22,x23,x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_150 : Remainder graph19_1.1 s19_1_150 19 reps19_1g2 :=
    close reps19_1g2 [x9,x0,x1,x2,x3,x11,x12,x13,x16,x22,x23] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_151 : Remainder graph19_1.1 s19_1_151 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_152 : Remainder graph19_1.1 s19_1_152 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x13,x18,x22,x23,x31,x33,x40,x46,x47,x56,x60] [941398172013098161783601579163698,941232288048313535583343314075656] sub19_1g2 (by decide +kernel)
  theorem end19_1_153 : Remainder graph19_1.1 s19_1_153 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x2,x3,x11,x12,x18,x22] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_154 : Remainder graph19_1.1 s19_1_154 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x13,x18,x22,x23] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_155 : Remainder graph19_1.1 s19_1_155 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x2,x3,x11,x12,x13,x18,x21,x22,x26,x31,x33,x38,x40,x47,x56,x57] [945985988017189890036685686571060,946133302881316060176573356064789] sub19_1g2 (by decide +kernel)
  theorem end19_1_156 : Remainder graph19_1.1 s19_1_156 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x18,x23] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_157 : Remainder graph19_1.1 s19_1_157 19 reps19_1g2 :=
    close reps19_1g2 [x11] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_158 : Remainder graph19_1.1 s19_1_158 19 reps19_1g2 :=
    close reps19_1g2 [x12,x19,x28] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_159 : Remainder graph19_1.1 s19_1_159 19 reps19_1g2 :=
    close reps19_1g2 [x11] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_160 : Remainder graph19_1.1 s19_1_160 19 reps19_1g2 :=
    close reps19_1g2 [x12] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_161 : Remainder graph19_1.1 s19_1_161 19 reps19_1g2 :=
    close reps19_1g2 [x11] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_162 : Remainder graph19_1.1 s19_1_162 19 reps19_1g2 :=
    close reps19_1g2 [x11] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_163 : Remainder graph19_1.1 s19_1_163 19 reps19_1g2 :=
    close reps19_1g2 [x12] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_164 : Remainder graph19_1.1 s19_1_164 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x12,x16,x18,x21,x22,x23,x33,x38,x40,x47,x56,x60] [941232288048313535583343314075657,946133302899024934487334588530708] sub19_1g2 (by decide +kernel)
  theorem end19_1_165 : Remainder graph19_1.1 s19_1_165 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x12,x16,x23] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_166 : Remainder graph19_1.1 s19_1_166 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x12,x18,x21,x22] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_167 : Remainder graph19_1.1 s19_1_167 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x16,x23] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_168 : Remainder graph19_1.1 s19_1_168 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x12,x18,x21] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_169 : Remainder graph19_1.1 s19_1_169 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x16,x26,x33] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_170 : Remainder graph19_1.1 s19_1_170 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x12,x16,x18,x21,x26,x33] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_171 : Remainder graph19_1.1 s19_1_171 19 reps19_1g2 :=
    close reps19_1g2 [x11,x16,x28] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_172 : Remainder graph19_1.1 s19_1_172 19 reps19_1g2 :=
    close reps19_1g2 [x11] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_173 : Remainder graph19_1.1 s19_1_173 19 reps19_1g2 :=
    close reps19_1g2 [x11] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_174 : Remainder graph19_1.1 s19_1_174 19 reps19_1g2 :=
    close reps19_1g2 [x12] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_175 : Remainder graph19_1.1 s19_1_175 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x12,x18,x22,x23] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_176 : Remainder graph19_1.1 s19_1_176 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x12,x18,x22,x23] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_177 : Remainder graph19_1.1 s19_1_177 19 reps19_1g2 :=
    close reps19_1g2 [x9,x0,x1,x2,x3,x11,x13,x16,x18,x21,x22,x23,x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_178 : Remainder graph19_1.1 s19_1_178 19 reps19_1g2 :=
    close reps19_1g2 [x9,x0,x1,x2,x3,x11,x13,x16,x21,x22,x23,x33,x46,x60] [945985988017189890036685686571019] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_179 : Remainder graph19_1.1 s19_1_179 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_180 : Remainder graph19_1.1 s19_1_180 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x16,x21] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_181 : Remainder graph19_1.1 s19_1_181 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x2,x3,x11,x13,x16,x18,x21,x22,x26,x31,x33,x34] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_182 : Remainder graph19_1.1 s19_1_182 19 reps19_1g2 :=
    close reps19_1g2 [x11] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_183 : Remainder graph19_1.1 s19_1_183 19 reps19_1g2 :=
    close reps19_1g2 [x28] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_184 : Remainder graph19_1.1 s19_1_184 19 reps19_1g2 :=
    close reps19_1g2 [x11] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_185 : Remainder graph19_1.1 s19_1_185 19 reps19_1g2 :=
    close reps19_1g2 [x28] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_186 : Remainder graph19_1.1 s19_1_186 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x13,x16,x18,x21,x23,x26,x31,x33,x38,x40,x41,x46,x60] [941398172013098161783601579163742,946133302899024934487334588530711] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_187 : Remainder graph19_1.1 s19_1_187 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x11,x13,x16,x18,x21,x23,x26,x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_188 : Remainder graph19_1.1 s19_1_188 19 reps19_1g2 :=
    close reps19_1g2 [x9,x0,x1,x2,x3,x12,x13,x16,x18,x21,x22,x23,x40,x47,x56] [941398171995389287472824303484976] sub19_1g2 (by decide +kernel)
  theorem end19_1_189 : Remainder graph19_1.1 s19_1_189 19 reps19_1g2 :=
    close reps19_1g2 [x9,x0,x1,x2,x3,x12,x13,x16,x18,x21,x22,x23,x33,x41,x46,x56,x60] [945985988017189890036685686571020,941398171995389287472824303484979] sub19_1g2 (by decide +kernel)
  theorem end19_1_190 : Remainder graph19_1.1 s19_1_190 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x12,x13,x18,x21,x22,x23] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_191 : Remainder graph19_1.1 s19_1_191 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x4,x12,x13,x16,x18,x21,x23,x40,x46,x60] [941232288048313535583343314075670] sub19_1g2 (by decide +kernel)
  theorem end19_1_192 : Remainder graph19_1.1 s19_1_192 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x2,x3,x12,x13,x16,x18,x21,x22] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_193 : Remainder graph19_1.1 s19_1_193 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x8,x11,x13,x23] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_194 : Remainder graph19_1.1 s19_1_194 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x8,x11,x12,x13] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_195 : Remainder graph19_1.1 s19_1_195 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x8,x11] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_196 : Remainder graph19_1.1 s19_1_196 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x8,x11,x12,x13,x16] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_197 : Remainder graph19_1.1 s19_1_197 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x11,x12,x13,x23,x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_198 : Remainder graph19_1.1 s19_1_198 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x11,x12] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_199 : Remainder graph19_1.1 s19_1_199 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x8,x11,x12,x13,x16,x21,x22,x23,x31,x33,x38,x41,x46,x56,x60] [946133302881316060176573356064850,941398171995389287472824303484934] sub19_1g2 (by decide +kernel)
  theorem end19_1_200 : Remainder graph19_1.1 s19_1_200 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x8,x11,x12,x23,x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_201 : Remainder graph19_1.1 s19_1_201 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x8,x11,x12,x13,x23,x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_202 : Remainder graph19_1.1 s19_1_202 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x8,x11,x12,x13,x16,x23,x31,x34,x38,x56] [946151871981974516236943951659032] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_203 : Remainder graph19_1.1 s19_1_203 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x8,x11,x13] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_204 : Remainder graph19_1.1 s19_1_204 19 reps19_1g2 :=
    close reps19_1g2 [x12] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_205 : Remainder graph19_1.1 s19_1_205 19 reps19_1g2 :=
    close reps19_1g2 [x13] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_206 : Remainder graph19_1.1 s19_1_206 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x8,x11,x12] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_207 : Remainder graph19_1.1 s19_1_207 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x8,x11,x12,x18] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_208 : Remainder graph19_1.1 s19_1_208 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x8,x11,x12,x16,x18,x21,x22,x23,x31,x38,x40,x47,x56,x60] [941232288048313535583343314075684,946133302899024934487334588530689] sub19_1g2 (by decide +kernel)
  theorem end19_1_209 : Remainder graph19_1.1 s19_1_209 19 reps19_1g2 :=
    close reps19_1g2 [x11] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_210 : Remainder graph19_1.1 s19_1_210 19 reps19_1g2 :=
    close reps19_1g2 [x12,x19,x28] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_211 : Remainder graph19_1.1 s19_1_211 19 reps19_1g2 :=
    close reps19_1g2 [x11] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_212 : Remainder graph19_1.1 s19_1_212 19 reps19_1g2 :=
    close reps19_1g2 [x12] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_213 : Remainder graph19_1.1 s19_1_213 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x8,x11,x12,x18,x23,x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_214 : Remainder graph19_1.1 s19_1_214 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x8,x11] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_215 : Remainder graph19_1.1 s19_1_215 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x8,x11,x13,x16,x18,x21,x22,x31,x47,x56] [941389506415146571582242675867715] sub19_1g2 (by decide +kernel)
  theorem end19_1_216 : Remainder graph19_1.1 s19_1_216 19 reps19_1g2 :=
    close reps19_1g2 [x28] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_217 : Remainder graph19_1.1 s19_1_217 19 reps19_1g2 :=
    close reps19_1g2 [x13] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_218 : Remainder graph19_1.1 s19_1_218 19 reps19_1g2 :=
    close reps19_1g2 [x13] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_219 : Remainder graph19_1.1 s19_1_219 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x8,x11,x13,x18] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_220 : Remainder graph19_1.1 s19_1_220 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x8,x12,x13,x18] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_221 : Remainder graph19_1.1 s19_1_221 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x1,x3,x8,x12,x13,x16,x18,x21,x22,x23,x26,x31,x33,x38,x47,x56] [946151871981974516236943951659012,941389506415146571582242675867713] sub19_1g2 (by decide +kernel)
  theorem end19_1_222 : Remainder graph19_1.1 s19_1_222 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x1,x2,x8,x12,x13,x16,x18,x22,x23,x26,x31,x40,x47] [941250857131263117332936633991252] sub19_1g2 (by decide +kernel)
  theorem end19_1_223 : Remainder graph19_1.1 s19_1_223 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x3,x12,x13] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_224 : Remainder graph19_1.1 s19_1_224 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x3,x12,x13,x18] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_225 : Remainder graph19_1.1 s19_1_225 19 reps19_1g2 :=
    close reps19_1g2 [x21,x13,x22,x36,x48,x38,x46,x63] [941232283514841712028483846012942] sub19_1g2 (by decide +kernel)
  theorem end19_1_226 : Remainder graph19_1.1 s19_1_226 19 reps19_1g2 :=
    close reps19_1g2 [x21] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_227 : Remainder graph19_1.1 s19_1_227 19 reps19_1g2 :=
    close reps19_1g2 [x21] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_228 : Remainder graph19_1.1 s19_1_228 19 reps19_1g2 :=
    close reps19_1g2 [x12,x18,x21,x22,x48,x38,x58] [946151867466211566992829672849422] sub19_1g2 (by decide +kernel)
  theorem end19_1_229 : Remainder graph19_1.1 s19_1_229 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x2,x8,x11,x12,x13,x16,x22,x23,x26,x31,x33,x34,x38,x41,x57] [946151867448502692682068440383529,946124637301073343824196846501958,946124637301073343824196846501954] sub19_1g2 (by decide +kernel)
  theorem end19_1_230 : Remainder graph19_1.1 s19_1_230 19 reps19_1g2 :=
    close reps19_1g2 [x11,x0,x1,x2,x4,x8,x12,x13,x16,x22,x23,x26,x31,x34] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_231 : Remainder graph19_1.1 s19_1_231 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x11,x12,x13,x16,x21,x23,x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_232 : Remainder graph19_1.1 s19_1_232 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x11,x12,x13,x16,x21,x22,x31,x41,x46,x56] [946151867466211566992829672849427] sub19_1g2 (by decide +kernel)
  theorem end19_1_233 : Remainder graph19_1.1 s19_1_233 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x2,x8,x11,x12,x13,x16,x21,x23,x33,x34,x38,x41,x57] [946124637301073343824196846501950] sub19_1g2 (by decide +kernel)
  theorem end19_1_234 : Remainder graph19_1.1 s19_1_234 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x2,x8,x11,x12,x13,x16,x21,x26,x31,x38,x40,x41,x57,x60] [946133302881316060176573356064853,946124637301073343824196846501947] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_235 : Remainder graph19_1.1 s19_1_235 19 reps19_1g2 :=
    close reps19_1g2 [x36] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_236 : Remainder graph19_1.1 s19_1_236 19 reps19_1g2 :=
    close reps19_1g2 [x19] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_237 : Remainder graph19_1.1 s19_1_237 19 reps19_1g2 :=
    close reps19_1g2 [x19] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_238 : Remainder graph19_1.1 s19_1_238 19 reps19_1g2 :=
    close reps19_1g2 [x19,x13,x21] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_239 : Remainder graph19_1.1 s19_1_239 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x11,x12,x13,x16,x22,x23,x26,x31,x33,x34,x38,x41,x46,x56] [946151867466211566992829672849434,946151867448502692682068440383513] sub19_1g2 (by decide +kernel)
  theorem end19_1_240 : Remainder graph19_1.1 s19_1_240 19 reps19_1g2 :=
    close reps19_1g2 [x19] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_241 : Remainder graph19_1.1 s19_1_241 19 reps19_1g2 :=
    close reps19_1g2 [x19] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_242 : Remainder graph19_1.1 s19_1_242 19 reps19_1g2 :=
    close reps19_1g2 [x21] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_243 : Remainder graph19_1.1 s19_1_243 19 reps19_1g2 :=
    close reps19_1g2 [x12] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_244 : Remainder graph19_1.1 s19_1_244 19 reps19_1g2 :=
    close reps19_1g2 [x19,x11,x21] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_245 : Remainder graph19_1.1 s19_1_245 19 reps19_1g2 :=
    close reps19_1g2 [x19] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_246 : Remainder graph19_1.1 s19_1_246 19 reps19_1g2 :=
    close reps19_1g2 [x12] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_247 : Remainder graph19_1.1 s19_1_247 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x11,x12,x18,x23] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_248 : Remainder graph19_1.1 s19_1_248 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x2,x8,x11,x13,x16,x18,x21,x22,x31,x33,x38,x40,x60] [941232283497132837717706570334242] sub19_1g2 (by decide +kernel)
  theorem end19_1_249 : Remainder graph19_1.1 s19_1_249 19 reps19_1g2 :=
    close reps19_1g2 [x11,x0,x1,x2,x4,x8,x13,x16,x18,x21,x22,x31,x33,x38,x40,x41,x56,x60] [941389506415146571582242675867720,945985988017189890036685686571039,941250857131263117332936633991239,941250857131263117332936633991232] sub19_1g2 (by decide +kernel)
  theorem end19_1_250 : Remainder graph19_1.1 s19_1_250 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x2,x8,x11,x13,x16,x18,x21,x22,x26,x31,x33,x34,x38,x41] [941250852597791293778077165928523] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_251 : Remainder graph19_1.1 s19_1_251 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x2,x8,x12,x13,x16,x18,x21,x22] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_252 : Remainder graph19_1.1 s19_1_252 19 reps19_1g2 :=
    close reps19_1g2 [x12,x0,x1,x2,x4,x8,x13,x16,x18,x21,x22,x23,x26,x31,x33,x38,x40,x41,x56,x60] [941389506415146571582242675867717,945985988017189890036685686571037,941250857131263117332936633991236] sub19_1g2 (by decide +kernel)
  theorem end19_1_253 : Remainder graph19_1.1 s19_1_253 19 reps19_1g2 :=
    close reps19_1g2 [x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_254 : Remainder graph19_1.1 s19_1_254 19 reps19_1g2 :=
    close reps19_1g2 [x21] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_255 : Remainder graph19_1.1 s19_1_255 19 reps19_1g2 :=
    close reps19_1g2 [x21] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_256 : Remainder graph19_1.1 s19_1_256 19 reps19_1g2 :=
    close reps19_1g2 [x19,x18,x21,x22,x36] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_257 : Remainder graph19_1.1 s19_1_257 19 reps19_1g2 :=
    close reps19_1g2 [x8,x0,x1,x2,x4,x12,x13,x16,x18,x21,x22,x31,x34,x38,x41,x46,x56] [941389506415146571582242675867728,946133302881316060176573356064841] sub19_1g2 (by decide +kernel)
  theorem end19_1_258 : Remainder graph19_1.1 s19_1_258 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x2,x8,x12,x13,x16,x18,x21,x22,x23,x26,x33,x34] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_259 : Remainder graph19_1.1 s19_1_259 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x3,x8,x11,x12,x13,x16,x21,x22,x31,x33,x34,x38,x46,x47,x57,x60] [941389506415146571582242675867678,941389506415146571582242675867740,941398171995389287472824303485023] sub19_1g2 (by decide +kernel)
  theorem end19_1_260 : Remainder graph19_1.1 s19_1_260 19 reps19_1g2 :=
    close reps19_1g2 [x42] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_261 : Remainder graph19_1.1 s19_1_261 19 reps19_1g2 :=
    close reps19_1g2 [x18] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_262 : Remainder graph19_1.1 s19_1_262 19 reps19_1g2 :=
    close reps19_1g2 [x22] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_263 : Remainder graph19_1.1 s19_1_263 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x3,x8,x11,x12,x13,x16,x21,x23,x26,x31,x33,x34,x38,x41,x57] [941398172013098161783601579163681,941389506415146571582242675867680] sub19_1g2 (by decide +kernel)
  theorem end19_1_264 : Remainder graph19_1.1 s19_1_264 19 reps19_1g2 :=
    close reps19_1g2 [x9,x0,x1,x3,x4,x11,x12,x13,x16,x21,x23,x26,x34] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_265 : Remainder graph19_1.1 s19_1_265 19 reps19_1g2 :=
    close reps19_1g2 [x9,x0,x1,x3,x4,x11,x12,x13,x16,x21,x22,x23,x31] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_266 : Remainder graph19_1.1 s19_1_266 19 reps19_1g2 :=
    close reps19_1g2 [x9,x0,x1,x3,x4,x11,x12,x13,x16,x21,x22,x31,x34,x38,x56] [941398172013098161783601579163685] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_267 : Remainder graph19_1.1 s19_1_267 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x3,x8,x11,x12,x13,x16,x21,x22,x23,x31,x33,x34,x40,x41,x46,x47,x57,x60] [941398172013098161783601579163690,941389506415146571582242675867691,941389506415146571582242675867741,941389506415146571582242675867693] sub19_1g2 (by decide +kernel)
  theorem end19_1_268 : Remainder graph19_1.1 s19_1_268 19 reps19_1g2 :=
    close reps19_1g2 [x11,x13,x28,x38] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_269 : Remainder graph19_1.1 s19_1_269 19 reps19_1g2 :=
    close reps19_1g2 [x22] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_270 : Remainder graph19_1.1 s19_1_270 19 reps19_1g2 :=
    close reps19_1g2 [x22] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_271 : Remainder graph19_1.1 s19_1_271 19 reps19_1g2 :=
    close reps19_1g2 [x13,x0,x1,x3,x4,x8,x11,x12,x16,x21,x23,x26,x31,x33,x34,x41,x46] [946151871999683390547705184124955] sub19_1g2 (by decide +kernel)
  theorem end19_1_272 : Remainder graph19_1.1 s19_1_272 19 reps19_1g2 :=
    close reps19_1g2 [x9,x0,x1,x3,x4,x11,x12,x13,x18] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_273 : Remainder graph19_1.1 s19_1_273 19 reps19_1g2 :=
    close reps19_1g2 [x18] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_274 : Remainder graph19_1.1 s19_1_274 19 reps19_1g2 :=
    close reps19_1g2 [x18] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_275 : Remainder graph19_1.1 s19_1_275 19 reps19_1g2 :=
    close reps19_1g2 [x22] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_276 : Remainder graph19_1.1 s19_1_276 19 reps19_1g2 :=
    close reps19_1g2 [x11,x13,x28,x38,x31,x57,x36] [946124637301073343824196846501964] sub19_1g2 (by decide +kernel)
  theorem end19_1_277 : Remainder graph19_1.1 s19_1_277 19 reps19_1g2 :=
    close reps19_1g2 [x13,x19,x21,x42,x48,x31,x58] [946124637318782218134958078967889] sub19_1g2 (by decide +kernel)
  theorem end19_1_278 : Remainder graph19_1.1 s19_1_278 19 reps19_1g2 :=
    close reps19_1g2 [x18] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_279 : Remainder graph19_1.1 s19_1_279 19 reps19_1g2 :=
    close reps19_1g2 [x9,x0,x1,x3,x4,x11,x13,x18] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_280 : Remainder graph19_1.1 s19_1_280 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x3,x8,x11,x12,x16,x18,x21,x22,x31,x33,x34,x38,x60] [941250852597791293778077165928494] sub19_1g2 (by decide +kernel)
  theorem end19_1_281 : Remainder graph19_1.1 s19_1_281 19 reps19_1g2 :=
    close reps19_1g2 [x9,x0,x1,x3,x4,x11,x12,x16,x18] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_282 : Remainder graph19_1.1 s19_1_282 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x3,x8,x11,x16,x22,x26,x31,x33,x34,x38,x40,x41,x47] [941232288048313535583343314075727,941250852597791293778077165928522] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_283 : Remainder graph19_1.1 s19_1_283 19 reps19_1g2 :=
    close reps19_1g2 [x12,x0,x1,x3,x4,x8,x13,x16,x18,x21,x22,x31,x33,x34,x38,x40,x46,x56,x60] [946124637301073343824196846501928,945985988017189890036685686571047,941250857131263117332936633991229,945985988017189890036685686571015] sub19_1g2 (by decide +kernel)
  theorem end19_1_284 : Remainder graph19_1.1 s19_1_284 19 reps19_1g2 :=
    close reps19_1g2 [x22] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_285 : Remainder graph19_1.1 s19_1_285 19 reps19_1g2 :=
    close reps19_1g2 [x38] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_286 : Remainder graph19_1.1 s19_1_286 19 reps19_1g2 :=
    close reps19_1g2 [x22] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_287 : Remainder graph19_1.1 s19_1_287 19 reps19_1g2 :=
    close reps19_1g2 [x18,x19,x22,x21,x42] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_288 : Remainder graph19_1.1 s19_1_288 19 reps19_1g2 :=
    close reps19_1g2 [x9,x0,x1,x3,x4,x12,x13,x16,x18,x21,x22,x23,x26,x31,x33,x34,x38,x41,x56] [941398171995389287472824303485006] sub19_1g2 (by decide +kernel)
  theorem end19_1_289 : Remainder graph19_1.1 s19_1_289 19 reps19_1g2 :=
    close reps19_1g2 [x4,x0,x1,x3,x8,x12,x13,x16,x18,x21,x22,x23,x26,x31,x33,x34] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_290 : Remainder graph19_1.1 s19_1_290 19 reps19_1g2 :=
    close reps19_1g2 [x3,x0,x2,x4,x8,x11,x12,x13,x16,x21,x22,x23,x26,x31,x34] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_291 : Remainder graph19_1.1 s19_1_291 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x3,x4,x8,x11,x12,x13,x16,x21,x22,x23,x26,x33] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_292 : Remainder graph19_1.1 s19_1_292 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x3,x4,x8,x11,x12,x13,x16,x21,x22,x23,x26,x33,x41,x46,x56] [946133302881316060176573356064828,941398171995389287472824303484972,941398171995389287472824303484933] sub19_1g2 (by decide +kernel)
  theorem end19_1_293 : Remainder graph19_1.1 s19_1_293 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x3,x4,x8,x11,x12,x13,x16,x21,x22,x23] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_294 : Remainder graph19_1.1 s19_1_294 19 reps19_1g2 :=
    close reps19_1g2 [x18] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_295 : Remainder graph19_1.1 s19_1_295 19 reps19_1g2 :=
    close reps19_1g2 [x18] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_296 : Remainder graph19_1.1 s19_1_296 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x3,x4,x8,x11,x16,x21,x22,x23,x26,x33] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_297 : Remainder graph19_1.1 s19_1_297 19 reps19_1g2 :=
    close reps19_1g2 [x12,x18,x36,x38,x22,x40,x48] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_298 : Remainder graph19_1.1 s19_1_298 19 reps19_1g2 :=
    close reps19_1g2 [x12,x19,x31] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_299 : Remainder graph19_1.1 s19_1_299 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x3,x4,x8,x11,x12,x16,x21,x22,x23] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_300 : Remainder graph19_1.1 s19_1_300 19 reps19_1g2 :=
    close reps19_1g2 [x13,x18,x36,x21,x33,x38] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_301 : Remainder graph19_1.1 s19_1_301 19 reps19_1g2 :=
    close reps19_1g2 [x13,x19,x31,x21,x33,x42,x48,x28] [945985983483718066481810175295565] sub19_1g2 (by decide +kernel)
  theorem end19_1_302 : Remainder graph19_1.1 s19_1_302 19 reps19_1g2 :=
    close reps19_1g2 [x18,x19,x31,x21,x33,x38,x42,x58] [941398172013098161783601579163725] sub19_1g2 (by decide +kernel)
  theorem end19_1_303 : Remainder graph19_1.1 s19_1_303 19 reps19_1g2 :=
    close reps19_1g2 [x2,x0,x3,x4,x8,x11,x16,x21,x22,x23,x33] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_304 : Remainder graph19_1.1 s19_1_304 19 reps19_1g2 :=
    close reps19_1g2 [x2,x1,x3,x4,x8,x11,x12,x13,x16,x18,x23,x33] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_305 : Remainder graph19_1.1 s19_1_305 19 reps19_1g2 :=
    close reps19_1g2 [x33,x21,x28,x38,x13] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_306 : Remainder graph19_1.1 s19_1_306 19 reps19_1g2 :=
    close reps19_1g2 [x12,x22,x28,x31,x13,x40] [] sub19_1g2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_307 : Remainder graph19_1.1 s19_1_307 19 reps19_1g2 :=
    close reps19_1g2 [x33,x21,x28,x38,x13] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_308 : Remainder graph19_1.1 s19_1_308 19 reps19_1g2 :=
    close reps19_1g2 [x23,x22,x36,x12,x33,x40] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_309 : Remainder graph19_1.1 s19_1_309 19 reps19_1g2 :=
    close reps19_1g2 [x12,x22,x28,x31,x13,x40] [] sub19_1g2 (by decide +kernel)
  theorem end19_1_310 : Remainder graph19_1.1 s19_1_310 19 reps19_1g2 :=
    close reps19_1g2 [x23,x28,x31,x12] [] sub19_1g2 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_37 : Remainder graph19_1.1 s19_1_690 19 reps19_1g2 := by
    apply branch19_1_37
    unfold kids19_1_37
    exact List.forall_mem_cons.mpr ⟨end19_1_104,List.forall_mem_cons.mpr ⟨end19_1_105,List.forall_mem_cons.mpr ⟨end19_1_106,(by simp)⟩⟩⟩
  private theorem joined19_1_38 : Remainder graph19_1.1 s19_1_691 19 reps19_1g2 := by
    apply branch19_1_38
    unfold kids19_1_38
    exact List.forall_mem_cons.mpr ⟨end19_1_109,List.forall_mem_cons.mpr ⟨end19_1_110,List.forall_mem_cons.mpr ⟨end19_1_111,List.forall_mem_cons.mpr ⟨end19_1_112,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_39 : Remainder graph19_1.1 s19_1_692 19 reps19_1g2 := by
    apply branch19_1_39
    unfold kids19_1_39
    exact List.forall_mem_cons.mpr ⟨end19_1_116,List.forall_mem_cons.mpr ⟨end19_1_117,List.forall_mem_cons.mpr ⟨end19_1_118,List.forall_mem_cons.mpr ⟨end19_1_119,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_40 : Remainder graph19_1.1 s19_1_693 19 reps19_1g2 := by
    apply branch19_1_40
    unfold kids19_1_40
    exact List.forall_mem_cons.mpr ⟨end19_1_128,List.forall_mem_cons.mpr ⟨end19_1_129,List.forall_mem_cons.mpr ⟨end19_1_130,List.forall_mem_cons.mpr ⟨end19_1_131,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_41 : Remainder graph19_1.1 s19_1_694 19 reps19_1g2 := by
    apply branch19_1_41
    unfold kids19_1_41
    exact List.forall_mem_cons.mpr ⟨end19_1_157,List.forall_mem_cons.mpr ⟨end19_1_158,List.forall_mem_cons.mpr ⟨end19_1_159,List.forall_mem_cons.mpr ⟨end19_1_160,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_42 : Remainder graph19_1.1 s19_1_695 19 reps19_1g2 := by
    apply branch19_1_42
    unfold kids19_1_42
    exact List.forall_mem_cons.mpr ⟨end19_1_161,List.forall_mem_cons.mpr ⟨end19_1_162,List.forall_mem_cons.mpr ⟨end19_1_163,(by simp)⟩⟩⟩
  private theorem joined19_1_43 : Remainder graph19_1.1 s19_1_696 19 reps19_1g2 := by
    apply branch19_1_43
    unfold kids19_1_43
    exact List.forall_mem_cons.mpr ⟨end19_1_171,List.forall_mem_cons.mpr ⟨end19_1_172,List.forall_mem_cons.mpr ⟨end19_1_173,List.forall_mem_cons.mpr ⟨end19_1_174,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_44 : Remainder graph19_1.1 s19_1_697 19 reps19_1g2 := by
    apply branch19_1_44
    unfold kids19_1_44
    exact List.forall_mem_cons.mpr ⟨end19_1_182,List.forall_mem_cons.mpr ⟨end19_1_183,List.forall_mem_cons.mpr ⟨end19_1_184,List.forall_mem_cons.mpr ⟨end19_1_185,(by simp)⟩⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_45 : Remainder graph19_1.1 s19_1_698 19 reps19_1g2 := by
    apply branch19_1_45
    unfold kids19_1_45
    exact List.forall_mem_cons.mpr ⟨end19_1_204,List.forall_mem_cons.mpr ⟨end19_1_205,(by simp)⟩⟩
  private theorem joined19_1_46 : Remainder graph19_1.1 s19_1_699 19 reps19_1g2 := by
    apply branch19_1_46
    unfold kids19_1_46
    exact List.forall_mem_cons.mpr ⟨end19_1_209,List.forall_mem_cons.mpr ⟨end19_1_210,List.forall_mem_cons.mpr ⟨end19_1_211,List.forall_mem_cons.mpr ⟨end19_1_212,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_47 : Remainder graph19_1.1 s19_1_700 19 reps19_1g2 := by
    apply branch19_1_47
    unfold kids19_1_47
    exact List.forall_mem_cons.mpr ⟨end19_1_216,List.forall_mem_cons.mpr ⟨end19_1_217,List.forall_mem_cons.mpr ⟨end19_1_218,(by simp)⟩⟩⟩
  private theorem joined19_1_48 : Remainder graph19_1.1 s19_1_701 19 reps19_1g2 := by
    apply branch19_1_48
    unfold kids19_1_48
    exact List.forall_mem_cons.mpr ⟨end19_1_225,List.forall_mem_cons.mpr ⟨end19_1_226,List.forall_mem_cons.mpr ⟨end19_1_227,List.forall_mem_cons.mpr ⟨end19_1_228,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_49 : Remainder graph19_1.1 s19_1_702 19 reps19_1g2 := by
    apply branch19_1_49
    unfold kids19_1_49
    exact List.forall_mem_cons.mpr ⟨end19_1_235,List.forall_mem_cons.mpr ⟨end19_1_236,List.forall_mem_cons.mpr ⟨end19_1_237,List.forall_mem_cons.mpr ⟨end19_1_238,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_50 : Remainder graph19_1.1 s19_1_703 19 reps19_1g2 := by
    apply branch19_1_50
    unfold kids19_1_50
    exact List.forall_mem_cons.mpr ⟨end19_1_240,List.forall_mem_cons.mpr ⟨end19_1_241,List.forall_mem_cons.mpr ⟨end19_1_242,(by simp)⟩⟩⟩
  private theorem joined19_1_51 : Remainder graph19_1.1 s19_1_704 19 reps19_1g2 := by
    apply branch19_1_51
    unfold kids19_1_51
    exact List.forall_mem_cons.mpr ⟨end19_1_243,List.forall_mem_cons.mpr ⟨end19_1_244,List.forall_mem_cons.mpr ⟨end19_1_245,List.forall_mem_cons.mpr ⟨end19_1_246,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_52 : Remainder graph19_1.1 s19_1_705 19 reps19_1g2 := by
    apply branch19_1_52
    unfold kids19_1_52
    exact List.forall_mem_cons.mpr ⟨end19_1_253,List.forall_mem_cons.mpr ⟨end19_1_254,List.forall_mem_cons.mpr ⟨end19_1_255,List.forall_mem_cons.mpr ⟨end19_1_256,(by simp)⟩⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_53 : Remainder graph19_1.1 s19_1_706 19 reps19_1g2 := by
    apply branch19_1_53
    unfold kids19_1_53
    exact List.forall_mem_cons.mpr ⟨end19_1_260,List.forall_mem_cons.mpr ⟨end19_1_261,List.forall_mem_cons.mpr ⟨end19_1_262,(by simp)⟩⟩⟩
  private theorem joined19_1_54 : Remainder graph19_1.1 s19_1_707 19 reps19_1g2 := by
    apply branch19_1_54
    unfold kids19_1_54
    exact List.forall_mem_cons.mpr ⟨end19_1_268,List.forall_mem_cons.mpr ⟨end19_1_269,List.forall_mem_cons.mpr ⟨end19_1_270,(by simp)⟩⟩⟩
  private theorem joined19_1_55 : Remainder graph19_1.1 s19_1_708 19 reps19_1g2 := by
    apply branch19_1_55
    unfold kids19_1_55
    exact List.forall_mem_cons.mpr ⟨end19_1_273,List.forall_mem_cons.mpr ⟨end19_1_274,List.forall_mem_cons.mpr ⟨end19_1_275,(by simp)⟩⟩⟩
  private theorem joined19_1_56 : Remainder graph19_1.1 s19_1_709 19 reps19_1g2 := by
    apply branch19_1_56
    unfold kids19_1_56
    exact List.forall_mem_cons.mpr ⟨end19_1_276,List.forall_mem_cons.mpr ⟨end19_1_277,List.forall_mem_cons.mpr ⟨end19_1_278,(by simp)⟩⟩⟩
  private theorem joined19_1_57 : Remainder graph19_1.1 s19_1_710 19 reps19_1g2 := by
    apply branch19_1_57
    unfold kids19_1_57
    exact List.forall_mem_cons.mpr ⟨end19_1_284,List.forall_mem_cons.mpr ⟨end19_1_285,List.forall_mem_cons.mpr ⟨end19_1_286,List.forall_mem_cons.mpr ⟨end19_1_287,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_58 : Remainder graph19_1.1 s19_1_711 19 reps19_1g2 := by
    apply branch19_1_58
    unfold kids19_1_58
    exact List.forall_mem_cons.mpr ⟨end19_1_294,List.forall_mem_cons.mpr ⟨end19_1_295,(by simp)⟩⟩
  private theorem joined19_1_59 : Remainder graph19_1.1 s19_1_712 19 reps19_1g2 := by
    apply branch19_1_59
    unfold kids19_1_59
    exact List.forall_mem_cons.mpr ⟨end19_1_297,List.forall_mem_cons.mpr ⟨end19_1_298,(by simp)⟩⟩
  private theorem joined19_1_60 : Remainder graph19_1.1 s19_1_713 19 reps19_1g2 := by
    apply branch19_1_60
    unfold kids19_1_60
    exact List.forall_mem_cons.mpr ⟨end19_1_300,List.forall_mem_cons.mpr ⟨end19_1_301,List.forall_mem_cons.mpr ⟨end19_1_302,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_61 : Remainder graph19_1.1 s19_1_714 19 reps19_1g2 := by
    apply branch19_1_61
    unfold kids19_1_61
    exact List.forall_mem_cons.mpr ⟨end19_1_305,List.forall_mem_cons.mpr ⟨end19_1_306,(by simp)⟩⟩
  private theorem joined19_1_62 : Remainder graph19_1.1 s19_1_715 19 reps19_1g2 := by
    apply branch19_1_62
    unfold kids19_1_62
    exact List.forall_mem_cons.mpr ⟨end19_1_307,(by simp)⟩
  private theorem joined19_1_63 : Remainder graph19_1.1 s19_1_716 19 reps19_1g2 := by
    apply branch19_1_63
    unfold kids19_1_63
    exact List.forall_mem_cons.mpr ⟨end19_1_308,List.forall_mem_cons.mpr ⟨end19_1_309,List.forall_mem_cons.mpr ⟨end19_1_310,(by simp)⟩⟩⟩
  theorem joined19_1_64 : Remainder graph19_1.1 s19_1_717 19 reps19_1g2 := by
    apply branch19_1_64
    unfold kids19_1_64
    exact List.forall_mem_cons.mpr ⟨end19_1_91,List.forall_mem_cons.mpr ⟨end19_1_92,List.forall_mem_cons.mpr ⟨end19_1_93,List.forall_mem_cons.mpr ⟨end19_1_94,List.forall_mem_cons.mpr ⟨end19_1_95,List.forall_mem_cons.mpr ⟨end19_1_96,List.forall_mem_cons.mpr ⟨end19_1_97,List.forall_mem_cons.mpr ⟨end19_1_98,List.forall_mem_cons.mpr ⟨end19_1_99,List.forall_mem_cons.mpr ⟨end19_1_100,List.forall_mem_cons.mpr ⟨end19_1_101,List.forall_mem_cons.mpr ⟨end19_1_102,List.forall_mem_cons.mpr ⟨end19_1_103,List.forall_mem_cons.mpr ⟨joined19_1_37,List.forall_mem_cons.mpr ⟨end19_1_107,List.forall_mem_cons.mpr ⟨end19_1_108,List.forall_mem_cons.mpr ⟨joined19_1_38,List.forall_mem_cons.mpr ⟨end19_1_113,List.forall_mem_cons.mpr ⟨end19_1_114,List.forall_mem_cons.mpr ⟨end19_1_115,List.forall_mem_cons.mpr ⟨joined19_1_39,List.forall_mem_cons.mpr ⟨end19_1_120,List.forall_mem_cons.mpr ⟨end19_1_121,List.forall_mem_cons.mpr ⟨end19_1_122,List.forall_mem_cons.mpr ⟨end19_1_123,List.forall_mem_cons.mpr ⟨end19_1_124,List.forall_mem_cons.mpr ⟨end19_1_125,List.forall_mem_cons.mpr ⟨end19_1_126,List.forall_mem_cons.mpr ⟨end19_1_127,List.forall_mem_cons.mpr ⟨joined19_1_40,List.forall_mem_cons.mpr ⟨end19_1_132,List.forall_mem_cons.mpr ⟨end19_1_133,List.forall_mem_cons.mpr ⟨end19_1_134,List.forall_mem_cons.mpr ⟨end19_1_135,List.forall_mem_cons.mpr ⟨end19_1_136,List.forall_mem_cons.mpr ⟨end19_1_137,List.forall_mem_cons.mpr ⟨end19_1_138,List.forall_mem_cons.mpr ⟨end19_1_139,List.forall_mem_cons.mpr ⟨end19_1_140,List.forall_mem_cons.mpr ⟨end19_1_141,List.forall_mem_cons.mpr ⟨end19_1_142,List.forall_mem_cons.mpr ⟨end19_1_143,List.forall_mem_cons.mpr ⟨end19_1_144,List.forall_mem_cons.mpr ⟨end19_1_145,List.forall_mem_cons.mpr ⟨end19_1_146,List.forall_mem_cons.mpr ⟨end19_1_147,List.forall_mem_cons.mpr ⟨end19_1_148,List.forall_mem_cons.mpr ⟨end19_1_149,List.forall_mem_cons.mpr ⟨end19_1_150,List.forall_mem_cons.mpr ⟨end19_1_151,List.forall_mem_cons.mpr ⟨end19_1_152,List.forall_mem_cons.mpr ⟨end19_1_153,List.forall_mem_cons.mpr ⟨end19_1_154,List.forall_mem_cons.mpr ⟨end19_1_155,List.forall_mem_cons.mpr ⟨end19_1_156,List.forall_mem_cons.mpr ⟨joined19_1_41,List.forall_mem_cons.mpr ⟨joined19_1_42,List.forall_mem_cons.mpr ⟨end19_1_164,List.forall_mem_cons.mpr ⟨end19_1_165,List.forall_mem_cons.mpr ⟨end19_1_166,List.forall_mem_cons.mpr ⟨end19_1_167,List.forall_mem_cons.mpr ⟨end19_1_168,List.forall_mem_cons.mpr ⟨end19_1_169,List.forall_mem_cons.mpr ⟨end19_1_170,List.forall_mem_cons.mpr ⟨joined19_1_43,List.forall_mem_cons.mpr ⟨end19_1_175,List.forall_mem_cons.mpr ⟨end19_1_176,List.forall_mem_cons.mpr ⟨end19_1_177,List.forall_mem_cons.mpr ⟨end19_1_178,List.forall_mem_cons.mpr ⟨end19_1_179,List.forall_mem_cons.mpr ⟨end19_1_180,List.forall_mem_cons.mpr ⟨end19_1_181,List.forall_mem_cons.mpr ⟨joined19_1_44,List.forall_mem_cons.mpr ⟨end19_1_186,List.forall_mem_cons.mpr ⟨end19_1_187,List.forall_mem_cons.mpr ⟨end19_1_188,List.forall_mem_cons.mpr ⟨end19_1_189,List.forall_mem_cons.mpr ⟨end19_1_190,List.forall_mem_cons.mpr ⟨end19_1_191,List.forall_mem_cons.mpr ⟨end19_1_192,List.forall_mem_cons.mpr ⟨end19_1_193,List.forall_mem_cons.mpr ⟨end19_1_194,List.forall_mem_cons.mpr ⟨end19_1_195,List.forall_mem_cons.mpr ⟨end19_1_196,List.forall_mem_cons.mpr ⟨end19_1_197,List.forall_mem_cons.mpr ⟨end19_1_198,List.forall_mem_cons.mpr ⟨end19_1_199,List.forall_mem_cons.mpr ⟨end19_1_200,List.forall_mem_cons.mpr ⟨end19_1_201,List.forall_mem_cons.mpr ⟨end19_1_202,List.forall_mem_cons.mpr ⟨end19_1_203,List.forall_mem_cons.mpr ⟨joined19_1_45,List.forall_mem_cons.mpr ⟨end19_1_206,List.forall_mem_cons.mpr ⟨end19_1_207,List.forall_mem_cons.mpr ⟨end19_1_208,List.forall_mem_cons.mpr ⟨joined19_1_46,List.forall_mem_cons.mpr ⟨end19_1_213,List.forall_mem_cons.mpr ⟨end19_1_214,List.forall_mem_cons.mpr ⟨end19_1_215,List.forall_mem_cons.mpr ⟨joined19_1_47,List.forall_mem_cons.mpr ⟨end19_1_219,List.forall_mem_cons.mpr ⟨end19_1_220,List.forall_mem_cons.mpr ⟨end19_1_221,List.forall_mem_cons.mpr ⟨end19_1_222,List.forall_mem_cons.mpr ⟨end19_1_223,List.forall_mem_cons.mpr ⟨end19_1_224,List.forall_mem_cons.mpr ⟨joined19_1_48,List.forall_mem_cons.mpr ⟨end19_1_229,List.forall_mem_cons.mpr ⟨end19_1_230,List.forall_mem_cons.mpr ⟨end19_1_231,List.forall_mem_cons.mpr ⟨end19_1_232,List.forall_mem_cons.mpr ⟨end19_1_233,List.forall_mem_cons.mpr ⟨end19_1_234,List.forall_mem_cons.mpr ⟨joined19_1_49,List.forall_mem_cons.mpr ⟨end19_1_239,List.forall_mem_cons.mpr ⟨joined19_1_50,List.forall_mem_cons.mpr ⟨joined19_1_51,List.forall_mem_cons.mpr ⟨end19_1_247,List.forall_mem_cons.mpr ⟨end19_1_248,List.forall_mem_cons.mpr ⟨end19_1_249,List.forall_mem_cons.mpr ⟨end19_1_250,List.forall_mem_cons.mpr ⟨end19_1_251,List.forall_mem_cons.mpr ⟨end19_1_252,List.forall_mem_cons.mpr ⟨joined19_1_52,List.forall_mem_cons.mpr ⟨end19_1_257,List.forall_mem_cons.mpr ⟨end19_1_258,List.forall_mem_cons.mpr ⟨end19_1_259,List.forall_mem_cons.mpr ⟨joined19_1_53,List.forall_mem_cons.mpr ⟨end19_1_263,List.forall_mem_cons.mpr ⟨end19_1_264,List.forall_mem_cons.mpr ⟨end19_1_265,List.forall_mem_cons.mpr ⟨end19_1_266,List.forall_mem_cons.mpr ⟨end19_1_267,List.forall_mem_cons.mpr ⟨joined19_1_54,List.forall_mem_cons.mpr ⟨end19_1_271,List.forall_mem_cons.mpr ⟨end19_1_272,List.forall_mem_cons.mpr ⟨joined19_1_55,List.forall_mem_cons.mpr ⟨joined19_1_56,List.forall_mem_cons.mpr ⟨end19_1_279,List.forall_mem_cons.mpr ⟨end19_1_280,List.forall_mem_cons.mpr ⟨end19_1_281,List.forall_mem_cons.mpr ⟨end19_1_282,List.forall_mem_cons.mpr ⟨end19_1_283,List.forall_mem_cons.mpr ⟨joined19_1_57,List.forall_mem_cons.mpr ⟨end19_1_288,List.forall_mem_cons.mpr ⟨end19_1_289,List.forall_mem_cons.mpr ⟨end19_1_290,List.forall_mem_cons.mpr ⟨end19_1_291,List.forall_mem_cons.mpr ⟨end19_1_292,List.forall_mem_cons.mpr ⟨end19_1_293,List.forall_mem_cons.mpr ⟨joined19_1_58,List.forall_mem_cons.mpr ⟨end19_1_296,List.forall_mem_cons.mpr ⟨joined19_1_59,List.forall_mem_cons.mpr ⟨end19_1_299,List.forall_mem_cons.mpr ⟨joined19_1_60,List.forall_mem_cons.mpr ⟨end19_1_303,List.forall_mem_cons.mpr ⟨end19_1_304,List.forall_mem_cons.mpr ⟨joined19_1_61,List.forall_mem_cons.mpr ⟨joined19_1_62,List.forall_mem_cons.mpr ⟨joined19_1_63,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases19_1g2 : List Nat := []
def set19_1_0g2 : List Pair := (Classify.Pack.Term.reps19_1g2.drop 0).zip [.s 0x20000004a02120000002006120450002000140504000000400100010803020570000c08b7,.s 0x10000001401004000100010002000005000382000a00020012004008200102000203160192,.s 0x100000100000400050006010200000200000000020202000203f400200024008802020881,.s 0x1000000000002000000020002010000800008000800080100000201000002002a01d9,.s 0x1000000020000000100040100012200860002012600040144000801080142008a070d,.s 0xa0001000a00100543030003020422008c002000040408002000020102050205ae141d,.s 0x30002000000030000000200000102019e0002000000060006000000040110010401d3,.s 0x30008000a00100003000006040000018a0200040000060104000a0002004201240016]
def set19_1_8g2 : List Pair := (Classify.Pack.Term.reps19_1g2.drop 8).zip [.s 0x900030082000003020082010c050600000106000000000302050201820790,.s 0x1000b03010000050e001400000100000200040112010a00020000050000ac050e,.s 0x20006000000060092000a00460006040c0000000001000100000003000000004a0104,.s 0x20009021205130122030202000020009800240404004201200008010a004a080210c7,.s 0x1000100480011001301500606000200220104060a0444003e01240402010a013a01200054,.s 0x10003000a00120002000201060002000400040010010000020202030200b0015d,.s 0x1010000010102000b0022010600020006010000000006012201fc00220222030a01b80918,.s 0x3000200000000000000040004002c0100000200020100002c00020002010000b0019d]
def set19_1_16g2 : List Pair := (Classify.Pack.Term.reps19_1g2.drop 16).zip [.s 0x3000200000000000000040004002c0100000200020100002c00020002010000b0019d,.s 0x5000900010000003200000600000408000000060000380004000002000100000a0083,.s 0x10001000102010002000a010203060000010400200000013c0010001202520010003c1348,.s 0x2000300030009010300000040002c0086010603060026004001000108032001000665,.s 0x21080000030001000000420002010200020902111201400102000200000022052b,.s 0x302010000000a000300420326000200040004010201ba0140010200200200012207bb,.s 0x20200000900090082000201000080005e04040202010600000008030a057a0186034d,.s 0x11001100000900002103020002010009800026080400ba0100000201000200002211d9]
def set19_1_24g2 : List Pair := (Classify.Pack.Term.reps19_1g2.drop 24).zip [.s 0x10000000800000002000201000100010404000004000c0108000a0002056a00a00355,.s 0x800420009000300010500000609060004040401060102002000080002056801821206,.s 0x20013001204020103000201060132000204040000011601000002002a002008aa085e,.s 0x100200842000000110400030200220182090a0106028400400440000411b801040e99,.s 0x1012300000101040001040004010000020004001600360002042a010000a0028f,.s 0x20041020200010103001000100022008e051200440104002004020108011a0032094e,.s 0x50011000100000031000003000002040000000600003a010000000600000201080281,.s 0x10001020200010010001002400020000603000004010e002400020108011a013a09cb]
def set19_1_32g2 : List Pair := (Classify.Pack.Term.reps19_1g2.drop 32).zip [.s 0x20040000101030002010200000106000000d209100044011e010008020018001201360b02,.s 0x420002004b00400602000400260102000203000000000006000002030000a804dd,.s 0x400000040402080109001503010800020800020213004000030800000402980e92005c,.s 0x10020100b0001010b048111020706012200100000001608300120000a0320007a03b61347,.s 0x90008000303000201000e01100408010000020002001200b20002000805120036029e,.s 0x2000102010108020401000088010000040002000c00240002010a021a00ac021a,.s 0x1000000000300020002000000400002010000020122000800000040000204ce,.s 0x1000212000100100401001006140002000400040300000c0110000200220108052c04c9]
def set19_1_40g2 : List Pair := (Classify.Pack.Term.reps19_1g2.drop 40).zip [.s 0x2108040101002100000100000200820a0000220506000400060100004202300587,.s 0x8004100200002000200420106040200000504040001020180050a0008004001ba0b32,.s 0x44000200000a00002300460006004200400300010001020100090800000040018a0d6c,.s 0x3020000010000000200020024000000440004010001240000001000220000001e0548,.s 0x100010001004100020002000201020000000200100440013a0004040a0008004a013a055a,.s 0x30001000302080340020a03660000004601000100013e000000220040000001320f14,.s 0x80000010900000405012002010001000000010000001000b100010024040410800115,.s 0x30000020000020000000200000102019e0000010400040104000a00020000008203ca]
def set19_1_48g2 : List Pair := (Classify.Pack.Term.reps19_1g2.drop 48).zip [.s 0x101030000000b00120042030206060000018e000405000072011400220000001001120a48,.s 0x30008000900010003000000060004000c000205060102003600020002040200a60511,.s 0x2000300020002000201000000000200020100000200020000010000db,.s 0x90001000201000001000001000422000000040002044e012401000010000201be0415,.s 0x7010000030004010002000004050c00100122030a0404000a0010000a00080187,.s 0x30200000a000200810526030600880008000204020004007803020100001000080658,.s 0x10108000a00010000000201040000014a00120526010200b8000a0102041201a207c8,.s 0x9014101110502000200020506002001800440012004040116010a000a0060101a06db]
def set19_1_56g2 : List Pair := (Classify.Pack.Term.reps19_1g2.drop 56).zip [.s 0x102000201000000000000040004012c0100000201060100002c00020002001a00b6029e,.s 0x30200000200020200002c000e000200080002000001020168000201000020011e01db,.s 0x208000a01300000000105040004092c000000000104010000140002000000180082069f,.s 0x10004200020009044003020000004201000604000a0000050205420000013c225e,.s 0x30010005200000020060404400002008c01000004008a0104060205420100012820dd,.s 0x1100410900000000210a0000400000000a050200000512002c06000100000001102140,.s 0x400001004204020002000201060000000208000004012400000c02004a0000053a035a,.s 0x20000000101400200010205000112001600000410006401360104002e0112000400400b81]
def set19_1_64g2 : List Pair := (Classify.Pack.Term.reps19_1g2.drop 64).zip [.s 0x1000001000001010300020102010200060000002000260190010a002000100120011e071a,.s 0x101000040000b00000142020004040000008604000506003e011400320650011201320218,.s 0x100030111012302080240020a0366000201460010043201340110052001320012000a0399,.s 0x1004001000100001200010002020200020008080001340002011000380a400012010a02db,.s 0x300430000002004200600010000120096000003040192010c000000120102081a0d06,.s 0x41004000000912000200020300000208000c040004004e0100000206000002012004d1,.s 0x30311006200000000044000260002000e0110052001240100051004600002000225df,.s 0x40001100600222002206420506003000800900030400a0010805080c00012000142c10]
def set19_1_72g2 : List Pair := (Classify.Pack.Term.reps19_1g2.drop 72).zip [.s 0x900000020011000420240020000000080010800420404010405100072010200062054,.s 0x1002430000000300830912004202000080020a08000002013001000114000601680811,.s 0x80048000c040504000001002005210001010200010031082101000010080000830173,.s 0x100020d00000004040100350229002004110303000200600611010503210040101a2235,.s 0x30007000402040340000d00250000010403310000002002010000001003490207,.s 0x4000101010082000901300002000005000110000a0246000c003604240214002601080251,.s 0x3000400060009000203020102038c0002010800000006000400000004010007de,.s 0x40209000c00050300042b020a0010030800020010003200010001040008000003057f]
def set19_1_80g2 : List Pair := (Classify.Pack.Term.reps19_1g2.drop 80).zip [.s 0x1000009000000020509000203000002020000060008044c0100000200020222014004d1,.s 0x2000a020c000402060002000a0472024d01000400020201000001000300100633007f,.s 0x80042001801000500050405000002008000280408040000280400000a012005300c99,.s 0x100010001010103000004010802400102010201240020016e010600020034028c003814cc,.s 0x10109021101020300051201220012000a01200424000c012801120028003200120414,.s 0x1010003000800020102030001040002000400240002010800120022030001a007ca,.s 0x1000101010002001001830102020401000002002000240126013002000032003201ae104b,.s 0x20002000200020006000200020000000001000100000200020000000e01d5]
def set19_1_88g2 : List Pair := (Classify.Pack.Term.reps19_1g2.drop 88).zip [.s 0x40000203030003010009020004003000480008000e01040020000a0900010200b011de,.s 0x30100022100020082000002060100001c0428000c0120000002080000042800980007,.s 0x50005002602020000000601060a00000002040228010600060106000400000103,.s 0x500010022030a0000000600040008000002040238000401040100000400000097,.s 0x5000500250104000003000002060000000204003a010000060002000800000281,.s 0x50001002101040000030000040400020400000334000400060100001000000383,.s 0x2000200030302000e0024000000080008004200000020010201000000009a004c,.s 0x4000701000006000d0100020401240c040010001000080426010e0010001a0008050d]
def set19_1_96g2 : List Pair := (Classify.Pack.Term.reps19_1g2.drop 96).zip [.s 0xa0000000800090002000203000800001a00000602000601000000000200000116024d,.s 0x20000000102030004000400660000010000020102000800000100000a01a805ce,.s 0x101030102000100010004010401220008001001140100009e000801000018019c06dd,.s 0x830008000111020182010202020000085c0008051a00100018120a01100402002c0ac4,.s 0x600000003000300020006002604440100000000020520010000000000001008d5]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_0g2 : good 19 openCases19_1g2 set19_1_0g2 = true := by decide +kernel
  private theorem pass19_1_8g2 : good 19 openCases19_1g2 set19_1_8g2 = true := by decide +kernel
  private theorem pass19_1_16g2 : good 19 openCases19_1g2 set19_1_16g2 = true := by decide +kernel
  private theorem pass19_1_24g2 : good 19 openCases19_1g2 set19_1_24g2 = true := by decide +kernel
  private theorem pass19_1_32g2 : good 19 openCases19_1g2 set19_1_32g2 = true := by decide +kernel
  private theorem pass19_1_40g2 : good 19 openCases19_1g2 set19_1_40g2 = true := by decide +kernel
  private theorem pass19_1_48g2 : good 19 openCases19_1g2 set19_1_48g2 = true := by decide +kernel
  private theorem pass19_1_56g2 : good 19 openCases19_1g2 set19_1_56g2 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_64g2 : good 19 openCases19_1g2 set19_1_64g2 = true := by decide +kernel
  private theorem pass19_1_72g2 : good 19 openCases19_1g2 set19_1_72g2 = true := by decide +kernel
  private theorem pass19_1_80g2 : good 19 openCases19_1g2 set19_1_80g2 = true := by decide +kernel
  private theorem pass19_1_88g2 : good 19 openCases19_1g2 set19_1_88g2 = true := by decide +kernel
  private theorem pass19_1_96g2 : good 19 openCases19_1g2 set19_1_96g2 = true := by decide +kernel
end
def table19_1g2 := set19_1_0g2 ++ set19_1_8g2 ++ set19_1_16g2 ++ set19_1_24g2 ++ set19_1_32g2 ++ set19_1_40g2 ++ set19_1_48g2 ++ set19_1_56g2 ++ set19_1_64g2 ++ set19_1_72g2 ++ set19_1_80g2 ++ set19_1_88g2 ++ set19_1_96g2
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened19_1g2 : Eliminate 19 Classify.Pack.Term.reps19_1g2 openCases19_1g2 := by
  exact Audit.Short.finish table19_1g2 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass19_1_0g2 pass19_1_8g2) pass19_1_16g2) pass19_1_24g2) pass19_1_32g2) pass19_1_40g2) pass19_1_48g2) pass19_1_56g2) pass19_1_64g2) pass19_1_72g2) pass19_1_80g2) pass19_1_88g2) pass19_1_96g2) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained19_1g2 : List Nat := [0x69a67858947b37a35634828b25724617914513b12a08a05b049023016]
theorem final19_1g2 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 19 Classify.Pack.Term.reps19_1g2 retained19_1g2 :=
  finish19 _ _ _ screened19_1g2 (by decide +kernel) K
end Audit.Short

namespace Classify.Site
open Classify.Twelve Orchard.Stage Orchard.Orbit
theorem at_index {m k : Nat} {t : Triple} (h : t ∈ Keys.row m k) :
    ∃ i, i<m ∧ t=Keys.triple (k >>> (12*i)) := by
  induction m generalizing k with
  | zero => contradiction
  | succ m ih =>
    change t ∈ Keys.triple k :: Keys.row m (k >>> 12) at h
    rcases List.mem_cons.mp h with e|ht
    · exact ⟨0,by omega,by simpa using e⟩
    obtain ⟨i,hi,eq⟩ := ih ht
    rw [← Nat.shiftRight_add] at eq
    exact ⟨i+1,by omega,by rw [show 12*(i+1)=12+12*i by omega]; exact eq⟩

def Reads (T : List Triple) (u : V → V) (s : Nat) : Prop :=
  ∀ a : Nat, a < 4 →
    let d := fun c : Nat => u (Fin.ofNat 12 ((s >>> (12*a+c))%16))
    Orchard.Appears T (d 8) (d 4) (d 0)

theorem live_row {T : List Triple} {u : V → V} {s : Nat}
    (h : Reads T u s)
    (sorted : (Keys.row 4 s).all (fun (a,b,c) => decide (a<b ∧ b<c)) = true) :
    ∀ t ∈ Keys.row 4 s, Pack.live T u t := by
  intro t ht
  have ord : t ∈ blocks := by
    obtain ⟨a,b,c⟩ := t
    exact (mem_blocks _ _ _).mpr (of_decide_eq_true (List.all_eq_true.mp sorted _ ht))
  refine ⟨ord,?_⟩
  obtain ⟨i,hi,rfl⟩ := at_index ht
  simpa only [Keys.triple, Keys.digit, ← Nat.shiftRight_add, Nat.add_zero] using h i hi
end Classify.Site
namespace Classify.Site
open Lean.Grind Classify.Twelve Orchard.Stage Orchard.Orbit Classify.Pack.Term
set_option maxHeartbeats 5000000 in
theorem starGroup2 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]
    : let V := Fin 12
    ∀ p : V → K × K × K,
    (∀ i j, i ≠ j → ∀ r : K, p i ≠ (r*(p j).1,r*(p j).2.1,r*(p j).2.2)) →
    let D := fun (a b c : K × K × K) =>
      (a.2.1*b.2.2-a.2.2*b.2.1)*c.1+(a.2.2*b.1-a.1*b.2.2)*c.2.1+(a.1*b.2.1-a.2.1*b.1)*c.2.2
    let E := fun i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, D (p i) (p j) (p l) = 0 ↔ l=i ∨ l=j ∨ l=k
    ∀ T : List (V × V × V), T.length = 19 →
    (∀ i j k, (i,j,k) ∈ T ↔ i<j ∧ j<k ∧ E i j k) →
    let U := T.flatMap fun (i,j,k) => [(i,j),(i,k),(j,k)]
    U.Nodup →
    (∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 1 ∧
      (∀ i j : V, i < j → ((0x3200600c020200000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
        (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) ∧
      ∃ s ∈ ([0x8b15b27b34b] : List Nat), ∀ a : Nat, a < 4 →
        let d := fun c : Nat => u (Fin.ofNat 12 ((s >>> (12*a+c))%16))
        let x := d 8
        let y := d 4
        let z := d 0
        (x,y,z) ∈ T ∨ (y,x,z) ∈ T ∨ (x,z,y) ∈ T ∨ (z,x,y) ∈ T ∨ (y,z,x) ∈ T ∨ (z,y,x) ∈ T) →
    ∃ r ∈ ([0x69a67858947b37a35634828b25724617914513b12a08a05b049023016] : List Nat), ∃ f : V → V, Function.Injective f ∧
    ∀ a : Nat, a < 19 →
      let d := fun b : Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
      E (d 8) (d 4) (d 0) := by
  intro V₀ p np D E T size shape U disj code
  have hp := to_packing p shape disj
  obtain ⟨u,hu,b,hb,he,s,hs,inputs⟩ := code
  have eb : b = 0 := by omega
  subst b
  have e : omission T u 0x3200600c020200000 0 := he
  have hi := iso_of_code (g := graph19_1.1) hp hu e (by decide +kernel)
  have reads : Reads T u s := inputs
  have hit : Pack.Match T 19 reps19_1g2 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact joined19_1_64 T hp u hi (live_row reads (by decide +kernel))
  have yes : Survives p 19 [0x69a67858947b37a35634828b25724617914513b12a08a05b049023016] :=
    result np shape size hit (Audit.Short.final19_1g2 K) (by decide +kernel)
  exact yes
end Classify.Site

theorem NineteenStars.part2 : NineteenStars.H2 :=
  Classify.Site.starGroup2 ℝ

/- The next two stars. -/
namespace Orchard.Stage
def s19_1_57 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a169268356467013025049
def s19_1_58 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a169268356467013024059
def s19_1_59 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a169268356467012034059
def s19_1_60 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a169267356468013025049
def s19_1_61 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a169267356468013024059
def s19_1_62 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a169267356468012034059
def s19_1_63 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a169256346678013024059
def s19_1_64 : List Triple := Classify.Keys.row 9 0x8b17b23b45b06a156268367469
def s19_1_65 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a156268346679019024035
def s19_1_66 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a156268346679013025049
def s19_1_67 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a156268346679013024059
def s19_1_68 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a156268346679012035049
def s19_1_69 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a156267346689019024035
def s19_1_70 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a156267346689013025049
def s19_1_71 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a156267346689013024059
def s19_1_72 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a156267346689012035049
def s19_1_73 : List Triple := Classify.Keys.row 9 0x8b17b23b45b06a136268469567
def s19_1_74 : List Triple := Classify.Keys.row 9 0x8b17b23b45b06a136267469568
def s19_1_75 : List Triple := Classify.Keys.row 9 0x8b17b23b45b06a136256469678
def s19_1_76 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a136256468679019024035
def s19_1_77 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a136256468679012035049
def s19_1_78 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a136256468679012034059
def s19_1_79 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a136256467689019024035
def s19_1_80 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a136256467689012035049
def s19_1_81 : List Triple := Classify.Keys.row 12 0x8b17b23b45b06a136256467689012034059
def s19_1_82 : List Triple := Classify.Keys.row 12 0x8b17b23b45b05614626836769a049159789
def s19_1_83 : List Triple := Classify.Keys.row 12 0x8b17b23b45b05614626836769a019489579
def s19_1_84 : List Triple := Classify.Keys.row 12 0x8b17b23b45b05614626836769a019479589
def s19_1_85 : List Triple := Classify.Keys.row 12 0x8b17b23b45b05613626a46967801902403a
def s19_1_86 : List Triple := Classify.Keys.row 12 0x8b17b23b45b05613626a46967801203409a
def s19_1_87 : List Triple := Classify.Keys.row 12 0x8b17b23b45b05613626846769a049159789
def s19_1_88 : List Triple := Classify.Keys.row 12 0x8b17b23b45b05613626746869a049159789
def s19_1_89 : List Triple := Classify.Keys.row 12 0x8b17b23b45b05613624667869a01902a034
def s19_1_90 : List Triple := Classify.Keys.row 12 0x8b17b23b45b05613624667869a01203a049
def s19_1_364 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a169267368456
def s19_1_365 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a169267356468
def s19_1_366 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a169267346568
def s19_1_367 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a169256368467
def s19_1_368 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a169256346678
def s19_1_369 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a169246368567
def s19_1_370 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a169246356678
def s19_1_371 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a169236468567
def s19_1_372 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a169236467568
def s19_1_373 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a169236456678
def s19_1_374 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a167256368469
def s19_1_375 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a167256346689019024038
def s19_1_376 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a167256346689019023048
def s19_1_377 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a167256346689012038049
def s19_1_378 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a167246368569
def s19_1_379 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a167246356689019023048
def s19_1_380 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a167246356689012038049
def s19_1_381 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a167236469568
def s19_1_382 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a167236468569
def s19_1_383 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a167236456689019024038
def s19_1_384 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a167236456689012038049
def s19_1_385 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a156267368469
def s19_1_386 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a156267346689019024038
def s19_1_387 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a156267346689019023048
def s19_1_388 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a156267346689012038049
def s19_1_389 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a156246368679019023048
def s19_1_390 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a156246368679012034089
def s19_1_391 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a156236469678
def s19_1_392 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a156236468679
def s19_1_393 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a156236467689
def s19_1_394 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a136267469568
def s19_1_395 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a136267468569
def s19_1_396 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a136256469678
def s19_1_397 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a136256468679
def s19_1_398 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a136256467689019024038
def s19_1_399 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a136256467689019023048
def s19_1_400 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a136256467689012038049
def s19_1_401 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a136246569678
def s19_1_402 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a136246568679019023048
def s19_1_403 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a136246568679012038049
def s19_1_404 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a136246568679012034089
def s19_1_405 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a136246567689
def s19_1_406 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a126368469567
def s19_1_407 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a126368467569
def s19_1_408 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a126356469678
def s19_1_409 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a126356468679019024038
def s19_1_410 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a126356468679013024089
def s19_1_411 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a126346569678
def s19_1_412 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a126346567689019024038
def s19_1_413 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06a126346567689019023048
def s19_1_414 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06916726a368456
def s19_1_415 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06916726a356468
def s19_1_416 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06916726a346568
def s19_1_417 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06916725636a468
def s19_1_418 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06916725634668a01a024038
def s19_1_419 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06916725634668a01a023048
def s19_1_420 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06916725634668a01302a048
def s19_1_421 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06916725634668a01203a048
def s19_1_422 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06916724636a568
def s19_1_423 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06916724635668a01a023048
def s19_1_424 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06916724635668a01302a048
def s19_1_425 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06916724635668a01203a048
def s19_1_426 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06916723645668a01a024038
def s19_1_427 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06916723645668a01302a048
def s19_1_428 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06916723645668a01203a048
def s19_1_429 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06915626a368467
def s19_1_430 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06915626a346678
def s19_1_431 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06915626736a468
def s19_1_432 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06915626734668a01a024038
def s19_1_433 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06915626734668a01a023048
def s19_1_434 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06915626734668a01302a048
def s19_1_435 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06915626734668a01203a048
def s19_1_436 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06915624636a678
def s19_1_437 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06915624636867a01a023048
def s19_1_438 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06915624636867a01302a048
def s19_1_439 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06915624636867a01203a048
def s19_1_440 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06915624636867a01203408a
def s19_1_441 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06915623646867a
def s19_1_442 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06915623646768a
def s19_1_443 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06913626a468567
def s19_1_444 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06913626a467568
def s19_1_445 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06913626a456678
def s19_1_446 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06913625646867a
def s19_1_447 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06913625646768a01a024038
def s19_1_448 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06913625646768a01a023048
def s19_1_449 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06913625646768a01203a048
def s19_1_450 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06913624656867a01a023048
def s19_1_451 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06913624656867a01203a048
def s19_1_452 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06913624656867a01203408a
def s19_1_453 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06913624656768a
def s19_1_454 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06912636a468567
def s19_1_455 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06912636a467568
def s19_1_456 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06912636a456678
def s19_1_457 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06912635646867a01a024038
def s19_1_458 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06912635646867a01302408a
def s19_1_459 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06912634656768a01a024038
def s19_1_460 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06912634656768a01a023048
def s19_1_461 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06912634656768a01302a048
def s19_1_462 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816726a35646901902403a
def s19_1_463 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816726a35646901302409a
def s19_1_464 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816726a35646901203409a
def s19_1_465 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816726a34656901a023049
def s19_1_466 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816726a34656901902403a
def s19_1_467 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816726a34656901302409a
def s19_1_468 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816726a34656901203a049
def s19_1_469 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816725634669a049159789
def s19_1_470 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816725634669a019489579
def s19_1_471 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816725634669a019479589
def s19_1_472 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816725634669a019459789
def s19_1_473 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816724635669a049159789
def s19_1_474 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816724635669a019489579
def s19_1_475 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816724635669a019479589
def s19_1_476 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816724635669a019459789
def s19_1_477 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816723645669a049159789
def s19_1_478 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816723645669a019489579
def s19_1_479 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06816723645669a019479589
def s19_1_480 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06815626736a46901902a034
def s19_1_481 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06815626736a46901302409a
def s19_1_482 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06815626736a46901203409a
def s19_1_483 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06815626734669a01a023049
def s19_1_484 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06815626734669a01902403a
def s19_1_485 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06815626734669a01302a049
def s19_1_486 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06815626734669a01203a049
def s19_1_487 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06815623646769a
def s19_1_488 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06813626a469567
def s19_1_489 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06813626a46756901a023049
def s19_1_490 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06813626a46756901902403a
def s19_1_491 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06813626a46756901203a049
def s19_1_492 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06813626a46756901203409a
def s19_1_493 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06813625646769a01a023049
def s19_1_494 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06813625646769a01902a034
def s19_1_495 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06813625646769a01902403a
def s19_1_496 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06813625646769a01203a049
def s19_1_497 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06813624656769a
def s19_1_498 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06812636a46956701902a034
def s19_1_499 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06812636a46956701302409a
def s19_1_500 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06812634656769a01a023049
def s19_1_501 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06812634656769a01902403a
def s19_1_502 : List Triple := Classify.Keys.row 12 0x5b14b28b37b06812634656769a01302a049
def s19_1_503 : List Triple := Classify.Keys.row 12 0x5b14b28b37b04615626736869a089179459
def s19_1_504 : List Triple := Classify.Keys.row 12 0x5b14b28b37b04615626736869a019489579
def s19_1_505 : List Triple := Classify.Keys.row 12 0x5b14b28b37b04615626736869a019479589
def s19_1_506 : List Triple := Classify.Keys.row 12 0x5b14b28b37b04615626736869a019459789
def s19_1_507 : List Triple := Classify.Keys.row 12 0x5b14b28b37b04615623667869a089179459
def s19_1_508 : List Triple := Classify.Keys.row 12 0x5b14b28b37b04615623667869a019489579
def s19_1_509 : List Triple := Classify.Keys.row 12 0x5b14b28b37b04615623667869a019479589
def s19_1_510 : List Triple := Classify.Keys.row 9 0x5b14b28b37b04613626a569678
def s19_1_511 : List Triple := Classify.Keys.row 12 0x5b14b28b37b04613626756869a01a023089
def s19_1_512 : List Triple := Classify.Keys.row 12 0x5b14b28b37b04613626756869a01902a038
def s19_1_513 : List Triple := Classify.Keys.row 12 0x5b14b28b37b04613626756869a01902308a
def s19_1_514 : List Triple := Classify.Keys.row 12 0x5b14b28b37b04613626756869a01203a089
def s19_1_515 : List Triple := Classify.Keys.row 9 0x5b14b28b37b04613625667869a
def s19_1_516 : List Triple := Classify.Keys.row 9 0x5b14b28b37b04612636a569678
def s19_1_517 : List Triple := Classify.Keys.row 12 0x5b14b28b37b04612636856769a01a023089
def s19_1_518 : List Triple := Classify.Keys.row 12 0x5b14b28b37b04612636856769a01902308a
def s19_1_519 : List Triple := Classify.Keys.row 12 0x5b14b28b37b04612636856769a01302a089
def s19_1_520 : List Triple := Classify.Keys.row 9 0x5b14b28b37b04612635667869a
def s19_1_521 : List Triple := Classify.Keys.row 12 0x5b14b28b37b03612646856769a089179459
def s19_1_522 : List Triple := Classify.Keys.row 12 0x5b14b28b37b03612646856769a089159479
def s19_1_523 : List Triple := Classify.Keys.row 12 0x5b14b28b37b03612646856769a049159789
def s19_1_524 : List Triple := Classify.Keys.row 12 0x5b14b28b37b03612646856769a019479589
def s19_1_525 : List Triple := Classify.Keys.row 12 0x5b14b28b37b03612646856769a019459789
def s19_1_526 : List Triple := Classify.Keys.row 12 0x5b14b28b37b03612646756869a089179459
def s19_1_527 : List Triple := Classify.Keys.row 12 0x5b14b28b37b03612646756869a049159789
def s19_1_528 : List Triple := Classify.Keys.row 12 0x5b14b28b37b03612646756869a019489579
def s19_1_529 : List Triple := Classify.Keys.row 12 0x5b14b28b37b03612646756869a019459789
def s19_1_530 : List Triple := Classify.Keys.row 12 0x5b14b28b37b03612645667869a089159479
def s19_1_531 : List Triple := Classify.Keys.row 12 0x5b14b28b37b03612645667869a019489579
def s19_1_532 : List Triple := Classify.Keys.row 12 0x5b14b28b37b03612645667869a019479589
def s19_1_533 : List Triple := Classify.Keys.row 12 0x5b14b28b37b02613646756869a089179459
def s19_1_534 : List Triple := Classify.Keys.row 12 0x5b14b28b37b02613646756869a049159789
def s19_1_535 : List Triple := Classify.Keys.row 12 0x5b14b28b37b02613646756869a019489579
def s19_1_536 : List Triple := Classify.Keys.row 12 0x5b14b28b37b02613646756869a019459789
def s19_1_537 : List Triple := Classify.Keys.row 12 0x5b14b28b37b02613645667869a089159479
def s19_1_538 : List Triple := Classify.Keys.row 12 0x5b14b28b37b02613645667869a019489579
def s19_1_539 : List Triple := Classify.Keys.row 12 0x5b14b28b37b02613645667869a019479589
def s19_1_540 : List Triple := Classify.Keys.row 12 0x5b14b28b37b01626a35646967802403a089
def s19_1_541 : List Triple := Classify.Keys.row 12 0x5b14b28b37b01626a35646967802403809a
def s19_1_542 : List Triple := Classify.Keys.row 12 0x5b14b28b37b01626a35646967802304809a
def s19_1_543 : List Triple := Classify.Keys.row 12 0x5b14b28b37b01626a34656967802403a089
def s19_1_544 : List Triple := Classify.Keys.row 12 0x5b14b28b37b01626a34656967802403809a
def s19_1_545 : List Triple := Classify.Keys.row 12 0x5b14b28b37b01626a34656967802304908a
def s19_1_546 : List Triple := Classify.Keys.row 12 0x5b14b28b37b01626a34656967802304809a
def s19_1_547 : List Triple := Classify.Keys.row 12 0x5b14b28b37b01625634667869a089179459
def s19_1_548 : List Triple := Classify.Keys.row 12 0x5b14b28b37b01625634667869a089159479
def s19_1_549 : List Triple := Classify.Keys.row 12 0x5b14b28b37b01624635667869a089179459
def s19_1_550 : List Triple := Classify.Keys.row 12 0x5b14b28b37b01624635667869a089159479
def s19_1_551 : List Triple := Classify.Keys.row 12 0x5b14b28b37b01623645667869a089159479
def s19_1_675 : List Triple := Classify.Keys.row 9 0x8b17b23b45b06a169268356467
def s19_1_676 : List Triple := Classify.Keys.row 9 0x8b17b23b45b06a169267356468
def s19_1_677 : List Triple := Classify.Keys.row 9 0x8b17b23b45b06a169256346678
def s19_1_678 : List Triple := Classify.Keys.row 9 0x8b17b23b45b06a156268346679
def s19_1_679 : List Triple := Classify.Keys.row 9 0x8b17b23b45b06a156267346689
def s19_1_680 : List Triple := Classify.Keys.row 9 0x8b17b23b45b06a136256468679
def s19_1_681 : List Triple := Classify.Keys.row 9 0x8b17b23b45b06a136256467689
def s19_1_682 : List Triple := Classify.Keys.row 9 0x8b17b23b45b05614626836769a
def s19_1_683 : List Triple := Classify.Keys.row 9 0x8b17b23b45b05613626a469678
def s19_1_684 : List Triple := Classify.Keys.row 9 0x8b17b23b45b05613626846769a
def s19_1_685 : List Triple := Classify.Keys.row 9 0x8b17b23b45b05613626746869a
def s19_1_686 : List Triple := Classify.Keys.row 9 0x8b17b23b45b05613624667869a
def s19_1_687 : List Triple := Classify.Keys.row 9 0x8b17b23b45b01626a356469678
def s19_1_688 : List Triple := Classify.Keys.row 9 0x8b17b23b45b01625634667869a
def s19_1_738 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a167256346689
def s19_1_739 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a167246356689
def s19_1_740 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a167236456689
def s19_1_741 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a156267346689
def s19_1_742 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a156246368679
def s19_1_743 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a136256467689
def s19_1_744 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a136246568679
def s19_1_745 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a126356468679
def s19_1_746 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06a126346567689
def s19_1_747 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06916725634668a
def s19_1_748 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06916724635668a
def s19_1_749 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06916723645668a
def s19_1_750 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06915626734668a
def s19_1_751 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06915624636867a
def s19_1_752 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06913625646768a
def s19_1_753 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06913624656867a
def s19_1_754 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06912635646867a
def s19_1_755 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06912634656768a
def s19_1_756 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06816726a356469
def s19_1_757 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06816726a346569
def s19_1_758 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06816725634669a
def s19_1_759 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06816724635669a
def s19_1_760 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06816723645669a
def s19_1_761 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06815626736a469
def s19_1_762 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06815626734669a
def s19_1_763 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06813626a467569
def s19_1_764 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06813625646769a
def s19_1_765 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06812636a469567
def s19_1_766 : List Triple := Classify.Keys.row 9 0x5b14b28b37b06812634656769a
def s19_1_767 : List Triple := Classify.Keys.row 9 0x5b14b28b37b04615626736869a
def s19_1_768 : List Triple := Classify.Keys.row 9 0x5b14b28b37b04615623667869a
def s19_1_769 : List Triple := Classify.Keys.row 9 0x5b14b28b37b04613626756869a
def s19_1_770 : List Triple := Classify.Keys.row 9 0x5b14b28b37b04612636856769a
def s19_1_771 : List Triple := Classify.Keys.row 9 0x5b14b28b37b03612646856769a
def s19_1_772 : List Triple := Classify.Keys.row 9 0x5b14b28b37b03612646756869a
def s19_1_773 : List Triple := Classify.Keys.row 9 0x5b14b28b37b03612645667869a
def s19_1_774 : List Triple := Classify.Keys.row 9 0x5b14b28b37b02613646756869a
def s19_1_775 : List Triple := Classify.Keys.row 9 0x5b14b28b37b02613645667869a
def s19_1_776 : List Triple := Classify.Keys.row 9 0x5b14b28b37b01626a356469678
def s19_1_777 : List Triple := Classify.Keys.row 9 0x5b14b28b37b01626a346569678
def s19_1_778 : List Triple := Classify.Keys.row 9 0x5b14b28b37b01625634667869a
def s19_1_779 : List Triple := Classify.Keys.row 9 0x5b14b28b37b01624635667869a
def s19_1_780 : List Triple := Classify.Keys.row 9 0x5b14b28b37b01623645667869a
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids19_1_22 : List (List Triple) := [s19_1_57,s19_1_58,s19_1_59]
private def maps19_1_22 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_23 : List (List Triple) := [s19_1_60,s19_1_61,s19_1_62]
private def maps19_1_23 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_24 : List (List Triple) := [s19_1_63]
private def maps19_1_24 : List Nat := [946151867448502692682068440383488,946151871999683390547705184124928]
def kids19_1_25 : List (List Triple) := [s19_1_65,s19_1_66,s19_1_67,s19_1_68]
private def maps19_1_25 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_26 : List (List Triple) := [s19_1_69,s19_1_70,s19_1_71,s19_1_72]
private def maps19_1_26 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_27 : List (List Triple) := [s19_1_76,s19_1_77,s19_1_78]
private def maps19_1_27 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_28 : List (List Triple) := [s19_1_79,s19_1_80,s19_1_81]
private def maps19_1_28 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_29 : List (List Triple) := [s19_1_82,s19_1_83,s19_1_84]
private def maps19_1_29 : List Nat := [946133298347844236621697844789250,946133298347844236621697844789249,946133298347844236621697844789248]
def kids19_1_30 : List (List Triple) := [s19_1_85,s19_1_86]
private def maps19_1_30 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_31 : List (List Triple) := [s19_1_87]
private def maps19_1_31 : List Nat := [946004552584376522542180770889728,946151871999683390547705184124928]
def kids19_1_32 : List (List Triple) := [s19_1_88]
private def maps19_1_32 : List Nat := [945985983483718066481810175295488,946151871999683390547705184124928]
def kids19_1_33 : List (List Triple) := [s19_1_89,s19_1_90]
private def maps19_1_33 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_34 : List (List Triple) := []
private def maps19_1_34 : List Nat := []
def kids19_1_35 : List (List Triple) := []
private def maps19_1_35 : List Nat := []
def kids19_1_36 : List (List Triple) := [s19_1_675,s19_1_676,s19_1_677,s19_1_64,s19_1_678,s19_1_679,s19_1_73,s19_1_74,s19_1_75,s19_1_680,s19_1_681,s19_1_682,s19_1_683,s19_1_684,s19_1_685,s19_1_686,s19_1_687,s19_1_688]
private def sub19_1_36b1 : List Triple := Classify.Keys.row 5 0x8b17b23b45b016
private def maps19_1_36b1 : List Nat := [946151867466211566992829672849425,945985983501426940792571407761410,946004552602085396852942003355650,945985988034898764347446919036943,945985983501426940792571407761416,946004557135557220407817514631183,946004552602085396852942003355656,941232288030604661272566038396936,941250857131263117332936633991176,946151867448502692682068440383504,941232283497132837717706570334225,945985988034898764347446919036930,946004557135557220407817514631170,945985983501426940792571407761423,945985988034898764347446919036936,946004552602085396852942003355663,946004557135557220407817514631176,941232283497132837717706570334216,941250852597791293778077165928456,946151871981974516236943951659024,945985988017189890036685686571023,945985983483718066481810175295496,945985983483718066481810175295503,945985988017189890036685686571016,945985983483718066481810175295500,945985988017189890036685686571020,946004557117848346097056282165263,946004552584376522542180770889736,946004552584376522542180770889743,946004557117848346097056282165256,946004552584376522542180770889740,946004557117848346097056282165260,941232288048313535583343314075656,941250857148971991643713909669896,946151867466211566992829672849424,941232283514841712028483846012936,941250852615500168088854441607176,941232288048313535583343314075664,945985983501426940792571407761420,945985988034898764347446919036940,946004552602085396852942003355660,946004557135557220407817514631180]
private def sub19_1_36b2 : List Triple := Classify.Keys.row 5 0x8b17b23b45b026
private def maps19_1_36b2 : List Nat := [946004552584376522542180770889739,945985983501426940792571407761411,946004557117848346097056282165259,946004552584376522542180770889731,945985988034898764347446919036931,946004557117848346097056282165251,946133298347844236621697844789263,945985988034898764347446919036928,946004557135557220407817514631169,946133298347844236621697844789261,945985983501426940792571407761414,946133298347844236621697844789262,946004552602085396852942003355655,941232288030604661272566038396935,941250857131263117332936633991174,946133298347844236621697844789260,946133302881316060176573356064783,945985983501426940792571407761408,946004552602085396852942003355649,946133302881316060176573356064781,945985988034898764347446919036934,946133302881316060176573356064782,946004557135557220407817514631175,941232283497132837717706570334215,941250852597791293778077165928454,946133302881316060176573356064780,945985988034898764347446919036932,946004557135557220407817514631173,945985983501426940792571407761412,946004552602085396852942003355653,941379602894730831412453707890691,941379598361259007857594239827971,946133298347844236621697844789257,946133298347844236621697844789258,946133298347844236621697844789256,946133302881316060176573356064777,946133302881316060176573356064778,946133302881316060176573356064776,946133298347844236621697844789254,946133302881316060176573356064774,946133298347844236621697844789255,946133302881316060176573356064775]
private def sub19_1_36b3 : List Triple := Classify.Keys.row 5 0x8b17b23b45b036
private def maps19_1_36b3 : List Nat := [946004552602085396852942003355659,945985983483718066481810175295491,946004557135557220407817514631179,946004552602085396852942003355651,945985988017189890036685686571011,946004557135557220407817514631171,946133298365553110932459077255183,945985988017189890036685686571008,946004557117848346097056282165249,946133298365553110932459077255181,945985983483718066481810175295494,946133298365553110932459077255182,946004552584376522542180770889735,941232288048313535583343314075655,941250857148971991643713909669894,946133298365553110932459077255180,946133302899024934487334588530703,945985983483718066481810175295488,946004552584376522542180770889729,946133302899024934487334588530701,945985988017189890036685686571014,946133302899024934487334588530702,946004557117848346097056282165255,941232283514841712028483846012935,941250852615500168088854441607174,946133302899024934487334588530700,945985988017189890036685686571012,946004557117848346097056282165253,945985983483718066481810175295492,946004552584376522542180770889733,941379602912439705723230983569411,941379598378967882168371515506691,946133298365553110932459077255177,946133298365553110932459077255178,946133298365553110932459077255176,946133302899024934487334588530697,946133302899024934487334588530698,946133302899024934487334588530696,946133298365553110932459077255174,946133302899024934487334588530694,946133298365553110932459077255175,946133302899024934487334588530695]
private def sub19_1_36b4 : List Triple := Classify.Keys.row 5 0x8b17b23b45b046
private def maps19_1_36b4 : List Nat := [946151867448502692682068440383503,945985988034898764347446919036929,946004557135557220407817514631168,946151867448502692682068440383502,945985983501426940792571407761415,946151867448502692682068440383501,946004552602085396852942003355654,941232288030604661272566038396934,941250857131263117332936633991175,946151867448502692682068440383500,946151867466211566992829672849423,945985988017189890036685686571009,946004557117848346097056282165248,946151867466211566992829672849422,945985983483718066481810175295495,946151867466211566992829672849421,946004552584376522542180770889734,941232288048313535583343314075654,941250857148971991643713909669895,946151867466211566992829672849420,946151867448502692682068440383499,941232288030604661272566038396931,946151867466211566992829672849419,941250852597791293778077165928451,941232288048313535583343314075651,941250852615500168088854441607171,945985988034898764347446919036937,946004557135557220407817514631178,941379598361259007857594239827976,945985988017189890036685686571017,941379598361259007857594239827975,946004557117848346097056282165258,941379598361259007857594239827974,941379598378967882168371515506696,941379598378967882168371515506695,941379598378967882168371515506694,946133298347844236621697844789252,946133298347844236621697844789253,946133298365553110932459077255172,946133298365553110932459077255171,946133298365553110932459077255173,946133298347844236621697844789251]
private def sub19_1_36b5 : List Triple := Classify.Keys.row 5 0x8b17b23b45b056
private def maps19_1_36b5 : List Nat := [946151871981974516236943951659023,945985983501426940792571407761409,946004552602085396852942003355648,946151871981974516236943951659022,945985988034898764347446919036935,946151871981974516236943951659021,946004557135557220407817514631174,941232283497132837717706570334214,941250852597791293778077165928455,946151871981974516236943951659020,941379602912439705723230983569423,945985983483718066481810175295489,946004552584376522542180770889728,941250852597791293778077165928462,945985988017189890036685686571015,941232283497132837717706570334221,946004557117848346097056282165254,941232283514841712028483846012934,941250852615500168088854441607175,941379602912439705723230983569420,946151871981974516236943951659019,941232283497132837717706570334211,941232283497132837717706570334219,941250857131263117332936633991171,941232283514841712028483846012931,941250857148971991643713909669891,945985983501426940792571407761417,946004552602085396852942003355658,941379602894730831412453707890696,945985983483718066481810175295497,941379602894730831412453707890695,946004552584376522542180770889738,941379602894730831412453707890694,941379602912439705723230983569416,941379602912439705723230983569415,941379602912439705723230983569414,946133302881316060176573356064772,946133302881316060176573356064773,946133302899024934487334588530692,946133302899024934487334588530691,946133302899024934487334588530693,946133302881316060176573356064771]
private def sub19_1_36b9 : List Triple := Classify.Keys.row 5 0x8b17b23b45b069
private def maps19_1_36b9 : List Nat := [945985988034898764347446919036933,946004557135557220407817514631172,945985983501426940792571407761413,946004552602085396852942003355652,941398167461917463917964835422211,941398171995389287472824303484931,945985988017189890036685686571013,946004557117848346097056282165252,945985983483718066481810175295493,946004552584376522542180770889732,941398167479626338228742111100931,941398172013098161783601579163651,945985988034898764347446919036938,946004557135557220407817514631177,941398167461917463917964835422216,945985988017189890036685686571018,941398167461917463917964835422214,946004557117848346097056282165257,941398167461917463917964835422215,941398167479626338228742111100936,941398167479626338228742111100934,941398167479626338228742111100935,945985983501426940792571407761418,946004552602085396852942003355657,941398171995389287472824303484936,945985983483718066481810175295498,941398171995389287472824303484934,946004552584376522542180770889737,941398171995389287472824303484935,941398172013098161783601579163656,941398172013098161783601579163654,941398172013098161783601579163655,946133298365553110932459077255170,946133298347844236621697844789248,946133298347844236621697844789249,946133302899024934487334588530690,946133302881316060176573356064768,946133302881316060176573356064769,946133298365553110932459077255168,946133302899024934487334588530688,946133298365553110932459077255169,946133302899024934487334588530689]
private def sub19_1_36b10 : List Triple := Classify.Keys.row 5 0x8b17b23b45b06a
private def maps19_1_36b10 : List Nat := [946151867448502692682068440383498,946151867448502692682068440383497,946151867448502692682068440383496,946151871981974516236943951659018,946151871981974516236943951659017,946151871981974516236943951659016,946151867448502692682068440383495,946151871981974516236943951659015,946151867448502692682068440383494,946151871981974516236943951659014,946151867466211566992829672849418,946151867466211566992829672849417,946151867466211566992829672849416,941232283497132837717706570334218,941250852597791293778077165928457,946151871999683390547705184124936,946151867466211566992829672849415,946151871999683390547705184124935,946151867466211566992829672849414,946151871999683390547705184124934,946151867448502692682068440383493,946151867448502692682068440383492,946151867466211566992829672849413,946151867448502692682068440383491,946151867466211566992829672849412,946151867466211566992829672849411,946151871981974516236943951659013,946151871981974516236943951659012,941232283497132837717706570334213,946151871981974516236943951659011,941250852597791293778077165928452,946151871999683390547705184124931,946151867466211566992829672849410,946151867448502692682068440383489,946151867448502692682068440383488,941379598361259007857594239827970,946151871981974516236943951659009,946151871981974516236943951659008,946151867466211566992829672849409,941379602912439705723230983569409,946151867466211566992829672849408,941379602912439705723230983569408]
private def first19_1_36 : List (List Triple) := [sub19_1_36b1,sub19_1_36b2,sub19_1_36b3,sub19_1_36b4,sub19_1_36b5,sub19_1_36b9,sub19_1_36b10]
private def id19_1_36 : List Nat := [946151871999683390547705184124928,946151871999683390547705184124929,946151871999683390547705184124930,946151871999683390547705184124931,946151871999683390547705184124932,946151871999683390547705184124933,946151871999683390547705184124934]
def kids19_1_85 : List (List Triple) := [s19_1_375,s19_1_376,s19_1_377]
private def maps19_1_85 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_86 : List (List Triple) := [s19_1_379,s19_1_380]
private def maps19_1_86 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_87 : List (List Triple) := [s19_1_383,s19_1_384]
private def maps19_1_87 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_88 : List (List Triple) := [s19_1_386,s19_1_387,s19_1_388]
private def maps19_1_88 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_89 : List (List Triple) := [s19_1_389,s19_1_390]
private def maps19_1_89 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_90 : List (List Triple) := [s19_1_398,s19_1_399,s19_1_400]
private def maps19_1_90 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_91 : List (List Triple) := [s19_1_402,s19_1_403,s19_1_404]
private def maps19_1_91 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_92 : List (List Triple) := [s19_1_409,s19_1_410]
private def maps19_1_92 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_93 : List (List Triple) := [s19_1_412,s19_1_413]
private def maps19_1_93 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_94 : List (List Triple) := [s19_1_418,s19_1_419,s19_1_420,s19_1_421]
private def maps19_1_94 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_95 : List (List Triple) := [s19_1_423,s19_1_424,s19_1_425]
private def maps19_1_95 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_96 : List (List Triple) := [s19_1_426,s19_1_427,s19_1_428]
private def maps19_1_96 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_97 : List (List Triple) := [s19_1_432,s19_1_433,s19_1_434,s19_1_435]
private def maps19_1_97 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_98 : List (List Triple) := [s19_1_437,s19_1_438,s19_1_439,s19_1_440]
private def maps19_1_98 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_99 : List (List Triple) := [s19_1_447,s19_1_448,s19_1_449]
private def maps19_1_99 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_100 : List (List Triple) := [s19_1_450,s19_1_451,s19_1_452]
private def maps19_1_100 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_101 : List (List Triple) := [s19_1_457,s19_1_458]
private def maps19_1_101 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_102 : List (List Triple) := [s19_1_459,s19_1_460,s19_1_461]
private def maps19_1_102 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_103 : List (List Triple) := [s19_1_462,s19_1_463,s19_1_464]
private def maps19_1_103 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_104 : List (List Triple) := [s19_1_465,s19_1_466,s19_1_467,s19_1_468]
private def maps19_1_104 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_105 : List (List Triple) := [s19_1_469,s19_1_470,s19_1_471,s19_1_472]
private def maps19_1_105 : List Nat := [946133298347844236621697844789251,946133298347844236621697844789250,946133298347844236621697844789249,946133298347844236621697844789248]
def kids19_1_106 : List (List Triple) := [s19_1_473,s19_1_474,s19_1_475,s19_1_476]
private def maps19_1_106 : List Nat := [946133298347844236621697844789251,946133298347844236621697844789250,946133298347844236621697844789249,946133298347844236621697844789248]
def kids19_1_107 : List (List Triple) := [s19_1_477,s19_1_478,s19_1_479]
private def maps19_1_107 : List Nat := [946133298347844236621697844789250,946133298347844236621697844789249,946133298347844236621697844789248]
def kids19_1_108 : List (List Triple) := [s19_1_480,s19_1_481,s19_1_482]
private def maps19_1_108 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_109 : List (List Triple) := [s19_1_483,s19_1_484,s19_1_485,s19_1_486]
private def maps19_1_109 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_110 : List (List Triple) := [s19_1_489,s19_1_490,s19_1_491,s19_1_492]
private def maps19_1_110 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_111 : List (List Triple) := [s19_1_493,s19_1_494,s19_1_495,s19_1_496]
private def maps19_1_111 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_112 : List (List Triple) := [s19_1_498,s19_1_499]
private def maps19_1_112 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_113 : List (List Triple) := [s19_1_500,s19_1_501,s19_1_502]
private def maps19_1_113 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_114 : List (List Triple) := [s19_1_503,s19_1_504,s19_1_505,s19_1_506]
private def maps19_1_114 : List Nat := [946133298347844236621697844789251,946133298347844236621697844789250,946133298347844236621697844789249,946133298347844236621697844789248]
def kids19_1_115 : List (List Triple) := [s19_1_507,s19_1_508,s19_1_509]
private def maps19_1_115 : List Nat := [946133298347844236621697844789250,946133298347844236621697844789249,946133298347844236621697844789248]
def kids19_1_116 : List (List Triple) := [s19_1_511,s19_1_512,s19_1_513,s19_1_514]
private def maps19_1_116 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_117 : List (List Triple) := [s19_1_517,s19_1_518,s19_1_519]
private def maps19_1_117 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_118 : List (List Triple) := [s19_1_521,s19_1_522,s19_1_523,s19_1_524,s19_1_525]
private def maps19_1_118 : List Nat := [946133298347844236621697844789252,946133298347844236621697844789251,946133298347844236621697844789250,946133298347844236621697844789249,946151871999683390547705184124929,946133298347844236621697844789248]
def kids19_1_119 : List (List Triple) := [s19_1_526,s19_1_527,s19_1_528,s19_1_529]
private def maps19_1_119 : List Nat := [946133298347844236621697844789251,946133298347844236621697844789250,946133298347844236621697844789249,946133298347844236621697844789248]
def kids19_1_120 : List (List Triple) := [s19_1_530,s19_1_531,s19_1_532]
private def maps19_1_120 : List Nat := [946133298347844236621697844789250,946133298347844236621697844789249,946133298347844236621697844789248,946151871999683390547705184124928]
def kids19_1_121 : List (List Triple) := [s19_1_533,s19_1_534,s19_1_535,s19_1_536]
private def maps19_1_121 : List Nat := [946133298347844236621697844789251,946133298347844236621697844789250,946133298347844236621697844789249,946133298347844236621697844789248]
def kids19_1_122 : List (List Triple) := [s19_1_537,s19_1_538,s19_1_539]
private def maps19_1_122 : List Nat := [946133298347844236621697844789250,946133298347844236621697844789249,946133298347844236621697844789248,946151871999683390547705184124928]
def kids19_1_123 : List (List Triple) := [s19_1_540,s19_1_541,s19_1_542]
private def maps19_1_123 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_124 : List (List Triple) := [s19_1_543,s19_1_544,s19_1_545,s19_1_546]
private def maps19_1_124 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_125 : List (List Triple) := [s19_1_547,s19_1_548]
private def maps19_1_125 : List Nat := [946133298347844236621697844789249,946151871999683390547705184124929,946133298347844236621697844789248]
def kids19_1_126 : List (List Triple) := [s19_1_549,s19_1_550]
private def maps19_1_126 : List Nat := [946133298347844236621697844789249,946151871999683390547705184124929,946133298347844236621697844789248]
def kids19_1_127 : List (List Triple) := [s19_1_551]
private def maps19_1_127 : List Nat := [946133298347844236621697844789248,946151871999683390547705184124928]
def kids19_1_128 : List (List Triple) := [s19_1_364,s19_1_365,s19_1_366,s19_1_367,s19_1_368,s19_1_369,s19_1_370,s19_1_371,s19_1_372,s19_1_373,s19_1_374,s19_1_738,s19_1_378,s19_1_739,s19_1_381,s19_1_382,s19_1_740,s19_1_385,s19_1_741,s19_1_742,s19_1_391,s19_1_392,s19_1_393,s19_1_394,s19_1_395,s19_1_396,s19_1_397,s19_1_743,s19_1_401,s19_1_744,s19_1_405,s19_1_406,s19_1_407,s19_1_408,s19_1_745,s19_1_411,s19_1_746,s19_1_414,s19_1_415,s19_1_416,s19_1_417,s19_1_747,s19_1_422,s19_1_748,s19_1_749,s19_1_429,s19_1_430,s19_1_431,s19_1_750,s19_1_436,s19_1_751,s19_1_441,s19_1_442,s19_1_443,s19_1_444,s19_1_445,s19_1_446,s19_1_752,s19_1_753,s19_1_453,s19_1_454,s19_1_455,s19_1_456,s19_1_754,s19_1_755,s19_1_756,s19_1_757,s19_1_758,s19_1_759,s19_1_760,s19_1_761,s19_1_762,s19_1_487,s19_1_488,s19_1_763,s19_1_764,s19_1_497,s19_1_765,s19_1_766,s19_1_767,s19_1_768,s19_1_510,s19_1_769,s19_1_515,s19_1_516,s19_1_770,s19_1_520,s19_1_771,s19_1_772,s19_1_773,s19_1_774,s19_1_775,s19_1_776,s19_1_777,s19_1_778,s19_1_779,s19_1_780]
private def sub19_1_128b1 : List Triple := Classify.Keys.row 5 0x5b14b28b37b016
private def maps19_1_128b1 : List Nat := [941232283497132837717706570334304,941250857148971991643713909669897,941232283497132837717706570334217,941250857148971991643713909669979,941232283497132837717706570334263,941250857148971991643713909669977,941250857148971991643713909669950,941232283497132837717706570334270,941250857148971991643713909669943,941232283497132837717706570334303,941250857148971991643713909669894,941232283497132837717706570334214,941232283497132837717706570334294,941250857148971991643713909669937,941232283497132837717706570334241,941250857148971991643713909669916,946133298347844236621697844789340,941232283497132837717706570334302,941250857148971991643713909669892,941232283497132837717706570334212,941232283497132837717706570334291,941250857148971991643713909669934,941232283497132837717706570334233,941250857148971991643713909669923,946133298347844236621697844789341,941250857148971991643713909669971,941232283497132837717706570334254,941250857148971991643713909669974,941232283497132837717706570334257,941250857148971991643713909669968,941232283497132837717706570334228,941250857148971991643713909669972,941250857148971991643713909669969,941232283497132837717706570334243,941250857148971991643713909669913,941232283497132837717706570334301,941232283497132837717706570334236,941250857148971991643713909669921,941250857148971991643713909669980,941250857148971991643713909669908,941232283497132837717706570334289,941232283497132837717706570334292]
private def sub19_1_128b2 : List Triple := Classify.Keys.row 5 0x5b14b28b37b026
private def maps19_1_128b2 : List Nat := [946133298347844236621697844789339,941250857148971991643713909669896,941232283497132837717706570334216,941232283497132837717706570334298,941232283497132837717706570334262,941250857148971991643713909669976,941250857148971991643713909669949,941232283497132837717706570334269,941250857148971991643713909669942,946133298347844236621697844789331,941250857148971991643713909669891,941232283497132837717706570334210,946133298347844236621697844789330,941250857148971991643713909669933,941232283497132837717706570334231,941250857148971991643713909669920,946133298347844236621697844789329,946133298347844236621697844789323,941232283497132837717706570334247,946133298347844236621697844789324,941232283497132837717706570334250,941250857148971991643713909669960,941232283497132837717706570334222,946133298347844236621697844789321,946133298347844236621697844789322,946133298347844236621697844789304,946133298347844236621697844789305,946133298347844236621697844789306,946133298347844236621697844789307,941250857148971991643713909669940,946133298347844236621697844789303,946133298347844236621697844789302,946133298347844236621697844789301,946133298347844236621697844789274,946133298347844236621697844789275,946133298347844236621697844789273,946133298347844236621697844789277,946133298347844236621697844789278,946133298347844236621697844789276,941250857148971991643713909669910,946133298347844236621697844789271,946133298347844236621697844789272]
private def sub19_1_128b3 : List Triple := Classify.Keys.row 5 0x5b14b28b37b036
private def maps19_1_128b3 : List Nat := [946133298347844236621697844789337,941250857148971991643713909669895,941232283497132837717706570334215,946133298347844236621697844789336,941232283497132837717706570334261,941232283497132837717706570334295,941250857148971991643713909669948,941232283497132837717706570334268,941250857148971991643713909669941,946133298347844236621697844789334,941250857148971991643713909669893,941232283497132837717706570334209,946133298347844236621697844789333,941232283497132837717706570334255,941232283497132837717706570334232,941250857148971991643713909669919,946133298347844236621697844789332,941250857148971991643713909669964,941232283497132837717706570334246,946133298347844236621697844789326,941232283497132837717706570334248,941232283497132837717706570334223,946133298347844236621697844789325,941250857148971991643713909669961,946133298347844236621697844789311,941250857148971991643713909669947,941232283497132837717706570334264,946133298347844236621697844789312,941232283497132837717706570334259,946133298347844236621697844789310,946133298347844236621697844789309,946133298347844236621697844789308,946133298347844236621697844789282,941250857148971991643713909669918,946133298347844236621697844789281,941232283497132837717706570334234,946133298347844236621697844789284,946133298347844236621697844789283,941232283497132837717706570334229,946133298347844236621697844789279,946133298347844236621697844789280]
private def sub19_1_128b4 : List Triple := Classify.Keys.row 5 0x5b14b28b37b046
private def maps19_1_128b4 : List Nat := [946151871999683390547705184125014,941250857148971991643713909669889,941232283497132837717706570334213,941232283497132837717706570334293,941250857148971991643713909669935,941232283497132837717706570334239,941250857148971991643713909669912,946151871999683390547705184125012,946151871999683390547705184125011,941250857148971991643713909669890,941232283497132837717706570334211,941250857148971991643713909669970,941232283497132837717706570334253,941232283497132837717706570334240,941250857148971991643713909669911,946151871999683390547705184125009,946133298347844236621697844789328,941250857148971991643713909669888,941232283497132837717706570334208,941232283497132837717706570334287,941232283497132837717706570334225,941250857148971991643713909669905,946133298347844236621697844789320,941232283497132837717706570334245,946133298347844236621697844789319,941232283497132837717706570334218,941232283497132837717706570334220,946133298347844236621697844789318,946133298347844236621697844789299,946133298347844236621697844789300,946133298347844236621697844789296,946133298347844236621697844789294,946133298347844236621697844789298,946133298347844236621697844789293,946133298347844236621697844789297,946133298347844236621697844789295,946133298347844236621697844789269,946133298347844236621697844789270,946133298347844236621697844789268,946133298347844236621697844789266,946133298347844236621697844789267,946133298347844236621697844789265]
private def sub19_1_128b8 : List Triple := Classify.Keys.row 5 0x5b14b28b37b068
private def maps19_1_128b8 : List Nat := [941232283497132837717706570334286,941250857148971991643713909669928,941232283497132837717706570334284,941250857148971991643713909669926,941250857148971991643713909669903,941232283497132837717706570334281,941232283497132837717706570334285,946151871999683390547705184125004,941250857148971991643713909669930,941232283497132837717706570334283,941250857148971991643713909669927,941232283497132837717706570334280,941250857148971991643713909669902,941232283497132837717706570334282,946151871999683390547705184125001,946151871999683390547705184125000,941250857148971991643713909669925,941250857148971991643713909669900,941232283497132837717706570334279,941232283497132837717706570334278,941250857148971991643713909669898,941232283497132837717706570334277,941232283497132837717706570334276,946133298347844236621697844789313,941232283497132837717706570334275,946133298347844236621697844789314,941232283497132837717706570334274,941250857148971991643713909669953,946133298347844236621697844789292,946133298347844236621697844789291,946133298347844236621697844789286,946133298347844236621697844789289,946133298347844236621697844789287,946133298347844236621697844789285,946133298347844236621697844789288,946133298347844236621697844789290,946133298347844236621697844789264,946133298347844236621697844789262,946133298347844236621697844789263,946133298347844236621697844789261,946133298347844236621697844789259,946133298347844236621697844789258,946133298347844236621697844789260]
private def sub19_1_128b9 : List Triple := Classify.Keys.row 5 0x5b14b28b37b069
private def maps19_1_128b9 : List Nat := [941232283497132837717706570334272,941250857148971991643713909669944,941232283497132837717706570334267,941250857148971991643713909669951,941250857148971991643713909669939,946151871999683390547705184124990,946151871999683390547705184124989,946151871999683390547705184124988,946151871999683390547705184124987,941250857148971991643713909669946,941232283497132837717706570334265,946151871999683390547705184124984,941232283497132837717706570334260,946151871999683390547705184124983,946151871999683390547705184124982,946151871999683390547705184124981,946151871999683390547705184124980,946151871999683390547705184124979,941250857148971991643713909669938,946151871999683390547705184124977,941232283497132837717706570334256,946151871999683390547705184124975,946151871999683390547705184124974,946151871999683390547705184124973,941232283497132837717706570334252,941232283497132837717706570334251,946151871999683390547705184124970,941232283497132837717706570334249,946151871999683390547705184124968,946151871999683390547705184124967,946151871999683390547705184124966,946151871999683390547705184124965,946133298347844236621697844789257,946133298347844236621697844789256,946133298347844236621697844789255,946133298347844236621697844789254,946133298347844236621697844789249,946133298347844236621697844789252,946133298347844236621697844789250,946133298347844236621697844789251,946133298347844236621697844789253,946133298347844236621697844789248]
private def sub19_1_128b10 : List Triple := Classify.Keys.row 5 0x5b14b28b37b06a
private def maps19_1_128b10 : List Nat := [941232283497132837717706570334244,941250857148971991643713909669914,946151871999683390547705184124963,941232283497132837717706570334238,941250857148971991643713909669922,946151871999683390547705184124961,941250857148971991643713909669909,946151871999683390547705184124960,946151871999683390547705184124959,946151871999683390547705184124958,941250857148971991643713909669917,946151871999683390547705184124956,941232283497132837717706570334235,946151871999683390547705184124954,946151871999683390547705184124953,941232283497132837717706570334230,946151871999683390547705184124952,946151871999683390547705184124951,946151871999683390547705184124950,946151871999683390547705184124949,946151871999683390547705184124948,941250857148971991643713909669907,941232283497132837717706570334226,946151871999683390547705184124945,941232283497132837717706570334224,946151871999683390547705184124943,946151871999683390547705184124942,941232283497132837717706570334221,946151871999683390547705184124940,941232283497132837717706570334219,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
private def first19_1_128 : List (List Triple) := [sub19_1_128b1,sub19_1_128b2,sub19_1_128b3,sub19_1_128b4,sub19_1_128b8,sub19_1_128b9,sub19_1_128b10]
private def id19_1_128 : List Nat := [946151871999683390547705184124928,946151871999683390547705184124929,946151871999683390547705184124930,946151871999683390547705184124931,946151871999683390547705184124932,946151871999683390547705184124933,946151871999683390547705184124934]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_22 : allSteps graph19_1.1 kids19_1_22 (starPaths graph19_1.1 s19_1_675 0xba9876543210 10) maps19_1_22 = true := by decide +kernel
  theorem branch19_1_22 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_22, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_675 m keys :=
    reduce 0xba9876543210 10 maps19_1_22 pass19_1_22 h
  private theorem pass19_1_23 : allSteps graph19_1.1 kids19_1_23 (starPaths graph19_1.1 s19_1_676 0xba9876543210 10) maps19_1_23 = true := by decide +kernel
  theorem branch19_1_23 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_23, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_676 m keys :=
    reduce 0xba9876543210 10 maps19_1_23 pass19_1_23 h
  private theorem pass19_1_24 : allSteps graph19_1.1 kids19_1_24 (starPaths graph19_1.1 s19_1_677 0xba9876543210 10) maps19_1_24 = true := by decide +kernel
  theorem branch19_1_24 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_24, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_677 m keys :=
    reduce 0xba9876543210 10 maps19_1_24 pass19_1_24 h
  private theorem pass19_1_25 : allSteps graph19_1.1 kids19_1_25 (starPaths graph19_1.1 s19_1_678 0xba9876543210 10) maps19_1_25 = true := by decide +kernel
  theorem branch19_1_25 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_25, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_678 m keys :=
    reduce 0xba9876543210 10 maps19_1_25 pass19_1_25 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_26 : allSteps graph19_1.1 kids19_1_26 (starPaths graph19_1.1 s19_1_679 0xba9876543210 10) maps19_1_26 = true := by decide +kernel
  theorem branch19_1_26 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_26, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_679 m keys :=
    reduce 0xba9876543210 10 maps19_1_26 pass19_1_26 h
  private theorem pass19_1_27 : allSteps graph19_1.1 kids19_1_27 (starPaths graph19_1.1 s19_1_680 0xba9876543210 10) maps19_1_27 = true := by decide +kernel
  theorem branch19_1_27 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_27, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_680 m keys :=
    reduce 0xba9876543210 10 maps19_1_27 pass19_1_27 h
  private theorem pass19_1_28 : allSteps graph19_1.1 kids19_1_28 (starPaths graph19_1.1 s19_1_681 0xba9876543210 10) maps19_1_28 = true := by decide +kernel
  theorem branch19_1_28 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_28, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_681 m keys :=
    reduce 0xba9876543210 10 maps19_1_28 pass19_1_28 h
  private theorem pass19_1_29 : allSteps graph19_1.1 kids19_1_29 (starPaths graph19_1.1 s19_1_682 0xba8765432109 8) maps19_1_29 = true := by decide +kernel
  theorem branch19_1_29 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_29, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_682 m keys :=
    reduce 0xba8765432109 8 maps19_1_29 pass19_1_29 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_30 : allSteps graph19_1.1 kids19_1_30 (starPaths graph19_1.1 s19_1_683 0xba9876543210 10) maps19_1_30 = true := by decide +kernel
  theorem branch19_1_30 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_30, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_683 m keys :=
    reduce 0xba9876543210 10 maps19_1_30 pass19_1_30 h
  private theorem pass19_1_31 : allSteps graph19_1.1 kids19_1_31 (starPaths graph19_1.1 s19_1_684 0xba8765432109 8) maps19_1_31 = true := by decide +kernel
  theorem branch19_1_31 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_31, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_684 m keys :=
    reduce 0xba8765432109 8 maps19_1_31 pass19_1_31 h
  private theorem pass19_1_32 : allSteps graph19_1.1 kids19_1_32 (starPaths graph19_1.1 s19_1_685 0xba8765432109 8) maps19_1_32 = true := by decide +kernel
  theorem branch19_1_32 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_32, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_685 m keys :=
    reduce 0xba8765432109 8 maps19_1_32 pass19_1_32 h
  private theorem pass19_1_33 : allSteps graph19_1.1 kids19_1_33 (starPaths graph19_1.1 s19_1_686 0xba9876543210 10) maps19_1_33 = true := by decide +kernel
  theorem branch19_1_33 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_33, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_686 m keys :=
    reduce 0xba9876543210 10 maps19_1_33 pass19_1_33 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_34 : allSteps graph19_1.1 kids19_1_34 (starPaths graph19_1.1 s19_1_687 0xba9876543102 10) maps19_1_34 = true := by decide +kernel
  theorem branch19_1_34 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_34, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_687 m keys :=
    reduce 0xba9876543102 10 maps19_1_34 pass19_1_34 h
  private theorem pass19_1_35 : allSteps graph19_1.1 kids19_1_35 (starPaths graph19_1.1 s19_1_688 0xba8765432109 8) maps19_1_35 = true := by decide +kernel
  theorem branch19_1_35 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_35, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_688 m keys :=
    reduce 0xba8765432109 8 maps19_1_35 pass19_1_35 h
  private theorem pass19_1_36b1LL : allSteps graph19_1.1 kids19_1_36 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_36b1 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_36b1)) = true := by decide +kernel
  private theorem pass19_1_36b1LR : allSteps graph19_1.1 kids19_1_36 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_36b1 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_36b1)) = true := by decide +kernel
  private theorem pass19_1_36b1L : allSteps graph19_1.1 kids19_1_36 (List.take 21 (starPaths graph19_1.1 sub19_1_36b1 0xba9875432106 10)) (List.take 21 maps19_1_36b1) = true := divide 10 pass19_1_36b1LL pass19_1_36b1LR
  private theorem pass19_1_36b1RL : allSteps graph19_1.1 kids19_1_36 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b1 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_36b1)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_36b1RR : allSteps graph19_1.1 kids19_1_36 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b1 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_36b1)) = true := by decide +kernel
  private theorem pass19_1_36b1R : allSteps graph19_1.1 kids19_1_36 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b1 0xba9875432106 10)) (List.drop 21 maps19_1_36b1) = true := divide 10 pass19_1_36b1RL pass19_1_36b1RR
  private theorem pass19_1_36b1 : allSteps graph19_1.1 kids19_1_36 (starPaths graph19_1.1 sub19_1_36b1 0xba9875432106 10) maps19_1_36b1 = true := divide 21 pass19_1_36b1L pass19_1_36b1R
  private theorem pass19_1_36b2LL : allSteps graph19_1.1 kids19_1_36 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_36b2 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_36b2)) = true := by decide +kernel
  private theorem pass19_1_36b2LR : allSteps graph19_1.1 kids19_1_36 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_36b2 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_36b2)) = true := by decide +kernel
  private theorem pass19_1_36b2L : allSteps graph19_1.1 kids19_1_36 (List.take 21 (starPaths graph19_1.1 sub19_1_36b2 0xba9875432106 10)) (List.take 21 maps19_1_36b2) = true := divide 10 pass19_1_36b2LL pass19_1_36b2LR
  private theorem pass19_1_36b2RL : allSteps graph19_1.1 kids19_1_36 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b2 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_36b2)) = true := by decide +kernel
  private theorem pass19_1_36b2RR : allSteps graph19_1.1 kids19_1_36 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b2 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_36b2)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_36b2R : allSteps graph19_1.1 kids19_1_36 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b2 0xba9875432106 10)) (List.drop 21 maps19_1_36b2) = true := divide 10 pass19_1_36b2RL pass19_1_36b2RR
  private theorem pass19_1_36b2 : allSteps graph19_1.1 kids19_1_36 (starPaths graph19_1.1 sub19_1_36b2 0xba9875432106 10) maps19_1_36b2 = true := divide 21 pass19_1_36b2L pass19_1_36b2R
  private theorem pass19_1_36b3LL : allSteps graph19_1.1 kids19_1_36 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_36b3 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_36b3)) = true := by decide +kernel
  private theorem pass19_1_36b3LR : allSteps graph19_1.1 kids19_1_36 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_36b3 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_36b3)) = true := by decide +kernel
  private theorem pass19_1_36b3L : allSteps graph19_1.1 kids19_1_36 (List.take 21 (starPaths graph19_1.1 sub19_1_36b3 0xba9875432106 10)) (List.take 21 maps19_1_36b3) = true := divide 10 pass19_1_36b3LL pass19_1_36b3LR
  private theorem pass19_1_36b3RL : allSteps graph19_1.1 kids19_1_36 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b3 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_36b3)) = true := by decide +kernel
  private theorem pass19_1_36b3RR : allSteps graph19_1.1 kids19_1_36 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b3 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_36b3)) = true := by decide +kernel
  private theorem pass19_1_36b3R : allSteps graph19_1.1 kids19_1_36 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b3 0xba9875432106 10)) (List.drop 21 maps19_1_36b3) = true := divide 10 pass19_1_36b3RL pass19_1_36b3RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_36b3 : allSteps graph19_1.1 kids19_1_36 (starPaths graph19_1.1 sub19_1_36b3 0xba9875432106 10) maps19_1_36b3 = true := divide 21 pass19_1_36b3L pass19_1_36b3R
  private theorem pass19_1_36b4LL : allSteps graph19_1.1 kids19_1_36 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_36b4 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_36b4)) = true := by decide +kernel
  private theorem pass19_1_36b4LR : allSteps graph19_1.1 kids19_1_36 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_36b4 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_36b4)) = true := by decide +kernel
  private theorem pass19_1_36b4L : allSteps graph19_1.1 kids19_1_36 (List.take 21 (starPaths graph19_1.1 sub19_1_36b4 0xba9875432106 10)) (List.take 21 maps19_1_36b4) = true := divide 10 pass19_1_36b4LL pass19_1_36b4LR
  private theorem pass19_1_36b4RL : allSteps graph19_1.1 kids19_1_36 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b4 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_36b4)) = true := by decide +kernel
  private theorem pass19_1_36b4RR : allSteps graph19_1.1 kids19_1_36 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b4 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_36b4)) = true := by decide +kernel
  private theorem pass19_1_36b4R : allSteps graph19_1.1 kids19_1_36 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b4 0xba9875432106 10)) (List.drop 21 maps19_1_36b4) = true := divide 10 pass19_1_36b4RL pass19_1_36b4RR
  private theorem pass19_1_36b4 : allSteps graph19_1.1 kids19_1_36 (starPaths graph19_1.1 sub19_1_36b4 0xba9875432106 10) maps19_1_36b4 = true := divide 21 pass19_1_36b4L pass19_1_36b4R
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_36b5LL : allSteps graph19_1.1 kids19_1_36 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_36b5 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_36b5)) = true := by decide +kernel
  private theorem pass19_1_36b5LR : allSteps graph19_1.1 kids19_1_36 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_36b5 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_36b5)) = true := by decide +kernel
  private theorem pass19_1_36b5L : allSteps graph19_1.1 kids19_1_36 (List.take 21 (starPaths graph19_1.1 sub19_1_36b5 0xba9875432106 10)) (List.take 21 maps19_1_36b5) = true := divide 10 pass19_1_36b5LL pass19_1_36b5LR
  private theorem pass19_1_36b5RL : allSteps graph19_1.1 kids19_1_36 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b5 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_36b5)) = true := by decide +kernel
  private theorem pass19_1_36b5RR : allSteps graph19_1.1 kids19_1_36 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b5 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_36b5)) = true := by decide +kernel
  private theorem pass19_1_36b5R : allSteps graph19_1.1 kids19_1_36 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b5 0xba9875432106 10)) (List.drop 21 maps19_1_36b5) = true := divide 10 pass19_1_36b5RL pass19_1_36b5RR
  private theorem pass19_1_36b5 : allSteps graph19_1.1 kids19_1_36 (starPaths graph19_1.1 sub19_1_36b5 0xba9875432106 10) maps19_1_36b5 = true := divide 21 pass19_1_36b5L pass19_1_36b5R
  private theorem pass19_1_36b9LL : allSteps graph19_1.1 kids19_1_36 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_36b9 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_36b9)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_36b9LR : allSteps graph19_1.1 kids19_1_36 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_36b9 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_36b9)) = true := by decide +kernel
  private theorem pass19_1_36b9L : allSteps graph19_1.1 kids19_1_36 (List.take 21 (starPaths graph19_1.1 sub19_1_36b9 0xba9875432106 10)) (List.take 21 maps19_1_36b9) = true := divide 10 pass19_1_36b9LL pass19_1_36b9LR
  private theorem pass19_1_36b9RL : allSteps graph19_1.1 kids19_1_36 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b9 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_36b9)) = true := by decide +kernel
  private theorem pass19_1_36b9RR : allSteps graph19_1.1 kids19_1_36 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b9 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_36b9)) = true := by decide +kernel
  private theorem pass19_1_36b9R : allSteps graph19_1.1 kids19_1_36 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b9 0xba9875432106 10)) (List.drop 21 maps19_1_36b9) = true := divide 10 pass19_1_36b9RL pass19_1_36b9RR
  private theorem pass19_1_36b9 : allSteps graph19_1.1 kids19_1_36 (starPaths graph19_1.1 sub19_1_36b9 0xba9875432106 10) maps19_1_36b9 = true := divide 21 pass19_1_36b9L pass19_1_36b9R
  private theorem pass19_1_36b10LL : allSteps graph19_1.1 kids19_1_36 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_36b10 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_36b10)) = true := by decide +kernel
  private theorem pass19_1_36b10LR : allSteps graph19_1.1 kids19_1_36 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_36b10 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_36b10)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_36b10L : allSteps graph19_1.1 kids19_1_36 (List.take 21 (starPaths graph19_1.1 sub19_1_36b10 0xba9875432106 10)) (List.take 21 maps19_1_36b10) = true := divide 10 pass19_1_36b10LL pass19_1_36b10LR
  private theorem pass19_1_36b10RL : allSteps graph19_1.1 kids19_1_36 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b10 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_36b10)) = true := by decide +kernel
  private theorem pass19_1_36b10RR : allSteps graph19_1.1 kids19_1_36 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b10 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_36b10)) = true := by decide +kernel
  private theorem pass19_1_36b10R : allSteps graph19_1.1 kids19_1_36 (List.drop 21 (starPaths graph19_1.1 sub19_1_36b10 0xba9875432106 10)) (List.drop 21 maps19_1_36b10) = true := divide 10 pass19_1_36b10RL pass19_1_36b10RR
  private theorem pass19_1_36b10 : allSteps graph19_1.1 kids19_1_36 (starPaths graph19_1.1 sub19_1_36b10 0xba9875432106 10) maps19_1_36b10 = true := divide 21 pass19_1_36b10L pass19_1_36b10R
  private theorem front19_1_36 : allSteps graph19_1.1 first19_1_36 (starPaths graph19_1.1 s19_1_689 0xba9875432106 1) id19_1_36 = true := by decide +kernel
  theorem branch19_1_36 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_36, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_689 m keys :=
    by apply reduce 0xba9875432106 1 id19_1_36 front19_1_36
       unfold first19_1_36
       exact List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_36b1 pass19_1_36b1 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_36b2 pass19_1_36b2 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_36b3 pass19_1_36b3 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_36b4 pass19_1_36b4 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_36b5 pass19_1_36b5 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_36b9 pass19_1_36b9 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_36b10 pass19_1_36b10 h,(by simp)⟩⟩⟩⟩⟩⟩⟩
  private theorem pass19_1_85 : allSteps graph19_1.1 kids19_1_85 (starPaths graph19_1.1 s19_1_738 0xba9876543210 10) maps19_1_85 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_85 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_85, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_738 m keys :=
    reduce 0xba9876543210 10 maps19_1_85 pass19_1_85 h
  private theorem pass19_1_86 : allSteps graph19_1.1 kids19_1_86 (starPaths graph19_1.1 s19_1_739 0xba9876543210 10) maps19_1_86 = true := by decide +kernel
  theorem branch19_1_86 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_86, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_739 m keys :=
    reduce 0xba9876543210 10 maps19_1_86 pass19_1_86 h
  private theorem pass19_1_87 : allSteps graph19_1.1 kids19_1_87 (starPaths graph19_1.1 s19_1_740 0xba9876543210 10) maps19_1_87 = true := by decide +kernel
  theorem branch19_1_87 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_87, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_740 m keys :=
    reduce 0xba9876543210 10 maps19_1_87 pass19_1_87 h
  private theorem pass19_1_88 : allSteps graph19_1.1 kids19_1_88 (starPaths graph19_1.1 s19_1_741 0xba9876543210 10) maps19_1_88 = true := by decide +kernel
  theorem branch19_1_88 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_88, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_741 m keys :=
    reduce 0xba9876543210 10 maps19_1_88 pass19_1_88 h
  private theorem pass19_1_89 : allSteps graph19_1.1 kids19_1_89 (starPaths graph19_1.1 s19_1_742 0xba9876543210 10) maps19_1_89 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_89 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_89, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_742 m keys :=
    reduce 0xba9876543210 10 maps19_1_89 pass19_1_89 h
  private theorem pass19_1_90 : allSteps graph19_1.1 kids19_1_90 (starPaths graph19_1.1 s19_1_743 0xba9876543210 10) maps19_1_90 = true := by decide +kernel
  theorem branch19_1_90 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_90, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_743 m keys :=
    reduce 0xba9876543210 10 maps19_1_90 pass19_1_90 h
  private theorem pass19_1_91 : allSteps graph19_1.1 kids19_1_91 (starPaths graph19_1.1 s19_1_744 0xba9876543210 10) maps19_1_91 = true := by decide +kernel
  theorem branch19_1_91 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_91, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_744 m keys :=
    reduce 0xba9876543210 10 maps19_1_91 pass19_1_91 h
  private theorem pass19_1_92 : allSteps graph19_1.1 kids19_1_92 (starPaths graph19_1.1 s19_1_745 0xba9876543210 10) maps19_1_92 = true := by decide +kernel
  theorem branch19_1_92 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_92, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_745 m keys :=
    reduce 0xba9876543210 10 maps19_1_92 pass19_1_92 h
  private theorem pass19_1_93 : allSteps graph19_1.1 kids19_1_93 (starPaths graph19_1.1 s19_1_746 0xba9876543210 10) maps19_1_93 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_93 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_93, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_746 m keys :=
    reduce 0xba9876543210 10 maps19_1_93 pass19_1_93 h
  private theorem pass19_1_94 : allSteps graph19_1.1 kids19_1_94 (starPaths graph19_1.1 s19_1_747 0xba9876543210 10) maps19_1_94 = true := by decide +kernel
  theorem branch19_1_94 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_94, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_747 m keys :=
    reduce 0xba9876543210 10 maps19_1_94 pass19_1_94 h
  private theorem pass19_1_95 : allSteps graph19_1.1 kids19_1_95 (starPaths graph19_1.1 s19_1_748 0xba9876543210 10) maps19_1_95 = true := by decide +kernel
  theorem branch19_1_95 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_95, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_748 m keys :=
    reduce 0xba9876543210 10 maps19_1_95 pass19_1_95 h
  private theorem pass19_1_96 : allSteps graph19_1.1 kids19_1_96 (starPaths graph19_1.1 s19_1_749 0xba9876543210 10) maps19_1_96 = true := by decide +kernel
  theorem branch19_1_96 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_96, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_749 m keys :=
    reduce 0xba9876543210 10 maps19_1_96 pass19_1_96 h
  private theorem pass19_1_97 : allSteps graph19_1.1 kids19_1_97 (starPaths graph19_1.1 s19_1_750 0xba9876543210 10) maps19_1_97 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_97 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_97, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_750 m keys :=
    reduce 0xba9876543210 10 maps19_1_97 pass19_1_97 h
  private theorem pass19_1_98 : allSteps graph19_1.1 kids19_1_98 (starPaths graph19_1.1 s19_1_751 0xba9876543210 10) maps19_1_98 = true := by decide +kernel
  theorem branch19_1_98 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_98, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_751 m keys :=
    reduce 0xba9876543210 10 maps19_1_98 pass19_1_98 h
  private theorem pass19_1_99 : allSteps graph19_1.1 kids19_1_99 (starPaths graph19_1.1 s19_1_752 0xba9876543210 10) maps19_1_99 = true := by decide +kernel
  theorem branch19_1_99 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_99, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_752 m keys :=
    reduce 0xba9876543210 10 maps19_1_99 pass19_1_99 h
  private theorem pass19_1_100 : allSteps graph19_1.1 kids19_1_100 (starPaths graph19_1.1 s19_1_753 0xba9876543210 10) maps19_1_100 = true := by decide +kernel
  theorem branch19_1_100 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_100, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_753 m keys :=
    reduce 0xba9876543210 10 maps19_1_100 pass19_1_100 h
  private theorem pass19_1_101 : allSteps graph19_1.1 kids19_1_101 (starPaths graph19_1.1 s19_1_754 0xba9876543210 10) maps19_1_101 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_101 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_101, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_754 m keys :=
    reduce 0xba9876543210 10 maps19_1_101 pass19_1_101 h
  private theorem pass19_1_102 : allSteps graph19_1.1 kids19_1_102 (starPaths graph19_1.1 s19_1_755 0xba9876543210 10) maps19_1_102 = true := by decide +kernel
  theorem branch19_1_102 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_102, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_755 m keys :=
    reduce 0xba9876543210 10 maps19_1_102 pass19_1_102 h
  private theorem pass19_1_103 : allSteps graph19_1.1 kids19_1_103 (starPaths graph19_1.1 s19_1_756 0xba9876543210 10) maps19_1_103 = true := by decide +kernel
  theorem branch19_1_103 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_103, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_756 m keys :=
    reduce 0xba9876543210 10 maps19_1_103 pass19_1_103 h
  private theorem pass19_1_104 : allSteps graph19_1.1 kids19_1_104 (starPaths graph19_1.1 s19_1_757 0xba9876543210 10) maps19_1_104 = true := by decide +kernel
  theorem branch19_1_104 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_104, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_757 m keys :=
    reduce 0xba9876543210 10 maps19_1_104 pass19_1_104 h
  private theorem pass19_1_105 : allSteps graph19_1.1 kids19_1_105 (starPaths graph19_1.1 s19_1_758 0xba8765432109 8) maps19_1_105 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_105 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_105, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_758 m keys :=
    reduce 0xba8765432109 8 maps19_1_105 pass19_1_105 h
  private theorem pass19_1_106 : allSteps graph19_1.1 kids19_1_106 (starPaths graph19_1.1 s19_1_759 0xba8765432109 8) maps19_1_106 = true := by decide +kernel
  theorem branch19_1_106 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_106, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_759 m keys :=
    reduce 0xba8765432109 8 maps19_1_106 pass19_1_106 h
  private theorem pass19_1_107 : allSteps graph19_1.1 kids19_1_107 (starPaths graph19_1.1 s19_1_760 0xba8765432109 8) maps19_1_107 = true := by decide +kernel
  theorem branch19_1_107 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_107, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_760 m keys :=
    reduce 0xba8765432109 8 maps19_1_107 pass19_1_107 h
  private theorem pass19_1_108 : allSteps graph19_1.1 kids19_1_108 (starPaths graph19_1.1 s19_1_761 0xba9876543210 10) maps19_1_108 = true := by decide +kernel
  theorem branch19_1_108 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_108, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_761 m keys :=
    reduce 0xba9876543210 10 maps19_1_108 pass19_1_108 h
  private theorem pass19_1_109 : allSteps graph19_1.1 kids19_1_109 (starPaths graph19_1.1 s19_1_762 0xba9876543210 10) maps19_1_109 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_109 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_109, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_762 m keys :=
    reduce 0xba9876543210 10 maps19_1_109 pass19_1_109 h
  private theorem pass19_1_110 : allSteps graph19_1.1 kids19_1_110 (starPaths graph19_1.1 s19_1_763 0xba9876543210 10) maps19_1_110 = true := by decide +kernel
  theorem branch19_1_110 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_110, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_763 m keys :=
    reduce 0xba9876543210 10 maps19_1_110 pass19_1_110 h
  private theorem pass19_1_111 : allSteps graph19_1.1 kids19_1_111 (starPaths graph19_1.1 s19_1_764 0xba9876543210 10) maps19_1_111 = true := by decide +kernel
  theorem branch19_1_111 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_111, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_764 m keys :=
    reduce 0xba9876543210 10 maps19_1_111 pass19_1_111 h
  private theorem pass19_1_112 : allSteps graph19_1.1 kids19_1_112 (starPaths graph19_1.1 s19_1_765 0xba9876543210 10) maps19_1_112 = true := by decide +kernel
  theorem branch19_1_112 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_112, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_765 m keys :=
    reduce 0xba9876543210 10 maps19_1_112 pass19_1_112 h
  private theorem pass19_1_113 : allSteps graph19_1.1 kids19_1_113 (starPaths graph19_1.1 s19_1_766 0xba9876543210 10) maps19_1_113 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_113 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_113, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_766 m keys :=
    reduce 0xba9876543210 10 maps19_1_113 pass19_1_113 h
  private theorem pass19_1_114 : allSteps graph19_1.1 kids19_1_114 (starPaths graph19_1.1 s19_1_767 0xba8765432109 8) maps19_1_114 = true := by decide +kernel
  theorem branch19_1_114 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_114, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_767 m keys :=
    reduce 0xba8765432109 8 maps19_1_114 pass19_1_114 h
  private theorem pass19_1_115 : allSteps graph19_1.1 kids19_1_115 (starPaths graph19_1.1 s19_1_768 0xba8765432109 8) maps19_1_115 = true := by decide +kernel
  theorem branch19_1_115 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_115, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_768 m keys :=
    reduce 0xba8765432109 8 maps19_1_115 pass19_1_115 h
  private theorem pass19_1_116 : allSteps graph19_1.1 kids19_1_116 (starPaths graph19_1.1 s19_1_769 0xba9876543210 10) maps19_1_116 = true := by decide +kernel
  theorem branch19_1_116 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_116, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_769 m keys :=
    reduce 0xba9876543210 10 maps19_1_116 pass19_1_116 h
  private theorem pass19_1_117 : allSteps graph19_1.1 kids19_1_117 (starPaths graph19_1.1 s19_1_770 0xba9876543210 10) maps19_1_117 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_117 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_117, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_770 m keys :=
    reduce 0xba9876543210 10 maps19_1_117 pass19_1_117 h
  private theorem pass19_1_118 : allSteps graph19_1.1 kids19_1_118 (starPaths graph19_1.1 s19_1_771 0xba8765432109 8) maps19_1_118 = true := by decide +kernel
  theorem branch19_1_118 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_118, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_771 m keys :=
    reduce 0xba8765432109 8 maps19_1_118 pass19_1_118 h
  private theorem pass19_1_119 : allSteps graph19_1.1 kids19_1_119 (starPaths graph19_1.1 s19_1_772 0xba8765432109 8) maps19_1_119 = true := by decide +kernel
  theorem branch19_1_119 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_119, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_772 m keys :=
    reduce 0xba8765432109 8 maps19_1_119 pass19_1_119 h
  private theorem pass19_1_120 : allSteps graph19_1.1 kids19_1_120 (starPaths graph19_1.1 s19_1_773 0xba8765432109 8) maps19_1_120 = true := by decide +kernel
  theorem branch19_1_120 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_120, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_773 m keys :=
    reduce 0xba8765432109 8 maps19_1_120 pass19_1_120 h
  private theorem pass19_1_121 : allSteps graph19_1.1 kids19_1_121 (starPaths graph19_1.1 s19_1_774 0xba8765432109 8) maps19_1_121 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_121 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_121, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_774 m keys :=
    reduce 0xba8765432109 8 maps19_1_121 pass19_1_121 h
  private theorem pass19_1_122 : allSteps graph19_1.1 kids19_1_122 (starPaths graph19_1.1 s19_1_775 0xba8765432109 8) maps19_1_122 = true := by decide +kernel
  theorem branch19_1_122 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_122, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_775 m keys :=
    reduce 0xba8765432109 8 maps19_1_122 pass19_1_122 h
  private theorem pass19_1_123 : allSteps graph19_1.1 kids19_1_123 (starPaths graph19_1.1 s19_1_776 0xba9876543210 10) maps19_1_123 = true := by decide +kernel
  theorem branch19_1_123 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_123, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_776 m keys :=
    reduce 0xba9876543210 10 maps19_1_123 pass19_1_123 h
  private theorem pass19_1_124 : allSteps graph19_1.1 kids19_1_124 (starPaths graph19_1.1 s19_1_777 0xba9876543210 10) maps19_1_124 = true := by decide +kernel
  theorem branch19_1_124 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_124, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_777 m keys :=
    reduce 0xba9876543210 10 maps19_1_124 pass19_1_124 h
  private theorem pass19_1_125 : allSteps graph19_1.1 kids19_1_125 (starPaths graph19_1.1 s19_1_778 0xba8765432109 8) maps19_1_125 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_125 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_125, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_778 m keys :=
    reduce 0xba8765432109 8 maps19_1_125 pass19_1_125 h
  private theorem pass19_1_126 : allSteps graph19_1.1 kids19_1_126 (starPaths graph19_1.1 s19_1_779 0xba8765432109 8) maps19_1_126 = true := by decide +kernel
  theorem branch19_1_126 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_126, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_779 m keys :=
    reduce 0xba8765432109 8 maps19_1_126 pass19_1_126 h
  private theorem pass19_1_127 : allSteps graph19_1.1 kids19_1_127 (starPaths graph19_1.1 s19_1_780 0xba8765432109 8) maps19_1_127 = true := by decide +kernel
  theorem branch19_1_127 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_127, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_780 m keys :=
    reduce 0xba8765432109 8 maps19_1_127 pass19_1_127 h
  private theorem pass19_1_128b1LL : allSteps graph19_1.1 kids19_1_128 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_128b1 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_128b1)) = true := by decide +kernel
  private theorem pass19_1_128b1LR : allSteps graph19_1.1 kids19_1_128 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_128b1 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_128b1)) = true := by decide +kernel
  private theorem pass19_1_128b1L : allSteps graph19_1.1 kids19_1_128 (List.take 21 (starPaths graph19_1.1 sub19_1_128b1 0xba9875432106 10)) (List.take 21 maps19_1_128b1) = true := divide 10 pass19_1_128b1LL pass19_1_128b1LR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_128b1RL : allSteps graph19_1.1 kids19_1_128 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_128b1 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_128b1)) = true := by decide +kernel
  private theorem pass19_1_128b1RR : allSteps graph19_1.1 kids19_1_128 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_128b1 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_128b1)) = true := by decide +kernel
  private theorem pass19_1_128b1R : allSteps graph19_1.1 kids19_1_128 (List.drop 21 (starPaths graph19_1.1 sub19_1_128b1 0xba9875432106 10)) (List.drop 21 maps19_1_128b1) = true := divide 10 pass19_1_128b1RL pass19_1_128b1RR
  private theorem pass19_1_128b1 : allSteps graph19_1.1 kids19_1_128 (starPaths graph19_1.1 sub19_1_128b1 0xba9875432106 10) maps19_1_128b1 = true := divide 21 pass19_1_128b1L pass19_1_128b1R
  private theorem pass19_1_128b2LL : allSteps graph19_1.1 kids19_1_128 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_128b2 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_128b2)) = true := by decide +kernel
  private theorem pass19_1_128b2LR : allSteps graph19_1.1 kids19_1_128 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_128b2 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_128b2)) = true := by decide +kernel
  private theorem pass19_1_128b2L : allSteps graph19_1.1 kids19_1_128 (List.take 21 (starPaths graph19_1.1 sub19_1_128b2 0xba9875432106 10)) (List.take 21 maps19_1_128b2) = true := divide 10 pass19_1_128b2LL pass19_1_128b2LR
  private theorem pass19_1_128b2RL : allSteps graph19_1.1 kids19_1_128 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_128b2 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_128b2)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_128b2RR : allSteps graph19_1.1 kids19_1_128 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_128b2 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_128b2)) = true := by decide +kernel
  private theorem pass19_1_128b2R : allSteps graph19_1.1 kids19_1_128 (List.drop 21 (starPaths graph19_1.1 sub19_1_128b2 0xba9875432106 10)) (List.drop 21 maps19_1_128b2) = true := divide 10 pass19_1_128b2RL pass19_1_128b2RR
  private theorem pass19_1_128b2 : allSteps graph19_1.1 kids19_1_128 (starPaths graph19_1.1 sub19_1_128b2 0xba9875432106 10) maps19_1_128b2 = true := divide 21 pass19_1_128b2L pass19_1_128b2R
  private theorem pass19_1_128b3LL : allSteps graph19_1.1 kids19_1_128 (List.take 10 (List.take 20 (starPaths graph19_1.1 sub19_1_128b3 0xba9875432106 10))) (List.take 10 (List.take 20 maps19_1_128b3)) = true := by decide +kernel
  private theorem pass19_1_128b3LR : allSteps graph19_1.1 kids19_1_128 (List.drop 10 (List.take 20 (starPaths graph19_1.1 sub19_1_128b3 0xba9875432106 10))) (List.drop 10 (List.take 20 maps19_1_128b3)) = true := by decide +kernel
  private theorem pass19_1_128b3L : allSteps graph19_1.1 kids19_1_128 (List.take 20 (starPaths graph19_1.1 sub19_1_128b3 0xba9875432106 10)) (List.take 20 maps19_1_128b3) = true := divide 10 pass19_1_128b3LL pass19_1_128b3LR
  private theorem pass19_1_128b3RL : allSteps graph19_1.1 kids19_1_128 (List.take 10 (List.drop 20 (starPaths graph19_1.1 sub19_1_128b3 0xba9875432106 10))) (List.take 10 (List.drop 20 maps19_1_128b3)) = true := by decide +kernel
  private theorem pass19_1_128b3RR : allSteps graph19_1.1 kids19_1_128 (List.drop 10 (List.drop 20 (starPaths graph19_1.1 sub19_1_128b3 0xba9875432106 10))) (List.drop 10 (List.drop 20 maps19_1_128b3)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_128b3R : allSteps graph19_1.1 kids19_1_128 (List.drop 20 (starPaths graph19_1.1 sub19_1_128b3 0xba9875432106 10)) (List.drop 20 maps19_1_128b3) = true := divide 10 pass19_1_128b3RL pass19_1_128b3RR
  private theorem pass19_1_128b3 : allSteps graph19_1.1 kids19_1_128 (starPaths graph19_1.1 sub19_1_128b3 0xba9875432106 10) maps19_1_128b3 = true := divide 20 pass19_1_128b3L pass19_1_128b3R
  private theorem pass19_1_128b4LL : allSteps graph19_1.1 kids19_1_128 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_128b4 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_128b4)) = true := by decide +kernel
  private theorem pass19_1_128b4LR : allSteps graph19_1.1 kids19_1_128 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_128b4 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_128b4)) = true := by decide +kernel
  private theorem pass19_1_128b4L : allSteps graph19_1.1 kids19_1_128 (List.take 21 (starPaths graph19_1.1 sub19_1_128b4 0xba9875432106 10)) (List.take 21 maps19_1_128b4) = true := divide 10 pass19_1_128b4LL pass19_1_128b4LR
  private theorem pass19_1_128b4RL : allSteps graph19_1.1 kids19_1_128 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_128b4 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_128b4)) = true := by decide +kernel
  private theorem pass19_1_128b4RR : allSteps graph19_1.1 kids19_1_128 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_128b4 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_128b4)) = true := by decide +kernel
  private theorem pass19_1_128b4R : allSteps graph19_1.1 kids19_1_128 (List.drop 21 (starPaths graph19_1.1 sub19_1_128b4 0xba9875432106 10)) (List.drop 21 maps19_1_128b4) = true := divide 10 pass19_1_128b4RL pass19_1_128b4RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_128b4 : allSteps graph19_1.1 kids19_1_128 (starPaths graph19_1.1 sub19_1_128b4 0xba9875432106 10) maps19_1_128b4 = true := divide 21 pass19_1_128b4L pass19_1_128b4R
  private theorem pass19_1_128b8LL : allSteps graph19_1.1 kids19_1_128 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_128b8 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_128b8)) = true := by decide +kernel
  private theorem pass19_1_128b8LR : allSteps graph19_1.1 kids19_1_128 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_128b8 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_128b8)) = true := by decide +kernel
  private theorem pass19_1_128b8L : allSteps graph19_1.1 kids19_1_128 (List.take 21 (starPaths graph19_1.1 sub19_1_128b8 0xba9875432106 10)) (List.take 21 maps19_1_128b8) = true := divide 10 pass19_1_128b8LL pass19_1_128b8LR
  private theorem pass19_1_128b8RL : allSteps graph19_1.1 kids19_1_128 (List.take 11 (List.drop 21 (starPaths graph19_1.1 sub19_1_128b8 0xba9875432106 10))) (List.take 11 (List.drop 21 maps19_1_128b8)) = true := by decide +kernel
  private theorem pass19_1_128b8RR : allSteps graph19_1.1 kids19_1_128 (List.drop 11 (List.drop 21 (starPaths graph19_1.1 sub19_1_128b8 0xba9875432106 10))) (List.drop 11 (List.drop 21 maps19_1_128b8)) = true := by decide +kernel
  private theorem pass19_1_128b8R : allSteps graph19_1.1 kids19_1_128 (List.drop 21 (starPaths graph19_1.1 sub19_1_128b8 0xba9875432106 10)) (List.drop 21 maps19_1_128b8) = true := divide 11 pass19_1_128b8RL pass19_1_128b8RR
  private theorem pass19_1_128b8 : allSteps graph19_1.1 kids19_1_128 (starPaths graph19_1.1 sub19_1_128b8 0xba9875432106 10) maps19_1_128b8 = true := divide 21 pass19_1_128b8L pass19_1_128b8R
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_128b9LL : allSteps graph19_1.1 kids19_1_128 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_128b9 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_128b9)) = true := by decide +kernel
  private theorem pass19_1_128b9LR : allSteps graph19_1.1 kids19_1_128 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_128b9 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_128b9)) = true := by decide +kernel
  private theorem pass19_1_128b9L : allSteps graph19_1.1 kids19_1_128 (List.take 21 (starPaths graph19_1.1 sub19_1_128b9 0xba9875432106 10)) (List.take 21 maps19_1_128b9) = true := divide 10 pass19_1_128b9LL pass19_1_128b9LR
  private theorem pass19_1_128b9RL : allSteps graph19_1.1 kids19_1_128 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_128b9 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_128b9)) = true := by decide +kernel
  private theorem pass19_1_128b9RR : allSteps graph19_1.1 kids19_1_128 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_128b9 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_128b9)) = true := by decide +kernel
  private theorem pass19_1_128b9R : allSteps graph19_1.1 kids19_1_128 (List.drop 21 (starPaths graph19_1.1 sub19_1_128b9 0xba9875432106 10)) (List.drop 21 maps19_1_128b9) = true := divide 10 pass19_1_128b9RL pass19_1_128b9RR
  private theorem pass19_1_128b9 : allSteps graph19_1.1 kids19_1_128 (starPaths graph19_1.1 sub19_1_128b9 0xba9875432106 10) maps19_1_128b9 = true := divide 21 pass19_1_128b9L pass19_1_128b9R
  private theorem pass19_1_128b10LL : allSteps graph19_1.1 kids19_1_128 (List.take 10 (List.take 20 (starPaths graph19_1.1 sub19_1_128b10 0xba9875432106 10))) (List.take 10 (List.take 20 maps19_1_128b10)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_128b10LR : allSteps graph19_1.1 kids19_1_128 (List.drop 10 (List.take 20 (starPaths graph19_1.1 sub19_1_128b10 0xba9875432106 10))) (List.drop 10 (List.take 20 maps19_1_128b10)) = true := by decide +kernel
  private theorem pass19_1_128b10L : allSteps graph19_1.1 kids19_1_128 (List.take 20 (starPaths graph19_1.1 sub19_1_128b10 0xba9875432106 10)) (List.take 20 maps19_1_128b10) = true := divide 10 pass19_1_128b10LL pass19_1_128b10LR
  private theorem pass19_1_128b10RL : allSteps graph19_1.1 kids19_1_128 (List.take 10 (List.drop 20 (starPaths graph19_1.1 sub19_1_128b10 0xba9875432106 10))) (List.take 10 (List.drop 20 maps19_1_128b10)) = true := by decide +kernel
  private theorem pass19_1_128b10RR : allSteps graph19_1.1 kids19_1_128 (List.drop 10 (List.drop 20 (starPaths graph19_1.1 sub19_1_128b10 0xba9875432106 10))) (List.drop 10 (List.drop 20 maps19_1_128b10)) = true := by decide +kernel
  private theorem pass19_1_128b10R : allSteps graph19_1.1 kids19_1_128 (List.drop 20 (starPaths graph19_1.1 sub19_1_128b10 0xba9875432106 10)) (List.drop 20 maps19_1_128b10) = true := divide 10 pass19_1_128b10RL pass19_1_128b10RR
  private theorem pass19_1_128b10 : allSteps graph19_1.1 kids19_1_128 (starPaths graph19_1.1 sub19_1_128b10 0xba9875432106 10) maps19_1_128b10 = true := divide 20 pass19_1_128b10L pass19_1_128b10R
  private theorem front19_1_128 : allSteps graph19_1.1 first19_1_128 (starPaths graph19_1.1 s19_1_781 0xba9875432106 1) id19_1_128 = true := by decide +kernel
  theorem branch19_1_128 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_128, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_781 m keys :=
    by apply reduce 0xba9875432106 1 id19_1_128 front19_1_128
       unfold first19_1_128
       exact List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_128b1 pass19_1_128b1 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_128b2 pass19_1_128b2 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_128b3 pass19_1_128b3 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_128b4 pass19_1_128b4 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_128b8 pass19_1_128b8 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_128b9 pass19_1_128b9 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_128b10 pass19_1_128b10 h,(by simp)⟩⟩⟩⟩⟩⟩⟩
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps19_1g3 : List Nat := [0x78956948b46737a35828a27b24523616a15714913b09a06805b034012,0x68957947845b38a36727a25824623b17b16a14913509a08b056034012,0x67958947845b37a36828a25724623b17b16a14913509a08b056034012,0x67958948b45737836a28a27b24623517a15614913b09a06805b034012,0x78956748b46937a35828a27b24523616a15914713b09a06805b034012,0x78956746945838a37b28b26a24723517a15914b13609a06805b034012,0x78a68947945b36735826a25724823b17b15914613a09a08b056034012,0x78a68947945837b35628b26a25723416715914b13a09a05b046038012,0x78a67948945b36835726a25824723b17b15914613a09a08b056034012,0x78a67948945738b35627b25824623a16a15914b13709a06805b034012,0x67957848945638a37b28b26a24723517a15914b13609a06805b034012,0x78a58947945638b36727b26a24823516915714b13a09a06805b034012,0x58956748b47937836a28a27b24623517a16914513b09a06805b034012,0x78a58946945738b36727b26a24823517915614b13a09a06805b034012,0x67a58947846938b35728a27b24523617915614b13a09a06805b034012,0x78a58946945738b36727b25624823a17916a14b13509a06805b034012,0x78a56948945738b36727b25824623a17916a14b13509a06805b034012,0x58956747846938a37b28b27a24523617916a14b13509a06805b034012,0x57856948946738a37b28b27a24523617916a14b13509a06805b034012,0x58956747846938b37a28a27b24523617916a14b13509a06805b034012,0x57856948946738b37a28a27b24523617916a14b13509a06805b034012,0x78967a46845937b35828b25624723a19a15714b13608a06905b034012,0x67a58948b47937835627b26824523a19a15714613b08a06905b034012,0x78956846745938b37a27b26a24823519a15714b13608a06905b034012,0x67858947945638b37a27b26a24823519a15714b13608a06905b034012,0x67858948b47937a35627b26a24523819a15714613b08a06905b034012,0x78a56948b47936835727b26a25823419a16714513b08905b04603a012,0x78a67946845937b35828b25624723a19a15714b13608906a05b034012,0x78a57948b46936735827b26824523a19a15614713b08906a05b034012,0x78a56948b47936835727b25824623a19a16714513b08906a05b034012,0x78a56947946837b35828b26724523a19a15714b13608906a05b034012,0x78a56948b47936735827b26824523a19a15714613b08906a05b034012,0x67956847845938a37b28b27a24623519a15714b13608906a05b034012,0x67856947945838a37b28b27a24623519a15714b13608906a05b034012,0x67957848b45937a36828a27b24623519a15614713b08906a05b034012,0x67956847845938b37a28a27b24623519a15714b13608906a05b034012,0x67857948b46937a35828a27b24523619a15614713b08906a05b034012,0x57856948b47937a36828a27b24623519a16714513b08906a05b034012,0x67856947945838b37a28a27b24623519a15714b13608906a05b034012,0x67856948b47937a35828a27b24523619a15714613b08906a05b034012,0x78a69a58947945b36734826825723b17b14613512a08b05603a024019,0x78969a56748b45935834727b26823a17a14613b12508a05b036024019,0x78969a56746845938b34727b25823a17a14b13512608a05b036024019,0x78969a48b45736735828a27b25623417a15914613b06805b04903a012,0x78969a56748b35834728a27b24523617a15914613b06805b04903a012,0x78969a56748b35834727b26824523a17a15914613b08a05b049036012,0x78969a46845737b35828b27a25623416715914b13a08a05b049036012,0x78969a56845737b34828b27a24623516715914b13a08a05b049036012,0x69a67858945737b34828b27a24623517915614b13a08a05b049036012,0x69a67858945737b35634828b27a24617914b13a12508a05b049023016,0x78a69a56746845938b34727b25823617914b13512a08905b03a024016,0x78a69a56846745937b34828b25723617914b13512a08905b03a024016,0x69a67857948b35834728a27b24523617a15614913b08905b04603a012,0x69a67857948b45635834728a27b23617a14913b12508905b03a024016,0x79a58948b46737835627b26824523a16a15714913b08a06905b034012,0x79a57848946738b35627b26824523a16a15914b13708a06905b034012,0x79a67848945738b35627b25824623a16a15914b13708a06905b034012,0x79a56847845938b36728a27b24623516915714b13a08906a05b034012]
theorem sub19_1g3 : reps19_1g3 ⊆ reps19_1g3 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_57 : Remainder graph19_1.1 s19_1_57 19 reps19_1g3 :=
    close reps19_1g3 [x14] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_58 : Remainder graph19_1.1 s19_1_58 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_59 : Remainder graph19_1.1 s19_1_59 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_60 : Remainder graph19_1.1 s19_1_60 19 reps19_1g3 :=
    close reps19_1g3 [x14] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_61 : Remainder graph19_1.1 s19_1_61 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_62 : Remainder graph19_1.1 s19_1_62 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_63 : Remainder graph19_1.1 s19_1_63 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_64 : Remainder graph19_1.1 s19_1_64 19 reps19_1g3 :=
    close reps19_1g3 [x8,x0,x1,x2,x11,x12,x13,x23,x25,x31,x34,x40,x46,x47,x57,x60] [941250857148971991643713909669896,941232288030604661272566038396934] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_65 : Remainder graph19_1.1 s19_1_65 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_66 : Remainder graph19_1.1 s19_1_66 19 reps19_1g3 :=
    close reps19_1g3 [x13,x18,x25,x31,x33,x34,x40,x48] [946133302881316060176573356064769] sub19_1g3 (by decide +kernel)
  theorem end19_1_67 : Remainder graph19_1.1 s19_1_67 19 reps19_1g3 :=
    close reps19_1g3 [x11,x13,x23,x31,x33,x40,x60] [941232288030604661272566038396929] sub19_1g3 (by decide +kernel)
  theorem end19_1_68 : Remainder graph19_1.1 s19_1_68 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_69 : Remainder graph19_1.1 s19_1_69 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_70 : Remainder graph19_1.1 s19_1_70 19 reps19_1g3 :=
    close reps19_1g3 [x13,x18,x26,x31,x33,x34,x40,x48] [946133302881316060176573356064770] sub19_1g3 (by decide +kernel)
  theorem end19_1_71 : Remainder graph19_1.1 s19_1_71 19 reps19_1g3 :=
    close reps19_1g3 [x11,x13,x23,x31,x34,x40,x57] [941250857131263117332936633991170] sub19_1g3 (by decide +kernel)
  theorem end19_1_72 : Remainder graph19_1.1 s19_1_72 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_73 : Remainder graph19_1.1 s19_1_73 19 reps19_1g3 :=
    close reps19_1g3 [x2,x0,x1,x3,x4,x11,x13,x14] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_74 : Remainder graph19_1.1 s19_1_74 19 reps19_1g3 :=
    close reps19_1g3 [x2,x0,x1,x3,x4,x11,x13,x14] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_75 : Remainder graph19_1.1 s19_1_75 19 reps19_1g3 :=
    close reps19_1g3 [x1,x0,x2,x3,x4,x11,x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_76 : Remainder graph19_1.1 s19_1_76 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_77 : Remainder graph19_1.1 s19_1_77 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_78 : Remainder graph19_1.1 s19_1_78 19 reps19_1g3 :=
    close reps19_1g3 [x14] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_79 : Remainder graph19_1.1 s19_1_79 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_80 : Remainder graph19_1.1 s19_1_80 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_81 : Remainder graph19_1.1 s19_1_81 19 reps19_1g3 :=
    close reps19_1g3 [x14] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_82 : Remainder graph19_1.1 s19_1_82 19 reps19_1g3 :=
    close reps19_1g3 [x40,x0,x1,x2,x11,x12] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_83 : Remainder graph19_1.1 s19_1_83 19 reps19_1g3 :=
    close reps19_1g3 [x40,x3,x1,x14,x11,x12,x47,x56] [941250857148971991643713909669928] sub19_1g3 (by decide +kernel)
  theorem end19_1_84 : Remainder graph19_1.1 s19_1_84 19 reps19_1g3 :=
    close reps19_1g3 [x41,x3,x2,x14,x11,x12,x46,x56] [946151871999683390547705184124968] sub19_1g3 (by decide +kernel)
  theorem end19_1_85 : Remainder graph19_1.1 s19_1_85 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_86 : Remainder graph19_1.1 s19_1_86 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_87 : Remainder graph19_1.1 s19_1_87 19 reps19_1g3 :=
    close reps19_1g3 [x2,x0,x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_88 : Remainder graph19_1.1 s19_1_88 19 reps19_1g3 :=
    close reps19_1g3 [x2,x0,x13] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_89 : Remainder graph19_1.1 s19_1_89 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_90 : Remainder graph19_1.1 s19_1_90 19 reps19_1g3 :=
    close reps19_1g3 [x13] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_364 : Remainder graph19_1.1 s19_1_364 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x7,x11,x12,x14,x16,x21,x22,x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_365 : Remainder graph19_1.1 s19_1_365 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x12,x14,x16,x21,x23,x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_366 : Remainder graph19_1.1 s19_1_366 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x12,x14,x16,x21,x22,x31,x34,x38,x40,x46,x57,x60] [946133298365553110932459077255223,946151871981974516236943951659065] sub19_1g3 (by decide +kernel)
  theorem end19_1_367 : Remainder graph19_1.1 s19_1_367 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x7,x11,x12,x14,x16,x21,x22] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_368 : Remainder graph19_1.1 s19_1_368 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x12,x14,x16,x21,x22,x38,x46,x60] [946133298365553110932459077255224] sub19_1g3 (by decide +kernel)
  theorem end19_1_369 : Remainder graph19_1.1 s19_1_369 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x7,x12,x14,x16,x21,x23] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_370 : Remainder graph19_1.1 s19_1_370 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x12,x14,x21] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_371 : Remainder graph19_1.1 s19_1_371 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x12,x14,x16,x22,x23,x25] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_372 : Remainder graph19_1.1 s19_1_372 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x12,x14,x16,x22,x23,x25,x30,x31] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_373 : Remainder graph19_1.1 s19_1_373 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x12,x14,x16,x22,x23,x25] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_374 : Remainder graph19_1.1 s19_1_374 19 reps19_1g3 :=
    close reps19_1g3 [x7,x0,x1,x2,x11,x12,x14,x18,x21,x22,x30,x38,x46,x56] [946133298365553110932459077255184] sub19_1g3 (by decide +kernel)
  theorem end19_1_375 : Remainder graph19_1.1 s19_1_375 19 reps19_1g3 :=
    close reps19_1g3 [x14,x11,x21] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_376 : Remainder graph19_1.1 s19_1_376 19 reps19_1g3 :=
    close reps19_1g3 [x11,x12,x22,x34,x42,x47,x57] [941250852615500168088854441607177] sub19_1g3 (by decide +kernel)
  theorem end19_1_377 : Remainder graph19_1.1 s19_1_377 19 reps19_1g3 :=
    close reps19_1g3 [x21,x12,x18,x22,x41,x56,x48] [946133298365553110932459077255177] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_378 : Remainder graph19_1.1 s19_1_378 19 reps19_1g3 :=
    close reps19_1g3 [x1,x0,x2,x3,x7,x11,x12,x14,x18,x21,x23,x25,x30,x38,x40,x46,x56,x60] [946133298365553110932459077255183,941232283497132837717706570334215] sub19_1g3 (by decide +kernel)
  theorem end19_1_379 : Remainder graph19_1.1 s19_1_379 19 reps19_1g3 :=
    close reps19_1g3 [x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_380 : Remainder graph19_1.1 s19_1_380 19 reps19_1g3 :=
    close reps19_1g3 [x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_381 : Remainder graph19_1.1 s19_1_381 19 reps19_1g3 :=
    close reps19_1g3 [x1,x0,x2,x3,x7,x11,x12,x14,x18,x22,x23,x25,x30,x31,x34,x40,x46,x57,x60] [946133298365553110932459077255188,946133298347844236621697844789266,941250857148971991643713909669898,946013222698091061987637909782564] sub19_1g3 (by decide +kernel)
  theorem end19_1_382 : Remainder graph19_1.1 s19_1_382 19 reps19_1g3 :=
    close reps19_1g3 [x1,x0,x2,x3,x7,x11,x12,x14,x18,x22,x23,x25,x30,x34,x40,x46,x60] [946133298365553110932459077255187,946133298347844236621697844789265,946013222698091061987637909782567] sub19_1g3 (by decide +kernel)
  theorem end19_1_383 : Remainder graph19_1.1 s19_1_383 19 reps19_1g3 :=
    close reps19_1g3 [x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_384 : Remainder graph19_1.1 s19_1_384 19 reps19_1g3 :=
    close reps19_1g3 [x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_385 : Remainder graph19_1.1 s19_1_385 19 reps19_1g3 :=
    close reps19_1g3 [x7,x0,x1,x2,x11,x12,x16,x21,x22,x30] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_386 : Remainder graph19_1.1 s19_1_386 19 reps19_1g3 :=
    close reps19_1g3 [x16,x11,x23] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_387 : Remainder graph19_1.1 s19_1_387 19 reps19_1g3 :=
    close reps19_1g3 [x11,x12] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_388 : Remainder graph19_1.1 s19_1_388 19 reps19_1g3 :=
    close reps19_1g3 [x12,x18,x21,x22] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_389 : Remainder graph19_1.1 s19_1_389 19 reps19_1g3 :=
    close reps19_1g3 [x12,x11,x23] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_390 : Remainder graph19_1.1 s19_1_390 19 reps19_1g3 :=
    close reps19_1g3 [x12,x18] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_391 : Remainder graph19_1.1 s19_1_391 19 reps19_1g3 :=
    close reps19_1g3 [x1,x0,x2,x3,x7,x11,x12,x16,x18,x22,x23,x25,x30,x31,x34,x40] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_392 : Remainder graph19_1.1 s19_1_392 19 reps19_1g3 :=
    close reps19_1g3 [x1,x0,x2,x3,x7,x11,x12,x16,x18,x23] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_393 : Remainder graph19_1.1 s19_1_393 19 reps19_1g3 :=
    close reps19_1g3 [x1,x0,x2,x3,x7,x11,x12,x16,x22,x23,x25,x30] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_394 : Remainder graph19_1.1 s19_1_394 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x14,x16,x18,x21,x22,x30,x31,x40,x46,x60] [946013222698091061987637909782556] sub19_1g3 (by decide +kernel)
  theorem end19_1_395 : Remainder graph19_1.1 s19_1_395 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x14,x16,x18,x21,x22,x23,x30,x31,x40,x46,x56,x60] [946151871999683390547705184124958,946013222698091061987637909782559] sub19_1g3 (by decide +kernel)
  theorem end19_1_396 : Remainder graph19_1.1 s19_1_396 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x14,x16,x18,x21,x22,x30,x31,x34,x38,x47,x57] [941389501899383622338160483483651] sub19_1g3 (by decide +kernel)
  theorem end19_1_397 : Remainder graph19_1.1 s19_1_397 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x14,x16,x18,x21,x22,x25,x30,x31,x38,x46,x47,x56,x60] [946151871999683390547705184124955,941389501899383622338160483483682,941250852615500168088854441607203] sub19_1g3 (by decide +kernel)
  theorem end19_1_398 : Remainder graph19_1.1 s19_1_398 19 reps19_1g3 :=
    close reps19_1g3 [x14,x11,x21] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_399 : Remainder graph19_1.1 s19_1_399 19 reps19_1g3 :=
    close reps19_1g3 [x22] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_400 : Remainder graph19_1.1 s19_1_400 19 reps19_1g3 :=
    close reps19_1g3 [x22,x18,x14,x16,x25,x31] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_401 : Remainder graph19_1.1 s19_1_401 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x14,x16,x18,x21,x23,x25,x30,x34,x38,x40] [946151871999683390547705184124961] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_402 : Remainder graph19_1.1 s19_1_402 19 reps19_1g3 :=
    close reps19_1g3 [x30,x11,x14,x16,x23,x25] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_403 : Remainder graph19_1.1 s19_1_403 19 reps19_1g3 :=
    close reps19_1g3 [x30,x18,x14,x16,x21,x23,x41,x60] [941250857148971991643713909669920] sub19_1g3 (by decide +kernel)
  theorem end19_1_404 : Remainder graph19_1.1 s19_1_404 19 reps19_1g3 :=
    close reps19_1g3 [x34,x18,x14,x16,x21,x25,x41,x42] [946151871999683390547705184124960] sub19_1g3 (by decide +kernel)
  theorem end19_1_405 : Remainder graph19_1.1 s19_1_405 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x14,x16,x21,x23,x25] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_406 : Remainder graph19_1.1 s19_1_406 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x12,x14,x16,x21,x22,x23,x25] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_407 : Remainder graph19_1.1 s19_1_407 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x12,x14,x16,x18,x21,x22,x23,x25,x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_408 : Remainder graph19_1.1 s19_1_408 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x12,x14,x16,x18,x21,x22,x23,x25,x30,x38] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_409 : Remainder graph19_1.1 s19_1_409 19 reps19_1g3 :=
    close reps19_1g3 [x30] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_410 : Remainder graph19_1.1 s19_1_410 19 reps19_1g3 :=
    close reps19_1g3 [x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_411 : Remainder graph19_1.1 s19_1_411 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x12,x14,x16,x18,x21,x22,x23,x25,x31,x34,x38,x40,x60] [946151871981974516236943951659046,941240953610847377624942547959820,946013222698091061987637909782557,946013222698091061987637909782565] sub19_1g3 (by decide +kernel)
  theorem end19_1_412 : Remainder graph19_1.1 s19_1_412 19 reps19_1g3 :=
    close reps19_1g3 [x14,x16,x21,x23] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_413 : Remainder graph19_1.1 s19_1_413 19 reps19_1g3 :=
    close reps19_1g3 [x14,x16,x22,x23,x25] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_414 : Remainder graph19_1.1 s19_1_414 19 reps19_1g3 :=
    close reps19_1g3 [x7,x0,x1,x2,x11,x12,x14,x18,x21,x22,x23,x40,x41,x46,x47,x56,x57] [946133298365553110932459077255179,941250852615500168088854441607182] sub19_1g3 (by decide +kernel)
  theorem end19_1_415 : Remainder graph19_1.1 s19_1_415 19 reps19_1g3 :=
    close reps19_1g3 [x3,x0,x1,x2,x7,x11,x12,x14,x18,x21,x23,x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_416 : Remainder graph19_1.1 s19_1_416 19 reps19_1g3 :=
    close reps19_1g3 [x3,x0,x1,x2,x7,x11,x12,x14,x18,x21,x23,x31] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_417 : Remainder graph19_1.1 s19_1_417 19 reps19_1g3 :=
    close reps19_1g3 [x3,x0,x1,x2,x7,x11,x12,x14,x18,x21,x25,x30,x40,x46,x60] [946013222698091061987637909782553] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_418 : Remainder graph19_1.1 s19_1_418 19 reps19_1g3 :=
    close reps19_1g3 [x11,x14,x28,x36] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_419 : Remainder graph19_1.1 s19_1_419 19 reps19_1g3 :=
    close reps19_1g3 [x11] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_420 : Remainder graph19_1.1 s19_1_420 19 reps19_1g3 :=
    close reps19_1g3 [x11] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_421 : Remainder graph19_1.1 s19_1_421 19 reps19_1g3 :=
    close reps19_1g3 [x21] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_422 : Remainder graph19_1.1 s19_1_422 19 reps19_1g3 :=
    close reps19_1g3 [x3,x0,x1,x2,x7,x11,x12,x18,x21] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_423 : Remainder graph19_1.1 s19_1_423 19 reps19_1g3 :=
    close reps19_1g3 [x12] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_424 : Remainder graph19_1.1 s19_1_424 19 reps19_1g3 :=
    close reps19_1g3 [x21] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_425 : Remainder graph19_1.1 s19_1_425 19 reps19_1g3 :=
    close reps19_1g3 [x12] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_426 : Remainder graph19_1.1 s19_1_426 19 reps19_1g3 :=
    close reps19_1g3 [x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_427 : Remainder graph19_1.1 s19_1_427 19 reps19_1g3 :=
    close reps19_1g3 [x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_428 : Remainder graph19_1.1 s19_1_428 19 reps19_1g3 :=
    close reps19_1g3 [x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_429 : Remainder graph19_1.1 s19_1_429 19 reps19_1g3 :=
    close reps19_1g3 [x7,x0,x1,x2,x11,x12,x16,x18,x21,x22,x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_430 : Remainder graph19_1.1 s19_1_430 19 reps19_1g3 :=
    close reps19_1g3 [x3,x0,x1,x2,x7,x11,x12,x16,x18,x21,x23,x31,x34] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_431 : Remainder graph19_1.1 s19_1_431 19 reps19_1g3 :=
    close reps19_1g3 [x3,x0,x1,x2,x7,x11,x12,x16,x21,x23,x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_432 : Remainder graph19_1.1 s19_1_432 19 reps19_1g3 :=
    close reps19_1g3 [x11,x16,x28] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_433 : Remainder graph19_1.1 s19_1_433 19 reps19_1g3 :=
    close reps19_1g3 [x11] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_434 : Remainder graph19_1.1 s19_1_434 19 reps19_1g3 :=
    close reps19_1g3 [x11] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_435 : Remainder graph19_1.1 s19_1_435 19 reps19_1g3 :=
    close reps19_1g3 [x12] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_436 : Remainder graph19_1.1 s19_1_436 19 reps19_1g3 :=
    close reps19_1g3 [x3,x0,x1,x2,x7,x11,x12,x18,x21,x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_437 : Remainder graph19_1.1 s19_1_437 19 reps19_1g3 :=
    close reps19_1g3 [x12] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_438 : Remainder graph19_1.1 s19_1_438 19 reps19_1g3 :=
    close reps19_1g3 [x36] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_439 : Remainder graph19_1.1 s19_1_439 19 reps19_1g3 :=
    close reps19_1g3 [x12] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_440 : Remainder graph19_1.1 s19_1_440 19 reps19_1g3 :=
    close reps19_1g3 [x12,x16,x21,x28] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_441 : Remainder graph19_1.1 s19_1_441 19 reps19_1g3 :=
    close reps19_1g3 [x3,x0,x1,x2,x7,x11,x12,x16,x18,x22,x23,x25,x30,x34] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_442 : Remainder graph19_1.1 s19_1_442 19 reps19_1g3 :=
    close reps19_1g3 [x7,x0,x1,x2,x3,x11,x12,x18,x22,x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_443 : Remainder graph19_1.1 s19_1_443 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x14,x16,x21,x22,x30,x34] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_444 : Remainder graph19_1.1 s19_1_444 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x14,x16,x18,x21,x22,x23,x30,x31] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_445 : Remainder graph19_1.1 s19_1_445 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x14,x16,x18,x21,x22,x23,x30,x31,x34,x40,x60] [941240953610847377624942547959808] sub19_1g3 (by decide +kernel)
  theorem end19_1_446 : Remainder graph19_1.1 s19_1_446 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x14,x16,x18,x21,x22,x30,x31,x38,x40,x46,x56,x60] [946151871999683390547705184124949,946013222698091061987637909782550] sub19_1g3 (by decide +kernel)
  theorem end19_1_447 : Remainder graph19_1.1 s19_1_447 19 reps19_1g3 :=
    close reps19_1g3 [x11,x14,x21,x30,x41,x47,x58] [946013222698091061987637909782582] sub19_1g3 (by decide +kernel)
  theorem end19_1_448 : Remainder graph19_1.1 s19_1_448 19 reps19_1g3 :=
    close reps19_1g3 [x22] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_449 : Remainder graph19_1.1 s19_1_449 19 reps19_1g3 :=
    close reps19_1g3 [x21,x19,x14,x28,x34,x38,x56] [941240953610847377624942547959862] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_450 : Remainder graph19_1.1 s19_1_450 19 reps19_1g3 :=
    close reps19_1g3 [x28] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_451 : Remainder graph19_1.1 s19_1_451 19 reps19_1g3 :=
    close reps19_1g3 [x28] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_452 : Remainder graph19_1.1 s19_1_452 19 reps19_1g3 :=
    close reps19_1g3 [x34] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_453 : Remainder graph19_1.1 s19_1_453 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x11,x14,x16,x21,x23,x25,x30,x34] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_454 : Remainder graph19_1.1 s19_1_454 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x12,x14,x16,x21,x25] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_455 : Remainder graph19_1.1 s19_1_455 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x12,x14,x16,x18,x21,x22,x23,x25,x30,x31,x38,x56] [946151871981974516236943951659031] sub19_1g3 (by decide +kernel)
  theorem end19_1_456 : Remainder graph19_1.1 s19_1_456 19 reps19_1g3 :=
    close reps19_1g3 [x0,x1,x2,x3,x7,x12,x14,x16,x18,x21,x22,x23,x25,x30,x31,x40,x47,x60] [946151871981974516236943951659032,941240953610847377624942547959812] sub19_1g3 (by decide +kernel)
  theorem end19_1_457 : Remainder graph19_1.1 s19_1_457 19 reps19_1g3 :=
    close reps19_1g3 [x12] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_458 : Remainder graph19_1.1 s19_1_458 19 reps19_1g3 :=
    close reps19_1g3 [x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_459 : Remainder graph19_1.1 s19_1_459 19 reps19_1g3 :=
    close reps19_1g3 [x12,x16,x21,x23] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_460 : Remainder graph19_1.1 s19_1_460 19 reps19_1g3 :=
    close reps19_1g3 [x36] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_461 : Remainder graph19_1.1 s19_1_461 19 reps19_1g3 :=
    close reps19_1g3 [x36] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_462 : Remainder graph19_1.1 s19_1_462 19 reps19_1g3 :=
    close reps19_1g3 [x19] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_463 : Remainder graph19_1.1 s19_1_463 19 reps19_1g3 :=
    close reps19_1g3 [x19] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_464 : Remainder graph19_1.1 s19_1_464 19 reps19_1g3 :=
    close reps19_1g3 [x21] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_465 : Remainder graph19_1.1 s19_1_465 19 reps19_1g3 :=
    close reps19_1g3 [x18] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_466 : Remainder graph19_1.1 s19_1_466 19 reps19_1g3 :=
    close reps19_1g3 [x19] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_467 : Remainder graph19_1.1 s19_1_467 19 reps19_1g3 :=
    close reps19_1g3 [x18] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_468 : Remainder graph19_1.1 s19_1_468 19 reps19_1g3 :=
    close reps19_1g3 [x12,x18,x21] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_469 : Remainder graph19_1.1 s19_1_469 19 reps19_1g3 :=
    close reps19_1g3 [x41,x0,x1,x2,x11,x12] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_470 : Remainder graph19_1.1 s19_1_470 19 reps19_1g3 :=
    close reps19_1g3 [x38] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_471 : Remainder graph19_1.1 s19_1_471 19 reps19_1g3 :=
    close reps19_1g3 [x38] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_472 : Remainder graph19_1.1 s19_1_472 19 reps19_1g3 :=
    close reps19_1g3 [x41] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_473 : Remainder graph19_1.1 s19_1_473 19 reps19_1g3 :=
    close reps19_1g3 [x40,x0,x1,x2,x11,x12] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_474 : Remainder graph19_1.1 s19_1_474 19 reps19_1g3 :=
    close reps19_1g3 [x38] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_475 : Remainder graph19_1.1 s19_1_475 19 reps19_1g3 :=
    close reps19_1g3 [x38] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_476 : Remainder graph19_1.1 s19_1_476 19 reps19_1g3 :=
    close reps19_1g3 [x40] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_477 : Remainder graph19_1.1 s19_1_477 19 reps19_1g3 :=
    close reps19_1g3 [x40,x0,x1,x2,x11,x12] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_478 : Remainder graph19_1.1 s19_1_478 19 reps19_1g3 :=
    close reps19_1g3 [x40,x3,x1,x14,x11,x12,x47,x56] [946013222698091061987637909782581] sub19_1g3 (by decide +kernel)
  theorem end19_1_479 : Remainder graph19_1.1 s19_1_479 19 reps19_1g3 :=
    close reps19_1g3 [x41,x3,x2,x14,x11,x12,x46,x56] [941389501899383622338160483483701] sub19_1g3 (by decide +kernel)
  theorem end19_1_480 : Remainder graph19_1.1 s19_1_480 19 reps19_1g3 :=
    close reps19_1g3 [x11,x19,x22,x31,x40,x63,x48] [941232288030604661272566038396941] sub19_1g3 (by decide +kernel)
  theorem end19_1_481 : Remainder graph19_1.1 s19_1_481 19 reps19_1g3 :=
    close reps19_1g3 [x11,x18,x21,x30,x38,x48,x58] [946151871981974516236943951659021] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_482 : Remainder graph19_1.1 s19_1_482 19 reps19_1g3 :=
    close reps19_1g3 [x12] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_483 : Remainder graph19_1.1 s19_1_483 19 reps19_1g3 :=
    close reps19_1g3 [x11] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_484 : Remainder graph19_1.1 s19_1_484 19 reps19_1g3 :=
    close reps19_1g3 [x12,x19,x28] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_485 : Remainder graph19_1.1 s19_1_485 19 reps19_1g3 :=
    close reps19_1g3 [x11] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_486 : Remainder graph19_1.1 s19_1_486 19 reps19_1g3 :=
    close reps19_1g3 [x12] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_487 : Remainder graph19_1.1 s19_1_487 19 reps19_1g3 :=
    close reps19_1g3 [x8,x0,x1,x2,x11,x12,x18,x22,x31,x41,x46,x56] [946124632785310394580082567692340] sub19_1g3 (by decide +kernel)
  theorem end19_1_488 : Remainder graph19_1.1 s19_1_488 19 reps19_1g3 :=
    close reps19_1g3 [x3,x0,x1,x2,x8,x11,x14,x16,x21,x22,x34,x38,x56] [946151871999683390547705184124933] sub19_1g3 (by decide +kernel)
  theorem end19_1_489 : Remainder graph19_1.1 s19_1_489 19 reps19_1g3 :=
    close reps19_1g3 [x18,x11,x22] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_490 : Remainder graph19_1.1 s19_1_490 19 reps19_1g3 :=
    close reps19_1g3 [x19,x11,x21] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_491 : Remainder graph19_1.1 s19_1_491 19 reps19_1g3 :=
    close reps19_1g3 [x14,x18,x21,x22,x23] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_492 : Remainder graph19_1.1 s19_1_492 19 reps19_1g3 :=
    close reps19_1g3 [x18,x19] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_493 : Remainder graph19_1.1 s19_1_493 19 reps19_1g3 :=
    close reps19_1g3 [x22] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_494 : Remainder graph19_1.1 s19_1_494 19 reps19_1g3 :=
    close reps19_1g3 [x21] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_495 : Remainder graph19_1.1 s19_1_495 19 reps19_1g3 :=
    close reps19_1g3 [x21] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_496 : Remainder graph19_1.1 s19_1_496 19 reps19_1g3 :=
    close reps19_1g3 [x19,x18,x21,x28] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_497 : Remainder graph19_1.1 s19_1_497 19 reps19_1g3 :=
    close reps19_1g3 [x3,x0,x1,x2,x8,x11,x14,x16,x21,x23,x25,x30,x31,x34,x40,x47] [941250857148971991643713909669935] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_498 : Remainder graph19_1.1 s19_1_498 19 reps19_1g3 :=
    close reps19_1g3 [x12,x19,x21] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_499 : Remainder graph19_1.1 s19_1_499 19 reps19_1g3 :=
    close reps19_1g3 [x19,x18,x21,x28] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_500 : Remainder graph19_1.1 s19_1_500 19 reps19_1g3 :=
    close reps19_1g3 [x12,x18,x22,x28,x36,x40,x48] [941250857148971991643713909669934] sub19_1g3 (by decide +kernel)
  theorem end19_1_501 : Remainder graph19_1.1 s19_1_501 19 reps19_1g3 :=
    close reps19_1g3 [x12,x19,x21] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_502 : Remainder graph19_1.1 s19_1_502 19 reps19_1g3 :=
    close reps19_1g3 [x19,x18,x21,x22,x36,x38,x57] [946133298347844236621697844789294] sub19_1g3 (by decide +kernel)
  theorem end19_1_503 : Remainder graph19_1.1 s19_1_503 19 reps19_1g3 :=
    close reps19_1g3 [x40,x0,x1,x2,x11,x12] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_504 : Remainder graph19_1.1 s19_1_504 19 reps19_1g3 :=
    close reps19_1g3 [x40] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_505 : Remainder graph19_1.1 s19_1_505 19 reps19_1g3 :=
    close reps19_1g3 [x41] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_506 : Remainder graph19_1.1 s19_1_506 19 reps19_1g3 :=
    close reps19_1g3 [x40] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_507 : Remainder graph19_1.1 s19_1_507 19 reps19_1g3 :=
    close reps19_1g3 [x40,x0,x1,x2,x11,x12] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_508 : Remainder graph19_1.1 s19_1_508 19 reps19_1g3 :=
    close reps19_1g3 [x1,x7,x16,x11,x12,x38,x40] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_509 : Remainder graph19_1.1 s19_1_509 19 reps19_1g3 :=
    close reps19_1g3 [x1,x7,x16,x11,x12,x38,x41] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_510 : Remainder graph19_1.1 s19_1_510 19 reps19_1g3 :=
    close reps19_1g3 [x1,x0,x2,x7,x8,x11,x14,x16,x18,x21,x22,x23,x30,x31,x34,x38,x41] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_511 : Remainder graph19_1.1 s19_1_511 19 reps19_1g3 :=
    close reps19_1g3 [x28] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_512 : Remainder graph19_1.1 s19_1_512 19 reps19_1g3 :=
    close reps19_1g3 [x36] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_513 : Remainder graph19_1.1 s19_1_513 19 reps19_1g3 :=
    close reps19_1g3 [x36] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_514 : Remainder graph19_1.1 s19_1_514 19 reps19_1g3 :=
    close reps19_1g3 [x28] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_515 : Remainder graph19_1.1 s19_1_515 19 reps19_1g3 :=
    close reps19_1g3 [x8,x0,x1,x2,x7,x11,x14,x16,x18,x21,x22,x25,x30,x31,x34] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_516 : Remainder graph19_1.1 s19_1_516 19 reps19_1g3 :=
    close reps19_1g3 [x1,x0,x2,x7,x12,x14,x16,x18,x21,x22,x23,x25,x30,x38,x40,x60] [946013222698091061987637909782554] sub19_1g3 (by decide +kernel)
  theorem end19_1_517 : Remainder graph19_1.1 s19_1_517 19 reps19_1g3 :=
    close reps19_1g3 [x36] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_518 : Remainder graph19_1.1 s19_1_518 19 reps19_1g3 :=
    close reps19_1g3 [x14,x19,x28] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_519 : Remainder graph19_1.1 s19_1_519 19 reps19_1g3 :=
    close reps19_1g3 [x36] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_520 : Remainder graph19_1.1 s19_1_520 19 reps19_1g3 :=
    close reps19_1g3 [x1,x0,x2,x7,x12,x14,x16,x18,x21,x22,x23,x25,x30,x34,x38,x40,x47] [941389501899383622338160483483691,946133298347844236621697844789296] sub19_1g3 (by decide +kernel)
  theorem end19_1_521 : Remainder graph19_1.1 s19_1_521 19 reps19_1g3 :=
    close reps19_1g3 [x0,x3,x14,x40] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_522 : Remainder graph19_1.1 s19_1_522 19 reps19_1g3 :=
    close reps19_1g3 [x0,x3,x16] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_523 : Remainder graph19_1.1 s19_1_523 19 reps19_1g3 :=
    close reps19_1g3 [x0,x7] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_524 : Remainder graph19_1.1 s19_1_524 19 reps19_1g3 :=
    close reps19_1g3 [x3,x7,x14,x16,x38] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_525 : Remainder graph19_1.1 s19_1_525 19 reps19_1g3 :=
    close reps19_1g3 [x3,x7,x14,x16,x40] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_526 : Remainder graph19_1.1 s19_1_526 19 reps19_1g3 :=
    close reps19_1g3 [x0,x3,x14,x41,x46,x56,x21] [941250852615500168088854441607210] sub19_1g3 (by decide +kernel)
  theorem end19_1_527 : Remainder graph19_1.1 s19_1_527 19 reps19_1g3 :=
    close reps19_1g3 [x0,x7] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_528 : Remainder graph19_1.1 s19_1_528 19 reps19_1g3 :=
    close reps19_1g3 [x3,x7,x14,x16,x38] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_529 : Remainder graph19_1.1 s19_1_529 19 reps19_1g3 :=
    close reps19_1g3 [x3,x7,x1,x14,x16,x12,x41,x22,x46,x23,x25,x34,x21] [941389501899383622338160483483689,941389501899383622338160483483693,941240953610847377624942547959853] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_530 : Remainder graph19_1.1 s19_1_530 19 reps19_1g3 :=
    close reps19_1g3 [x0,x3,x16] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_531 : Remainder graph19_1.1 s19_1_531 19 reps19_1g3 :=
    close reps19_1g3 [x3,x7,x14,x16,x40] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_532 : Remainder graph19_1.1 s19_1_532 19 reps19_1g3 :=
    close reps19_1g3 [x3,x7,x1,x14,x16,x12,x41,x22,x46,x23,x25,x34,x21] [941250852615500168088854441607218,941389501899383622338160483483692,941240953610847377624942547959852] sub19_1g3 (by decide +kernel)
  theorem end19_1_533 : Remainder graph19_1.1 s19_1_533 19 reps19_1g3 :=
    close reps19_1g3 [x0,x3,x14,x41] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_534 : Remainder graph19_1.1 s19_1_534 19 reps19_1g3 :=
    close reps19_1g3 [x0,x7,x16,x38,x41] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_535 : Remainder graph19_1.1 s19_1_535 19 reps19_1g3 :=
    close reps19_1g3 [x3,x7,x14,x16,x38] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_536 : Remainder graph19_1.1 s19_1_536 19 reps19_1g3 :=
    close reps19_1g3 [x22,x3,x2,x14,x16,x11,x46,x23] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_537 : Remainder graph19_1.1 s19_1_537 19 reps19_1g3 :=
    close reps19_1g3 [x0,x3,x16,x41] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_538 : Remainder graph19_1.1 s19_1_538 19 reps19_1g3 :=
    close reps19_1g3 [x3,x7,x14,x16,x40,x47,x21] [941250857148971991643713909669939] sub19_1g3 (by decide +kernel)
  theorem end19_1_539 : Remainder graph19_1.1 s19_1_539 19 reps19_1g3 :=
    close reps19_1g3 [x22,x3,x2,x14,x16,x11,x46,x23] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_540 : Remainder graph19_1.1 s19_1_540 19 reps19_1g3 :=
    close reps19_1g3 [x61] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_541 : Remainder graph19_1.1 s19_1_541 19 reps19_1g3 :=
    close reps19_1g3 [x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_542 : Remainder graph19_1.1 s19_1_542 19 reps19_1g3 :=
    close reps19_1g3 [x30] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_543 : Remainder graph19_1.1 s19_1_543 19 reps19_1g3 :=
    close reps19_1g3 [x61] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_544 : Remainder graph19_1.1 s19_1_544 19 reps19_1g3 :=
    close reps19_1g3 [x61] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_545 : Remainder graph19_1.1 s19_1_545 19 reps19_1g3 :=
    close reps19_1g3 [x60] [] sub19_1g3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_546 : Remainder graph19_1.1 s19_1_546 19 reps19_1g3 :=
    close reps19_1g3 [x60] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_547 : Remainder graph19_1.1 s19_1_547 19 reps19_1g3 :=
    close reps19_1g3 [x41] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_548 : Remainder graph19_1.1 s19_1_548 19 reps19_1g3 :=
    close reps19_1g3 [x46] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_549 : Remainder graph19_1.1 s19_1_549 19 reps19_1g3 :=
    close reps19_1g3 [x40] [] sub19_1g3 (by decide +kernel)
  theorem end19_1_550 : Remainder graph19_1.1 s19_1_550 19 reps19_1g3 :=
    close reps19_1g3 [x3,x1,x16,x11,x12,x38,x46,x34] [946133298347844236621697844789297] sub19_1g3 (by decide +kernel)
  theorem end19_1_551 : Remainder graph19_1.1 s19_1_551 19 reps19_1g3 :=
    close reps19_1g3 [x12,x3,x1,x2,x16,x41] [] sub19_1g3 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_22 : Remainder graph19_1.1 s19_1_675 19 reps19_1g3 := by
    apply branch19_1_22
    unfold kids19_1_22
    exact List.forall_mem_cons.mpr ⟨end19_1_57,List.forall_mem_cons.mpr ⟨end19_1_58,List.forall_mem_cons.mpr ⟨end19_1_59,(by simp)⟩⟩⟩
  private theorem joined19_1_23 : Remainder graph19_1.1 s19_1_676 19 reps19_1g3 := by
    apply branch19_1_23
    unfold kids19_1_23
    exact List.forall_mem_cons.mpr ⟨end19_1_60,List.forall_mem_cons.mpr ⟨end19_1_61,List.forall_mem_cons.mpr ⟨end19_1_62,(by simp)⟩⟩⟩
  private theorem joined19_1_24 : Remainder graph19_1.1 s19_1_677 19 reps19_1g3 := by
    apply branch19_1_24
    unfold kids19_1_24
    exact List.forall_mem_cons.mpr ⟨end19_1_63,(by simp)⟩
  private theorem joined19_1_25 : Remainder graph19_1.1 s19_1_678 19 reps19_1g3 := by
    apply branch19_1_25
    unfold kids19_1_25
    exact List.forall_mem_cons.mpr ⟨end19_1_65,List.forall_mem_cons.mpr ⟨end19_1_66,List.forall_mem_cons.mpr ⟨end19_1_67,List.forall_mem_cons.mpr ⟨end19_1_68,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_26 : Remainder graph19_1.1 s19_1_679 19 reps19_1g3 := by
    apply branch19_1_26
    unfold kids19_1_26
    exact List.forall_mem_cons.mpr ⟨end19_1_69,List.forall_mem_cons.mpr ⟨end19_1_70,List.forall_mem_cons.mpr ⟨end19_1_71,List.forall_mem_cons.mpr ⟨end19_1_72,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_27 : Remainder graph19_1.1 s19_1_680 19 reps19_1g3 := by
    apply branch19_1_27
    unfold kids19_1_27
    exact List.forall_mem_cons.mpr ⟨end19_1_76,List.forall_mem_cons.mpr ⟨end19_1_77,List.forall_mem_cons.mpr ⟨end19_1_78,(by simp)⟩⟩⟩
  private theorem joined19_1_28 : Remainder graph19_1.1 s19_1_681 19 reps19_1g3 := by
    apply branch19_1_28
    unfold kids19_1_28
    exact List.forall_mem_cons.mpr ⟨end19_1_79,List.forall_mem_cons.mpr ⟨end19_1_80,List.forall_mem_cons.mpr ⟨end19_1_81,(by simp)⟩⟩⟩
  private theorem joined19_1_29 : Remainder graph19_1.1 s19_1_682 19 reps19_1g3 := by
    apply branch19_1_29
    unfold kids19_1_29
    exact List.forall_mem_cons.mpr ⟨end19_1_82,List.forall_mem_cons.mpr ⟨end19_1_83,List.forall_mem_cons.mpr ⟨end19_1_84,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_30 : Remainder graph19_1.1 s19_1_683 19 reps19_1g3 := by
    apply branch19_1_30
    unfold kids19_1_30
    exact List.forall_mem_cons.mpr ⟨end19_1_85,List.forall_mem_cons.mpr ⟨end19_1_86,(by simp)⟩⟩
  private theorem joined19_1_31 : Remainder graph19_1.1 s19_1_684 19 reps19_1g3 := by
    apply branch19_1_31
    unfold kids19_1_31
    exact List.forall_mem_cons.mpr ⟨end19_1_87,(by simp)⟩
  private theorem joined19_1_32 : Remainder graph19_1.1 s19_1_685 19 reps19_1g3 := by
    apply branch19_1_32
    unfold kids19_1_32
    exact List.forall_mem_cons.mpr ⟨end19_1_88,(by simp)⟩
  private theorem joined19_1_33 : Remainder graph19_1.1 s19_1_686 19 reps19_1g3 := by
    apply branch19_1_33
    unfold kids19_1_33
    exact List.forall_mem_cons.mpr ⟨end19_1_89,List.forall_mem_cons.mpr ⟨end19_1_90,(by simp)⟩⟩
  private theorem joined19_1_34 : Remainder graph19_1.1 s19_1_687 19 reps19_1g3 := by
    apply branch19_1_34
    unfold kids19_1_34
    exact (by simp)
  private theorem joined19_1_35 : Remainder graph19_1.1 s19_1_688 19 reps19_1g3 := by
    apply branch19_1_35
    unfold kids19_1_35
    exact (by simp)
  theorem joined19_1_36 : Remainder graph19_1.1 s19_1_689 19 reps19_1g3 := by
    apply branch19_1_36
    unfold kids19_1_36
    exact List.forall_mem_cons.mpr ⟨joined19_1_22,List.forall_mem_cons.mpr ⟨joined19_1_23,List.forall_mem_cons.mpr ⟨joined19_1_24,List.forall_mem_cons.mpr ⟨end19_1_64,List.forall_mem_cons.mpr ⟨joined19_1_25,List.forall_mem_cons.mpr ⟨joined19_1_26,List.forall_mem_cons.mpr ⟨end19_1_73,List.forall_mem_cons.mpr ⟨end19_1_74,List.forall_mem_cons.mpr ⟨end19_1_75,List.forall_mem_cons.mpr ⟨joined19_1_27,List.forall_mem_cons.mpr ⟨joined19_1_28,List.forall_mem_cons.mpr ⟨joined19_1_29,List.forall_mem_cons.mpr ⟨joined19_1_30,List.forall_mem_cons.mpr ⟨joined19_1_31,List.forall_mem_cons.mpr ⟨joined19_1_32,List.forall_mem_cons.mpr ⟨joined19_1_33,List.forall_mem_cons.mpr ⟨joined19_1_34,List.forall_mem_cons.mpr ⟨joined19_1_35,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined19_1_85 : Remainder graph19_1.1 s19_1_738 19 reps19_1g3 := by
    apply branch19_1_85
    unfold kids19_1_85
    exact List.forall_mem_cons.mpr ⟨end19_1_375,List.forall_mem_cons.mpr ⟨end19_1_376,List.forall_mem_cons.mpr ⟨end19_1_377,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_86 : Remainder graph19_1.1 s19_1_739 19 reps19_1g3 := by
    apply branch19_1_86
    unfold kids19_1_86
    exact List.forall_mem_cons.mpr ⟨end19_1_379,List.forall_mem_cons.mpr ⟨end19_1_380,(by simp)⟩⟩
  private theorem joined19_1_87 : Remainder graph19_1.1 s19_1_740 19 reps19_1g3 := by
    apply branch19_1_87
    unfold kids19_1_87
    exact List.forall_mem_cons.mpr ⟨end19_1_383,List.forall_mem_cons.mpr ⟨end19_1_384,(by simp)⟩⟩
  private theorem joined19_1_88 : Remainder graph19_1.1 s19_1_741 19 reps19_1g3 := by
    apply branch19_1_88
    unfold kids19_1_88
    exact List.forall_mem_cons.mpr ⟨end19_1_386,List.forall_mem_cons.mpr ⟨end19_1_387,List.forall_mem_cons.mpr ⟨end19_1_388,(by simp)⟩⟩⟩
  private theorem joined19_1_89 : Remainder graph19_1.1 s19_1_742 19 reps19_1g3 := by
    apply branch19_1_89
    unfold kids19_1_89
    exact List.forall_mem_cons.mpr ⟨end19_1_389,List.forall_mem_cons.mpr ⟨end19_1_390,(by simp)⟩⟩
  private theorem joined19_1_90 : Remainder graph19_1.1 s19_1_743 19 reps19_1g3 := by
    apply branch19_1_90
    unfold kids19_1_90
    exact List.forall_mem_cons.mpr ⟨end19_1_398,List.forall_mem_cons.mpr ⟨end19_1_399,List.forall_mem_cons.mpr ⟨end19_1_400,(by simp)⟩⟩⟩
  private theorem joined19_1_91 : Remainder graph19_1.1 s19_1_744 19 reps19_1g3 := by
    apply branch19_1_91
    unfold kids19_1_91
    exact List.forall_mem_cons.mpr ⟨end19_1_402,List.forall_mem_cons.mpr ⟨end19_1_403,List.forall_mem_cons.mpr ⟨end19_1_404,(by simp)⟩⟩⟩
  private theorem joined19_1_92 : Remainder graph19_1.1 s19_1_745 19 reps19_1g3 := by
    apply branch19_1_92
    unfold kids19_1_92
    exact List.forall_mem_cons.mpr ⟨end19_1_409,List.forall_mem_cons.mpr ⟨end19_1_410,(by simp)⟩⟩
  private theorem joined19_1_93 : Remainder graph19_1.1 s19_1_746 19 reps19_1g3 := by
    apply branch19_1_93
    unfold kids19_1_93
    exact List.forall_mem_cons.mpr ⟨end19_1_412,List.forall_mem_cons.mpr ⟨end19_1_413,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_94 : Remainder graph19_1.1 s19_1_747 19 reps19_1g3 := by
    apply branch19_1_94
    unfold kids19_1_94
    exact List.forall_mem_cons.mpr ⟨end19_1_418,List.forall_mem_cons.mpr ⟨end19_1_419,List.forall_mem_cons.mpr ⟨end19_1_420,List.forall_mem_cons.mpr ⟨end19_1_421,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_95 : Remainder graph19_1.1 s19_1_748 19 reps19_1g3 := by
    apply branch19_1_95
    unfold kids19_1_95
    exact List.forall_mem_cons.mpr ⟨end19_1_423,List.forall_mem_cons.mpr ⟨end19_1_424,List.forall_mem_cons.mpr ⟨end19_1_425,(by simp)⟩⟩⟩
  private theorem joined19_1_96 : Remainder graph19_1.1 s19_1_749 19 reps19_1g3 := by
    apply branch19_1_96
    unfold kids19_1_96
    exact List.forall_mem_cons.mpr ⟨end19_1_426,List.forall_mem_cons.mpr ⟨end19_1_427,List.forall_mem_cons.mpr ⟨end19_1_428,(by simp)⟩⟩⟩
  private theorem joined19_1_97 : Remainder graph19_1.1 s19_1_750 19 reps19_1g3 := by
    apply branch19_1_97
    unfold kids19_1_97
    exact List.forall_mem_cons.mpr ⟨end19_1_432,List.forall_mem_cons.mpr ⟨end19_1_433,List.forall_mem_cons.mpr ⟨end19_1_434,List.forall_mem_cons.mpr ⟨end19_1_435,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_98 : Remainder graph19_1.1 s19_1_751 19 reps19_1g3 := by
    apply branch19_1_98
    unfold kids19_1_98
    exact List.forall_mem_cons.mpr ⟨end19_1_437,List.forall_mem_cons.mpr ⟨end19_1_438,List.forall_mem_cons.mpr ⟨end19_1_439,List.forall_mem_cons.mpr ⟨end19_1_440,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_99 : Remainder graph19_1.1 s19_1_752 19 reps19_1g3 := by
    apply branch19_1_99
    unfold kids19_1_99
    exact List.forall_mem_cons.mpr ⟨end19_1_447,List.forall_mem_cons.mpr ⟨end19_1_448,List.forall_mem_cons.mpr ⟨end19_1_449,(by simp)⟩⟩⟩
  private theorem joined19_1_100 : Remainder graph19_1.1 s19_1_753 19 reps19_1g3 := by
    apply branch19_1_100
    unfold kids19_1_100
    exact List.forall_mem_cons.mpr ⟨end19_1_450,List.forall_mem_cons.mpr ⟨end19_1_451,List.forall_mem_cons.mpr ⟨end19_1_452,(by simp)⟩⟩⟩
  private theorem joined19_1_101 : Remainder graph19_1.1 s19_1_754 19 reps19_1g3 := by
    apply branch19_1_101
    unfold kids19_1_101
    exact List.forall_mem_cons.mpr ⟨end19_1_457,List.forall_mem_cons.mpr ⟨end19_1_458,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_102 : Remainder graph19_1.1 s19_1_755 19 reps19_1g3 := by
    apply branch19_1_102
    unfold kids19_1_102
    exact List.forall_mem_cons.mpr ⟨end19_1_459,List.forall_mem_cons.mpr ⟨end19_1_460,List.forall_mem_cons.mpr ⟨end19_1_461,(by simp)⟩⟩⟩
  private theorem joined19_1_103 : Remainder graph19_1.1 s19_1_756 19 reps19_1g3 := by
    apply branch19_1_103
    unfold kids19_1_103
    exact List.forall_mem_cons.mpr ⟨end19_1_462,List.forall_mem_cons.mpr ⟨end19_1_463,List.forall_mem_cons.mpr ⟨end19_1_464,(by simp)⟩⟩⟩
  private theorem joined19_1_104 : Remainder graph19_1.1 s19_1_757 19 reps19_1g3 := by
    apply branch19_1_104
    unfold kids19_1_104
    exact List.forall_mem_cons.mpr ⟨end19_1_465,List.forall_mem_cons.mpr ⟨end19_1_466,List.forall_mem_cons.mpr ⟨end19_1_467,List.forall_mem_cons.mpr ⟨end19_1_468,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_105 : Remainder graph19_1.1 s19_1_758 19 reps19_1g3 := by
    apply branch19_1_105
    unfold kids19_1_105
    exact List.forall_mem_cons.mpr ⟨end19_1_469,List.forall_mem_cons.mpr ⟨end19_1_470,List.forall_mem_cons.mpr ⟨end19_1_471,List.forall_mem_cons.mpr ⟨end19_1_472,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_106 : Remainder graph19_1.1 s19_1_759 19 reps19_1g3 := by
    apply branch19_1_106
    unfold kids19_1_106
    exact List.forall_mem_cons.mpr ⟨end19_1_473,List.forall_mem_cons.mpr ⟨end19_1_474,List.forall_mem_cons.mpr ⟨end19_1_475,List.forall_mem_cons.mpr ⟨end19_1_476,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_107 : Remainder graph19_1.1 s19_1_760 19 reps19_1g3 := by
    apply branch19_1_107
    unfold kids19_1_107
    exact List.forall_mem_cons.mpr ⟨end19_1_477,List.forall_mem_cons.mpr ⟨end19_1_478,List.forall_mem_cons.mpr ⟨end19_1_479,(by simp)⟩⟩⟩
  private theorem joined19_1_108 : Remainder graph19_1.1 s19_1_761 19 reps19_1g3 := by
    apply branch19_1_108
    unfold kids19_1_108
    exact List.forall_mem_cons.mpr ⟨end19_1_480,List.forall_mem_cons.mpr ⟨end19_1_481,List.forall_mem_cons.mpr ⟨end19_1_482,(by simp)⟩⟩⟩
  private theorem joined19_1_109 : Remainder graph19_1.1 s19_1_762 19 reps19_1g3 := by
    apply branch19_1_109
    unfold kids19_1_109
    exact List.forall_mem_cons.mpr ⟨end19_1_483,List.forall_mem_cons.mpr ⟨end19_1_484,List.forall_mem_cons.mpr ⟨end19_1_485,List.forall_mem_cons.mpr ⟨end19_1_486,(by simp)⟩⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_110 : Remainder graph19_1.1 s19_1_763 19 reps19_1g3 := by
    apply branch19_1_110
    unfold kids19_1_110
    exact List.forall_mem_cons.mpr ⟨end19_1_489,List.forall_mem_cons.mpr ⟨end19_1_490,List.forall_mem_cons.mpr ⟨end19_1_491,List.forall_mem_cons.mpr ⟨end19_1_492,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_111 : Remainder graph19_1.1 s19_1_764 19 reps19_1g3 := by
    apply branch19_1_111
    unfold kids19_1_111
    exact List.forall_mem_cons.mpr ⟨end19_1_493,List.forall_mem_cons.mpr ⟨end19_1_494,List.forall_mem_cons.mpr ⟨end19_1_495,List.forall_mem_cons.mpr ⟨end19_1_496,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_112 : Remainder graph19_1.1 s19_1_765 19 reps19_1g3 := by
    apply branch19_1_112
    unfold kids19_1_112
    exact List.forall_mem_cons.mpr ⟨end19_1_498,List.forall_mem_cons.mpr ⟨end19_1_499,(by simp)⟩⟩
  private theorem joined19_1_113 : Remainder graph19_1.1 s19_1_766 19 reps19_1g3 := by
    apply branch19_1_113
    unfold kids19_1_113
    exact List.forall_mem_cons.mpr ⟨end19_1_500,List.forall_mem_cons.mpr ⟨end19_1_501,List.forall_mem_cons.mpr ⟨end19_1_502,(by simp)⟩⟩⟩
  private theorem joined19_1_114 : Remainder graph19_1.1 s19_1_767 19 reps19_1g3 := by
    apply branch19_1_114
    unfold kids19_1_114
    exact List.forall_mem_cons.mpr ⟨end19_1_503,List.forall_mem_cons.mpr ⟨end19_1_504,List.forall_mem_cons.mpr ⟨end19_1_505,List.forall_mem_cons.mpr ⟨end19_1_506,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_115 : Remainder graph19_1.1 s19_1_768 19 reps19_1g3 := by
    apply branch19_1_115
    unfold kids19_1_115
    exact List.forall_mem_cons.mpr ⟨end19_1_507,List.forall_mem_cons.mpr ⟨end19_1_508,List.forall_mem_cons.mpr ⟨end19_1_509,(by simp)⟩⟩⟩
  private theorem joined19_1_116 : Remainder graph19_1.1 s19_1_769 19 reps19_1g3 := by
    apply branch19_1_116
    unfold kids19_1_116
    exact List.forall_mem_cons.mpr ⟨end19_1_511,List.forall_mem_cons.mpr ⟨end19_1_512,List.forall_mem_cons.mpr ⟨end19_1_513,List.forall_mem_cons.mpr ⟨end19_1_514,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_117 : Remainder graph19_1.1 s19_1_770 19 reps19_1g3 := by
    apply branch19_1_117
    unfold kids19_1_117
    exact List.forall_mem_cons.mpr ⟨end19_1_517,List.forall_mem_cons.mpr ⟨end19_1_518,List.forall_mem_cons.mpr ⟨end19_1_519,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_118 : Remainder graph19_1.1 s19_1_771 19 reps19_1g3 := by
    apply branch19_1_118
    unfold kids19_1_118
    exact List.forall_mem_cons.mpr ⟨end19_1_521,List.forall_mem_cons.mpr ⟨end19_1_522,List.forall_mem_cons.mpr ⟨end19_1_523,List.forall_mem_cons.mpr ⟨end19_1_524,List.forall_mem_cons.mpr ⟨end19_1_525,(by simp)⟩⟩⟩⟩⟩
  private theorem joined19_1_119 : Remainder graph19_1.1 s19_1_772 19 reps19_1g3 := by
    apply branch19_1_119
    unfold kids19_1_119
    exact List.forall_mem_cons.mpr ⟨end19_1_526,List.forall_mem_cons.mpr ⟨end19_1_527,List.forall_mem_cons.mpr ⟨end19_1_528,List.forall_mem_cons.mpr ⟨end19_1_529,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_120 : Remainder graph19_1.1 s19_1_773 19 reps19_1g3 := by
    apply branch19_1_120
    unfold kids19_1_120
    exact List.forall_mem_cons.mpr ⟨end19_1_530,List.forall_mem_cons.mpr ⟨end19_1_531,List.forall_mem_cons.mpr ⟨end19_1_532,(by simp)⟩⟩⟩
  private theorem joined19_1_121 : Remainder graph19_1.1 s19_1_774 19 reps19_1g3 := by
    apply branch19_1_121
    unfold kids19_1_121
    exact List.forall_mem_cons.mpr ⟨end19_1_533,List.forall_mem_cons.mpr ⟨end19_1_534,List.forall_mem_cons.mpr ⟨end19_1_535,List.forall_mem_cons.mpr ⟨end19_1_536,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_122 : Remainder graph19_1.1 s19_1_775 19 reps19_1g3 := by
    apply branch19_1_122
    unfold kids19_1_122
    exact List.forall_mem_cons.mpr ⟨end19_1_537,List.forall_mem_cons.mpr ⟨end19_1_538,List.forall_mem_cons.mpr ⟨end19_1_539,(by simp)⟩⟩⟩
  private theorem joined19_1_123 : Remainder graph19_1.1 s19_1_776 19 reps19_1g3 := by
    apply branch19_1_123
    unfold kids19_1_123
    exact List.forall_mem_cons.mpr ⟨end19_1_540,List.forall_mem_cons.mpr ⟨end19_1_541,List.forall_mem_cons.mpr ⟨end19_1_542,(by simp)⟩⟩⟩
  private theorem joined19_1_124 : Remainder graph19_1.1 s19_1_777 19 reps19_1g3 := by
    apply branch19_1_124
    unfold kids19_1_124
    exact List.forall_mem_cons.mpr ⟨end19_1_543,List.forall_mem_cons.mpr ⟨end19_1_544,List.forall_mem_cons.mpr ⟨end19_1_545,List.forall_mem_cons.mpr ⟨end19_1_546,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_125 : Remainder graph19_1.1 s19_1_778 19 reps19_1g3 := by
    apply branch19_1_125
    unfold kids19_1_125
    exact List.forall_mem_cons.mpr ⟨end19_1_547,List.forall_mem_cons.mpr ⟨end19_1_548,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_126 : Remainder graph19_1.1 s19_1_779 19 reps19_1g3 := by
    apply branch19_1_126
    unfold kids19_1_126
    exact List.forall_mem_cons.mpr ⟨end19_1_549,List.forall_mem_cons.mpr ⟨end19_1_550,(by simp)⟩⟩
  private theorem joined19_1_127 : Remainder graph19_1.1 s19_1_780 19 reps19_1g3 := by
    apply branch19_1_127
    unfold kids19_1_127
    exact List.forall_mem_cons.mpr ⟨end19_1_551,(by simp)⟩
  theorem joined19_1_128 : Remainder graph19_1.1 s19_1_781 19 reps19_1g3 := by
    apply branch19_1_128
    unfold kids19_1_128
    exact List.forall_mem_cons.mpr ⟨end19_1_364,List.forall_mem_cons.mpr ⟨end19_1_365,List.forall_mem_cons.mpr ⟨end19_1_366,List.forall_mem_cons.mpr ⟨end19_1_367,List.forall_mem_cons.mpr ⟨end19_1_368,List.forall_mem_cons.mpr ⟨end19_1_369,List.forall_mem_cons.mpr ⟨end19_1_370,List.forall_mem_cons.mpr ⟨end19_1_371,List.forall_mem_cons.mpr ⟨end19_1_372,List.forall_mem_cons.mpr ⟨end19_1_373,List.forall_mem_cons.mpr ⟨end19_1_374,List.forall_mem_cons.mpr ⟨joined19_1_85,List.forall_mem_cons.mpr ⟨end19_1_378,List.forall_mem_cons.mpr ⟨joined19_1_86,List.forall_mem_cons.mpr ⟨end19_1_381,List.forall_mem_cons.mpr ⟨end19_1_382,List.forall_mem_cons.mpr ⟨joined19_1_87,List.forall_mem_cons.mpr ⟨end19_1_385,List.forall_mem_cons.mpr ⟨joined19_1_88,List.forall_mem_cons.mpr ⟨joined19_1_89,List.forall_mem_cons.mpr ⟨end19_1_391,List.forall_mem_cons.mpr ⟨end19_1_392,List.forall_mem_cons.mpr ⟨end19_1_393,List.forall_mem_cons.mpr ⟨end19_1_394,List.forall_mem_cons.mpr ⟨end19_1_395,List.forall_mem_cons.mpr ⟨end19_1_396,List.forall_mem_cons.mpr ⟨end19_1_397,List.forall_mem_cons.mpr ⟨joined19_1_90,List.forall_mem_cons.mpr ⟨end19_1_401,List.forall_mem_cons.mpr ⟨joined19_1_91,List.forall_mem_cons.mpr ⟨end19_1_405,List.forall_mem_cons.mpr ⟨end19_1_406,List.forall_mem_cons.mpr ⟨end19_1_407,List.forall_mem_cons.mpr ⟨end19_1_408,List.forall_mem_cons.mpr ⟨joined19_1_92,List.forall_mem_cons.mpr ⟨end19_1_411,List.forall_mem_cons.mpr ⟨joined19_1_93,List.forall_mem_cons.mpr ⟨end19_1_414,List.forall_mem_cons.mpr ⟨end19_1_415,List.forall_mem_cons.mpr ⟨end19_1_416,List.forall_mem_cons.mpr ⟨end19_1_417,List.forall_mem_cons.mpr ⟨joined19_1_94,List.forall_mem_cons.mpr ⟨end19_1_422,List.forall_mem_cons.mpr ⟨joined19_1_95,List.forall_mem_cons.mpr ⟨joined19_1_96,List.forall_mem_cons.mpr ⟨end19_1_429,List.forall_mem_cons.mpr ⟨end19_1_430,List.forall_mem_cons.mpr ⟨end19_1_431,List.forall_mem_cons.mpr ⟨joined19_1_97,List.forall_mem_cons.mpr ⟨end19_1_436,List.forall_mem_cons.mpr ⟨joined19_1_98,List.forall_mem_cons.mpr ⟨end19_1_441,List.forall_mem_cons.mpr ⟨end19_1_442,List.forall_mem_cons.mpr ⟨end19_1_443,List.forall_mem_cons.mpr ⟨end19_1_444,List.forall_mem_cons.mpr ⟨end19_1_445,List.forall_mem_cons.mpr ⟨end19_1_446,List.forall_mem_cons.mpr ⟨joined19_1_99,List.forall_mem_cons.mpr ⟨joined19_1_100,List.forall_mem_cons.mpr ⟨end19_1_453,List.forall_mem_cons.mpr ⟨end19_1_454,List.forall_mem_cons.mpr ⟨end19_1_455,List.forall_mem_cons.mpr ⟨end19_1_456,List.forall_mem_cons.mpr ⟨joined19_1_101,List.forall_mem_cons.mpr ⟨joined19_1_102,List.forall_mem_cons.mpr ⟨joined19_1_103,List.forall_mem_cons.mpr ⟨joined19_1_104,List.forall_mem_cons.mpr ⟨joined19_1_105,List.forall_mem_cons.mpr ⟨joined19_1_106,List.forall_mem_cons.mpr ⟨joined19_1_107,List.forall_mem_cons.mpr ⟨joined19_1_108,List.forall_mem_cons.mpr ⟨joined19_1_109,List.forall_mem_cons.mpr ⟨end19_1_487,List.forall_mem_cons.mpr ⟨end19_1_488,List.forall_mem_cons.mpr ⟨joined19_1_110,List.forall_mem_cons.mpr ⟨joined19_1_111,List.forall_mem_cons.mpr ⟨end19_1_497,List.forall_mem_cons.mpr ⟨joined19_1_112,List.forall_mem_cons.mpr ⟨joined19_1_113,List.forall_mem_cons.mpr ⟨joined19_1_114,List.forall_mem_cons.mpr ⟨joined19_1_115,List.forall_mem_cons.mpr ⟨end19_1_510,List.forall_mem_cons.mpr ⟨joined19_1_116,List.forall_mem_cons.mpr ⟨end19_1_515,List.forall_mem_cons.mpr ⟨end19_1_516,List.forall_mem_cons.mpr ⟨joined19_1_117,List.forall_mem_cons.mpr ⟨end19_1_520,List.forall_mem_cons.mpr ⟨joined19_1_118,List.forall_mem_cons.mpr ⟨joined19_1_119,List.forall_mem_cons.mpr ⟨joined19_1_120,List.forall_mem_cons.mpr ⟨joined19_1_121,List.forall_mem_cons.mpr ⟨joined19_1_122,List.forall_mem_cons.mpr ⟨joined19_1_123,List.forall_mem_cons.mpr ⟨joined19_1_124,List.forall_mem_cons.mpr ⟨joined19_1_125,List.forall_mem_cons.mpr ⟨joined19_1_126,List.forall_mem_cons.mpr ⟨joined19_1_127,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases19_1g3 : List Nat := []
def set19_1_0g3 : List Pair := (Classify.Pack.Term.reps19_1g3.drop 0).zip [.s 0x300000041050b00400202000600aa0104040a03440104010400020042010209200346,.s 0x100080013000301430302050200020012050402120002013a000800020048009a025f,.s 0x1000003010300000043020400040042010200040300002000900040000a0002000204ca,.s 0x9000000100500002303020000000200800022001204040104000202000102092a1055,.s 0x3000200020002000201000002000000020100000000020002010000db,.s 0x10002000200000006000200000082000000040104010200020000010201b60146,.s 0x1000001010000000a00020002030000000130012200140004011000220122020000200a54,.s 0x3000901010102000003000192000a00000126000000000206000600801381]
def set19_1_8g3 : List Pair := (Classify.Pack.Term.reps19_1g3.drop 8).zip [.s 0x80002000a000001020602000000020000040000060108000a0002024001b204d2,.s 0x1010000010003010000130004020400120100000000060120007a00220310002201b0019c,.s 0x20001010300200122030000040140019a0300000400340006000200080110013a194e,.s 0x901280101050000000040010000000506000c002200400100000a002204120565,.s 0x10121000305010000010004000020000000200104000c00220010004800300810141d,.s 0x40009000000230000011300060002040000800408001801041100002002120102009a0145,.s 0x10000020001000202000200000026008001040008012c00040008001000180122000c028d,.s 0x3020000030112008103060122010e0008000201000130013600100308002201940e56]
def set19_1_16g3 : List Pair := (Classify.Pack.Term.reps19_1g3.drop 16).zip [.s 0x9000900010101000100000400040000000006000000220026000000000022000e0003,.s 0x200000080002220223022202220400000208000000000200080030004a00320106001d,.s 0x1100010942022003210320066004020100091604400032012c010200420000013218b2,.s 0x300100051000000400002000400080154060405000100010c060205020002009805db,.s 0x12004209400000040104000000042001060810044200000108042200400000092e0012,.s 0x90000000804000100050001040000000003040024000600000000022202081118,.s 0x4300210002050001030404010601ba002008000112011600060910004a0110092e06d4,.s 0xa0008002000210206000400400180000204020104002003000402011000a6014d]
def set19_1_24g3 : List Pair := (Classify.Pack.Term.reps19_1g3.drop 24).zip [.s 0x800210002000100020000000201080002050200000022000204020002012c029b,.s 0x201030003000a01410002024200aa010601000304002601260000014801220010228a,.s 0x8000001230141000b0108040201000200009e04100224010a002200220034010800580586,.s 0x90000000804000100050001040000000003040024000600000000022202081118,.s 0x10200004103010008011402840184000004080340010c0014001804400130001e0a0f,.s 0x20000000101000008000b00080310010200180010022600100006002001100102019c0398,.s 0x600120023000000a20304050400a60000000000020020040a0600000003000104149e,.s 0x6002300220000002a04040306002e0000000001000010000206000000001201800680]
def set19_1_32g3 : List Pair := (Classify.Pack.Term.reps19_1g3.drop 32).zip [.s 0xa0120026002200224032400400000020a044001000040061a0160003000b00911,.s 0x1000900000020004300030002010204000102020a00400002001c061000520000010608d3,.s 0x10000010000000142020001000002008000080052000601140008022001120102081d,.s 0xa01200220032102640224004000000108044001000040051a0160003000b02159,.s 0x300000002000000020002000401aa01420008004200040004000201000100002601df,.s 0x110022092100120040024605060140000001100a260820011005100160000200162950,.s 0x90000002303210321026402220442018801080140002601440510016001100106225f,.s 0x300000043050a004002020002002a00040408034600040100001200600002092802cf]
def set19_1_40g3 : List Pair := (Classify.Pack.Term.reps19_1g3.drop 40).zip [.s 0x402020401050106002902080123020100070008138c0000000b011a000009030036,.s 0x11004000010801000201030100010200110905045300120108000000110115019d0a06,.s 0x90001004d00090105008202010402012000030023010b004705030031020403110a00,.s 0x10000020301010102000a012201220200008401220010011a0012021e003000100130111a,.s 0x2000300020002000201000002000000020100000200020000010000db,.s 0x20003000200020002010000020000000201000002000200000100009f,.s 0x202000001000b0302008003220142042000080400010000340110002602020056002e1a0d,.s 0x2000500060080020000020102029400040000000401000002012000000006015c]
def set19_1_48g3 : List Pair := (Classify.Pack.Term.reps19_1g3.drop 48).zip [.s 0x200001000901020100058203001100010a0206100c011402300010000200140412007e1b01,.s 0x20001000600040005008002050001021900010101000102310001002500041199011a,.s 0xa000c000000050400000805000204000002000391000000000100000003890001,.s 0xa000c000000050400000805000204000002000389000000000100000003910001,.s 0x200020006020602030000010002ba011c0000010201000214000c0112001e00000b0c,.s 0x20001000800040400000000020102021800020001011100a80008041201010190001b,.s 0x10200010012050202020006040600b4000000000012012001060000002a010008b00106,.s 0x101020000010902130100020400a4010000020120012000840002002a033200a00b19]
def set19_1_56g3 : List Pair := (Classify.Pack.Term.reps19_1g3.drop 56).zip [.s 0xa0101000a00200102060600200000000006000006018600000300021000080881,.s 0x4000a020900000300022301000020040a001e0200050400201020003000320000000c1299]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_0g3 : good 19 openCases19_1g3 set19_1_0g3 = true := by decide +kernel
  private theorem pass19_1_8g3 : good 19 openCases19_1g3 set19_1_8g3 = true := by decide +kernel
  private theorem pass19_1_16g3 : good 19 openCases19_1g3 set19_1_16g3 = true := by decide +kernel
  private theorem pass19_1_24g3 : good 19 openCases19_1g3 set19_1_24g3 = true := by decide +kernel
  private theorem pass19_1_32g3 : good 19 openCases19_1g3 set19_1_32g3 = true := by decide +kernel
  private theorem pass19_1_40g3 : good 19 openCases19_1g3 set19_1_40g3 = true := by decide +kernel
  private theorem pass19_1_48g3 : good 19 openCases19_1g3 set19_1_48g3 = true := by decide +kernel
  private theorem pass19_1_56g3 : good 19 openCases19_1g3 set19_1_56g3 = true := by decide +kernel
end
def table19_1g3 := set19_1_0g3 ++ set19_1_8g3 ++ set19_1_16g3 ++ set19_1_24g3 ++ set19_1_32g3 ++ set19_1_40g3 ++ set19_1_48g3 ++ set19_1_56g3
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened19_1g3 : Eliminate 19 Classify.Pack.Term.reps19_1g3 openCases19_1g3 := by
  exact Audit.Short.finish table19_1g3 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass19_1_0g3 pass19_1_8g3) pass19_1_16g3) pass19_1_24g3) pass19_1_32g3) pass19_1_40g3) pass19_1_48g3) pass19_1_56g3) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained19_1g3 : List Nat := [0x69a67858947b37a35634828b25724617914513b12a08a05b049023016]
theorem final19_1g3 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 19 Classify.Pack.Term.reps19_1g3 retained19_1g3 :=
  finish19 _ _ _ screened19_1g3 (by decide +kernel) K
end Audit.Short

namespace Classify.Site
open Lean.Grind Classify.Twelve Orchard.Stage Orchard.Orbit Classify.Pack.Term
set_option maxHeartbeats 5000000 in
theorem starGroup3 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]
    : let V := Fin 12
    ∀ p : V → K × K × K,
    (∀ i j, i ≠ j → ∀ r : K, p i ≠ (r*(p j).1,r*(p j).2.1,r*(p j).2.2)) →
    let D := fun (a b c : K × K × K) =>
      (a.2.1*b.2.2-a.2.2*b.2.1)*c.1+(a.2.2*b.1-a.1*b.2.2)*c.2.1+(a.1*b.2.1-a.2.1*b.1)*c.2.2
    let E := fun i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, D (p i) (p j) (p l) = 0 ↔ l=i ∨ l=j ∨ l=k
    ∀ T : List (V × V × V), T.length = 19 →
    (∀ i j k, (i,j,k) ∈ T ↔ i<j ∧ j<k ∧ E i j k) →
    let U := T.flatMap fun (i,j,k) => [(i,j),(i,k),(j,k)]
    U.Nodup →
    (∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 1 ∧
      (∀ i j : V, i < j → ((0x3200600c020200000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
        (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) ∧
      ∃ s ∈ ([0x5b14b28b37b,0x8b17b23b45b] : List Nat), ∀ a : Nat, a < 4 →
        let d := fun c : Nat => u (Fin.ofNat 12 ((s >>> (12*a+c))%16))
        let x := d 8
        let y := d 4
        let z := d 0
        (x,y,z) ∈ T ∨ (y,x,z) ∈ T ∨ (x,z,y) ∈ T ∨ (z,x,y) ∈ T ∨ (y,z,x) ∈ T ∨ (z,y,x) ∈ T) →
    ∃ r ∈ ([0x69a67858947b37a35634828b25724617914513b12a08a05b049023016] : List Nat), ∃ f : V → V, Function.Injective f ∧
    ∀ a : Nat, a < 19 →
      let d := fun b : Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
      E (d 8) (d 4) (d 0) := by
  intro V₀ p np D E T size shape U disj code
  have hp := to_packing p shape disj
  obtain ⟨u,hu,b,hb,he,s,hs,inputs⟩ := code
  have eb : b = 0 := by omega
  subst b
  have e : omission T u 0x3200600c020200000 0 := he
  have hi := iso_of_code (g := graph19_1.1) hp hu e (by decide +kernel)
  have reads : Reads T u s := inputs
  have hit : Pack.Match T 19 reps19_1g3 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl
    · exact joined19_1_128 T hp u hi (live_row reads (by decide +kernel))
    · exact joined19_1_36 T hp u hi (live_row reads (by decide +kernel))
  have yes : Survives p 19 [0x69a67858947b37a35634828b25724617914513b12a08a05b049023016] :=
    result np shape size hit (Audit.Short.final19_1g3 K) (by decide +kernel)
  exact yes
end Classify.Site

theorem NineteenStars.part3 : NineteenStars.H3 :=
  Classify.Site.starGroup3 ℝ

/- The last three stars. -/
namespace Orchard.Stage
def s19_1_0 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a169268367456
def s19_1_1 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a169268356467015023049
def s19_1_2 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a169268356467014023059
def s19_1_3 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a169268356467013024059
def s19_1_4 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a169267356468015023049
def s19_1_5 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a169267356468014023059
def s19_1_6 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a169267356468013024059
def s19_1_7 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a169246356678015023049
def s19_1_8 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a169236456678013024059
def s19_1_9 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a156268367469
def s19_1_10 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a156267368469
def s19_1_11 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a156246368679019023045
def s19_1_12 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a156246368679014023059
def s19_1_13 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a156246368679012035049
def s19_1_14 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a156246367689019023045
def s19_1_15 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a156246367689014023059
def s19_1_16 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a156246367689012035049
def s19_1_17 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a156236469678
def s19_1_18 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a156236468679
def s19_1_19 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a156236467689
def s19_1_20 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a136268469567
def s19_1_21 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a136268467569
def s19_1_22 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a136267469568
def s19_1_23 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a136267468569
def s19_1_24 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a136246569678
def s19_1_25 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a136246568679019023045
def s19_1_26 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a136246568679015023049
def s19_1_27 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a136246568679014023059
def s19_1_28 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a136246568679012035049
def s19_1_29 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a136246567689019023045
def s19_1_30 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a136246567689015023049
def s19_1_31 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a136246567689014023059
def s19_1_32 : List Triple := Classify.Keys.row 12 0x8b17b25b34b06a136246567689012035049
def s19_1_33 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05614626836769a049159789
def s19_1_34 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05614626836769a019489579
def s19_1_35 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05614626836769a019479589
def s19_1_36 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05614626836769a019459789
def s19_1_37 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05614626736869a049159789
def s19_1_38 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05614626736869a019489579
def s19_1_39 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05614626736869a019479589
def s19_1_40 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05614626736869a019459789
def s19_1_41 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05614623667869a019489579
def s19_1_42 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05614623667869a019479589
def s19_1_43 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05613626a46967801902403a
def s19_1_44 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05613626a46967801402309a
def s19_1_45 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05613626846769a049159789
def s19_1_46 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05613626846769a019459789
def s19_1_47 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05613626746869a049159789
def s19_1_48 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05613626746869a019459789
def s19_1_49 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05613624667869a01a023049
def s19_1_50 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05613624667869a01203a049
def s19_1_51 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05612636a46967801402309a
def s19_1_52 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05612636a46967801302409a
def s19_1_53 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05612636846769a049159789
def s19_1_54 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05612636846769a019459789
def s19_1_55 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05612636746869a049159789
def s19_1_56 : List Triple := Classify.Keys.row 12 0x8b17b25b34b05612636746869a019459789
def s19_1_311 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a179489569016025034
def s19_1_312 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a179489569014026035
def s19_1_313 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a179489569013026045
def s19_1_314 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a179489569013025046
def s19_1_315 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a179469589016025034
def s19_1_316 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a179469589014026035
def s19_1_317 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a179469589013026045
def s19_1_318 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a179469589013024056
def s19_1_319 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a179459689016025034
def s19_1_320 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a179459689014026035
def s19_1_321 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a179459689013025046
def s19_1_322 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a179459689013024056
def s19_1_323 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a169489579014026035
def s19_1_324 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a169489579013026045
def s19_1_325 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a169489579013025046
def s19_1_326 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a169489579013024056
def s19_1_327 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a169459789014026035
def s19_1_328 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a169459789013025046
def s19_1_329 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a169459789013024056
def s19_1_330 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a149589679016025034
def s19_1_331 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a149589679013026045
def s19_1_332 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a149589679013025046
def s19_1_333 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a149589679013024056
def s19_1_334 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a149579689016025034
def s19_1_335 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a149579689013026045
def s19_1_336 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a149579689013025046
def s19_1_337 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a149579689013024056
def s19_1_338 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a149569789016025034
def s19_1_339 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a149569789013026045
def s19_1_340 : List Triple := Classify.Keys.row 11 0x8b15b23b47b09a149569789013025046
def s19_1_341 : List Triple := Classify.Keys.row 11 0x8b15b23b47b06919a48957901402a035
def s19_1_342 : List Triple := Classify.Keys.row 11 0x8b15b23b47b06919a48957901302a045
def s19_1_343 : List Triple := Classify.Keys.row 11 0x8b15b23b47b06919a45978901402a035
def s19_1_344 : List Triple := Classify.Keys.row 11 0x8b15b23b47b06914958979a01a025034
def s19_1_345 : List Triple := Classify.Keys.row 11 0x8b15b23b47b06914958979a01302a045
def s19_1_346 : List Triple := Classify.Keys.row 11 0x8b15b23b47b05919a48967901602a034
def s19_1_347 : List Triple := Classify.Keys.row 11 0x8b15b23b47b05919a48967901402a036
def s19_1_348 : List Triple := Classify.Keys.row 11 0x8b15b23b47b05919a48967901302a046
def s19_1_349 : List Triple := Classify.Keys.row 11 0x8b15b23b47b05919a48967901302406a
def s19_1_350 : List Triple := Classify.Keys.row 11 0x8b15b23b47b05919a46978901602a034
def s19_1_351 : List Triple := Classify.Keys.row 11 0x8b15b23b47b05919a46978901402a036
def s19_1_352 : List Triple := Classify.Keys.row 11 0x8b15b23b47b05919a46978901302406a
def s19_1_353 : List Triple := Classify.Keys.row 11 0x8b15b23b47b05917948969a03a12a78a
def s19_1_354 : List Triple := Classify.Keys.row 11 0x8b15b23b47b05914969a78901a026034
def s19_1_355 : List Triple := Classify.Keys.row 11 0x8b15b23b47b05914969a78901602a034
def s19_1_356 : List Triple := Classify.Keys.row 11 0x8b15b23b47b05914969a78901302a046
def s19_1_357 : List Triple := Classify.Keys.row 11 0x8b15b23b47b04919a58967901602a035
def s19_1_358 : List Triple := Classify.Keys.row 11 0x8b15b23b47b04919a58967901302a056
def s19_1_359 : List Triple := Classify.Keys.row 11 0x8b15b23b47b04919a58967901302506a
def s19_1_360 : List Triple := Classify.Keys.row 11 0x8b15b23b47b04919a56978901602a035
def s19_1_361 : List Triple := Classify.Keys.row 11 0x8b15b23b47b04919a56978901302506a
def s19_1_362 : List Triple := Classify.Keys.row 11 0x8b15b23b47b04917958969a03a12a78a
def s19_1_363 : List Triple := Classify.Keys.row 11 0x8b15b23b47b01945969a78903a17a28a
def s19_1_552 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a169267368456
def s19_1_553 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a169267356468014023089
def s19_1_554 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a169267356468012038049
def s19_1_555 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a169267356468012034089
def s19_1_556 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a169267346568
def s19_1_557 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a169256346678014023089
def s19_1_558 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a169256346678012038049
def s19_1_559 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a169246368567014023089
def s19_1_560 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a169246368567012034089
def s19_1_561 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a169246367568014023089
def s19_1_562 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a169246367568012038049
def s19_1_563 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a169246367568012034089
def s19_1_564 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a169246356678014023089
def s19_1_565 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a169246356678012038049
def s19_1_566 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a169246356678012034089
def s19_1_567 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a169236456678012038049
def s19_1_568 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a169236456678012034089
def s19_1_569 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a167256368469
def s19_1_570 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a167246368569
def s19_1_571 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a167236469568
def s19_1_572 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a167236468569
def s19_1_573 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a156267368469
def s19_1_574 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a156246368679
def s19_1_575 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a156236468679
def s19_1_576 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a146267368569
def s19_1_577 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a146256368679
def s19_1_578 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a126368469567019023048
def s19_1_579 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06a126368456679019023048
def s19_1_580 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06916a267368456
def s19_1_581 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a26735646801402a038
def s19_1_582 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a26735646801402308a
def s19_1_583 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a26735646801203408a
def s19_1_584 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06916a267346568
def s19_1_585 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a25634667801402a038
def s19_1_586 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a25634667801402308a
def s19_1_587 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a25634667801203a048
def s19_1_588 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a24636856701402308a
def s19_1_589 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a24636856701203a048
def s19_1_590 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a24636856701203408a
def s19_1_591 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a24636756801402a038
def s19_1_592 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a24636756801402308a
def s19_1_593 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a24636756801203a048
def s19_1_594 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a24636756801203408a
def s19_1_595 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a24635667801402a038
def s19_1_596 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a24635667801402308a
def s19_1_597 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a24635667801203a048
def s19_1_598 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a24635667801203408a
def s19_1_599 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a23645667801402a038
def s19_1_600 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a23645667801203a048
def s19_1_601 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06916a23645667801203408a
def s19_1_602 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06916726a368456
def s19_1_603 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06916726a356468
def s19_1_604 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06916726a346568
def s19_1_605 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06916725636a468
def s19_1_606 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06916724636a568
def s19_1_607 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06915626a367468
def s19_1_608 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06915626736a468
def s19_1_609 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06914626a368567
def s19_1_610 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06816726a35646901902403a
def s19_1_611 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06816726a35646901402309a
def s19_1_612 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06816726a35646901203409a
def s19_1_613 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06816726a34656901a023049
def s19_1_614 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06816726a34656901902403a
def s19_1_615 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06816726a34656901402309a
def s19_1_616 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06816726a34656901203a049
def s19_1_617 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06816725634669a049159789
def s19_1_618 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06816725634669a019459789
def s19_1_619 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06816724635669a049159789
def s19_1_620 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06816724635669a019459789
def s19_1_621 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06816723645669a049159789
def s19_1_622 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06815626a367469
def s19_1_623 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06815626736a46901902a034
def s19_1_624 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06815626736a46901402309a
def s19_1_625 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06815626736a46901203409a
def s19_1_626 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06815626734669a01a023049
def s19_1_627 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06815626734669a01902403a
def s19_1_628 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06815626734669a01203a049
def s19_1_629 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06815624636769a
def s19_1_630 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06814626a36756901a023049
def s19_1_631 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06814626a36756901902403a
def s19_1_632 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06814626a36756901203a049
def s19_1_633 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06814626a36756901203409a
def s19_1_634 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06814625636769a01a023049
def s19_1_635 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06814625636769a01902a034
def s19_1_636 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06814625636769a01902403a
def s19_1_637 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06814625636769a01203a049
def s19_1_638 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06814623656769a
def s19_1_639 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06812636a46956701902a034
def s19_1_640 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06812636a46956701402309a
def s19_1_641 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06812634656769a01a023049
def s19_1_642 : List Triple := Classify.Keys.row 12 0x5b13b28b47b06812634656769a01902403a
def s19_1_643 : List Triple := Classify.Keys.row 12 0x5b13b28b47b04615626736869a01a023089
def s19_1_644 : List Triple := Classify.Keys.row 12 0x5b13b28b47b04615626736869a01902308a
def s19_1_645 : List Triple := Classify.Keys.row 12 0x5b13b28b47b04615626736869a01203a089
def s19_1_646 : List Triple := Classify.Keys.row 12 0x5b13b28b47b04612636856769a089179459
def s19_1_647 : List Triple := Classify.Keys.row 12 0x5b13b28b47b03615626746869a089179459
def s19_1_648 : List Triple := Classify.Keys.row 12 0x5b13b28b47b03615626746869a089149579
def s19_1_649 : List Triple := Classify.Keys.row 12 0x5b13b28b47b03615626746869a019459789
def s19_1_650 : List Triple := Classify.Keys.row 12 0x5b13b28b47b03614626756869a089179459
def s19_1_651 : List Triple := Classify.Keys.row 12 0x5b13b28b47b03614626756869a049159789
def s19_1_652 : List Triple := Classify.Keys.row 12 0x5b13b28b47b03614626756869a019459789
def s19_1_653 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a169268356467
def s19_1_654 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a169267356468
def s19_1_655 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a169246356678
def s19_1_656 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a169236456678
def s19_1_657 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a156246368679
def s19_1_658 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a156246367689
def s19_1_659 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a136246568679
def s19_1_660 : List Triple := Classify.Keys.row 9 0x8b17b25b34b06a136246567689
def s19_1_661 : List Triple := Classify.Keys.row 9 0x8b17b25b34b05614626836769a
def s19_1_662 : List Triple := Classify.Keys.row 9 0x8b17b25b34b05614626736869a
def s19_1_663 : List Triple := Classify.Keys.row 9 0x8b17b25b34b05614623667869a
def s19_1_664 : List Triple := Classify.Keys.row 9 0x8b17b25b34b05613626a469678
def s19_1_665 : List Triple := Classify.Keys.row 9 0x8b17b25b34b05613626846769a
def s19_1_666 : List Triple := Classify.Keys.row 9 0x8b17b25b34b05613626746869a
def s19_1_667 : List Triple := Classify.Keys.row 9 0x8b17b25b34b05613624667869a
def s19_1_668 : List Triple := Classify.Keys.row 9 0x8b17b25b34b05612636a469678
def s19_1_669 : List Triple := Classify.Keys.row 9 0x8b17b25b34b05612636846769a
def s19_1_670 : List Triple := Classify.Keys.row 9 0x8b17b25b34b05612636746869a
def s19_1_671 : List Triple := Classify.Keys.row 9 0x8b17b25b34b01626a356469678
def s19_1_672 : List Triple := Classify.Keys.row 9 0x8b17b25b34b01624635667869a
def s19_1_673 : List Triple := Classify.Keys.row 9 0x8b17b25b34b01623645667869a
def s19_1_718 : List Triple := Classify.Keys.row 8 0x8b15b23b47b09a179489569
def s19_1_719 : List Triple := Classify.Keys.row 8 0x8b15b23b47b09a179469589
def s19_1_720 : List Triple := Classify.Keys.row 8 0x8b15b23b47b09a179459689
def s19_1_721 : List Triple := Classify.Keys.row 8 0x8b15b23b47b09a169489579
def s19_1_722 : List Triple := Classify.Keys.row 8 0x8b15b23b47b09a169459789
def s19_1_723 : List Triple := Classify.Keys.row 8 0x8b15b23b47b09a149589679
def s19_1_724 : List Triple := Classify.Keys.row 8 0x8b15b23b47b09a149579689
def s19_1_725 : List Triple := Classify.Keys.row 8 0x8b15b23b47b09a149569789
def s19_1_726 : List Triple := Classify.Keys.row 8 0x8b15b23b47b06919a489579
def s19_1_727 : List Triple := Classify.Keys.row 8 0x8b15b23b47b06919a459789
def s19_1_728 : List Triple := Classify.Keys.row 8 0x8b15b23b47b06914958979a
def s19_1_729 : List Triple := Classify.Keys.row 8 0x8b15b23b47b05919a489679
def s19_1_730 : List Triple := Classify.Keys.row 8 0x8b15b23b47b05919a469789
def s19_1_731 : List Triple := Classify.Keys.row 8 0x8b15b23b47b05917948969a
def s19_1_732 : List Triple := Classify.Keys.row 8 0x8b15b23b47b05914969a789
def s19_1_733 : List Triple := Classify.Keys.row 8 0x8b15b23b47b04919a589679
def s19_1_734 : List Triple := Classify.Keys.row 8 0x8b15b23b47b04919a569789
def s19_1_735 : List Triple := Classify.Keys.row 8 0x8b15b23b47b04917958969a
def s19_1_736 : List Triple := Classify.Keys.row 8 0x8b15b23b47b01945969a789
def s19_1_782 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a169267356468
def s19_1_783 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a169256346678
def s19_1_784 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a169246368567
def s19_1_785 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a169246367568
def s19_1_786 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a169246356678
def s19_1_787 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a169236456678
def s19_1_788 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a126368469567
def s19_1_789 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06a126368456679
def s19_1_790 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06916a267356468
def s19_1_791 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06916a256346678
def s19_1_792 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06916a246368567
def s19_1_793 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06916a246367568
def s19_1_794 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06916a246356678
def s19_1_795 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06916a236456678
def s19_1_796 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06816726a356469
def s19_1_797 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06816726a346569
def s19_1_798 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06816725634669a
def s19_1_799 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06816724635669a
def s19_1_800 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06816723645669a
def s19_1_801 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06815626736a469
def s19_1_802 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06815626734669a
def s19_1_803 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06814626a367569
def s19_1_804 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06814625636769a
def s19_1_805 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06812636a469567
def s19_1_806 : List Triple := Classify.Keys.row 9 0x5b13b28b47b06812634656769a
def s19_1_807 : List Triple := Classify.Keys.row 9 0x5b13b28b47b04615626736869a
def s19_1_808 : List Triple := Classify.Keys.row 9 0x5b13b28b47b04612636856769a
def s19_1_809 : List Triple := Classify.Keys.row 9 0x5b13b28b47b03615626746869a
def s19_1_810 : List Triple := Classify.Keys.row 9 0x5b13b28b47b03614626756869a
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids19_1_0 : List (List Triple) := [s19_1_1,s19_1_2,s19_1_3]
private def maps19_1_0 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_1 : List (List Triple) := [s19_1_4,s19_1_5,s19_1_6]
private def maps19_1_1 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_2 : List (List Triple) := [s19_1_7]
private def maps19_1_2 : List Nat := [946151867448502692682068440383488,946151871999683390547705184124928]
def kids19_1_3 : List (List Triple) := [s19_1_8]
private def maps19_1_3 : List Nat := [946151867448502692682068440383488,946151871999683390547705184124928]
def kids19_1_4 : List (List Triple) := [s19_1_11,s19_1_12,s19_1_13]
private def maps19_1_4 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_5 : List (List Triple) := [s19_1_14,s19_1_15,s19_1_16]
private def maps19_1_5 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_6 : List (List Triple) := [s19_1_25,s19_1_26,s19_1_27,s19_1_28]
private def maps19_1_6 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_7 : List (List Triple) := [s19_1_29,s19_1_30,s19_1_31,s19_1_32]
private def maps19_1_7 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_8 : List (List Triple) := [s19_1_33,s19_1_34,s19_1_35,s19_1_36]
private def maps19_1_8 : List Nat := [946133298347844236621697844789251,946133298347844236621697844789250,946133298347844236621697844789249,946133298347844236621697844789248]
def kids19_1_9 : List (List Triple) := [s19_1_37,s19_1_38,s19_1_39,s19_1_40]
private def maps19_1_9 : List Nat := [946133298347844236621697844789251,946133298347844236621697844789250,946133298347844236621697844789249,946133298347844236621697844789248]
def kids19_1_10 : List (List Triple) := [s19_1_41,s19_1_42]
private def maps19_1_10 : List Nat := [946133298347844236621697844789249,946133298347844236621697844789248]
def kids19_1_11 : List (List Triple) := [s19_1_43,s19_1_44]
private def maps19_1_11 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_12 : List (List Triple) := [s19_1_45,s19_1_46]
private def maps19_1_12 : List Nat := [946004552584376522542180770889729,946004552584376522542180770889728,946151871999683390547705184124928]
def kids19_1_13 : List (List Triple) := [s19_1_47,s19_1_48]
private def maps19_1_13 : List Nat := [945985983483718066481810175295489,945985983483718066481810175295488,946151871999683390547705184124928]
def kids19_1_14 : List (List Triple) := [s19_1_49,s19_1_50]
private def maps19_1_14 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_15 : List (List Triple) := [s19_1_51,s19_1_52]
private def maps19_1_15 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_16 : List (List Triple) := [s19_1_53,s19_1_54]
private def maps19_1_16 : List Nat := [946004552584376522542180770889729,946004552584376522542180770889728,946151871999683390547705184124928]
def kids19_1_17 : List (List Triple) := [s19_1_55,s19_1_56]
private def maps19_1_17 : List Nat := [945985983483718066481810175295489,945985983483718066481810175295488,946151871999683390547705184124928]
def kids19_1_18 : List (List Triple) := []
private def maps19_1_18 : List Nat := []
def kids19_1_19 : List (List Triple) := []
private def maps19_1_19 : List Nat := []
def kids19_1_20 : List (List Triple) := []
private def maps19_1_20 : List Nat := []
def kids19_1_21 : List (List Triple) := [s19_1_0,s19_1_653,s19_1_654,s19_1_655,s19_1_656,s19_1_9,s19_1_10,s19_1_657,s19_1_658,s19_1_17,s19_1_18,s19_1_19,s19_1_20,s19_1_21,s19_1_22,s19_1_23,s19_1_24,s19_1_659,s19_1_660,s19_1_661,s19_1_662,s19_1_663,s19_1_664,s19_1_665,s19_1_666,s19_1_667,s19_1_668,s19_1_669,s19_1_670,s19_1_671,s19_1_672,s19_1_673]
private def sub19_1_21b1 : List Triple := Classify.Keys.row 5 0x8b17b25b34b016
private def maps19_1_21b1 : List Nat := [941232283497132837717706570334239,945985988034898764347446919036932,946004557135557220407817514631172,946004552584376522542180770889749,945985983483718066481810175295497,946004557135557220407817514631189,946004552584376522542180770889737,945985988034898764347446919036937,946004557135557220407817514631177,941232283497132837717706570334238,945985988034898764347446919036931,946004557135557220407817514631171,945985988034898764347446919036953,945985988034898764347446919036944,946004557135557220407817514631193,946004557135557220407817514631184,941232288048313535583343314075664,941250857148971991643713909669904,946151867448502692682068440383517,945985983483718066481810175295513,945985983483718066481810175295504,941250852597791293778077165928469,941232283497132837717706570334217,945985983483718066481810175295510,945985988034898764347446919036954,946004552584376522542180770889753,946004552584376522542180770889744,941250857148971991643713909669909,941250852597791293778077165928457,946004552584376522542180770889750,946004557135557220407817514631194,941232283497132837717706570334224,941250852597791293778077165928464,941232288048313535583343314075677,941232288048313535583343314075657,945985983483718066481810175295514,945985988034898764347446919036950,941250857148971991643713909669897,946004552584376522542180770889754,946004557135557220407817514631190]
private def sub19_1_21b2 : List Triple := Classify.Keys.row 5 0x8b17b25b34b026
private def maps19_1_21b2 : List Nat := [941398167461917463917964835422229,945985988034898764347446919036928,946004552584376522542180770889728,946004552584376522542180770889747,945985983483718066481810175295494,946004557135557220407817514631188,946004552584376522542180770889733,945985988034898764347446919036933,946004557135557220407817514631174,946133298347844236621697844789273,945985988034898764347446919036929,946004557135557220407817514631170,946133298347844236621697844789271,945985988034898764347446919036941,946133298347844236621697844789272,946004557135557220407817514631183,941232288048313535583343314075663,941250857148971991643713909669901,946133298347844236621697844789270,946133302899024934487334588530715,945985988034898764347446919036940,946133302899024934487334588530716,946004557135557220407817514631182,941232283497132837717706570334222,941250852597791293778077165928460,946133302899024934487334588530714,945985983483718066481810175295495,946004552584376522542180770889736,941379598361259007857594239827978,941379598361259007857594239827979,941379598361259007857594239827977,941379598361259007857594239827974,941379598361259007857594239827973,946133298347844236621697844789265,946133298347844236621697844789266,946133298347844236621697844789264,941232288048313535583343314075658,946133298347844236621697844789260,946133298347844236621697844789261,941250857148971991643713909669899,946133298347844236621697844789262,946133298347844236621697844789263]
private def sub19_1_21b3 : List Triple := Classify.Keys.row 5 0x8b17b25b34b036
private def maps19_1_21b3 : List Nat := [941398172013098161783601579163669,945985983483718066481810175295488,946004557135557220407817514631168,946004552584376522542180770889748,945985983483718066481810175295493,946004557135557220407817514631187,946004552584376522542180770889734,945985988034898764347446919036934,946004557135557220407817514631173,946133298347844236621697844789275,945985983483718066481810175295500,946133298347844236621697844789276,946004552584376522542180770889742,941232288048313535583343314075662,941250857148971991643713909669900,946133298347844236621697844789274,946133302899024934487334588530713,945985983483718066481810175295489,946004552584376522542180770889730,946133302899024934487334588530711,945985983483718066481810175295501,946133302899024934487334588530712,946004552584376522542180770889743,941232283497132837717706570334223,941250852597791293778077165928461,946133302899024934487334588530710,945985988034898764347446919036935,946004557135557220407817514631176,941379602912439705723230983569418,941379602912439705723230983569419,941379602912439705723230983569417,941379602912439705723230983569413,941379602912439705723230983569414,946133302899024934487334588530705,946133302899024934487334588530706,946133302899024934487334588530704,941232283497132837717706570334218,946133302899024934487334588530701,946133302899024934487334588530700,941250852597791293778077165928459,946133302899024934487334588530703,946133302899024934487334588530702]
private def sub19_1_21b4 : List Triple := Classify.Keys.row 5 0x8b17b25b34b046
private def maps19_1_21b4 : List Nat := [946151867448502692682068440383513,945985988034898764347446919036930,946004557135557220407817514631169,946151867448502692682068440383512,945985988034898764347446919036943,946151867448502692682068440383511,946004557135557220407817514631181,941232288048313535583343314075661,941250857148971991643713909669903,946151867448502692682068440383510,946151867448502692682068440383516,945985983483718066481810175295502,946151867448502692682068440383515,946004552584376522542180770889740,941232288048313535583343314075660,941250857148971991643713909669902,946151867448502692682068440383514,946151867448502692682068440383509,941250852597791293778077165928448,941232288048313535583343314075648,946151867448502692682068440383507,941232283497132837717706570334214,946151867448502692682068440383508,941250852597791293778077165928453,941232288048313535583343314075653,941250857148971991643713909669894,945985988034898764347446919036938,946004557135557220407817514631179,945985983483718066481810175295505,941379598361259007857594239827982,946004552584376522542180770889746,941379598361259007857594239827980,941379598361259007857594239827984,941379598361259007857594239827983,941379598361259007857594239827981,946133298347844236621697844789258,946133298347844236621697844789259,946133298347844236621697844789257,946133298347844236621697844789255,946133298347844236621697844789254,946133298347844236621697844789256,946133298347844236621697844789253]
private def sub19_1_21b5 : List Triple := Classify.Keys.row 5 0x8b17b25b34b056
private def maps19_1_21b5 : List Nat := [941250857148971991643713909669916,945985988034898764347446919036942,941232288048313535583343314075675,946004557135557220407817514631180,941232283497132837717706570334220,941250852597791293778077165928462,941379598361259007857594239827994,941379602912439705723230983569433,945985983483718066481810175295490,946004552584376522542180770889729,941250852597791293778077165928472,945985983483718066481810175295503,941232283497132837717706570334231,946004552584376522542180770889741,941232283497132837717706570334221,941250852597791293778077165928463,941379602912439705723230983569430,946133298347844236621697844789269,941250857148971991643713909669888,941232283497132837717706570334208,941232288048313535583343314075668,941232283497132837717706570334213,941232283497132837717706570334227,941250852597791293778077165928454,941232288048313535583343314075654,941250857148971991643713909669893,945985983483718066481810175295498,946004552584376522542180770889739,945985988034898764347446919036945,946004557135557220407817514631186,941379602912439705723230983569424,941379602912439705723230983569423,941379602912439705723230983569421,941379602912439705723230983569422,941379602912439705723230983569420,946133302899024934487334588530698,946133302899024934487334588530699,946133302899024934487334588530697,946133302899024934487334588530695,946133302899024934487334588530696,946133302899024934487334588530693,946133302899024934487334588530694]
private def sub19_1_21b9 : List Triple := Classify.Keys.row 5 0x8b17b25b34b069
private def maps19_1_21b9 : List Nat := [945985983483718066481810175295496,946004552584376522542180770889735,941398167461917463917964835422219,941398167461917463917964835422218,941398167461917463917964835422217,941398167461917463917964835422213,941398167461917463917964835422214,945985988034898764347446919036936,946004557135557220407817514631175,941398172013098161783601579163659,941398172013098161783601579163658,941398172013098161783601579163657,941398172013098161783601579163654,941398172013098161783601579163653,945985988034898764347446919036939,946004557135557220407817514631178,945985983483718066481810175295506,941398167461917463917964835422220,946004552584376522542180770889745,941398167461917463917964835422222,941398167461917463917964835422224,941398167461917463917964835422221,941398167461917463917964835422223,945985983483718066481810175295499,946004552584376522542180770889738,945985988034898764347446919036946,946004557135557220407817514631185,941398172013098161783601579163664,941398172013098161783601579163661,941398172013098161783601579163663,941398172013098161783601579163660,941398172013098161783601579163662,946133302899024934487334588530692,941398167461917463917964835422208,941398172013098161783601579163648,946133302899024934487334588530691,946133298347844236621697844789249,946133298347844236621697844789250,946133302899024934487334588530689,946133302899024934487334588530688,946133302899024934487334588530690,946133298347844236621697844789248]
private def sub19_1_21b10 : List Triple := Classify.Keys.row 5 0x8b17b25b34b06a
private def maps19_1_21b10 : List Nat := [946151867448502692682068440383506,946151867448502692682068440383505,946151867448502692682068440383504,941232288048313535583343314075659,946151867448502692682068440383502,946151867448502692682068440383503,941250857148971991643713909669898,946151867448502692682068440383500,946151867448502692682068440383501,941232288048313535583343314075666,941250857148971991643713909669905,946151871999683390547705184124944,941232283497132837717706570334219,946151871999683390547705184124943,946151871999683390547705184124942,941250852597791293778077165928458,946151871999683390547705184124941,946151871999683390547705184124940,946151867448502692682068440383499,946151867448502692682068440383498,946151867448502692682068440383497,946151867448502692682068440383496,946151867448502692682068440383493,946151867448502692682068440383495,946151867448502692682068440383494,946151871999683390547705184124939,946151871999683390547705184124938,946151871999683390547705184124937,941232288048313535583343314075656,941250857148971991643713909669895,946151871999683390547705184124934,946151871999683390547705184124933,941379598361259007857594239827972,941379602912439705723230983569408,941379598361259007857594239827968,941379598361259007857594239827971,946151867448502692682068440383490,946151867448502692682068440383489,941379602912439705723230983569410,946151867448502692682068440383488,941379602912439705723230983569409,946151871999683390547705184124928]
private def first19_1_21 : List (List Triple) := [sub19_1_21b1,sub19_1_21b2,sub19_1_21b3,sub19_1_21b4,sub19_1_21b5,sub19_1_21b9,sub19_1_21b10]
private def id19_1_21 : List Nat := [946151871999683390547705184124928,946151871999683390547705184124929,946151871999683390547705184124930,946151871999683390547705184124931,946151871999683390547705184124932,946151871999683390547705184124933,946151871999683390547705184124934]
def kids19_1_65 : List (List Triple) := [s19_1_311,s19_1_312,s19_1_313,s19_1_314]
private def maps19_1_65 : List Nat := [946151871981974516236943951659011,946151871981974516236943951659010,946151871999683390547705184124931,946151871999683390547705184124930,946151871981974516236943951659009,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_66 : List (List Triple) := [s19_1_315,s19_1_316,s19_1_317,s19_1_318]
private def maps19_1_66 : List Nat := [946151871981974516236943951659011,946151871981974516236943951659010,946151871999683390547705184124931,946151871999683390547705184124930,946151871981974516236943951659009,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_67 : List (List Triple) := [s19_1_319,s19_1_320,s19_1_321,s19_1_322]
private def maps19_1_67 : List Nat := [946151871981974516236943951659011,946151871981974516236943951659010,946151871999683390547705184124931,946151871999683390547705184124930,946151871981974516236943951659009,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_68 : List (List Triple) := [s19_1_323,s19_1_324,s19_1_325,s19_1_326]
private def maps19_1_68 : List Nat := [946151871981974516236943951659011,946151871981974516236943951659010,946151871981974516236943951659009,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_69 : List (List Triple) := [s19_1_327,s19_1_328,s19_1_329]
private def maps19_1_69 : List Nat := [946151871981974516236943951659010,946151871981974516236943951659009,946151871999683390547705184124930,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_70 : List (List Triple) := [s19_1_330,s19_1_331,s19_1_332,s19_1_333]
private def maps19_1_70 : List Nat := [946151871981974516236943951659011,946151871981974516236943951659010,946151871981974516236943951659009,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_71 : List (List Triple) := [s19_1_334,s19_1_335,s19_1_336,s19_1_337]
private def maps19_1_71 : List Nat := [946151871981974516236943951659011,946151871981974516236943951659010,946151871981974516236943951659009,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_72 : List (List Triple) := [s19_1_338,s19_1_339,s19_1_340]
private def maps19_1_72 : List Nat := [946151871981974516236943951659010,946151871981974516236943951659009,946151871999683390547705184124930,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_73 : List (List Triple) := [s19_1_341,s19_1_342]
private def maps19_1_73 : List Nat := [946151871981974516236943951659009,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_74 : List (List Triple) := [s19_1_343]
private def maps19_1_74 : List Nat := [946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_75 : List (List Triple) := [s19_1_344,s19_1_345]
private def maps19_1_75 : List Nat := [946151871981974516236943951659009,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_76 : List (List Triple) := [s19_1_346,s19_1_347,s19_1_348,s19_1_349]
private def maps19_1_76 : List Nat := [946151871981974516236943951659011,946151871981974516236943951659010,946151871999683390547705184124931,946151871999683390547705184124930,946151871981974516236943951659009,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_77 : List (List Triple) := [s19_1_350,s19_1_351,s19_1_352]
private def maps19_1_77 : List Nat := [946151871981974516236943951659010,946151871999683390547705184124930,946151871981974516236943951659009,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_78 : List (List Triple) := [s19_1_353]
private def maps19_1_78 : List Nat := [945985983501426940792571407761408,945985983483718066481810175295488,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_79 : List (List Triple) := [s19_1_354,s19_1_355,s19_1_356]
private def maps19_1_79 : List Nat := [946151871981974516236943951659010,946151871999683390547705184124930,946151871981974516236943951659009,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_80 : List (List Triple) := [s19_1_357,s19_1_358,s19_1_359]
private def maps19_1_80 : List Nat := [946151871981974516236943951659010,946151871981974516236943951659009,946151871999683390547705184124930,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_81 : List (List Triple) := [s19_1_360,s19_1_361]
private def maps19_1_81 : List Nat := [946151871981974516236943951659009,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_82 : List (List Triple) := [s19_1_362]
private def maps19_1_82 : List Nat := [945985983501426940792571407761408,945985983483718066481810175295488,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_1_83 : List (List Triple) := [s19_1_363]
private def maps19_1_83 : List Nat := [946151871981974516236943951659008,945985983483718066481810175295488]
def kids19_1_84 : List (List Triple) := [s19_1_718,s19_1_719,s19_1_720,s19_1_721,s19_1_722,s19_1_723,s19_1_724,s19_1_725,s19_1_726,s19_1_727,s19_1_728,s19_1_729,s19_1_730,s19_1_731,s19_1_732,s19_1_733,s19_1_734,s19_1_735,s19_1_736]
private def maps19_1_84 : List Nat := [945985983501426940792571407761412,945985983501426940792571407761417,945985983483718066481810175295506,945985983501426940792571407761415,945985983501426940792571407761424,945985983501426940792571407761420,945985983501426940792571407761422,945985983501426940792571407761413,945985983501426940792571407761423,945985983501426940792571407761409,945985983483718066481810175295505,946151871981974516236943951659024,945985983501426940792571407761418,946151871981974516236943951659023,945985983501426940792571407761411,945985983501426940792571407761416,946151871981974516236943951659022,945985983501426940792571407761419,945985983501426940792571407761408,945985983483718066481810175295501,946151871981974516236943951659020,946151871981974516236943951659019,945985983501426940792571407761414,946151871981974516236943951659018,945985983501426940792571407761410,946151871981974516236943951659017,946151871981974516236943951659016,946151871981974516236943951659015,946151871981974516236943951659014,946151871981974516236943951659013,946151871981974516236943951659012,946151871981974516236943951659011,946151871981974516236943951659010,946151871981974516236943951659009,946151871981974516236943951659008]
def kids19_1_129 : List (List Triple) := [s19_1_553,s19_1_554,s19_1_555]
private def maps19_1_129 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_130 : List (List Triple) := [s19_1_557,s19_1_558]
private def maps19_1_130 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_131 : List (List Triple) := [s19_1_559,s19_1_560]
private def maps19_1_131 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_132 : List (List Triple) := [s19_1_561,s19_1_562,s19_1_563]
private def maps19_1_132 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_133 : List (List Triple) := [s19_1_564,s19_1_565,s19_1_566]
private def maps19_1_133 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_134 : List (List Triple) := [s19_1_567,s19_1_568]
private def maps19_1_134 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_135 : List (List Triple) := [s19_1_578]
private def maps19_1_135 : List Nat := [946013222698091061987637909782528,946151871999683390547705184124928]
def kids19_1_136 : List (List Triple) := [s19_1_579]
private def maps19_1_136 : List Nat := [946013222698091061987637909782528,946151871999683390547705184124928]
def kids19_1_137 : List (List Triple) := [s19_1_581,s19_1_582,s19_1_583]
private def maps19_1_137 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_138 : List (List Triple) := [s19_1_585,s19_1_586,s19_1_587]
private def maps19_1_138 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_139 : List (List Triple) := [s19_1_588,s19_1_589,s19_1_590]
private def maps19_1_139 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_140 : List (List Triple) := [s19_1_591,s19_1_592,s19_1_593,s19_1_594]
private def maps19_1_140 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_141 : List (List Triple) := [s19_1_595,s19_1_596,s19_1_597,s19_1_598]
private def maps19_1_141 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_142 : List (List Triple) := [s19_1_599,s19_1_600,s19_1_601]
private def maps19_1_142 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_143 : List (List Triple) := [s19_1_610,s19_1_611,s19_1_612]
private def maps19_1_143 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_144 : List (List Triple) := [s19_1_613,s19_1_614,s19_1_615,s19_1_616]
private def maps19_1_144 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_145 : List (List Triple) := [s19_1_617,s19_1_618]
private def maps19_1_145 : List Nat := [946004552584376522542180770889729,946004552584376522542180770889728,946151871999683390547705184124928]
def kids19_1_146 : List (List Triple) := [s19_1_619,s19_1_620]
private def maps19_1_146 : List Nat := [946004552584376522542180770889729,946004552584376522542180770889728,946151871999683390547705184124928]
def kids19_1_147 : List (List Triple) := [s19_1_621]
private def maps19_1_147 : List Nat := [946004552584376522542180770889728,946151871999683390547705184124928]
def kids19_1_148 : List (List Triple) := [s19_1_623,s19_1_624,s19_1_625]
private def maps19_1_148 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_149 : List (List Triple) := [s19_1_626,s19_1_627,s19_1_628]
private def maps19_1_149 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_150 : List (List Triple) := [s19_1_630,s19_1_631,s19_1_632,s19_1_633]
private def maps19_1_150 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_151 : List (List Triple) := [s19_1_634,s19_1_635,s19_1_636,s19_1_637]
private def maps19_1_151 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_152 : List (List Triple) := [s19_1_639,s19_1_640]
private def maps19_1_152 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_153 : List (List Triple) := [s19_1_641,s19_1_642]
private def maps19_1_153 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_154 : List (List Triple) := [s19_1_643,s19_1_644,s19_1_645]
private def maps19_1_154 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_1_155 : List (List Triple) := [s19_1_646]
private def maps19_1_155 : List Nat := [946013222698091061987637909782528,946004552584376522542180770889728]
def kids19_1_156 : List (List Triple) := [s19_1_647,s19_1_648,s19_1_649]
private def maps19_1_156 : List Nat := [946004552584376522542180770889730,946004552584376522542180770889729,946151871999683390547705184124929,946004552584376522542180770889728]
def kids19_1_157 : List (List Triple) := [s19_1_650,s19_1_651,s19_1_652]
private def maps19_1_157 : List Nat := [946004552584376522542180770889730,946004552584376522542180770889729,946151871999683390547705184124929,946004552584376522542180770889728]
def kids19_1_158 : List (List Triple) := [s19_1_552,s19_1_782,s19_1_556,s19_1_783,s19_1_784,s19_1_785,s19_1_786,s19_1_787,s19_1_569,s19_1_570,s19_1_571,s19_1_572,s19_1_573,s19_1_574,s19_1_575,s19_1_576,s19_1_577,s19_1_788,s19_1_789,s19_1_580,s19_1_790,s19_1_584,s19_1_791,s19_1_792,s19_1_793,s19_1_794,s19_1_795,s19_1_602,s19_1_603,s19_1_604,s19_1_605,s19_1_606,s19_1_607,s19_1_608,s19_1_609,s19_1_796,s19_1_797,s19_1_798,s19_1_799,s19_1_800,s19_1_622,s19_1_801,s19_1_802,s19_1_629,s19_1_803,s19_1_804,s19_1_638,s19_1_805,s19_1_806,s19_1_807,s19_1_808,s19_1_809,s19_1_810]
private def sub19_1_158b1 : List Triple := Classify.Keys.row 5 0x5b13b28b47b016
private def maps19_1_158b1 : List Nat := [946013222698091061987637909782567,946004552584376522542180770889754,946004552584376522542180770889735,946013222698091061987637909782574,946143201885968851102248045232138,941240953610847377624942547959835,946143201885968851102248045232139,946013222698091061987637909782565,946004552584376522542180770889753,946004552584376522542180770889734,946013222698091061987637909782570,941240953610847377624942547959838,946013222698091061987637909782576,946143201885968851102248045232136,941240953610847377624942547959816,946143201885968851102248045232158,946013222698091061987637909782564,946013222698091061987637909782566,946004552584376522542180770889750,946004552584376522542180770889731,941370932798725165815995005943851,941240953610847377624942547959836,946143201885968851102248045232137,946143201885968851102248045232159,946013222698091061987637909782563,946013222698091061987637909782571,941240953610847377624942547959839,946013222698091061987637909782573,941240953610847377624942547959837,941370932798725165815995005943854,941240953610847377624942547959818,946013222698091061987637909782572,946013222698091061987637909782568,941240953610847377624942547959817,946143201885968851102248045232156,946143201885968851102248045232163,946143201885968851102248045232157,946143201885968851102248045232164,941240953610847377624942547959819,941370932798725165815995005943848,946013222698091061987637909782569,946143201885968851102248045232155,946013222698091061987637909782575]
private def sub19_1_158b2 : List Triple := Classify.Keys.row 5 0x5b13b28b47b026
private def maps19_1_158b2 : List Nat := [946143201885968851102248045232170,946004552584376522542180770889752,946004552584376522542180770889733,946013222698091061987637909782579,941240953610847377624942547959841,946143201885968851102248045232177,946143201885968851102248045232140,941240953610847377624942547959820,946143201885968851102248045232161,946143201885968851102248045232169,941240953610847377624942547959851,941232283497132837717706570334229,941232283497132837717706570334210,946013222698091061987637909782580,941240953610847377624942547959840,946143201885968851102248045232143,946004552584376522542180770889760,941240953610847377624942547959848,946004552584376522542180770889773,941232283497132837717706570334237,946004552584376522542180770889771,941232283497132837717706570334239,941379602912439705723230983569454,941232283497132837717706570334218,946004552584376522542180770889768,946004552584376522542180770889772,941379602912439705723230983569424,946143201885968851102248045232129,946143201885968851102248045232130,941370932798725165815995005943822,946143201885968851102248045232128,941370932798725165815995005943819,941379602912439705723230983569423,941240953610847377624942547959821,946143201885968851102248045232148,941370932798725165815995005943836,946143201885968851102248045232149,941370932798725165815995005943838,941240953610847377624942547959822,941370932798725165815995005943840,941370932798725165815995005943841,946143201885968851102248045232147,941379602912439705723230983569442]
private def sub19_1_158b3 : List Triple := Classify.Keys.row 5 0x5b13b28b47b036
private def maps19_1_158b3 : List Nat := [941240953610847377624942547959854,946004552584376522542180770889747,946004552584376522542180770889728,946004552584376522542180770889777,946004552584376522542180770889740,941240953610847377624942547959842,946004552584376522542180770889743,946143201885968851102248045232171,946004552584376522542180770889749,946004552584376522542180770889730,941240953610847377624942547959860,941232283497132837717706570334240,941240953610847377624942547959823,946143201885968851102248045232160,946143201885968851102248045232168,946143201885968851102248045232173,946004552584376522542180770889748,946004552584376522542180770889729,941232283497132837717706570334259,941232283497132837717706570334241,946004552584376522542180770889761,946143201885968851102248045232172,941379602912439705723230983569451,941232283497132837717706570334236,946004552584376522542180770889770,941232283497132837717706570334238,941232283497132837717706570334219,946004552584376522542180770889769,941379602912439705723230983569448,941379602912439705723230983569421,941370932798725165815995005943810,946143201885968851102248045232133,941379602912439705723230983569422,941370932798725165815995005943818,941379602912439705723230983569420,941240953610847377624942547959824,941370932798725165815995005943829,941370932798725165815995005943837,946143201885968851102248045232152,941370932798725165815995005943839,941232283497132837717706570334222,941379602912439705723230983569441,941379602912439705723230983569440]
private def sub19_1_158b4 : List Triple := Classify.Keys.row 5 0x5b13b28b47b046
private def maps19_1_158b4 : List Nat := [946143201885968851102248045232176,946004552584376522542180770889751,946004552584376522542180770889732,946013222698091061987637909782577,941232283497132837717706570334242,941232283497132837717706570334258,946143201885968851102248045232145,941240953610847377624942547959825,946004552584376522542180770889762,946143201885968851102248045232175,946143201885968851102248045232174,941232283497132837717706570334227,941232283497132837717706570334208,941232283497132837717706570334257,941232283497132837717706570334220,941232283497132837717706570334223,946143201885968851102248045232162,946004552584376522542180770889774,941232283497132837717706570334235,946004552584376522542180770889776,941232283497132837717706570334216,941232283497132837717706570334217,946004552584376522542180770889775,941379602912439705723230983569426,941370932798725165815995005943808,941370932798725165815995005943821,946143201885968851102248045232132,941370932798725165815995005943817,941370932798725165815995005943824,941370932798725165815995005943823,941370932798725165815995005943816,941370932798725165815995005943820,941379602912439705723230983569425,941240953610847377624942547959826,941370932798725165815995005943827,941370932798725165815995005943835,941232283497132837717706570334224,946143201885968851102248045232151,941232283497132837717706570334221,941370932798725165815995005943842]
private def sub19_1_158b8 : List Triple := Classify.Keys.row 5 0x5b13b28b47b068
private def maps19_1_158b8 : List Nat := [941232283497132837717706570334256,946004552584376522542180770889736,946004552584376522542180770889737,941232283497132837717706570334254,946004552584376522542180770889755,941232283497132837717706570334255,946151871999683390547705184124974,946004552584376522542180770889738,941232283497132837717706570334253,946004552584376522542180770889757,941232283497132837717706570334251,941232283497132837717706570334248,946004552584376522542180770889759,941232283497132837717706570334252,946004552584376522542180770889739,946151871999683390547705184124971,946004552584376522542180770889756,941232283497132837717706570334250,941232283497132837717706570334249,946004552584376522542180770889758,946151871999683390547705184124968,941232283497132837717706570334247,941232283497132837717706570334246,946004552584376522542180770889763,941232283497132837717706570334245,946004552584376522542180770889764,941232283497132837717706570334244,941379602912439705723230983569443,946143201885968851102248045232135,946143201885968851102248045232131,941379602912439705723230983569417,946143201885968851102248045232134,941379602912439705723230983569419,941379602912439705723230983569416,941379602912439705723230983569418,946143201885968851102248045232154,941379602912439705723230983569435,946143201885968851102248045232150,941379602912439705723230983569439,946143201885968851102248045232153,941379602912439705723230983569437,941379602912439705723230983569438,941379602912439705723230983569436]
private def sub19_1_158b9 : List Triple := Classify.Keys.row 5 0x5b13b28b47b069
private def maps19_1_158b9 : List Nat := [946013222698091061987637909782551,946004552584376522542180770889744,946004552584376522542180770889741,946013222698091061987637909782547,946143201885968851102248045232146,946013222698091061987637909782555,946013222698091061987637909782562,941240953610847377624942547959827,946143201885968851102248045232142,946013222698091061987637909782548,946143201885968851102248045232141,946013222698091061987637909782556,941240953610847377624942547959829,946013222698091061987637909782560,946013222698091061987637909782558,946013222698091061987637909782561,946151871999683390547705184124962,946004552584376522542180770889742,946013222698091061987637909782549,946143201885968851102248045232144,946013222698091061987637909782557,946013222698091061987637909782552,946151871999683390547705184124961,946013222698091061987637909782559,946151871999683390547705184124960,946013222698091061987637909782554,946013222698091061987637909782550,946151871999683390547705184124959,946013222698091061987637909782553,946151871999683390547705184124958,946151871999683390547705184124957,946151871999683390547705184124956,946151871999683390547705184124955,941379602912439705723230983569434,941379602912439705723230983569427,941379602912439705723230983569433,941379602912439705723230983569432,941379602912439705723230983569431,941379602912439705723230983569430,941379602912439705723230983569429,946151871999683390547705184124949,941379602912439705723230983569428,946151871999683390547705184124947]
private def sub19_1_158b10 : List Triple := Classify.Keys.row 5 0x5b13b28b47b06a
private def maps19_1_158b10 : List Nat := [946013222698091061987637909782532,946013222698091061987637909782541,946013222698091061987637909782537,946013222698091061987637909782544,946013222698091061987637909782536,946013222698091061987637909782528,946013222698091061987637909782543,946013222698091061987637909782540,946013222698091061987637909782546,946013222698091061987637909782545,941240953610847377624942547959808,946013222698091061987637909782542,946013222698091061987637909782539,946013222698091061987637909782529,946151871999683390547705184124944,941240953610847377624942547959810,946151871999683390547705184124943,946151871999683390547705184124942,946013222698091061987637909782538,946013222698091061987637909782530,946151871999683390547705184124941,946013222698091061987637909782533,946151871999683390547705184124940,946013222698091061987637909782535,946151871999683390547705184124939,946151871999683390547705184124938,946013222698091061987637909782531,946151871999683390547705184124937,946013222698091061987637909782534,946151871999683390547705184124936,941379602912439705723230983569415,941379602912439705723230983569408,941379602912439705723230983569414,941379602912439705723230983569413,941379602912439705723230983569412,941379602912439705723230983569411,941379602912439705723230983569410,946151871999683390547705184124930,941379602912439705723230983569409,946151871999683390547705184124928]
private def first19_1_158 : List (List Triple) := [sub19_1_158b1,sub19_1_158b2,sub19_1_158b3,sub19_1_158b4,sub19_1_158b8,sub19_1_158b9,sub19_1_158b10]
private def id19_1_158 : List Nat := [946151871999683390547705184124928,946151871999683390547705184124929,946151871999683390547705184124930,946151871999683390547705184124931,946151871999683390547705184124932,946151871999683390547705184124933,946151871999683390547705184124934]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_0 : allSteps graph19_1.1 kids19_1_0 (starPaths graph19_1.1 s19_1_653 0xba9876543210 10) maps19_1_0 = true := by decide +kernel
  theorem branch19_1_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_0, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_653 m keys :=
    reduce 0xba9876543210 10 maps19_1_0 pass19_1_0 h
  private theorem pass19_1_1 : allSteps graph19_1.1 kids19_1_1 (starPaths graph19_1.1 s19_1_654 0xba9876543210 10) maps19_1_1 = true := by decide +kernel
  theorem branch19_1_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_1, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_654 m keys :=
    reduce 0xba9876543210 10 maps19_1_1 pass19_1_1 h
  private theorem pass19_1_2 : allSteps graph19_1.1 kids19_1_2 (starPaths graph19_1.1 s19_1_655 0xba9876543210 10) maps19_1_2 = true := by decide +kernel
  theorem branch19_1_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_2, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_655 m keys :=
    reduce 0xba9876543210 10 maps19_1_2 pass19_1_2 h
  private theorem pass19_1_3 : allSteps graph19_1.1 kids19_1_3 (starPaths graph19_1.1 s19_1_656 0xba9876543210 10) maps19_1_3 = true := by decide +kernel
  theorem branch19_1_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_3, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_656 m keys :=
    reduce 0xba9876543210 10 maps19_1_3 pass19_1_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_4 : allSteps graph19_1.1 kids19_1_4 (starPaths graph19_1.1 s19_1_657 0xba9876543210 10) maps19_1_4 = true := by decide +kernel
  theorem branch19_1_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_4, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_657 m keys :=
    reduce 0xba9876543210 10 maps19_1_4 pass19_1_4 h
  private theorem pass19_1_5 : allSteps graph19_1.1 kids19_1_5 (starPaths graph19_1.1 s19_1_658 0xba9876543210 10) maps19_1_5 = true := by decide +kernel
  theorem branch19_1_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_5, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_658 m keys :=
    reduce 0xba9876543210 10 maps19_1_5 pass19_1_5 h
  private theorem pass19_1_6 : allSteps graph19_1.1 kids19_1_6 (starPaths graph19_1.1 s19_1_659 0xba9876543210 10) maps19_1_6 = true := by decide +kernel
  theorem branch19_1_6 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_6, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_659 m keys :=
    reduce 0xba9876543210 10 maps19_1_6 pass19_1_6 h
  private theorem pass19_1_7 : allSteps graph19_1.1 kids19_1_7 (starPaths graph19_1.1 s19_1_660 0xba9876543210 10) maps19_1_7 = true := by decide +kernel
  theorem branch19_1_7 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_7, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_660 m keys :=
    reduce 0xba9876543210 10 maps19_1_7 pass19_1_7 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_8 : allSteps graph19_1.1 kids19_1_8 (starPaths graph19_1.1 s19_1_661 0xba8765432109 8) maps19_1_8 = true := by decide +kernel
  theorem branch19_1_8 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_8, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_661 m keys :=
    reduce 0xba8765432109 8 maps19_1_8 pass19_1_8 h
  private theorem pass19_1_9 : allSteps graph19_1.1 kids19_1_9 (starPaths graph19_1.1 s19_1_662 0xba8765432109 8) maps19_1_9 = true := by decide +kernel
  theorem branch19_1_9 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_9, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_662 m keys :=
    reduce 0xba8765432109 8 maps19_1_9 pass19_1_9 h
  private theorem pass19_1_10 : allSteps graph19_1.1 kids19_1_10 (starPaths graph19_1.1 s19_1_663 0xba8765432109 8) maps19_1_10 = true := by decide +kernel
  theorem branch19_1_10 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_10, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_663 m keys :=
    reduce 0xba8765432109 8 maps19_1_10 pass19_1_10 h
  private theorem pass19_1_11 : allSteps graph19_1.1 kids19_1_11 (starPaths graph19_1.1 s19_1_664 0xba9876543210 10) maps19_1_11 = true := by decide +kernel
  theorem branch19_1_11 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_11, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_664 m keys :=
    reduce 0xba9876543210 10 maps19_1_11 pass19_1_11 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_12 : allSteps graph19_1.1 kids19_1_12 (starPaths graph19_1.1 s19_1_665 0xba8765432109 8) maps19_1_12 = true := by decide +kernel
  theorem branch19_1_12 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_12, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_665 m keys :=
    reduce 0xba8765432109 8 maps19_1_12 pass19_1_12 h
  private theorem pass19_1_13 : allSteps graph19_1.1 kids19_1_13 (starPaths graph19_1.1 s19_1_666 0xba8765432109 8) maps19_1_13 = true := by decide +kernel
  theorem branch19_1_13 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_13, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_666 m keys :=
    reduce 0xba8765432109 8 maps19_1_13 pass19_1_13 h
  private theorem pass19_1_14 : allSteps graph19_1.1 kids19_1_14 (starPaths graph19_1.1 s19_1_667 0xba9876543210 10) maps19_1_14 = true := by decide +kernel
  theorem branch19_1_14 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_14, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_667 m keys :=
    reduce 0xba9876543210 10 maps19_1_14 pass19_1_14 h
  private theorem pass19_1_15 : allSteps graph19_1.1 kids19_1_15 (starPaths graph19_1.1 s19_1_668 0xba9876543210 10) maps19_1_15 = true := by decide +kernel
  theorem branch19_1_15 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_15, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_668 m keys :=
    reduce 0xba9876543210 10 maps19_1_15 pass19_1_15 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_16 : allSteps graph19_1.1 kids19_1_16 (starPaths graph19_1.1 s19_1_669 0xba8765432109 8) maps19_1_16 = true := by decide +kernel
  theorem branch19_1_16 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_16, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_669 m keys :=
    reduce 0xba8765432109 8 maps19_1_16 pass19_1_16 h
  private theorem pass19_1_17 : allSteps graph19_1.1 kids19_1_17 (starPaths graph19_1.1 s19_1_670 0xba8765432109 8) maps19_1_17 = true := by decide +kernel
  theorem branch19_1_17 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_17, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_670 m keys :=
    reduce 0xba8765432109 8 maps19_1_17 pass19_1_17 h
  private theorem pass19_1_18 : allSteps graph19_1.1 kids19_1_18 (starPaths graph19_1.1 s19_1_671 0xba9876543102 10) maps19_1_18 = true := by decide +kernel
  theorem branch19_1_18 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_18, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_671 m keys :=
    reduce 0xba9876543102 10 maps19_1_18 pass19_1_18 h
  private theorem pass19_1_19 : allSteps graph19_1.1 kids19_1_19 (starPaths graph19_1.1 s19_1_672 0xba8765432109 8) maps19_1_19 = true := by decide +kernel
  theorem branch19_1_19 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_19, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_672 m keys :=
    reduce 0xba8765432109 8 maps19_1_19 pass19_1_19 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_20 : allSteps graph19_1.1 kids19_1_20 (starPaths graph19_1.1 s19_1_673 0xba8765432109 8) maps19_1_20 = true := by decide +kernel
  theorem branch19_1_20 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_20, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_673 m keys :=
    reduce 0xba8765432109 8 maps19_1_20 pass19_1_20 h
  private theorem pass19_1_21b1LL : allSteps graph19_1.1 kids19_1_21 (List.take 10 (List.take 20 (starPaths graph19_1.1 sub19_1_21b1 0xba9875432106 10))) (List.take 10 (List.take 20 maps19_1_21b1)) = true := by decide +kernel
  private theorem pass19_1_21b1LR : allSteps graph19_1.1 kids19_1_21 (List.drop 10 (List.take 20 (starPaths graph19_1.1 sub19_1_21b1 0xba9875432106 10))) (List.drop 10 (List.take 20 maps19_1_21b1)) = true := by decide +kernel
  private theorem pass19_1_21b1L : allSteps graph19_1.1 kids19_1_21 (List.take 20 (starPaths graph19_1.1 sub19_1_21b1 0xba9875432106 10)) (List.take 20 maps19_1_21b1) = true := divide 10 pass19_1_21b1LL pass19_1_21b1LR
  private theorem pass19_1_21b1RL : allSteps graph19_1.1 kids19_1_21 (List.take 10 (List.drop 20 (starPaths graph19_1.1 sub19_1_21b1 0xba9875432106 10))) (List.take 10 (List.drop 20 maps19_1_21b1)) = true := by decide +kernel
  private theorem pass19_1_21b1RR : allSteps graph19_1.1 kids19_1_21 (List.drop 10 (List.drop 20 (starPaths graph19_1.1 sub19_1_21b1 0xba9875432106 10))) (List.drop 10 (List.drop 20 maps19_1_21b1)) = true := by decide +kernel
  private theorem pass19_1_21b1R : allSteps graph19_1.1 kids19_1_21 (List.drop 20 (starPaths graph19_1.1 sub19_1_21b1 0xba9875432106 10)) (List.drop 20 maps19_1_21b1) = true := divide 10 pass19_1_21b1RL pass19_1_21b1RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_21b1 : allSteps graph19_1.1 kids19_1_21 (starPaths graph19_1.1 sub19_1_21b1 0xba9875432106 10) maps19_1_21b1 = true := divide 20 pass19_1_21b1L pass19_1_21b1R
  private theorem pass19_1_21b2LL : allSteps graph19_1.1 kids19_1_21 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_21b2 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_21b2)) = true := by decide +kernel
  private theorem pass19_1_21b2LR : allSteps graph19_1.1 kids19_1_21 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_21b2 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_21b2)) = true := by decide +kernel
  private theorem pass19_1_21b2L : allSteps graph19_1.1 kids19_1_21 (List.take 21 (starPaths graph19_1.1 sub19_1_21b2 0xba9875432106 10)) (List.take 21 maps19_1_21b2) = true := divide 10 pass19_1_21b2LL pass19_1_21b2LR
  private theorem pass19_1_21b2RL : allSteps graph19_1.1 kids19_1_21 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b2 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_21b2)) = true := by decide +kernel
  private theorem pass19_1_21b2RR : allSteps graph19_1.1 kids19_1_21 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b2 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_21b2)) = true := by decide +kernel
  private theorem pass19_1_21b2R : allSteps graph19_1.1 kids19_1_21 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b2 0xba9875432106 10)) (List.drop 21 maps19_1_21b2) = true := divide 10 pass19_1_21b2RL pass19_1_21b2RR
  private theorem pass19_1_21b2 : allSteps graph19_1.1 kids19_1_21 (starPaths graph19_1.1 sub19_1_21b2 0xba9875432106 10) maps19_1_21b2 = true := divide 21 pass19_1_21b2L pass19_1_21b2R
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_21b3LL : allSteps graph19_1.1 kids19_1_21 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_21b3 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_21b3)) = true := by decide +kernel
  private theorem pass19_1_21b3LR : allSteps graph19_1.1 kids19_1_21 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_21b3 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_21b3)) = true := by decide +kernel
  private theorem pass19_1_21b3L : allSteps graph19_1.1 kids19_1_21 (List.take 21 (starPaths graph19_1.1 sub19_1_21b3 0xba9875432106 10)) (List.take 21 maps19_1_21b3) = true := divide 10 pass19_1_21b3LL pass19_1_21b3LR
  private theorem pass19_1_21b3RL : allSteps graph19_1.1 kids19_1_21 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b3 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_21b3)) = true := by decide +kernel
  private theorem pass19_1_21b3RR : allSteps graph19_1.1 kids19_1_21 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b3 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_21b3)) = true := by decide +kernel
  private theorem pass19_1_21b3R : allSteps graph19_1.1 kids19_1_21 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b3 0xba9875432106 10)) (List.drop 21 maps19_1_21b3) = true := divide 10 pass19_1_21b3RL pass19_1_21b3RR
  private theorem pass19_1_21b3 : allSteps graph19_1.1 kids19_1_21 (starPaths graph19_1.1 sub19_1_21b3 0xba9875432106 10) maps19_1_21b3 = true := divide 21 pass19_1_21b3L pass19_1_21b3R
  private theorem pass19_1_21b4LL : allSteps graph19_1.1 kids19_1_21 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_21b4 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_21b4)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_21b4LR : allSteps graph19_1.1 kids19_1_21 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_21b4 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_21b4)) = true := by decide +kernel
  private theorem pass19_1_21b4L : allSteps graph19_1.1 kids19_1_21 (List.take 21 (starPaths graph19_1.1 sub19_1_21b4 0xba9875432106 10)) (List.take 21 maps19_1_21b4) = true := divide 10 pass19_1_21b4LL pass19_1_21b4LR
  private theorem pass19_1_21b4RL : allSteps graph19_1.1 kids19_1_21 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b4 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_21b4)) = true := by decide +kernel
  private theorem pass19_1_21b4RR : allSteps graph19_1.1 kids19_1_21 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b4 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_21b4)) = true := by decide +kernel
  private theorem pass19_1_21b4R : allSteps graph19_1.1 kids19_1_21 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b4 0xba9875432106 10)) (List.drop 21 maps19_1_21b4) = true := divide 10 pass19_1_21b4RL pass19_1_21b4RR
  private theorem pass19_1_21b4 : allSteps graph19_1.1 kids19_1_21 (starPaths graph19_1.1 sub19_1_21b4 0xba9875432106 10) maps19_1_21b4 = true := divide 21 pass19_1_21b4L pass19_1_21b4R
  private theorem pass19_1_21b5LL : allSteps graph19_1.1 kids19_1_21 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_21b5 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_21b5)) = true := by decide +kernel
  private theorem pass19_1_21b5LR : allSteps graph19_1.1 kids19_1_21 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_21b5 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_21b5)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_21b5L : allSteps graph19_1.1 kids19_1_21 (List.take 21 (starPaths graph19_1.1 sub19_1_21b5 0xba9875432106 10)) (List.take 21 maps19_1_21b5) = true := divide 10 pass19_1_21b5LL pass19_1_21b5LR
  private theorem pass19_1_21b5RL : allSteps graph19_1.1 kids19_1_21 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b5 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_21b5)) = true := by decide +kernel
  private theorem pass19_1_21b5RR : allSteps graph19_1.1 kids19_1_21 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b5 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_21b5)) = true := by decide +kernel
  private theorem pass19_1_21b5R : allSteps graph19_1.1 kids19_1_21 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b5 0xba9875432106 10)) (List.drop 21 maps19_1_21b5) = true := divide 10 pass19_1_21b5RL pass19_1_21b5RR
  private theorem pass19_1_21b5 : allSteps graph19_1.1 kids19_1_21 (starPaths graph19_1.1 sub19_1_21b5 0xba9875432106 10) maps19_1_21b5 = true := divide 21 pass19_1_21b5L pass19_1_21b5R
  private theorem pass19_1_21b9LL : allSteps graph19_1.1 kids19_1_21 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_21b9 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_21b9)) = true := by decide +kernel
  private theorem pass19_1_21b9LR : allSteps graph19_1.1 kids19_1_21 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_21b9 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_21b9)) = true := by decide +kernel
  private theorem pass19_1_21b9L : allSteps graph19_1.1 kids19_1_21 (List.take 21 (starPaths graph19_1.1 sub19_1_21b9 0xba9875432106 10)) (List.take 21 maps19_1_21b9) = true := divide 10 pass19_1_21b9LL pass19_1_21b9LR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_21b9RL : allSteps graph19_1.1 kids19_1_21 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b9 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_21b9)) = true := by decide +kernel
  private theorem pass19_1_21b9RR : allSteps graph19_1.1 kids19_1_21 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b9 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_21b9)) = true := by decide +kernel
  private theorem pass19_1_21b9R : allSteps graph19_1.1 kids19_1_21 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b9 0xba9875432106 10)) (List.drop 21 maps19_1_21b9) = true := divide 10 pass19_1_21b9RL pass19_1_21b9RR
  private theorem pass19_1_21b9 : allSteps graph19_1.1 kids19_1_21 (starPaths graph19_1.1 sub19_1_21b9 0xba9875432106 10) maps19_1_21b9 = true := divide 21 pass19_1_21b9L pass19_1_21b9R
  private theorem pass19_1_21b10LL : allSteps graph19_1.1 kids19_1_21 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_21b10 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_21b10)) = true := by decide +kernel
  private theorem pass19_1_21b10LR : allSteps graph19_1.1 kids19_1_21 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_21b10 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_21b10)) = true := by decide +kernel
  private theorem pass19_1_21b10L : allSteps graph19_1.1 kids19_1_21 (List.take 21 (starPaths graph19_1.1 sub19_1_21b10 0xba9875432106 10)) (List.take 21 maps19_1_21b10) = true := divide 10 pass19_1_21b10LL pass19_1_21b10LR
  private theorem pass19_1_21b10RL : allSteps graph19_1.1 kids19_1_21 (List.take 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b10 0xba9875432106 10))) (List.take 10 (List.drop 21 maps19_1_21b10)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_21b10RR : allSteps graph19_1.1 kids19_1_21 (List.drop 10 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b10 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps19_1_21b10)) = true := by decide +kernel
  private theorem pass19_1_21b10R : allSteps graph19_1.1 kids19_1_21 (List.drop 21 (starPaths graph19_1.1 sub19_1_21b10 0xba9875432106 10)) (List.drop 21 maps19_1_21b10) = true := divide 10 pass19_1_21b10RL pass19_1_21b10RR
  private theorem pass19_1_21b10 : allSteps graph19_1.1 kids19_1_21 (starPaths graph19_1.1 sub19_1_21b10 0xba9875432106 10) maps19_1_21b10 = true := divide 21 pass19_1_21b10L pass19_1_21b10R
  private theorem front19_1_21 : allSteps graph19_1.1 first19_1_21 (starPaths graph19_1.1 s19_1_674 0xba9875432106 1) id19_1_21 = true := by decide +kernel
  theorem branch19_1_21 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_21, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_674 m keys :=
    by apply reduce 0xba9875432106 1 id19_1_21 front19_1_21
       unfold first19_1_21
       exact List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_21b1 pass19_1_21b1 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_21b2 pass19_1_21b2 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_21b3 pass19_1_21b3 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_21b4 pass19_1_21b4 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_21b5 pass19_1_21b5 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_21b9 pass19_1_21b9 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_21b10 pass19_1_21b10 h,(by simp)⟩⟩⟩⟩⟩⟩⟩
  private theorem pass19_1_65 : allSteps graph19_1.1 kids19_1_65 (starPaths graph19_1.1 s19_1_718 0xba9876543210 10) maps19_1_65 = true := by decide +kernel
  theorem branch19_1_65 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_65, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_718 m keys :=
    reduce 0xba9876543210 10 maps19_1_65 pass19_1_65 h
  private theorem pass19_1_66 : allSteps graph19_1.1 kids19_1_66 (starPaths graph19_1.1 s19_1_719 0xba9876543210 10) maps19_1_66 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_66 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_66, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_719 m keys :=
    reduce 0xba9876543210 10 maps19_1_66 pass19_1_66 h
  private theorem pass19_1_67 : allSteps graph19_1.1 kids19_1_67 (starPaths graph19_1.1 s19_1_720 0xba9876543210 10) maps19_1_67 = true := by decide +kernel
  theorem branch19_1_67 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_67, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_720 m keys :=
    reduce 0xba9876543210 10 maps19_1_67 pass19_1_67 h
  private theorem pass19_1_68 : allSteps graph19_1.1 kids19_1_68 (starPaths graph19_1.1 s19_1_721 0xba9876543210 10) maps19_1_68 = true := by decide +kernel
  theorem branch19_1_68 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_68, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_721 m keys :=
    reduce 0xba9876543210 10 maps19_1_68 pass19_1_68 h
  private theorem pass19_1_69 : allSteps graph19_1.1 kids19_1_69 (starPaths graph19_1.1 s19_1_722 0xba9876543210 10) maps19_1_69 = true := by decide +kernel
  theorem branch19_1_69 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_69, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_722 m keys :=
    reduce 0xba9876543210 10 maps19_1_69 pass19_1_69 h
  private theorem pass19_1_70 : allSteps graph19_1.1 kids19_1_70 (starPaths graph19_1.1 s19_1_723 0xba9876543210 10) maps19_1_70 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_70 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_70, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_723 m keys :=
    reduce 0xba9876543210 10 maps19_1_70 pass19_1_70 h
  private theorem pass19_1_71 : allSteps graph19_1.1 kids19_1_71 (starPaths graph19_1.1 s19_1_724 0xba9876543210 10) maps19_1_71 = true := by decide +kernel
  theorem branch19_1_71 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_71, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_724 m keys :=
    reduce 0xba9876543210 10 maps19_1_71 pass19_1_71 h
  private theorem pass19_1_72 : allSteps graph19_1.1 kids19_1_72 (starPaths graph19_1.1 s19_1_725 0xba9876543210 10) maps19_1_72 = true := by decide +kernel
  theorem branch19_1_72 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_72, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_725 m keys :=
    reduce 0xba9876543210 10 maps19_1_72 pass19_1_72 h
  private theorem pass19_1_73 : allSteps graph19_1.1 kids19_1_73 (starPaths graph19_1.1 s19_1_726 0xba9876543210 10) maps19_1_73 = true := by decide +kernel
  theorem branch19_1_73 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_73, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_726 m keys :=
    reduce 0xba9876543210 10 maps19_1_73 pass19_1_73 h
  private theorem pass19_1_74 : allSteps graph19_1.1 kids19_1_74 (starPaths graph19_1.1 s19_1_727 0xba9876543210 10) maps19_1_74 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_74 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_74, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_727 m keys :=
    reduce 0xba9876543210 10 maps19_1_74 pass19_1_74 h
  private theorem pass19_1_75 : allSteps graph19_1.1 kids19_1_75 (starPaths graph19_1.1 s19_1_728 0xba9876543210 10) maps19_1_75 = true := by decide +kernel
  theorem branch19_1_75 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_75, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_728 m keys :=
    reduce 0xba9876543210 10 maps19_1_75 pass19_1_75 h
  private theorem pass19_1_76 : allSteps graph19_1.1 kids19_1_76 (starPaths graph19_1.1 s19_1_729 0xba9876543210 10) maps19_1_76 = true := by decide +kernel
  theorem branch19_1_76 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_76, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_729 m keys :=
    reduce 0xba9876543210 10 maps19_1_76 pass19_1_76 h
  private theorem pass19_1_77 : allSteps graph19_1.1 kids19_1_77 (starPaths graph19_1.1 s19_1_730 0xba9876543210 10) maps19_1_77 = true := by decide +kernel
  theorem branch19_1_77 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_77, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_730 m keys :=
    reduce 0xba9876543210 10 maps19_1_77 pass19_1_77 h
  private theorem pass19_1_78 : allSteps graph19_1.1 kids19_1_78 (starPaths graph19_1.1 s19_1_731 0xb9876543210a 8) maps19_1_78 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_78 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_78, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_731 m keys :=
    reduce 0xb9876543210a 8 maps19_1_78 pass19_1_78 h
  private theorem pass19_1_79 : allSteps graph19_1.1 kids19_1_79 (starPaths graph19_1.1 s19_1_732 0xba9876543210 10) maps19_1_79 = true := by decide +kernel
  theorem branch19_1_79 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_79, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_732 m keys :=
    reduce 0xba9876543210 10 maps19_1_79 pass19_1_79 h
  private theorem pass19_1_80 : allSteps graph19_1.1 kids19_1_80 (starPaths graph19_1.1 s19_1_733 0xba9876543210 10) maps19_1_80 = true := by decide +kernel
  theorem branch19_1_80 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_80, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_733 m keys :=
    reduce 0xba9876543210 10 maps19_1_80 pass19_1_80 h
  private theorem pass19_1_81 : allSteps graph19_1.1 kids19_1_81 (starPaths graph19_1.1 s19_1_734 0xba9876543210 10) maps19_1_81 = true := by decide +kernel
  theorem branch19_1_81 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_81, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_734 m keys :=
    reduce 0xba9876543210 10 maps19_1_81 pass19_1_81 h
  private theorem pass19_1_82 : allSteps graph19_1.1 kids19_1_82 (starPaths graph19_1.1 s19_1_735 0xb9876543210a 8) maps19_1_82 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_82 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_82, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_735 m keys :=
    reduce 0xb9876543210a 8 maps19_1_82 pass19_1_82 h
  private theorem pass19_1_83 : allSteps graph19_1.1 kids19_1_83 (starPaths graph19_1.1 s19_1_736 0xb9876543210a 8) maps19_1_83 = true := by decide +kernel
  theorem branch19_1_83 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_83, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_736 m keys :=
    reduce 0xb9876543210a 8 maps19_1_83 pass19_1_83 h
  private theorem pass19_1_84LL : allSteps graph19_1.1 kids19_1_84 (List.take 8 (List.take 17 (starPaths graph19_1.1 s19_1_737 0xba8765432109 8))) (List.take 8 (List.take 17 maps19_1_84)) = true := by decide +kernel
  private theorem pass19_1_84LR : allSteps graph19_1.1 kids19_1_84 (List.drop 8 (List.take 17 (starPaths graph19_1.1 s19_1_737 0xba8765432109 8))) (List.drop 8 (List.take 17 maps19_1_84)) = true := by decide +kernel
  private theorem pass19_1_84L : allSteps graph19_1.1 kids19_1_84 (List.take 17 (starPaths graph19_1.1 s19_1_737 0xba8765432109 8)) (List.take 17 maps19_1_84) = true := divide 8 pass19_1_84LL pass19_1_84LR
  private theorem pass19_1_84RL : allSteps graph19_1.1 kids19_1_84 (List.take 9 (List.drop 17 (starPaths graph19_1.1 s19_1_737 0xba8765432109 8))) (List.take 9 (List.drop 17 maps19_1_84)) = true := by decide +kernel
  private theorem pass19_1_84RR : allSteps graph19_1.1 kids19_1_84 (List.drop 9 (List.drop 17 (starPaths graph19_1.1 s19_1_737 0xba8765432109 8))) (List.drop 9 (List.drop 17 maps19_1_84)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_84R : allSteps graph19_1.1 kids19_1_84 (List.drop 17 (starPaths graph19_1.1 s19_1_737 0xba8765432109 8)) (List.drop 17 maps19_1_84) = true := divide 9 pass19_1_84RL pass19_1_84RR
  private theorem pass19_1_84 : allSteps graph19_1.1 kids19_1_84 (starPaths graph19_1.1 s19_1_737 0xba8765432109 8) maps19_1_84 = true := divide 17 pass19_1_84L pass19_1_84R
  theorem branch19_1_84 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_84, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_737 m keys :=
    reduce 0xba8765432109 8 maps19_1_84 pass19_1_84 h
  private theorem pass19_1_129 : allSteps graph19_1.1 kids19_1_129 (starPaths graph19_1.1 s19_1_782 0xba9876543210 10) maps19_1_129 = true := by decide +kernel
  theorem branch19_1_129 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_129, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_782 m keys :=
    reduce 0xba9876543210 10 maps19_1_129 pass19_1_129 h
  private theorem pass19_1_130 : allSteps graph19_1.1 kids19_1_130 (starPaths graph19_1.1 s19_1_783 0xba9876543210 10) maps19_1_130 = true := by decide +kernel
  theorem branch19_1_130 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_130, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_783 m keys :=
    reduce 0xba9876543210 10 maps19_1_130 pass19_1_130 h
  private theorem pass19_1_131 : allSteps graph19_1.1 kids19_1_131 (starPaths graph19_1.1 s19_1_784 0xba9876543210 10) maps19_1_131 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_131 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_131, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_784 m keys :=
    reduce 0xba9876543210 10 maps19_1_131 pass19_1_131 h
  private theorem pass19_1_132 : allSteps graph19_1.1 kids19_1_132 (starPaths graph19_1.1 s19_1_785 0xba9876543210 10) maps19_1_132 = true := by decide +kernel
  theorem branch19_1_132 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_132, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_785 m keys :=
    reduce 0xba9876543210 10 maps19_1_132 pass19_1_132 h
  private theorem pass19_1_133 : allSteps graph19_1.1 kids19_1_133 (starPaths graph19_1.1 s19_1_786 0xba9876543210 10) maps19_1_133 = true := by decide +kernel
  theorem branch19_1_133 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_133, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_786 m keys :=
    reduce 0xba9876543210 10 maps19_1_133 pass19_1_133 h
  private theorem pass19_1_134 : allSteps graph19_1.1 kids19_1_134 (starPaths graph19_1.1 s19_1_787 0xba9876543210 10) maps19_1_134 = true := by decide +kernel
  theorem branch19_1_134 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_134, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_787 m keys :=
    reduce 0xba9876543210 10 maps19_1_134 pass19_1_134 h
  private theorem pass19_1_135 : allSteps graph19_1.1 kids19_1_135 (starPaths graph19_1.1 s19_1_788 0xba9876543210 10) maps19_1_135 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_135 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_135, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_788 m keys :=
    reduce 0xba9876543210 10 maps19_1_135 pass19_1_135 h
  private theorem pass19_1_136 : allSteps graph19_1.1 kids19_1_136 (starPaths graph19_1.1 s19_1_789 0xba9876543210 10) maps19_1_136 = true := by decide +kernel
  theorem branch19_1_136 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_136, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_789 m keys :=
    reduce 0xba9876543210 10 maps19_1_136 pass19_1_136 h
  private theorem pass19_1_137 : allSteps graph19_1.1 kids19_1_137 (starPaths graph19_1.1 s19_1_790 0xba9876543210 10) maps19_1_137 = true := by decide +kernel
  theorem branch19_1_137 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_137, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_790 m keys :=
    reduce 0xba9876543210 10 maps19_1_137 pass19_1_137 h
  private theorem pass19_1_138 : allSteps graph19_1.1 kids19_1_138 (starPaths graph19_1.1 s19_1_791 0xba9876543210 10) maps19_1_138 = true := by decide +kernel
  theorem branch19_1_138 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_138, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_791 m keys :=
    reduce 0xba9876543210 10 maps19_1_138 pass19_1_138 h
  private theorem pass19_1_139 : allSteps graph19_1.1 kids19_1_139 (starPaths graph19_1.1 s19_1_792 0xba9876543210 10) maps19_1_139 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_139 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_139, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_792 m keys :=
    reduce 0xba9876543210 10 maps19_1_139 pass19_1_139 h
  private theorem pass19_1_140 : allSteps graph19_1.1 kids19_1_140 (starPaths graph19_1.1 s19_1_793 0xba9876543210 10) maps19_1_140 = true := by decide +kernel
  theorem branch19_1_140 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_140, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_793 m keys :=
    reduce 0xba9876543210 10 maps19_1_140 pass19_1_140 h
  private theorem pass19_1_141 : allSteps graph19_1.1 kids19_1_141 (starPaths graph19_1.1 s19_1_794 0xba9876543210 10) maps19_1_141 = true := by decide +kernel
  theorem branch19_1_141 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_141, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_794 m keys :=
    reduce 0xba9876543210 10 maps19_1_141 pass19_1_141 h
  private theorem pass19_1_142 : allSteps graph19_1.1 kids19_1_142 (starPaths graph19_1.1 s19_1_795 0xba9876543210 10) maps19_1_142 = true := by decide +kernel
  theorem branch19_1_142 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_142, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_795 m keys :=
    reduce 0xba9876543210 10 maps19_1_142 pass19_1_142 h
  private theorem pass19_1_143 : allSteps graph19_1.1 kids19_1_143 (starPaths graph19_1.1 s19_1_796 0xba9876543210 10) maps19_1_143 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_143 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_143, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_796 m keys :=
    reduce 0xba9876543210 10 maps19_1_143 pass19_1_143 h
  private theorem pass19_1_144 : allSteps graph19_1.1 kids19_1_144 (starPaths graph19_1.1 s19_1_797 0xba9876543210 10) maps19_1_144 = true := by decide +kernel
  theorem branch19_1_144 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_144, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_797 m keys :=
    reduce 0xba9876543210 10 maps19_1_144 pass19_1_144 h
  private theorem pass19_1_145 : allSteps graph19_1.1 kids19_1_145 (starPaths graph19_1.1 s19_1_798 0xba8765432109 8) maps19_1_145 = true := by decide +kernel
  theorem branch19_1_145 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_145, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_798 m keys :=
    reduce 0xba8765432109 8 maps19_1_145 pass19_1_145 h
  private theorem pass19_1_146 : allSteps graph19_1.1 kids19_1_146 (starPaths graph19_1.1 s19_1_799 0xba8765432109 8) maps19_1_146 = true := by decide +kernel
  theorem branch19_1_146 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_146, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_799 m keys :=
    reduce 0xba8765432109 8 maps19_1_146 pass19_1_146 h
  private theorem pass19_1_147 : allSteps graph19_1.1 kids19_1_147 (starPaths graph19_1.1 s19_1_800 0xba8765432109 8) maps19_1_147 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_147 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_147, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_800 m keys :=
    reduce 0xba8765432109 8 maps19_1_147 pass19_1_147 h
  private theorem pass19_1_148 : allSteps graph19_1.1 kids19_1_148 (starPaths graph19_1.1 s19_1_801 0xba9876543210 10) maps19_1_148 = true := by decide +kernel
  theorem branch19_1_148 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_148, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_801 m keys :=
    reduce 0xba9876543210 10 maps19_1_148 pass19_1_148 h
  private theorem pass19_1_149 : allSteps graph19_1.1 kids19_1_149 (starPaths graph19_1.1 s19_1_802 0xba9876543210 10) maps19_1_149 = true := by decide +kernel
  theorem branch19_1_149 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_149, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_802 m keys :=
    reduce 0xba9876543210 10 maps19_1_149 pass19_1_149 h
  private theorem pass19_1_150 : allSteps graph19_1.1 kids19_1_150 (starPaths graph19_1.1 s19_1_803 0xba9876543210 10) maps19_1_150 = true := by decide +kernel
  theorem branch19_1_150 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_150, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_803 m keys :=
    reduce 0xba9876543210 10 maps19_1_150 pass19_1_150 h
  private theorem pass19_1_151 : allSteps graph19_1.1 kids19_1_151 (starPaths graph19_1.1 s19_1_804 0xba9876543210 10) maps19_1_151 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_151 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_151, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_804 m keys :=
    reduce 0xba9876543210 10 maps19_1_151 pass19_1_151 h
  private theorem pass19_1_152 : allSteps graph19_1.1 kids19_1_152 (starPaths graph19_1.1 s19_1_805 0xba9876543210 10) maps19_1_152 = true := by decide +kernel
  theorem branch19_1_152 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_152, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_805 m keys :=
    reduce 0xba9876543210 10 maps19_1_152 pass19_1_152 h
  private theorem pass19_1_153 : allSteps graph19_1.1 kids19_1_153 (starPaths graph19_1.1 s19_1_806 0xba9876543210 10) maps19_1_153 = true := by decide +kernel
  theorem branch19_1_153 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_153, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_806 m keys :=
    reduce 0xba9876543210 10 maps19_1_153 pass19_1_153 h
  private theorem pass19_1_154 : allSteps graph19_1.1 kids19_1_154 (starPaths graph19_1.1 s19_1_807 0xba9876543210 10) maps19_1_154 = true := by decide +kernel
  theorem branch19_1_154 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_154, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_807 m keys :=
    reduce 0xba9876543210 10 maps19_1_154 pass19_1_154 h
  private theorem pass19_1_155 : allSteps graph19_1.1 kids19_1_155 (starPaths graph19_1.1 s19_1_808 0xba8765432109 8) maps19_1_155 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch19_1_155 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_155, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_808 m keys :=
    reduce 0xba8765432109 8 maps19_1_155 pass19_1_155 h
  private theorem pass19_1_156 : allSteps graph19_1.1 kids19_1_156 (starPaths graph19_1.1 s19_1_809 0xba8765432109 8) maps19_1_156 = true := by decide +kernel
  theorem branch19_1_156 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_156, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_809 m keys :=
    reduce 0xba8765432109 8 maps19_1_156 pass19_1_156 h
  private theorem pass19_1_157 : allSteps graph19_1.1 kids19_1_157 (starPaths graph19_1.1 s19_1_810 0xba8765432109 8) maps19_1_157 = true := by decide +kernel
  theorem branch19_1_157 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_157, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_810 m keys :=
    reduce 0xba8765432109 8 maps19_1_157 pass19_1_157 h
  private theorem pass19_1_158b1LL : allSteps graph19_1.1 kids19_1_158 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_158b1 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_158b1)) = true := by decide +kernel
  private theorem pass19_1_158b1LR : allSteps graph19_1.1 kids19_1_158 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_158b1 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_158b1)) = true := by decide +kernel
  private theorem pass19_1_158b1L : allSteps graph19_1.1 kids19_1_158 (List.take 21 (starPaths graph19_1.1 sub19_1_158b1 0xba9875432106 10)) (List.take 21 maps19_1_158b1) = true := divide 10 pass19_1_158b1LL pass19_1_158b1LR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_158b1RL : allSteps graph19_1.1 kids19_1_158 (List.take 11 (List.drop 21 (starPaths graph19_1.1 sub19_1_158b1 0xba9875432106 10))) (List.take 11 (List.drop 21 maps19_1_158b1)) = true := by decide +kernel
  private theorem pass19_1_158b1RR : allSteps graph19_1.1 kids19_1_158 (List.drop 11 (List.drop 21 (starPaths graph19_1.1 sub19_1_158b1 0xba9875432106 10))) (List.drop 11 (List.drop 21 maps19_1_158b1)) = true := by decide +kernel
  private theorem pass19_1_158b1R : allSteps graph19_1.1 kids19_1_158 (List.drop 21 (starPaths graph19_1.1 sub19_1_158b1 0xba9875432106 10)) (List.drop 21 maps19_1_158b1) = true := divide 11 pass19_1_158b1RL pass19_1_158b1RR
  private theorem pass19_1_158b1 : allSteps graph19_1.1 kids19_1_158 (starPaths graph19_1.1 sub19_1_158b1 0xba9875432106 10) maps19_1_158b1 = true := divide 21 pass19_1_158b1L pass19_1_158b1R
  private theorem pass19_1_158b2LL : allSteps graph19_1.1 kids19_1_158 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_158b2 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_158b2)) = true := by decide +kernel
  private theorem pass19_1_158b2LR : allSteps graph19_1.1 kids19_1_158 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_158b2 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_158b2)) = true := by decide +kernel
  private theorem pass19_1_158b2L : allSteps graph19_1.1 kids19_1_158 (List.take 21 (starPaths graph19_1.1 sub19_1_158b2 0xba9875432106 10)) (List.take 21 maps19_1_158b2) = true := divide 10 pass19_1_158b2LL pass19_1_158b2LR
  private theorem pass19_1_158b2RL : allSteps graph19_1.1 kids19_1_158 (List.take 11 (List.drop 21 (starPaths graph19_1.1 sub19_1_158b2 0xba9875432106 10))) (List.take 11 (List.drop 21 maps19_1_158b2)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_158b2RR : allSteps graph19_1.1 kids19_1_158 (List.drop 11 (List.drop 21 (starPaths graph19_1.1 sub19_1_158b2 0xba9875432106 10))) (List.drop 11 (List.drop 21 maps19_1_158b2)) = true := by decide +kernel
  private theorem pass19_1_158b2R : allSteps graph19_1.1 kids19_1_158 (List.drop 21 (starPaths graph19_1.1 sub19_1_158b2 0xba9875432106 10)) (List.drop 21 maps19_1_158b2) = true := divide 11 pass19_1_158b2RL pass19_1_158b2RR
  private theorem pass19_1_158b2 : allSteps graph19_1.1 kids19_1_158 (starPaths graph19_1.1 sub19_1_158b2 0xba9875432106 10) maps19_1_158b2 = true := divide 21 pass19_1_158b2L pass19_1_158b2R
  private theorem pass19_1_158b3LL : allSteps graph19_1.1 kids19_1_158 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_158b3 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_158b3)) = true := by decide +kernel
  private theorem pass19_1_158b3LR : allSteps graph19_1.1 kids19_1_158 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_158b3 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_158b3)) = true := by decide +kernel
  private theorem pass19_1_158b3L : allSteps graph19_1.1 kids19_1_158 (List.take 21 (starPaths graph19_1.1 sub19_1_158b3 0xba9875432106 10)) (List.take 21 maps19_1_158b3) = true := divide 10 pass19_1_158b3LL pass19_1_158b3LR
  private theorem pass19_1_158b3RL : allSteps graph19_1.1 kids19_1_158 (List.take 11 (List.drop 21 (starPaths graph19_1.1 sub19_1_158b3 0xba9875432106 10))) (List.take 11 (List.drop 21 maps19_1_158b3)) = true := by decide +kernel
  private theorem pass19_1_158b3RR : allSteps graph19_1.1 kids19_1_158 (List.drop 11 (List.drop 21 (starPaths graph19_1.1 sub19_1_158b3 0xba9875432106 10))) (List.drop 11 (List.drop 21 maps19_1_158b3)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_158b3R : allSteps graph19_1.1 kids19_1_158 (List.drop 21 (starPaths graph19_1.1 sub19_1_158b3 0xba9875432106 10)) (List.drop 21 maps19_1_158b3) = true := divide 11 pass19_1_158b3RL pass19_1_158b3RR
  private theorem pass19_1_158b3 : allSteps graph19_1.1 kids19_1_158 (starPaths graph19_1.1 sub19_1_158b3 0xba9875432106 10) maps19_1_158b3 = true := divide 21 pass19_1_158b3L pass19_1_158b3R
  private theorem pass19_1_158b4LL : allSteps graph19_1.1 kids19_1_158 (List.take 10 (List.take 20 (starPaths graph19_1.1 sub19_1_158b4 0xba9875432106 10))) (List.take 10 (List.take 20 maps19_1_158b4)) = true := by decide +kernel
  private theorem pass19_1_158b4LR : allSteps graph19_1.1 kids19_1_158 (List.drop 10 (List.take 20 (starPaths graph19_1.1 sub19_1_158b4 0xba9875432106 10))) (List.drop 10 (List.take 20 maps19_1_158b4)) = true := by decide +kernel
  private theorem pass19_1_158b4L : allSteps graph19_1.1 kids19_1_158 (List.take 20 (starPaths graph19_1.1 sub19_1_158b4 0xba9875432106 10)) (List.take 20 maps19_1_158b4) = true := divide 10 pass19_1_158b4LL pass19_1_158b4LR
  private theorem pass19_1_158b4RL : allSteps graph19_1.1 kids19_1_158 (List.take 10 (List.drop 20 (starPaths graph19_1.1 sub19_1_158b4 0xba9875432106 10))) (List.take 10 (List.drop 20 maps19_1_158b4)) = true := by decide +kernel
  private theorem pass19_1_158b4RR : allSteps graph19_1.1 kids19_1_158 (List.drop 10 (List.drop 20 (starPaths graph19_1.1 sub19_1_158b4 0xba9875432106 10))) (List.drop 10 (List.drop 20 maps19_1_158b4)) = true := by decide +kernel
  private theorem pass19_1_158b4R : allSteps graph19_1.1 kids19_1_158 (List.drop 20 (starPaths graph19_1.1 sub19_1_158b4 0xba9875432106 10)) (List.drop 20 maps19_1_158b4) = true := divide 10 pass19_1_158b4RL pass19_1_158b4RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_158b4 : allSteps graph19_1.1 kids19_1_158 (starPaths graph19_1.1 sub19_1_158b4 0xba9875432106 10) maps19_1_158b4 = true := divide 20 pass19_1_158b4L pass19_1_158b4R
  private theorem pass19_1_158b8LL : allSteps graph19_1.1 kids19_1_158 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_158b8 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_158b8)) = true := by decide +kernel
  private theorem pass19_1_158b8LR : allSteps graph19_1.1 kids19_1_158 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_158b8 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_158b8)) = true := by decide +kernel
  private theorem pass19_1_158b8L : allSteps graph19_1.1 kids19_1_158 (List.take 21 (starPaths graph19_1.1 sub19_1_158b8 0xba9875432106 10)) (List.take 21 maps19_1_158b8) = true := divide 10 pass19_1_158b8LL pass19_1_158b8LR
  private theorem pass19_1_158b8RL : allSteps graph19_1.1 kids19_1_158 (List.take 11 (List.drop 21 (starPaths graph19_1.1 sub19_1_158b8 0xba9875432106 10))) (List.take 11 (List.drop 21 maps19_1_158b8)) = true := by decide +kernel
  private theorem pass19_1_158b8RR : allSteps graph19_1.1 kids19_1_158 (List.drop 11 (List.drop 21 (starPaths graph19_1.1 sub19_1_158b8 0xba9875432106 10))) (List.drop 11 (List.drop 21 maps19_1_158b8)) = true := by decide +kernel
  private theorem pass19_1_158b8R : allSteps graph19_1.1 kids19_1_158 (List.drop 21 (starPaths graph19_1.1 sub19_1_158b8 0xba9875432106 10)) (List.drop 21 maps19_1_158b8) = true := divide 11 pass19_1_158b8RL pass19_1_158b8RR
  private theorem pass19_1_158b8 : allSteps graph19_1.1 kids19_1_158 (starPaths graph19_1.1 sub19_1_158b8 0xba9875432106 10) maps19_1_158b8 = true := divide 21 pass19_1_158b8L pass19_1_158b8R
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_158b9LL : allSteps graph19_1.1 kids19_1_158 (List.take 10 (List.take 21 (starPaths graph19_1.1 sub19_1_158b9 0xba9875432106 10))) (List.take 10 (List.take 21 maps19_1_158b9)) = true := by decide +kernel
  private theorem pass19_1_158b9LR : allSteps graph19_1.1 kids19_1_158 (List.drop 10 (List.take 21 (starPaths graph19_1.1 sub19_1_158b9 0xba9875432106 10))) (List.drop 10 (List.take 21 maps19_1_158b9)) = true := by decide +kernel
  private theorem pass19_1_158b9L : allSteps graph19_1.1 kids19_1_158 (List.take 21 (starPaths graph19_1.1 sub19_1_158b9 0xba9875432106 10)) (List.take 21 maps19_1_158b9) = true := divide 10 pass19_1_158b9LL pass19_1_158b9LR
  private theorem pass19_1_158b9RL : allSteps graph19_1.1 kids19_1_158 (List.take 11 (List.drop 21 (starPaths graph19_1.1 sub19_1_158b9 0xba9875432106 10))) (List.take 11 (List.drop 21 maps19_1_158b9)) = true := by decide +kernel
  private theorem pass19_1_158b9RR : allSteps graph19_1.1 kids19_1_158 (List.drop 11 (List.drop 21 (starPaths graph19_1.1 sub19_1_158b9 0xba9875432106 10))) (List.drop 11 (List.drop 21 maps19_1_158b9)) = true := by decide +kernel
  private theorem pass19_1_158b9R : allSteps graph19_1.1 kids19_1_158 (List.drop 21 (starPaths graph19_1.1 sub19_1_158b9 0xba9875432106 10)) (List.drop 21 maps19_1_158b9) = true := divide 11 pass19_1_158b9RL pass19_1_158b9RR
  private theorem pass19_1_158b9 : allSteps graph19_1.1 kids19_1_158 (starPaths graph19_1.1 sub19_1_158b9 0xba9875432106 10) maps19_1_158b9 = true := divide 21 pass19_1_158b9L pass19_1_158b9R
  private theorem pass19_1_158b10LL : allSteps graph19_1.1 kids19_1_158 (List.take 10 (List.take 20 (starPaths graph19_1.1 sub19_1_158b10 0xba9875432106 10))) (List.take 10 (List.take 20 maps19_1_158b10)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_158b10LR : allSteps graph19_1.1 kids19_1_158 (List.drop 10 (List.take 20 (starPaths graph19_1.1 sub19_1_158b10 0xba9875432106 10))) (List.drop 10 (List.take 20 maps19_1_158b10)) = true := by decide +kernel
  private theorem pass19_1_158b10L : allSteps graph19_1.1 kids19_1_158 (List.take 20 (starPaths graph19_1.1 sub19_1_158b10 0xba9875432106 10)) (List.take 20 maps19_1_158b10) = true := divide 10 pass19_1_158b10LL pass19_1_158b10LR
  private theorem pass19_1_158b10RL : allSteps graph19_1.1 kids19_1_158 (List.take 10 (List.drop 20 (starPaths graph19_1.1 sub19_1_158b10 0xba9875432106 10))) (List.take 10 (List.drop 20 maps19_1_158b10)) = true := by decide +kernel
  private theorem pass19_1_158b10RR : allSteps graph19_1.1 kids19_1_158 (List.drop 10 (List.drop 20 (starPaths graph19_1.1 sub19_1_158b10 0xba9875432106 10))) (List.drop 10 (List.drop 20 maps19_1_158b10)) = true := by decide +kernel
  private theorem pass19_1_158b10R : allSteps graph19_1.1 kids19_1_158 (List.drop 20 (starPaths graph19_1.1 sub19_1_158b10 0xba9875432106 10)) (List.drop 20 maps19_1_158b10) = true := divide 10 pass19_1_158b10RL pass19_1_158b10RR
  private theorem pass19_1_158b10 : allSteps graph19_1.1 kids19_1_158 (starPaths graph19_1.1 sub19_1_158b10 0xba9875432106 10) maps19_1_158b10 = true := divide 20 pass19_1_158b10L pass19_1_158b10R
  private theorem front19_1_158 : allSteps graph19_1.1 first19_1_158 (starPaths graph19_1.1 s19_1_811 0xba9875432106 1) id19_1_158 = true := by decide +kernel
  theorem branch19_1_158 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_1_158, Remainder graph19_1.1 B m keys) :
      Remainder graph19_1.1 s19_1_811 m keys :=
    by apply reduce 0xba9875432106 1 id19_1_158 front19_1_158
       unfold first19_1_158
       exact List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_158b1 pass19_1_158b1 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_158b2 pass19_1_158b2 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_158b3 pass19_1_158b3 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_158b4 pass19_1_158b4 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_158b8 pass19_1_158b8 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_158b9 pass19_1_158b9 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps19_1_158b10 pass19_1_158b10 h,(by simp)⟩⟩⟩⟩⟩⟩⟩
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps19_1g4 : List Nat := [0x78956947b45838a36728b27a24623516a15714913b09a06805b034012,0x78968a56947b35734827a25824623b16715b14913a09a08b045036012,0x67958947845b37a36828a27b24623516a15714913b09a08b056034012,0x67958947b46838a35727826a24523b17a15b14913609a08b056034012,0x68967a47945837835b28a25724b23617b15914613a09a08b056034012,0x68957847945b38a36727b26a24823517a15914613b09a08b056034012,0x78a68956747935834b26a25b24823717b15914613a09a08b045036012,0x78a68956747935b34826a25824b23717b15914613a09a08b045036012,0x78a68947945836735b26a25724b23817b15914613a09a08b056034012,0x78a67948945736835b26a25824b23717b15914613a09a08b056034012,0x78a67956848935734b26a25b24723817b15914613a09a08b045036012,0x78a67956848935b34726a25724b23817b15914613a09a08b045036012,0x68a67948945737835b27a25824b23617b15914613a09a08b056034012,0x78a67948945b36835727b25824623a16a15914713b09a08b056034012,0x78b67948945738a35627a25824623b16a15914b13709a06805b034012,0x67957848945b37a36828a27b24623516a15914713b09a08b056034012,0x78b67948945638a35726a25824723b17a15914b13609a06805b034012,0x67957848947b38a35628b26a24523717a15914613b09a06805b034012,0x78a58947946836735b26a25724b23817b16914513a09a08b056034012,0x78a57948946736835b26a25824b23717b16914513a09a08b056034012,0x68a57948946737835b27a25824b23617b16914513a09a08b056034012,0x67a58947946837835b28a25724b23617b16914513a09a08b056034012,0x78957b46845938a36726a25824723b17a16914b13509a08b056034012,0x58957b47946838a36727826a24523b17a16914b13509a08b056034012,0x78b58947945638a36726a25724823b17a16914b13509a06805b034012,0x78b57948945638a36726a25824723b17a16914b13509a06805b034012,0x58957b47946837836a28a26724523b17a16914b13509a08b056034012,0x78a68947b45936735826a25724823b17915b14613a09a08b056034012,0x78a56948947b36735828b25724623a17916a14513b09a06805b034012,0x68957b47845938a36727a25824623b17916a14b13509a08b056034012,0x58957b47846938a36727a26824523b17916a14b13509a08b056034012,0x78b58946945738a36727a25624823b17916a14b13509a06805b034012,0x67858947b46938a35728b27a25623417916a14513b09a05b048036012,0x78b56948945738a36727a25824623b17916a14b13509a06805b034012,0x57856948947b38a36728b27a24623517916a14513b09a06805b034012,0x58957b47846937a36828a26724523b17916a14b13509a08b056034012,0x78956947b46837a35828b26a25723419a16714513b08a05b049036012,0x78957b46945837a36828a25624723b19a16714b13508b06a059034012,0x78a68947945b36735827b25624823a19a15714613b08b06a059034012,0x67957848947b38a35627a26824523b19a15b14613708b06a059034012,0x67957848945b37a36828a27b24623519a15614713b08b06a059034012,0x78a67948945b36835727b25824623a19a15614713b08b06a059034012,0x57956848947b37836a28b27a24623519a16714513b08a06905b034012,0x78b57948946736a35827a26824523b19a15614b13708a06905b034012,0x67856948b47938a35727a25824623b19a17b14513608906a05b034012,0x67857948b46937a35828a25624723b19a17b14513608906a05b034012,0x78b56947946837a35828a26724523b19a15714b13608906a05b034012,0x67856948b47937a35828a25724623b19a17b14513608906a05b034012,0x78a69a58947946835734b26725b23817b14513612a08b05603a024019,0x78a69a57948946735834b26825b23717b14513612a08b05603a024019,0x78969a48b46745937a35826825723b17b15613412a08a05b036024019,0x78969a56748b45935834727a26823b17b14613a12508a05b036024019,0x78969a56847b45935734828b26723a17a14613b12508a05b036024019,0x78969a47b46845938b35726725823a17a15613412b08a05b036024019,0x78969a56847b35734828b26724523a17a15914613b08a05b049036012,0x78969a56748b35834727a26824523b17b15914613a08a05b049036012,0x69a67858947b37a35634828b25724617914513b12a08a05b049023016,0x78b69a58946735734827a26824523b17915614b13a08a05b049036012,0x78969a56746845b35834728a27b23617a14913b12508b05903a024016,0x78969a56846745b35734828a27b23617a14913b12508b05903a024016,0x78a69a57b48945636834726725823b17914b13512a08b05903a024016,0x79a68947b45837835628a25724623b16715b14913a08b06a059034012,0x79a58947b46837835628b26724523a16a15714913b08a06905b034012,0x79a78b68945635734826a25824723b16715914b13a08a05b049036012,0x79a78b68945635834726a25724823b16715914b13a08a05b049036012,0x79a78b48945636835726a25824723b16715914b13a08a06905b034012,0x79a78b46945836835728a25624723b16715914b13a08906a05b034012,0x79a67858948b35634728a25724623b17b16914513a06a05b049038012,0x79a67858948b35734628a25624723b17b16914513a06a05b049038012,0x79a57848946736835b28a25624b23717b16914513a08b06a059034012,0x89a57847946836735b27a25624b23817b16914513a08b06a059034012]
theorem sub19_1g4 : reps19_1g4 ⊆ reps19_1g4 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_0 : Remainder graph19_1.1 s19_1_0 19 reps19_1g4 :=
    close reps19_1g4 [x8,x0,x1,x2,x11,x12,x13,x22,x25,x31,x34,x40,x41,x46,x57,x60] [941232288030604661272566038396932,941250852615500168088854441607180] sub19_1g4 (by decide +kernel)
  theorem end19_1_1 : Remainder graph19_1.1 s19_1_1 19 reps19_1g4 :=
    close reps19_1g4 [x12,x11,x25,x33,x38,x48,x60] [941379598378967882168371515506757] sub19_1g4 (by decide +kernel)
  theorem end19_1_2 : Remainder graph19_1.1 s19_1_2 19 reps19_1g4 :=
    close reps19_1g4 [x14] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_3 : Remainder graph19_1.1 s19_1_3 19 reps19_1g4 :=
    close reps19_1g4 [x11,x13,x21,x34,x42,x46,x57] [946151871981974516236943951659077] sub19_1g4 (by decide +kernel)
  theorem end19_1_4 : Remainder graph19_1.1 s19_1_4 19 reps19_1g4 :=
    close reps19_1g4 [x12,x11,x26,x33,x38,x48,x57] [941379598378967882168371515506758] sub19_1g4 (by decide +kernel)
  theorem end19_1_5 : Remainder graph19_1.1 s19_1_5 19 reps19_1g4 :=
    close reps19_1g4 [x14] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_6 : Remainder graph19_1.1 s19_1_6 19 reps19_1g4 :=
    close reps19_1g4 [x11,x13,x21,x33,x42,x46,x60] [946151871981974516236943951659078] sub19_1g4 (by decide +kernel)
  theorem end19_1_7 : Remainder graph19_1.1 s19_1_7 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_8 : Remainder graph19_1.1 s19_1_8 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_9 : Remainder graph19_1.1 s19_1_9 19 reps19_1g4 :=
    close reps19_1g4 [x8,x0,x1,x2,x3,x11,x12,x13,x25,x31,x40,x46,x60] [941232288030604661272566038396936] sub19_1g4 (by decide +kernel)
  theorem end19_1_10 : Remainder graph19_1.1 s19_1_10 19 reps19_1g4 :=
    close reps19_1g4 [x8,x0,x1,x2,x3,x11,x12,x13,x26,x31,x40,x47,x57] [941250857131263117332936633991177] sub19_1g4 (by decide +kernel)
  theorem end19_1_11 : Remainder graph19_1.1 s19_1_11 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_12 : Remainder graph19_1.1 s19_1_12 19 reps19_1g4 :=
    close reps19_1g4 [x11,x12] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_13 : Remainder graph19_1.1 s19_1_13 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_14 : Remainder graph19_1.1 s19_1_14 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_15 : Remainder graph19_1.1 s19_1_15 19 reps19_1g4 :=
    close reps19_1g4 [x11,x12] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_16 : Remainder graph19_1.1 s19_1_16 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_17 : Remainder graph19_1.1 s19_1_17 19 reps19_1g4 :=
    close reps19_1g4 [x1,x0,x2,x3,x4,x11,x12,x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_18 : Remainder graph19_1.1 s19_1_18 19 reps19_1g4 :=
    close reps19_1g4 [x1,x0,x2,x3,x4,x11,x12,x13,x25,x31,x33,x34,x38,x60] [945985983501426940792571407761428] sub19_1g4 (by decide +kernel)
  theorem end19_1_19 : Remainder graph19_1.1 s19_1_19 19 reps19_1g4 :=
    close reps19_1g4 [x1,x0,x2,x3,x4,x11,x12,x13,x25,x31,x33,x34,x38,x57] [946004552602085396852942003355669] sub19_1g4 (by decide +kernel)
  theorem end19_1_20 : Remainder graph19_1.1 s19_1_20 19 reps19_1g4 :=
    close reps19_1g4 [x2,x0,x1,x3,x4,x11,x13,x14,x21,x34,x40,x47,x57] [941250857148971991643713909669898] sub19_1g4 (by decide +kernel)
  theorem end19_1_21 : Remainder graph19_1.1 s19_1_21 19 reps19_1g4 :=
    close reps19_1g4 [x2,x0,x1,x3,x4,x11,x13,x14,x18,x21,x22,x25,x31,x33,x34,x38,x41,x46,x56,x57] [941379598378967882168371515506707,941250852615500168088854441607179] sub19_1g4 (by decide +kernel)
  theorem end19_1_22 : Remainder graph19_1.1 s19_1_22 19 reps19_1g4 :=
    close reps19_1g4 [x2,x0,x1,x3,x4,x11,x13,x14,x21,x33,x40,x46,x60] [941232288048313535583343314075654] sub19_1g4 (by decide +kernel)
  theorem end19_1_23 : Remainder graph19_1.1 s19_1_23 19 reps19_1g4 :=
    close reps19_1g4 [x2,x0,x1,x3,x4,x11,x13,x14,x18,x21,x22,x26,x31,x33,x34,x38,x40,x46,x56,x60] [941379598378967882168371515506706,941232283514841712028483846012935] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_24 : Remainder graph19_1.1 s19_1_24 19 reps19_1g4 :=
    close reps19_1g4 [x1,x0,x2,x3,x4,x11,x13,x18,x21,x25,x26,x33,x34] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_25 : Remainder graph19_1.1 s19_1_25 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_26 : Remainder graph19_1.1 s19_1_26 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_27 : Remainder graph19_1.1 s19_1_27 19 reps19_1g4 :=
    close reps19_1g4 [x14] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_28 : Remainder graph19_1.1 s19_1_28 19 reps19_1g4 :=
    close reps19_1g4 [x13,x18,x21,x25,x26,x33,x34] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_29 : Remainder graph19_1.1 s19_1_29 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_30 : Remainder graph19_1.1 s19_1_30 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_31 : Remainder graph19_1.1 s19_1_31 19 reps19_1g4 :=
    close reps19_1g4 [x14] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_32 : Remainder graph19_1.1 s19_1_32 19 reps19_1g4 :=
    close reps19_1g4 [x13,x18,x21,x25,x26,x33,x34] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_33 : Remainder graph19_1.1 s19_1_33 19 reps19_1g4 :=
    close reps19_1g4 [x41,x0,x1,x2,x11,x12] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_34 : Remainder graph19_1.1 s19_1_34 19 reps19_1g4 :=
    close reps19_1g4 [x38] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_35 : Remainder graph19_1.1 s19_1_35 19 reps19_1g4 :=
    close reps19_1g4 [x38] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_36 : Remainder graph19_1.1 s19_1_36 19 reps19_1g4 :=
    close reps19_1g4 [x41] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_37 : Remainder graph19_1.1 s19_1_37 19 reps19_1g4 :=
    close reps19_1g4 [x40,x0,x1,x2,x11,x12] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_38 : Remainder graph19_1.1 s19_1_38 19 reps19_1g4 :=
    close reps19_1g4 [x38] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_39 : Remainder graph19_1.1 s19_1_39 19 reps19_1g4 :=
    close reps19_1g4 [x38] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_40 : Remainder graph19_1.1 s19_1_40 19 reps19_1g4 :=
    close reps19_1g4 [x40] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_41 : Remainder graph19_1.1 s19_1_41 19 reps19_1g4 :=
    close reps19_1g4 [x38] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_42 : Remainder graph19_1.1 s19_1_42 19 reps19_1g4 :=
    close reps19_1g4 [x38] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_43 : Remainder graph19_1.1 s19_1_43 19 reps19_1g4 :=
    close reps19_1g4 [x11] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_44 : Remainder graph19_1.1 s19_1_44 19 reps19_1g4 :=
    close reps19_1g4 [x11] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_45 : Remainder graph19_1.1 s19_1_45 19 reps19_1g4 :=
    close reps19_1g4 [x13,x0,x1,x38,x46,x25,x34] [946004552584376522542180770889777] sub19_1g4 (by decide +kernel)
  theorem end19_1_46 : Remainder graph19_1.1 s19_1_46 19 reps19_1g4 :=
    close reps19_1g4 [x14] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_47 : Remainder graph19_1.1 s19_1_47 19 reps19_1g4 :=
    close reps19_1g4 [x13,x0,x1,x38,x47,x33,x26] [945985983483718066481810175295536] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_48 : Remainder graph19_1.1 s19_1_48 19 reps19_1g4 :=
    close reps19_1g4 [x14] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_49 : Remainder graph19_1.1 s19_1_49 19 reps19_1g4 :=
    close reps19_1g4 [x11] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_50 : Remainder graph19_1.1 s19_1_50 19 reps19_1g4 :=
    close reps19_1g4 [x19] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_51 : Remainder graph19_1.1 s19_1_51 19 reps19_1g4 :=
    close reps19_1g4 [x19] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_52 : Remainder graph19_1.1 s19_1_52 19 reps19_1g4 :=
    close reps19_1g4 [x19] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_53 : Remainder graph19_1.1 s19_1_53 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_54 : Remainder graph19_1.1 s19_1_54 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_55 : Remainder graph19_1.1 s19_1_55 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_56 : Remainder graph19_1.1 s19_1_56 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_311 : Remainder graph19_1.1 s19_1_311 19 reps19_1g4 :=
    close reps19_1g4 [x38] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_312 : Remainder graph19_1.1 s19_1_312 19 reps19_1g4 :=
    close reps19_1g4 [x11,x12,x38,x30] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_313 : Remainder graph19_1.1 s19_1_313 19 reps19_1g4 :=
    close reps19_1g4 [x22,x15,x30,x23,x31,x25,x26,x33,x34,x51] [946133302881316060176573356064815,946133302881316060176573356064812] sub19_1g4 (by decide +kernel)
  theorem end19_1_314 : Remainder graph19_1.1 s19_1_314 19 reps19_1g4 :=
    close reps19_1g4 [x13,x15,x38,x46,x24,x25,x26,x32,x33,x34] [946151867448502692682068440383518,946151867448502692682068440383523] sub19_1g4 (by decide +kernel)
  theorem end19_1_315 : Remainder graph19_1.1 s19_1_315 19 reps19_1g4 :=
    close reps19_1g4 [x38] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_316 : Remainder graph19_1.1 s19_1_316 19 reps19_1g4 :=
    close reps19_1g4 [x11,x12,x38,x30,x45,x25,x33,x52] [941398171995389287472824303484933] sub19_1g4 (by decide +kernel)
  theorem end19_1_317 : Remainder graph19_1.1 s19_1_317 19 reps19_1g4 :=
    close reps19_1g4 [x13,x15,x30,x23,x31,x26,x33,x51] [946133302881316060176573356064813] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_318 : Remainder graph19_1.1 s19_1_318 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_319 : Remainder graph19_1.1 s19_1_319 19 reps19_1g4 :=
    close reps19_1g4 [x13,x12,x39] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_320 : Remainder graph19_1.1 s19_1_320 19 reps19_1g4 :=
    close reps19_1g4 [x11,x12,x22,x30] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_321 : Remainder graph19_1.1 s19_1_321 19 reps19_1g4 :=
    close reps19_1g4 [x13,x15,x30,x31,x45,x46,x24,x26,x33] [946151867448502692682068440383517] sub19_1g4 (by decide +kernel)
  theorem end19_1_322 : Remainder graph19_1.1 s19_1_322 19 reps19_1g4 :=
    close reps19_1g4 [x13,x11,x30,x23,x31,x24,x32,x56] [946151871981974516236943951659035] sub19_1g4 (by decide +kernel)
  theorem end19_1_323 : Remainder graph19_1.1 s19_1_323 19 reps19_1g4 :=
    close reps19_1g4 [x22,x11,x12,x30,x45,x25,x26,x33,x34,x51] [941398171995389287472824303484930,941398171995389287472824303484943] sub19_1g4 (by decide +kernel)
  theorem end19_1_324 : Remainder graph19_1.1 s19_1_324 19 reps19_1g4 :=
    close reps19_1g4 [x13,x16,x30,x23,x31] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_325 : Remainder graph19_1.1 s19_1_325 19 reps19_1g4 :=
    close reps19_1g4 [x13,x16,x38,x45,x24,x25,x26,x32,x33,x34] [946151867448502692682068440383511,946151867448502692682068440383514] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_326 : Remainder graph19_1.1 s19_1_326 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_327 : Remainder graph19_1.1 s19_1_327 19 reps19_1g4 :=
    close reps19_1g4 [x22,x11,x12,x30,x23,x45,x34,x51] [941398171995389287472824303484941] sub19_1g4 (by decide +kernel)
  theorem end19_1_328 : Remainder graph19_1.1 s19_1_328 19 reps19_1g4 :=
    close reps19_1g4 [x13,x16,x30,x31,x45,x46,x24,x25,x26,x32] [946151867448502692682068440383510] sub19_1g4 (by decide +kernel)
  theorem end19_1_329 : Remainder graph19_1.1 s19_1_329 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_330 : Remainder graph19_1.1 s19_1_330 19 reps19_1g4 :=
    close reps19_1g4 [x38,x11,x12,x22,x31,x24,x32,x56] [946143201885968851102248045232193] sub19_1g4 (by decide +kernel)
  theorem end19_1_331 : Remainder graph19_1.1 s19_1_331 19 reps19_1g4 :=
    close reps19_1g4 [x15,x11,x22,x30,x23] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_332 : Remainder graph19_1.1 s19_1_332 19 reps19_1g4 :=
    close reps19_1g4 [x38,x11,x15,x16,x22,x45] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_333 : Remainder graph19_1.1 s19_1_333 19 reps19_1g4 :=
    close reps19_1g4 [x38,x11,x15,x16,x39,x23,x26,x32,x33] [946151871981974516236943951659011] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_334 : Remainder graph19_1.1 s19_1_334 19 reps19_1g4 :=
    close reps19_1g4 [x11,x12,x38,x22,x31,x24,x25,x26,x32,x33,x34,x51,x56] [946143201885968851102248045232191,946004552584376522542180770889795,946143201868259976791486812766272,946004552602085396852942003355716] sub19_1g4 (by decide +kernel)
  theorem end19_1_335 : Remainder graph19_1.1 s19_1_335 19 reps19_1g4 :=
    close reps19_1g4 [x22,x11,x15,x30,x23] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_336 : Remainder graph19_1.1 s19_1_336 19 reps19_1g4 :=
    close reps19_1g4 [x22,x11,x15,x16,x38,x45] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_337 : Remainder graph19_1.1 s19_1_337 19 reps19_1g4 :=
    close reps19_1g4 [x39,x11,x15,x16,x38,x23] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_338 : Remainder graph19_1.1 s19_1_338 19 reps19_1g4 :=
    close reps19_1g4 [x38,x11,x12,x22,x31,x26,x32,x51] [946143201885968851102248045232194] sub19_1g4 (by decide +kernel)
  theorem end19_1_339 : Remainder graph19_1.1 s19_1_339 19 reps19_1g4 :=
    close reps19_1g4 [x22,x11,x15,x30,x23,x31,x33,x52] [946151871981974516236943951659009] sub19_1g4 (by decide +kernel)
  theorem end19_1_340 : Remainder graph19_1.1 s19_1_340 19 reps19_1g4 :=
    close reps19_1g4 [x22,x11,x15,x16,x38,x46] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_341 : Remainder graph19_1.1 s19_1_341 19 reps19_1g4 :=
    close reps19_1g4 [x30,x11,x12,x38,x47,x36,x58,x25] [941398171995389287472824303484968] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_342 : Remainder graph19_1.1 s19_1_342 19 reps19_1g4 :=
    close reps19_1g4 [x30,x13,x16,x23,x31,x36,x61,x25] [945985983501426940792571407761469] sub19_1g4 (by decide +kernel)
  theorem end19_1_343 : Remainder graph19_1.1 s19_1_343 19 reps19_1g4 :=
    close reps19_1g4 [x11,x12,x22,x30,x23,x46,x47,x36,x58,x61] [941398171995389287472824303484969,941398171995389287472824303484966] sub19_1g4 (by decide +kernel)
  theorem end19_1_344 : Remainder graph19_1.1 s19_1_344 19 reps19_1g4 :=
    close reps19_1g4 [x38,x11,x12,x22,x31,x28,x36,x56] [946143201885968851102248045232144] sub19_1g4 (by decide +kernel)
  theorem end19_1_345 : Remainder graph19_1.1 s19_1_345 19 reps19_1g4 :=
    close reps19_1g4 [x19,x11,x22,x30,x23,x31,x36,x56] [946143201885968851102248045232142] sub19_1g4 (by decide +kernel)
  theorem end19_1_346 : Remainder graph19_1.1 s19_1_346 19 reps19_1g4 :=
    close reps19_1g4 [x13,x12,x38,x36,x54,x58,x23,x24,x31] [946124637301073343824196846501912] sub19_1g4 (by decide +kernel)
  theorem end19_1_347 : Remainder graph19_1.1 s19_1_347 19 reps19_1g4 :=
    close reps19_1g4 [x12,x11,x22,x30] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_348 : Remainder graph19_1.1 s19_1_348 19 reps19_1g4 :=
    close reps19_1g4 [x13,x15] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_349 : Remainder graph19_1.1 s19_1_349 19 reps19_1g4 :=
    close reps19_1g4 [x13,x11,x30,x28,x36,x23,x32,x46] [946151871981974516236943951659047] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_350 : Remainder graph19_1.1 s19_1_350 19 reps19_1g4 :=
    close reps19_1g4 [x13,x12,x38,x36,x54,x58,x23,x24,x25,x31] [946124637301073343824196846501919] sub19_1g4 (by decide +kernel)
  theorem end19_1_351 : Remainder graph19_1.1 s19_1_351 19 reps19_1g4 :=
    close reps19_1g4 [x12,x11,x22,x30,x36,x54,x23,x45] [946143201868259976791486812766254] sub19_1g4 (by decide +kernel)
  theorem end19_1_352 : Remainder graph19_1.1 s19_1_352 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_353 : Remainder graph19_1.1 s19_1_353 19 reps19_1g4 :=
    close reps19_1g4 [x0,x1,x12,x25,x33,x26,x34,x38] [941398172013098161783601579163706,941398172013098161783601579163707] sub19_1g4 (by decide +kernel)
  theorem end19_1_354 : Remainder graph19_1.1 s19_1_354 19 reps19_1g4 :=
    close reps19_1g4 [x11,x12,x22,x38,x39,x28,x36,x31,x45] [946124637318782218134958078967865] sub19_1g4 (by decide +kernel)
  theorem end19_1_355 : Remainder graph19_1.1 s19_1_355 19 reps19_1g4 :=
    close reps19_1g4 [x11,x19,x22,x38,x39,x58] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_356 : Remainder graph19_1.1 s19_1_356 19 reps19_1g4 :=
    close reps19_1g4 [x19,x11,x22,x30,x36,x23,x32,x45] [946133302881316060176573356064823] sub19_1g4 (by decide +kernel)
  theorem end19_1_357 : Remainder graph19_1.1 s19_1_357 19 reps19_1g4 :=
    close reps19_1g4 [x46,x11,x12,x38,x36,x54,x58,x24,x30] [946124637301073343824196846501913] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_358 : Remainder graph19_1.1 s19_1_358 19 reps19_1g4 :=
    close reps19_1g4 [x16,x13,x23,x31,x36,x54,x58,x24,x30] [946143201885968851102248045232171] sub19_1g4 (by decide +kernel)
  theorem end19_1_359 : Remainder graph19_1.1 s19_1_359 19 reps19_1g4 :=
    close reps19_1g4 [x16,x13,x31,x38,x45] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_360 : Remainder graph19_1.1 s19_1_360 19 reps19_1g4 :=
    close reps19_1g4 [x46,x11,x12,x38,x36,x54,x58,x24,x30] [946124637301073343824196846501921] sub19_1g4 (by decide +kernel)
  theorem end19_1_361 : Remainder graph19_1.1 s19_1_361 19 reps19_1g4 :=
    close reps19_1g4 [x46,x11,x13,x15,x38,x28,x36,x24,x30] [946151867448502692682068440383525] sub19_1g4 (by decide +kernel)
  theorem end19_1_362 : Remainder graph19_1.1 s19_1_362 19 reps19_1g4 :=
    close reps19_1g4 [x0,x1,x12,x25,x33,x26,x34,x38] [946151867466211566992829672849468] sub19_1g4 (by decide +kernel)
  theorem end19_1_363 : Remainder graph19_1.1 s19_1_363 19 reps19_1g4 :=
    close reps19_1g4 [x3,x1,x4,x11,x12,x25,x33,x34,x41,x47] [946133302881316060176573356064818,946133302899024934487334588530739] sub19_1g4 (by decide +kernel)
  theorem end19_1_552 : Remainder graph19_1.1 s19_1_552 19 reps19_1g4 :=
    close reps19_1g4 [x0,x1,x2,x7,x11,x13,x14,x16,x22] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_553 : Remainder graph19_1.1 s19_1_553 19 reps19_1g4 :=
    close reps19_1g4 [x30] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_554 : Remainder graph19_1.1 s19_1_554 19 reps19_1g4 :=
    close reps19_1g4 [x13,x16,x21,x22,x23] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_555 : Remainder graph19_1.1 s19_1_555 19 reps19_1g4 :=
    close reps19_1g4 [x13,x16,x21,x22] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_556 : Remainder graph19_1.1 s19_1_556 19 reps19_1g4 :=
    close reps19_1g4 [x0,x1,x2,x3,x7,x11,x13,x14,x16,x21,x22,x31] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_557 : Remainder graph19_1.1 s19_1_557 19 reps19_1g4 :=
    close reps19_1g4 [x22] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_558 : Remainder graph19_1.1 s19_1_558 19 reps19_1g4 :=
    close reps19_1g4 [x22] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_559 : Remainder graph19_1.1 s19_1_559 19 reps19_1g4 :=
    close reps19_1g4 [x14,x16,x25] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_560 : Remainder graph19_1.1 s19_1_560 19 reps19_1g4 :=
    close reps19_1g4 [x13,x16,x21,x23,x25] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_561 : Remainder graph19_1.1 s19_1_561 19 reps19_1g4 :=
    close reps19_1g4 [x31,x11,x14,x16,x23,x25] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_562 : Remainder graph19_1.1 s19_1_562 19 reps19_1g4 :=
    close reps19_1g4 [x41] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_563 : Remainder graph19_1.1 s19_1_563 19 reps19_1g4 :=
    close reps19_1g4 [x41] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_564 : Remainder graph19_1.1 s19_1_564 19 reps19_1g4 :=
    close reps19_1g4 [x30,x11,x14,x16,x23,x25] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_565 : Remainder graph19_1.1 s19_1_565 19 reps19_1g4 :=
    close reps19_1g4 [x30] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_566 : Remainder graph19_1.1 s19_1_566 19 reps19_1g4 :=
    close reps19_1g4 [x13,x16,x21,x23,x34] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_567 : Remainder graph19_1.1 s19_1_567 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_568 : Remainder graph19_1.1 s19_1_568 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_569 : Remainder graph19_1.1 s19_1_569 19 reps19_1g4 :=
    close reps19_1g4 [x2,x0,x1,x3,x7,x11,x13,x14,x18,x21,x22] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_570 : Remainder graph19_1.1 s19_1_570 19 reps19_1g4 :=
    close reps19_1g4 [x1,x0,x2,x3,x7,x11,x13,x14,x18,x21,x23,x25,x30,x31,x33] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_571 : Remainder graph19_1.1 s19_1_571 19 reps19_1g4 :=
    close reps19_1g4 [x1,x0,x2,x3,x7,x11,x13,x18,x22,x23,x30] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_572 : Remainder graph19_1.1 s19_1_572 19 reps19_1g4 :=
    close reps19_1g4 [x1,x0,x2,x3,x7,x11,x13,x14,x18,x22,x23,x30] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_573 : Remainder graph19_1.1 s19_1_573 19 reps19_1g4 :=
    close reps19_1g4 [x2,x0,x1,x3,x7,x11,x13,x16,x22,x23,x30] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_574 : Remainder graph19_1.1 s19_1_574 19 reps19_1g4 :=
    close reps19_1g4 [x1,x0,x2,x3,x7,x11,x13,x16,x18,x21,x23,x25,x31] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_575 : Remainder graph19_1.1 s19_1_575 19 reps19_1g4 :=
    close reps19_1g4 [x1,x0,x2,x3,x7,x11,x13,x16,x22,x25] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_576 : Remainder graph19_1.1 s19_1_576 19 reps19_1g4 :=
    close reps19_1g4 [x0,x1,x2,x3,x7,x11,x14,x16,x18,x21,x22,x30,x31] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_577 : Remainder graph19_1.1 s19_1_577 19 reps19_1g4 :=
    close reps19_1g4 [x0,x1,x2,x3,x7,x11,x14,x16,x18,x21,x22] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_578 : Remainder graph19_1.1 s19_1_578 19 reps19_1g4 :=
    close reps19_1g4 [x13,x16,x22] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_579 : Remainder graph19_1.1 s19_1_579 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_580 : Remainder graph19_1.1 s19_1_580 19 reps19_1g4 :=
    close reps19_1g4 [x0,x1,x2,x3,x7,x11,x13,x14,x16,x21,x22,x23] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_581 : Remainder graph19_1.1 s19_1_581 19 reps19_1g4 :=
    close reps19_1g4 [x11,x16,x21,x36,x38,x61,x47] [941379602912439705723230983569470] sub19_1g4 (by decide +kernel)
  theorem end19_1_582 : Remainder graph19_1.1 s19_1_582 19 reps19_1g4 :=
    close reps19_1g4 [x28] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_583 : Remainder graph19_1.1 s19_1_583 19 reps19_1g4 :=
    close reps19_1g4 [x21,x13,x14,x16,x22,x34,x47,x58] [946151871999683390547705184124990] sub19_1g4 (by decide +kernel)
  theorem end19_1_584 : Remainder graph19_1.1 s19_1_584 19 reps19_1g4 :=
    close reps19_1g4 [x0,x1,x2,x3,x7,x11,x13,x14,x16,x21,x22] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_585 : Remainder graph19_1.1 s19_1_585 19 reps19_1g4 :=
    close reps19_1g4 [x22] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_586 : Remainder graph19_1.1 s19_1_586 19 reps19_1g4 :=
    close reps19_1g4 [x22] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_587 : Remainder graph19_1.1 s19_1_587 19 reps19_1g4 :=
    close reps19_1g4 [x22] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_588 : Remainder graph19_1.1 s19_1_588 19 reps19_1g4 :=
    close reps19_1g4 [x28,x11,x16,x30,x36] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_589 : Remainder graph19_1.1 s19_1_589 19 reps19_1g4 :=
    close reps19_1g4 [x16,x13,x21,x28,x30] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_590 : Remainder graph19_1.1 s19_1_590 19 reps19_1g4 :=
    close reps19_1g4 [x16,x13,x21,x28,x23,x36] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_591 : Remainder graph19_1.1 s19_1_591 19 reps19_1g4 :=
    close reps19_1g4 [x36] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_592 : Remainder graph19_1.1 s19_1_592 19 reps19_1g4 :=
    close reps19_1g4 [x36] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_593 : Remainder graph19_1.1 s19_1_593 19 reps19_1g4 :=
    close reps19_1g4 [x34] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_594 : Remainder graph19_1.1 s19_1_594 19 reps19_1g4 :=
    close reps19_1g4 [x34] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_595 : Remainder graph19_1.1 s19_1_595 19 reps19_1g4 :=
    close reps19_1g4 [x30] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_596 : Remainder graph19_1.1 s19_1_596 19 reps19_1g4 :=
    close reps19_1g4 [x28,x11,x16,x30,x36] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_597 : Remainder graph19_1.1 s19_1_597 19 reps19_1g4 :=
    close reps19_1g4 [x30] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_598 : Remainder graph19_1.1 s19_1_598 19 reps19_1g4 :=
    close reps19_1g4 [x34] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_599 : Remainder graph19_1.1 s19_1_599 19 reps19_1g4 :=
    close reps19_1g4 [x22] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_600 : Remainder graph19_1.1 s19_1_600 19 reps19_1g4 :=
    close reps19_1g4 [x22] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_601 : Remainder graph19_1.1 s19_1_601 19 reps19_1g4 :=
    close reps19_1g4 [x22] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_602 : Remainder graph19_1.1 s19_1_602 19 reps19_1g4 :=
    close reps19_1g4 [x7,x0,x1,x2,x11,x13,x14,x18,x22,x23,x30] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_603 : Remainder graph19_1.1 s19_1_603 19 reps19_1g4 :=
    close reps19_1g4 [x7,x0,x1,x2,x3,x11,x13,x14,x18,x21,x22,x30] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_604 : Remainder graph19_1.1 s19_1_604 19 reps19_1g4 :=
    close reps19_1g4 [x19,x0,x1,x2,x3,x7,x11,x13,x14,x21,x22,x23,x31] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_605 : Remainder graph19_1.1 s19_1_605 19 reps19_1g4 :=
    close reps19_1g4 [x7,x0,x1,x2,x3,x11,x13,x14,x18,x21,x22] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_606 : Remainder graph19_1.1 s19_1_606 19 reps19_1g4 :=
    close reps19_1g4 [x0,x1,x2,x3,x7,x11,x13,x14,x18,x21,x23,x25,x30,x31,x33,x38,x41,x46,x56,x57,x60] [946151871999683390547705184124970,941379602912439705723230983569442,941379602912439705723230983569436,946004552584376522542180770889745,941379602912439705723230983569408,941240953610847377624942547959840] sub19_1g4 (by decide +kernel)
  theorem end19_1_607 : Remainder graph19_1.1 s19_1_607 19 reps19_1g4 :=
    close reps19_1g4 [x7,x0,x1,x2,x3,x11,x13,x16,x18,x21,x22,x30] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_608 : Remainder graph19_1.1 s19_1_608 19 reps19_1g4 :=
    close reps19_1g4 [x7,x0,x1,x2,x3,x11,x13,x16,x21,x22,x30] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_609 : Remainder graph19_1.1 s19_1_609 19 reps19_1g4 :=
    close reps19_1g4 [x0,x1,x2,x3,x7,x11,x14,x16,x21,x22,x23,x30,x31] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_610 : Remainder graph19_1.1 s19_1_610 19 reps19_1g4 :=
    close reps19_1g4 [x19] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_611 : Remainder graph19_1.1 s19_1_611 19 reps19_1g4 :=
    close reps19_1g4 [x19] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_612 : Remainder graph19_1.1 s19_1_612 19 reps19_1g4 :=
    close reps19_1g4 [x19] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_613 : Remainder graph19_1.1 s19_1_613 19 reps19_1g4 :=
    close reps19_1g4 [x18] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_614 : Remainder graph19_1.1 s19_1_614 19 reps19_1g4 :=
    close reps19_1g4 [x19] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_615 : Remainder graph19_1.1 s19_1_615 19 reps19_1g4 :=
    close reps19_1g4 [x18] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_616 : Remainder graph19_1.1 s19_1_616 19 reps19_1g4 :=
    close reps19_1g4 [x13,x18,x21,x22] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_617 : Remainder graph19_1.1 s19_1_617 19 reps19_1g4 :=
    close reps19_1g4 [x13,x0,x1,x38,x46,x25,x34] [946013222698091061987637909782584] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_618 : Remainder graph19_1.1 s19_1_618 19 reps19_1g4 :=
    close reps19_1g4 [x14] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_619 : Remainder graph19_1.1 s19_1_619 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_620 : Remainder graph19_1.1 s19_1_620 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_621 : Remainder graph19_1.1 s19_1_621 19 reps19_1g4 :=
    close reps19_1g4 [x2,x0,x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_622 : Remainder graph19_1.1 s19_1_622 19 reps19_1g4 :=
    close reps19_1g4 [x8,x0,x1,x2,x3,x11,x13,x18] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_623 : Remainder graph19_1.1 s19_1_623 19 reps19_1g4 :=
    close reps19_1g4 [x11,x19,x21,x33,x38,x63,x48] [946004552584376522542180770889764] sub19_1g4 (by decide +kernel)
  theorem end19_1_624 : Remainder graph19_1.1 s19_1_624 19 reps19_1g4 :=
    close reps19_1g4 [x11,x18,x22,x30,x31,x48,x58] [941379602912439705723230983569444] sub19_1g4 (by decide +kernel)
  theorem end19_1_625 : Remainder graph19_1.1 s19_1_625 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_626 : Remainder graph19_1.1 s19_1_626 19 reps19_1g4 :=
    close reps19_1g4 [x28] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_627 : Remainder graph19_1.1 s19_1_627 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_628 : Remainder graph19_1.1 s19_1_628 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_629 : Remainder graph19_1.1 s19_1_629 19 reps19_1g4 :=
    close reps19_1g4 [x8,x0,x1,x2,x3,x11,x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_630 : Remainder graph19_1.1 s19_1_630 19 reps19_1g4 :=
    close reps19_1g4 [x18,x11,x22] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_631 : Remainder graph19_1.1 s19_1_631 19 reps19_1g4 :=
    close reps19_1g4 [x19,x11,x21] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_632 : Remainder graph19_1.1 s19_1_632 19 reps19_1g4 :=
    close reps19_1g4 [x14,x18,x21,x22,x23] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_633 : Remainder graph19_1.1 s19_1_633 19 reps19_1g4 :=
    close reps19_1g4 [x18,x19] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_634 : Remainder graph19_1.1 s19_1_634 19 reps19_1g4 :=
    close reps19_1g4 [x22] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_635 : Remainder graph19_1.1 s19_1_635 19 reps19_1g4 :=
    close reps19_1g4 [x21] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_636 : Remainder graph19_1.1 s19_1_636 19 reps19_1g4 :=
    close reps19_1g4 [x21] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_637 : Remainder graph19_1.1 s19_1_637 19 reps19_1g4 :=
    close reps19_1g4 [x19,x18,x21,x28] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_638 : Remainder graph19_1.1 s19_1_638 19 reps19_1g4 :=
    close reps19_1g4 [x2,x0,x1,x3,x8,x11,x14,x16,x22,x25] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_639 : Remainder graph19_1.1 s19_1_639 19 reps19_1g4 :=
    close reps19_1g4 [x13,x19,x21,x22] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_640 : Remainder graph19_1.1 s19_1_640 19 reps19_1g4 :=
    close reps19_1g4 [x19,x18,x22,x28] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_641 : Remainder graph19_1.1 s19_1_641 19 reps19_1g4 :=
    close reps19_1g4 [x13,x18,x22] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_642 : Remainder graph19_1.1 s19_1_642 19 reps19_1g4 :=
    close reps19_1g4 [x13,x19,x21,x28] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_643 : Remainder graph19_1.1 s19_1_643 19 reps19_1g4 :=
    close reps19_1g4 [x28] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_644 : Remainder graph19_1.1 s19_1_644 19 reps19_1g4 :=
    close reps19_1g4 [x13,x19,x28] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_645 : Remainder graph19_1.1 s19_1_645 19 reps19_1g4 :=
    close reps19_1g4 [x28] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_646 : Remainder graph19_1.1 s19_1_646 19 reps19_1g4 :=
    close reps19_1g4 [x13] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_647 : Remainder graph19_1.1 s19_1_647 19 reps19_1g4 :=
    close reps19_1g4 [x30,x0,x3,x1,x11] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_648 : Remainder graph19_1.1 s19_1_648 19 reps19_1g4 :=
    close reps19_1g4 [x3,x0,x16] [] sub19_1g4 (by decide +kernel)
  theorem end19_1_649 : Remainder graph19_1.1 s19_1_649 19 reps19_1g4 :=
    close reps19_1g4 [x3,x7,x13] [] sub19_1g4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_1_650 : Remainder graph19_1.1 s19_1_650 19 reps19_1g4 :=
    close reps19_1g4 [x3,x0,x14,x41,x46,x56,x21] [946013222715799936298399142248501] sub19_1g4 (by decide +kernel)
  theorem end19_1_651 : Remainder graph19_1.1 s19_1_651 19 reps19_1g4 :=
    close reps19_1g4 [x7,x0,x16,x38,x41,x46,x21] [946151871999683390547705184124982] sub19_1g4 (by decide +kernel)
  theorem end19_1_652 : Remainder graph19_1.1 s19_1_652 19 reps19_1g4 :=
    close reps19_1g4 [x3,x7,x1,x14,x16,x11,x41,x22,x46,x23,x33,x34,x21] [946151871999683390547705184124980,941370932798725165815995005943862,941240953610847377624942547959862] sub19_1g4 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_0 : Remainder graph19_1.1 s19_1_653 19 reps19_1g4 := by
    apply branch19_1_0
    unfold kids19_1_0
    exact List.forall_mem_cons.mpr ⟨end19_1_1,List.forall_mem_cons.mpr ⟨end19_1_2,List.forall_mem_cons.mpr ⟨end19_1_3,(by simp)⟩⟩⟩
  private theorem joined19_1_1 : Remainder graph19_1.1 s19_1_654 19 reps19_1g4 := by
    apply branch19_1_1
    unfold kids19_1_1
    exact List.forall_mem_cons.mpr ⟨end19_1_4,List.forall_mem_cons.mpr ⟨end19_1_5,List.forall_mem_cons.mpr ⟨end19_1_6,(by simp)⟩⟩⟩
  private theorem joined19_1_2 : Remainder graph19_1.1 s19_1_655 19 reps19_1g4 := by
    apply branch19_1_2
    unfold kids19_1_2
    exact List.forall_mem_cons.mpr ⟨end19_1_7,(by simp)⟩
  private theorem joined19_1_3 : Remainder graph19_1.1 s19_1_656 19 reps19_1g4 := by
    apply branch19_1_3
    unfold kids19_1_3
    exact List.forall_mem_cons.mpr ⟨end19_1_8,(by simp)⟩
  private theorem joined19_1_4 : Remainder graph19_1.1 s19_1_657 19 reps19_1g4 := by
    apply branch19_1_4
    unfold kids19_1_4
    exact List.forall_mem_cons.mpr ⟨end19_1_11,List.forall_mem_cons.mpr ⟨end19_1_12,List.forall_mem_cons.mpr ⟨end19_1_13,(by simp)⟩⟩⟩
  private theorem joined19_1_5 : Remainder graph19_1.1 s19_1_658 19 reps19_1g4 := by
    apply branch19_1_5
    unfold kids19_1_5
    exact List.forall_mem_cons.mpr ⟨end19_1_14,List.forall_mem_cons.mpr ⟨end19_1_15,List.forall_mem_cons.mpr ⟨end19_1_16,(by simp)⟩⟩⟩
  private theorem joined19_1_6 : Remainder graph19_1.1 s19_1_659 19 reps19_1g4 := by
    apply branch19_1_6
    unfold kids19_1_6
    exact List.forall_mem_cons.mpr ⟨end19_1_25,List.forall_mem_cons.mpr ⟨end19_1_26,List.forall_mem_cons.mpr ⟨end19_1_27,List.forall_mem_cons.mpr ⟨end19_1_28,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_7 : Remainder graph19_1.1 s19_1_660 19 reps19_1g4 := by
    apply branch19_1_7
    unfold kids19_1_7
    exact List.forall_mem_cons.mpr ⟨end19_1_29,List.forall_mem_cons.mpr ⟨end19_1_30,List.forall_mem_cons.mpr ⟨end19_1_31,List.forall_mem_cons.mpr ⟨end19_1_32,(by simp)⟩⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_8 : Remainder graph19_1.1 s19_1_661 19 reps19_1g4 := by
    apply branch19_1_8
    unfold kids19_1_8
    exact List.forall_mem_cons.mpr ⟨end19_1_33,List.forall_mem_cons.mpr ⟨end19_1_34,List.forall_mem_cons.mpr ⟨end19_1_35,List.forall_mem_cons.mpr ⟨end19_1_36,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_9 : Remainder graph19_1.1 s19_1_662 19 reps19_1g4 := by
    apply branch19_1_9
    unfold kids19_1_9
    exact List.forall_mem_cons.mpr ⟨end19_1_37,List.forall_mem_cons.mpr ⟨end19_1_38,List.forall_mem_cons.mpr ⟨end19_1_39,List.forall_mem_cons.mpr ⟨end19_1_40,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_10 : Remainder graph19_1.1 s19_1_663 19 reps19_1g4 := by
    apply branch19_1_10
    unfold kids19_1_10
    exact List.forall_mem_cons.mpr ⟨end19_1_41,List.forall_mem_cons.mpr ⟨end19_1_42,(by simp)⟩⟩
  private theorem joined19_1_11 : Remainder graph19_1.1 s19_1_664 19 reps19_1g4 := by
    apply branch19_1_11
    unfold kids19_1_11
    exact List.forall_mem_cons.mpr ⟨end19_1_43,List.forall_mem_cons.mpr ⟨end19_1_44,(by simp)⟩⟩
  private theorem joined19_1_12 : Remainder graph19_1.1 s19_1_665 19 reps19_1g4 := by
    apply branch19_1_12
    unfold kids19_1_12
    exact List.forall_mem_cons.mpr ⟨end19_1_45,List.forall_mem_cons.mpr ⟨end19_1_46,(by simp)⟩⟩
  private theorem joined19_1_13 : Remainder graph19_1.1 s19_1_666 19 reps19_1g4 := by
    apply branch19_1_13
    unfold kids19_1_13
    exact List.forall_mem_cons.mpr ⟨end19_1_47,List.forall_mem_cons.mpr ⟨end19_1_48,(by simp)⟩⟩
  private theorem joined19_1_14 : Remainder graph19_1.1 s19_1_667 19 reps19_1g4 := by
    apply branch19_1_14
    unfold kids19_1_14
    exact List.forall_mem_cons.mpr ⟨end19_1_49,List.forall_mem_cons.mpr ⟨end19_1_50,(by simp)⟩⟩
  private theorem joined19_1_15 : Remainder graph19_1.1 s19_1_668 19 reps19_1g4 := by
    apply branch19_1_15
    unfold kids19_1_15
    exact List.forall_mem_cons.mpr ⟨end19_1_51,List.forall_mem_cons.mpr ⟨end19_1_52,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_16 : Remainder graph19_1.1 s19_1_669 19 reps19_1g4 := by
    apply branch19_1_16
    unfold kids19_1_16
    exact List.forall_mem_cons.mpr ⟨end19_1_53,List.forall_mem_cons.mpr ⟨end19_1_54,(by simp)⟩⟩
  private theorem joined19_1_17 : Remainder graph19_1.1 s19_1_670 19 reps19_1g4 := by
    apply branch19_1_17
    unfold kids19_1_17
    exact List.forall_mem_cons.mpr ⟨end19_1_55,List.forall_mem_cons.mpr ⟨end19_1_56,(by simp)⟩⟩
  private theorem joined19_1_18 : Remainder graph19_1.1 s19_1_671 19 reps19_1g4 := by
    apply branch19_1_18
    unfold kids19_1_18
    exact (by simp)
  private theorem joined19_1_19 : Remainder graph19_1.1 s19_1_672 19 reps19_1g4 := by
    apply branch19_1_19
    unfold kids19_1_19
    exact (by simp)
  private theorem joined19_1_20 : Remainder graph19_1.1 s19_1_673 19 reps19_1g4 := by
    apply branch19_1_20
    unfold kids19_1_20
    exact (by simp)
  theorem joined19_1_21 : Remainder graph19_1.1 s19_1_674 19 reps19_1g4 := by
    apply branch19_1_21
    unfold kids19_1_21
    exact List.forall_mem_cons.mpr ⟨end19_1_0,List.forall_mem_cons.mpr ⟨joined19_1_0,List.forall_mem_cons.mpr ⟨joined19_1_1,List.forall_mem_cons.mpr ⟨joined19_1_2,List.forall_mem_cons.mpr ⟨joined19_1_3,List.forall_mem_cons.mpr ⟨end19_1_9,List.forall_mem_cons.mpr ⟨end19_1_10,List.forall_mem_cons.mpr ⟨joined19_1_4,List.forall_mem_cons.mpr ⟨joined19_1_5,List.forall_mem_cons.mpr ⟨end19_1_17,List.forall_mem_cons.mpr ⟨end19_1_18,List.forall_mem_cons.mpr ⟨end19_1_19,List.forall_mem_cons.mpr ⟨end19_1_20,List.forall_mem_cons.mpr ⟨end19_1_21,List.forall_mem_cons.mpr ⟨end19_1_22,List.forall_mem_cons.mpr ⟨end19_1_23,List.forall_mem_cons.mpr ⟨end19_1_24,List.forall_mem_cons.mpr ⟨joined19_1_6,List.forall_mem_cons.mpr ⟨joined19_1_7,List.forall_mem_cons.mpr ⟨joined19_1_8,List.forall_mem_cons.mpr ⟨joined19_1_9,List.forall_mem_cons.mpr ⟨joined19_1_10,List.forall_mem_cons.mpr ⟨joined19_1_11,List.forall_mem_cons.mpr ⟨joined19_1_12,List.forall_mem_cons.mpr ⟨joined19_1_13,List.forall_mem_cons.mpr ⟨joined19_1_14,List.forall_mem_cons.mpr ⟨joined19_1_15,List.forall_mem_cons.mpr ⟨joined19_1_16,List.forall_mem_cons.mpr ⟨joined19_1_17,List.forall_mem_cons.mpr ⟨joined19_1_18,List.forall_mem_cons.mpr ⟨joined19_1_19,List.forall_mem_cons.mpr ⟨joined19_1_20,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined19_1_65 : Remainder graph19_1.1 s19_1_718 19 reps19_1g4 := by
    apply branch19_1_65
    unfold kids19_1_65
    exact List.forall_mem_cons.mpr ⟨end19_1_311,List.forall_mem_cons.mpr ⟨end19_1_312,List.forall_mem_cons.mpr ⟨end19_1_313,List.forall_mem_cons.mpr ⟨end19_1_314,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_66 : Remainder graph19_1.1 s19_1_719 19 reps19_1g4 := by
    apply branch19_1_66
    unfold kids19_1_66
    exact List.forall_mem_cons.mpr ⟨end19_1_315,List.forall_mem_cons.mpr ⟨end19_1_316,List.forall_mem_cons.mpr ⟨end19_1_317,List.forall_mem_cons.mpr ⟨end19_1_318,(by simp)⟩⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_67 : Remainder graph19_1.1 s19_1_720 19 reps19_1g4 := by
    apply branch19_1_67
    unfold kids19_1_67
    exact List.forall_mem_cons.mpr ⟨end19_1_319,List.forall_mem_cons.mpr ⟨end19_1_320,List.forall_mem_cons.mpr ⟨end19_1_321,List.forall_mem_cons.mpr ⟨end19_1_322,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_68 : Remainder graph19_1.1 s19_1_721 19 reps19_1g4 := by
    apply branch19_1_68
    unfold kids19_1_68
    exact List.forall_mem_cons.mpr ⟨end19_1_323,List.forall_mem_cons.mpr ⟨end19_1_324,List.forall_mem_cons.mpr ⟨end19_1_325,List.forall_mem_cons.mpr ⟨end19_1_326,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_69 : Remainder graph19_1.1 s19_1_722 19 reps19_1g4 := by
    apply branch19_1_69
    unfold kids19_1_69
    exact List.forall_mem_cons.mpr ⟨end19_1_327,List.forall_mem_cons.mpr ⟨end19_1_328,List.forall_mem_cons.mpr ⟨end19_1_329,(by simp)⟩⟩⟩
  private theorem joined19_1_70 : Remainder graph19_1.1 s19_1_723 19 reps19_1g4 := by
    apply branch19_1_70
    unfold kids19_1_70
    exact List.forall_mem_cons.mpr ⟨end19_1_330,List.forall_mem_cons.mpr ⟨end19_1_331,List.forall_mem_cons.mpr ⟨end19_1_332,List.forall_mem_cons.mpr ⟨end19_1_333,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_71 : Remainder graph19_1.1 s19_1_724 19 reps19_1g4 := by
    apply branch19_1_71
    unfold kids19_1_71
    exact List.forall_mem_cons.mpr ⟨end19_1_334,List.forall_mem_cons.mpr ⟨end19_1_335,List.forall_mem_cons.mpr ⟨end19_1_336,List.forall_mem_cons.mpr ⟨end19_1_337,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_72 : Remainder graph19_1.1 s19_1_725 19 reps19_1g4 := by
    apply branch19_1_72
    unfold kids19_1_72
    exact List.forall_mem_cons.mpr ⟨end19_1_338,List.forall_mem_cons.mpr ⟨end19_1_339,List.forall_mem_cons.mpr ⟨end19_1_340,(by simp)⟩⟩⟩
  private theorem joined19_1_73 : Remainder graph19_1.1 s19_1_726 19 reps19_1g4 := by
    apply branch19_1_73
    unfold kids19_1_73
    exact List.forall_mem_cons.mpr ⟨end19_1_341,List.forall_mem_cons.mpr ⟨end19_1_342,(by simp)⟩⟩
  private theorem joined19_1_74 : Remainder graph19_1.1 s19_1_727 19 reps19_1g4 := by
    apply branch19_1_74
    unfold kids19_1_74
    exact List.forall_mem_cons.mpr ⟨end19_1_343,(by simp)⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_75 : Remainder graph19_1.1 s19_1_728 19 reps19_1g4 := by
    apply branch19_1_75
    unfold kids19_1_75
    exact List.forall_mem_cons.mpr ⟨end19_1_344,List.forall_mem_cons.mpr ⟨end19_1_345,(by simp)⟩⟩
  private theorem joined19_1_76 : Remainder graph19_1.1 s19_1_729 19 reps19_1g4 := by
    apply branch19_1_76
    unfold kids19_1_76
    exact List.forall_mem_cons.mpr ⟨end19_1_346,List.forall_mem_cons.mpr ⟨end19_1_347,List.forall_mem_cons.mpr ⟨end19_1_348,List.forall_mem_cons.mpr ⟨end19_1_349,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_77 : Remainder graph19_1.1 s19_1_730 19 reps19_1g4 := by
    apply branch19_1_77
    unfold kids19_1_77
    exact List.forall_mem_cons.mpr ⟨end19_1_350,List.forall_mem_cons.mpr ⟨end19_1_351,List.forall_mem_cons.mpr ⟨end19_1_352,(by simp)⟩⟩⟩
  private theorem joined19_1_78 : Remainder graph19_1.1 s19_1_731 19 reps19_1g4 := by
    apply branch19_1_78
    unfold kids19_1_78
    exact List.forall_mem_cons.mpr ⟨end19_1_353,(by simp)⟩
  private theorem joined19_1_79 : Remainder graph19_1.1 s19_1_732 19 reps19_1g4 := by
    apply branch19_1_79
    unfold kids19_1_79
    exact List.forall_mem_cons.mpr ⟨end19_1_354,List.forall_mem_cons.mpr ⟨end19_1_355,List.forall_mem_cons.mpr ⟨end19_1_356,(by simp)⟩⟩⟩
  private theorem joined19_1_80 : Remainder graph19_1.1 s19_1_733 19 reps19_1g4 := by
    apply branch19_1_80
    unfold kids19_1_80
    exact List.forall_mem_cons.mpr ⟨end19_1_357,List.forall_mem_cons.mpr ⟨end19_1_358,List.forall_mem_cons.mpr ⟨end19_1_359,(by simp)⟩⟩⟩
  private theorem joined19_1_81 : Remainder graph19_1.1 s19_1_734 19 reps19_1g4 := by
    apply branch19_1_81
    unfold kids19_1_81
    exact List.forall_mem_cons.mpr ⟨end19_1_360,List.forall_mem_cons.mpr ⟨end19_1_361,(by simp)⟩⟩
  private theorem joined19_1_82 : Remainder graph19_1.1 s19_1_735 19 reps19_1g4 := by
    apply branch19_1_82
    unfold kids19_1_82
    exact List.forall_mem_cons.mpr ⟨end19_1_362,(by simp)⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_83 : Remainder graph19_1.1 s19_1_736 19 reps19_1g4 := by
    apply branch19_1_83
    unfold kids19_1_83
    exact List.forall_mem_cons.mpr ⟨end19_1_363,(by simp)⟩
  theorem joined19_1_84 : Remainder graph19_1.1 s19_1_737 19 reps19_1g4 := by
    apply branch19_1_84
    unfold kids19_1_84
    exact List.forall_mem_cons.mpr ⟨joined19_1_65,List.forall_mem_cons.mpr ⟨joined19_1_66,List.forall_mem_cons.mpr ⟨joined19_1_67,List.forall_mem_cons.mpr ⟨joined19_1_68,List.forall_mem_cons.mpr ⟨joined19_1_69,List.forall_mem_cons.mpr ⟨joined19_1_70,List.forall_mem_cons.mpr ⟨joined19_1_71,List.forall_mem_cons.mpr ⟨joined19_1_72,List.forall_mem_cons.mpr ⟨joined19_1_73,List.forall_mem_cons.mpr ⟨joined19_1_74,List.forall_mem_cons.mpr ⟨joined19_1_75,List.forall_mem_cons.mpr ⟨joined19_1_76,List.forall_mem_cons.mpr ⟨joined19_1_77,List.forall_mem_cons.mpr ⟨joined19_1_78,List.forall_mem_cons.mpr ⟨joined19_1_79,List.forall_mem_cons.mpr ⟨joined19_1_80,List.forall_mem_cons.mpr ⟨joined19_1_81,List.forall_mem_cons.mpr ⟨joined19_1_82,List.forall_mem_cons.mpr ⟨joined19_1_83,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined19_1_129 : Remainder graph19_1.1 s19_1_782 19 reps19_1g4 := by
    apply branch19_1_129
    unfold kids19_1_129
    exact List.forall_mem_cons.mpr ⟨end19_1_553,List.forall_mem_cons.mpr ⟨end19_1_554,List.forall_mem_cons.mpr ⟨end19_1_555,(by simp)⟩⟩⟩
  private theorem joined19_1_130 : Remainder graph19_1.1 s19_1_783 19 reps19_1g4 := by
    apply branch19_1_130
    unfold kids19_1_130
    exact List.forall_mem_cons.mpr ⟨end19_1_557,List.forall_mem_cons.mpr ⟨end19_1_558,(by simp)⟩⟩
  private theorem joined19_1_131 : Remainder graph19_1.1 s19_1_784 19 reps19_1g4 := by
    apply branch19_1_131
    unfold kids19_1_131
    exact List.forall_mem_cons.mpr ⟨end19_1_559,List.forall_mem_cons.mpr ⟨end19_1_560,(by simp)⟩⟩
  private theorem joined19_1_132 : Remainder graph19_1.1 s19_1_785 19 reps19_1g4 := by
    apply branch19_1_132
    unfold kids19_1_132
    exact List.forall_mem_cons.mpr ⟨end19_1_561,List.forall_mem_cons.mpr ⟨end19_1_562,List.forall_mem_cons.mpr ⟨end19_1_563,(by simp)⟩⟩⟩
  private theorem joined19_1_133 : Remainder graph19_1.1 s19_1_786 19 reps19_1g4 := by
    apply branch19_1_133
    unfold kids19_1_133
    exact List.forall_mem_cons.mpr ⟨end19_1_564,List.forall_mem_cons.mpr ⟨end19_1_565,List.forall_mem_cons.mpr ⟨end19_1_566,(by simp)⟩⟩⟩
  private theorem joined19_1_134 : Remainder graph19_1.1 s19_1_787 19 reps19_1g4 := by
    apply branch19_1_134
    unfold kids19_1_134
    exact List.forall_mem_cons.mpr ⟨end19_1_567,List.forall_mem_cons.mpr ⟨end19_1_568,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_135 : Remainder graph19_1.1 s19_1_788 19 reps19_1g4 := by
    apply branch19_1_135
    unfold kids19_1_135
    exact List.forall_mem_cons.mpr ⟨end19_1_578,(by simp)⟩
  private theorem joined19_1_136 : Remainder graph19_1.1 s19_1_789 19 reps19_1g4 := by
    apply branch19_1_136
    unfold kids19_1_136
    exact List.forall_mem_cons.mpr ⟨end19_1_579,(by simp)⟩
  private theorem joined19_1_137 : Remainder graph19_1.1 s19_1_790 19 reps19_1g4 := by
    apply branch19_1_137
    unfold kids19_1_137
    exact List.forall_mem_cons.mpr ⟨end19_1_581,List.forall_mem_cons.mpr ⟨end19_1_582,List.forall_mem_cons.mpr ⟨end19_1_583,(by simp)⟩⟩⟩
  private theorem joined19_1_138 : Remainder graph19_1.1 s19_1_791 19 reps19_1g4 := by
    apply branch19_1_138
    unfold kids19_1_138
    exact List.forall_mem_cons.mpr ⟨end19_1_585,List.forall_mem_cons.mpr ⟨end19_1_586,List.forall_mem_cons.mpr ⟨end19_1_587,(by simp)⟩⟩⟩
  private theorem joined19_1_139 : Remainder graph19_1.1 s19_1_792 19 reps19_1g4 := by
    apply branch19_1_139
    unfold kids19_1_139
    exact List.forall_mem_cons.mpr ⟨end19_1_588,List.forall_mem_cons.mpr ⟨end19_1_589,List.forall_mem_cons.mpr ⟨end19_1_590,(by simp)⟩⟩⟩
  private theorem joined19_1_140 : Remainder graph19_1.1 s19_1_793 19 reps19_1g4 := by
    apply branch19_1_140
    unfold kids19_1_140
    exact List.forall_mem_cons.mpr ⟨end19_1_591,List.forall_mem_cons.mpr ⟨end19_1_592,List.forall_mem_cons.mpr ⟨end19_1_593,List.forall_mem_cons.mpr ⟨end19_1_594,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_141 : Remainder graph19_1.1 s19_1_794 19 reps19_1g4 := by
    apply branch19_1_141
    unfold kids19_1_141
    exact List.forall_mem_cons.mpr ⟨end19_1_595,List.forall_mem_cons.mpr ⟨end19_1_596,List.forall_mem_cons.mpr ⟨end19_1_597,List.forall_mem_cons.mpr ⟨end19_1_598,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_142 : Remainder graph19_1.1 s19_1_795 19 reps19_1g4 := by
    apply branch19_1_142
    unfold kids19_1_142
    exact List.forall_mem_cons.mpr ⟨end19_1_599,List.forall_mem_cons.mpr ⟨end19_1_600,List.forall_mem_cons.mpr ⟨end19_1_601,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_143 : Remainder graph19_1.1 s19_1_796 19 reps19_1g4 := by
    apply branch19_1_143
    unfold kids19_1_143
    exact List.forall_mem_cons.mpr ⟨end19_1_610,List.forall_mem_cons.mpr ⟨end19_1_611,List.forall_mem_cons.mpr ⟨end19_1_612,(by simp)⟩⟩⟩
  private theorem joined19_1_144 : Remainder graph19_1.1 s19_1_797 19 reps19_1g4 := by
    apply branch19_1_144
    unfold kids19_1_144
    exact List.forall_mem_cons.mpr ⟨end19_1_613,List.forall_mem_cons.mpr ⟨end19_1_614,List.forall_mem_cons.mpr ⟨end19_1_615,List.forall_mem_cons.mpr ⟨end19_1_616,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_145 : Remainder graph19_1.1 s19_1_798 19 reps19_1g4 := by
    apply branch19_1_145
    unfold kids19_1_145
    exact List.forall_mem_cons.mpr ⟨end19_1_617,List.forall_mem_cons.mpr ⟨end19_1_618,(by simp)⟩⟩
  private theorem joined19_1_146 : Remainder graph19_1.1 s19_1_799 19 reps19_1g4 := by
    apply branch19_1_146
    unfold kids19_1_146
    exact List.forall_mem_cons.mpr ⟨end19_1_619,List.forall_mem_cons.mpr ⟨end19_1_620,(by simp)⟩⟩
  private theorem joined19_1_147 : Remainder graph19_1.1 s19_1_800 19 reps19_1g4 := by
    apply branch19_1_147
    unfold kids19_1_147
    exact List.forall_mem_cons.mpr ⟨end19_1_621,(by simp)⟩
  private theorem joined19_1_148 : Remainder graph19_1.1 s19_1_801 19 reps19_1g4 := by
    apply branch19_1_148
    unfold kids19_1_148
    exact List.forall_mem_cons.mpr ⟨end19_1_623,List.forall_mem_cons.mpr ⟨end19_1_624,List.forall_mem_cons.mpr ⟨end19_1_625,(by simp)⟩⟩⟩
  private theorem joined19_1_149 : Remainder graph19_1.1 s19_1_802 19 reps19_1g4 := by
    apply branch19_1_149
    unfold kids19_1_149
    exact List.forall_mem_cons.mpr ⟨end19_1_626,List.forall_mem_cons.mpr ⟨end19_1_627,List.forall_mem_cons.mpr ⟨end19_1_628,(by simp)⟩⟩⟩
  private theorem joined19_1_150 : Remainder graph19_1.1 s19_1_803 19 reps19_1g4 := by
    apply branch19_1_150
    unfold kids19_1_150
    exact List.forall_mem_cons.mpr ⟨end19_1_630,List.forall_mem_cons.mpr ⟨end19_1_631,List.forall_mem_cons.mpr ⟨end19_1_632,List.forall_mem_cons.mpr ⟨end19_1_633,(by simp)⟩⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_1_151 : Remainder graph19_1.1 s19_1_804 19 reps19_1g4 := by
    apply branch19_1_151
    unfold kids19_1_151
    exact List.forall_mem_cons.mpr ⟨end19_1_634,List.forall_mem_cons.mpr ⟨end19_1_635,List.forall_mem_cons.mpr ⟨end19_1_636,List.forall_mem_cons.mpr ⟨end19_1_637,(by simp)⟩⟩⟩⟩
  private theorem joined19_1_152 : Remainder graph19_1.1 s19_1_805 19 reps19_1g4 := by
    apply branch19_1_152
    unfold kids19_1_152
    exact List.forall_mem_cons.mpr ⟨end19_1_639,List.forall_mem_cons.mpr ⟨end19_1_640,(by simp)⟩⟩
  private theorem joined19_1_153 : Remainder graph19_1.1 s19_1_806 19 reps19_1g4 := by
    apply branch19_1_153
    unfold kids19_1_153
    exact List.forall_mem_cons.mpr ⟨end19_1_641,List.forall_mem_cons.mpr ⟨end19_1_642,(by simp)⟩⟩
  private theorem joined19_1_154 : Remainder graph19_1.1 s19_1_807 19 reps19_1g4 := by
    apply branch19_1_154
    unfold kids19_1_154
    exact List.forall_mem_cons.mpr ⟨end19_1_643,List.forall_mem_cons.mpr ⟨end19_1_644,List.forall_mem_cons.mpr ⟨end19_1_645,(by simp)⟩⟩⟩
  private theorem joined19_1_155 : Remainder graph19_1.1 s19_1_808 19 reps19_1g4 := by
    apply branch19_1_155
    unfold kids19_1_155
    exact List.forall_mem_cons.mpr ⟨end19_1_646,(by simp)⟩
  private theorem joined19_1_156 : Remainder graph19_1.1 s19_1_809 19 reps19_1g4 := by
    apply branch19_1_156
    unfold kids19_1_156
    exact List.forall_mem_cons.mpr ⟨end19_1_647,List.forall_mem_cons.mpr ⟨end19_1_648,List.forall_mem_cons.mpr ⟨end19_1_649,(by simp)⟩⟩⟩
  private theorem joined19_1_157 : Remainder graph19_1.1 s19_1_810 19 reps19_1g4 := by
    apply branch19_1_157
    unfold kids19_1_157
    exact List.forall_mem_cons.mpr ⟨end19_1_650,List.forall_mem_cons.mpr ⟨end19_1_651,List.forall_mem_cons.mpr ⟨end19_1_652,(by simp)⟩⟩⟩
  theorem joined19_1_158 : Remainder graph19_1.1 s19_1_811 19 reps19_1g4 := by
    apply branch19_1_158
    unfold kids19_1_158
    exact List.forall_mem_cons.mpr ⟨end19_1_552,List.forall_mem_cons.mpr ⟨joined19_1_129,List.forall_mem_cons.mpr ⟨end19_1_556,List.forall_mem_cons.mpr ⟨joined19_1_130,List.forall_mem_cons.mpr ⟨joined19_1_131,List.forall_mem_cons.mpr ⟨joined19_1_132,List.forall_mem_cons.mpr ⟨joined19_1_133,List.forall_mem_cons.mpr ⟨joined19_1_134,List.forall_mem_cons.mpr ⟨end19_1_569,List.forall_mem_cons.mpr ⟨end19_1_570,List.forall_mem_cons.mpr ⟨end19_1_571,List.forall_mem_cons.mpr ⟨end19_1_572,List.forall_mem_cons.mpr ⟨end19_1_573,List.forall_mem_cons.mpr ⟨end19_1_574,List.forall_mem_cons.mpr ⟨end19_1_575,List.forall_mem_cons.mpr ⟨end19_1_576,List.forall_mem_cons.mpr ⟨end19_1_577,List.forall_mem_cons.mpr ⟨joined19_1_135,List.forall_mem_cons.mpr ⟨joined19_1_136,List.forall_mem_cons.mpr ⟨end19_1_580,List.forall_mem_cons.mpr ⟨joined19_1_137,List.forall_mem_cons.mpr ⟨end19_1_584,List.forall_mem_cons.mpr ⟨joined19_1_138,List.forall_mem_cons.mpr ⟨joined19_1_139,List.forall_mem_cons.mpr ⟨joined19_1_140,List.forall_mem_cons.mpr ⟨joined19_1_141,List.forall_mem_cons.mpr ⟨joined19_1_142,List.forall_mem_cons.mpr ⟨end19_1_602,List.forall_mem_cons.mpr ⟨end19_1_603,List.forall_mem_cons.mpr ⟨end19_1_604,List.forall_mem_cons.mpr ⟨end19_1_605,List.forall_mem_cons.mpr ⟨end19_1_606,List.forall_mem_cons.mpr ⟨end19_1_607,List.forall_mem_cons.mpr ⟨end19_1_608,List.forall_mem_cons.mpr ⟨end19_1_609,List.forall_mem_cons.mpr ⟨joined19_1_143,List.forall_mem_cons.mpr ⟨joined19_1_144,List.forall_mem_cons.mpr ⟨joined19_1_145,List.forall_mem_cons.mpr ⟨joined19_1_146,List.forall_mem_cons.mpr ⟨joined19_1_147,List.forall_mem_cons.mpr ⟨end19_1_622,List.forall_mem_cons.mpr ⟨joined19_1_148,List.forall_mem_cons.mpr ⟨joined19_1_149,List.forall_mem_cons.mpr ⟨end19_1_629,List.forall_mem_cons.mpr ⟨joined19_1_150,List.forall_mem_cons.mpr ⟨joined19_1_151,List.forall_mem_cons.mpr ⟨end19_1_638,List.forall_mem_cons.mpr ⟨joined19_1_152,List.forall_mem_cons.mpr ⟨joined19_1_153,List.forall_mem_cons.mpr ⟨joined19_1_154,List.forall_mem_cons.mpr ⟨joined19_1_155,List.forall_mem_cons.mpr ⟨joined19_1_156,List.forall_mem_cons.mpr ⟨joined19_1_157,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases19_1g4 : List Nat := [0x78969a56847b45935734828b26723a17a14613b12508a05b036024019,0x69a67858947b37a35634828b25724617914513b12a08a05b049023016]
def set19_1_0g4 : List Pair := (Classify.Pack.Term.reps19_1g4.drop 0).zip [.s 0x820003000305020002000200020002000200000124000000000402000210df,.s 0x30001000400000200010a01060106010600000000000000060292010a0703,.s 0x101420103050300400602010600020006020a0056000401160008002a0142080a085f,.s 0x2000000020002000300020102003400040002010001000144000a00080140003407d9,.s 0x10000000200000002000201000004000400040004010000020002010000a8015d,.s 0x90011000300000504010200820004000604040044003200080100014001000cd8,.s 0x1100010001080001000000010001000000000c0800003200000000000000ba04040303,.s 0x5010100000500040020000201000200020000000020002c0100000200060210113c0247]
def set19_1_8g4 : List Pair := (Classify.Pack.Term.reps19_1g4.drop 8).zip [.s 0x100090001010001130000070400120000030a0400003a00000000000a003a01120a08,.s 0x405010100002001010102010000000900000a002400020108000a000a006a10320642,.s 0x30301000003000500160040030600a00002030800120034004001000002010200140a75,.s 0x10010200010004008500020a04001000040300080400120100000200020132013808de,.s 0x410008000000000023110206040122000a000604060128015010020300002200b4084b,.s 0x100000022000a0202000e068201000008010000080108010000080502026a001c04d9,.s 0x6000a00020000003100000600003800040000060000040800000003000100000a0083,.s 0x901090002000300400202000600000002020204240506010000480000004201920142]
def set19_1_16g4 : List Pair := (Classify.Pack.Term.reps19_1g4.drop 16).zip [.s 0x400103040a03420106020200460002030a0040010001460400004a000210920d9d,.a 0xa091791548806b2723b4b051361435f52400123412340 0x20020000 1 [0x80000138a,0x830001578],.s 0x1001100010400010000000100010000000000040000ba00000000000a002a04940303,.s 0x101000001010000020021000203020102008001260014001a011000220222000801b40bde,.s 0x10003000a00110002030201100002030600040012010000020002000001b00bde,.s 0x1001000110402010000020006011000040100040401b601000002002a012008aa08d6,.s 0xa000100010002000200020000040600260000000405200100000201000000003e01d5,.s 0x2005102100012011006120212000e000605100444010000040408000a017800980905]
def set19_1_24g4 : List Pair := (Classify.Pack.Term.reps19_1g4.drop 24).zip [.s 0x49002800000543020000020000000206100444010001000410000000020588018e,.s 0x10040000800310113014300020002010200000a3204400010010a081206520010013a015e,.s 0x200000084102010910007103100044080000200722020400200800062001000030003a18c1,.s 0x200000101010300000042010200080004000e010001080140010200080038002401b9,.s 0x43002101200309010b05020224001c000805100940003001300800030a001000801cd3,.s 0x100010002000200020000000200200004000000200002000201000002013a00dd,.s 0x2000000010012001205020042020400300022051002400120000001080102005005980920,.s 0x80023020200400206050000400002040002000100000600220040000201ae0399]
def set19_1_32g4 : List Pair := (Classify.Pack.Term.reps19_1g4.drop 32).zip [.s 0x2010001020202000020002a0140010a0004010001040002000400140040004607dc,.s 0x9000000210012004102020006041000020402000001000126002003000002018401c0,.a 0xa091691748806b2736b4f6240b0513514230123412340 0x20040000 2 [0x800001578],.s 0x2000000a1100410050040200100610080400220a0407000120000c06080102015205a2054c,.a 0xa0819904568b23560371725b445123f3b100125b125b0 0x80020000 11 [0x1820180000226a,0x20403c1000237a,0x60c068407c10003468],.s 0x49000800010442020001020100000204020006010001240002062a044205b80295,.s 0x20100020013000b02010502020001ac0008000406000172013201000100002a00be08df,.s 0x30041000204020100000201040118002204000020011401040102002a0040118e0449]
def set19_1_40g4 : List Pair := (Classify.Pack.Term.reps19_1g4.drop 40).zip [.a 0xa0619905488b036714b2b134561524f52300123412340 0x80020000 14 [0x30206c0000237a,0x20c038402c10003578,0x18402010002679],.s 0x1000100090003000a000101040602000200000004022401580012002000100408010a0997,.s 0x2008430020041000320400020200220000040000001000000006320962002209ba0054,.s 0x2000100100042040a0042041204520002001000000220000000040330040a00100534008b,.s 0x1000300030001004b00400202032600040102020200060032001c031200500002012802c7,.s 0x1000000020041020100010004000000420002040000000002005a001004520002009400d0,.a 0xa0619908478354671526f61305b024b14230123412340 0xc0020000 42 [0x20101281000228a,0x80081640000237a,0x110c08c1019c10003569],.s 0x300000340050a004002020224000401140420010600a2000400120060011208280845]
def set19_1_48g4 : List Pair := (Classify.Pack.Term.reps19_1g4.drop 48).zip [.s 0x1000100000005000500160009021202000300001002060008000a0100000800010c0c,.a 0xa0312901487b1231364534b58b0825f82600245624560 0x60060192 7 [0x144008302c1010202000005579,0x145018400c3000369a],.s 0x8000100000000050201020001010500030011020c0000000005030111009f0000,.s 0x50008000005000005000000010100000300020000009d00000403040100920000,.k,.s 0x9000100410009000300010101000000210009044a001d010305000000000c00980a00,.s 0x20002040206000200120082020c0000000000000102030000000014000001160101,.s 0x20003000200020002010000020000000201000002000200000100005f]
def set19_1_56g4 : List Pair := (Classify.Pack.Term.reps19_1g4.drop 56).zip [.k,.s 0x2020100060306020100020160021c010000080112000201200100000200260274065e,.s 0x800000244000500060000040000000211000008000202010200020001002015200273,.s 0x100000100000300020003000300010003000001000193000a0000010001030404,.s 0x8000d0015040705280200010001200206042200310000010a0411000000b0031a,.s 0x3008200000003000600040142012600040506000001080502010200000014039f,.a 0xa0816906148b23767235715b4b0513f52400123412340 0xc0060000 1 [0x58100b81000223a,0xa180bc20002468,0x18100d0180a020003589,0xc00000179a],.s 0x1010004030302060000030600060002000a00280100000000000004002202220380]
def set19_1_64g4 : List Pair := (Classify.Pack.Term.reps19_1g4.drop 64).zip [.s 0x20003000200020002010000020000000201000002000200000100005f,.s 0x4000400000021000801380000000001021002020e060801001000002204100010008c0088,.s 0x10802080400000800080344010800060304040801040008001a0100010205b8065e,.s 0x6000400040022000f00060204025a0310010202000300010801020014000c0f06098d,.s 0x8101001005000510270000030203020310110602240016000000000002020a00a60b8f,.s 0x30110000205020101000a0066000001060006052401b80108000a01020122052e0506,.s 0x800010101026101000003010000260102000800060510013a001800020430013201b60c9c]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_1_0g4 : good 19 openCases19_1g4 set19_1_0g4 = true := by decide +kernel
  private theorem pass19_1_8g4 : good 19 openCases19_1g4 set19_1_8g4 = true := by decide +kernel
  private theorem pass19_1_16g4 : good 19 openCases19_1g4 set19_1_16g4 = true := by decide +kernel
  private theorem pass19_1_24g4 : good 19 openCases19_1g4 set19_1_24g4 = true := by decide +kernel
  private theorem pass19_1_32g4 : good 19 openCases19_1g4 set19_1_32g4 = true := by decide +kernel
  private theorem pass19_1_40g4 : good 19 openCases19_1g4 set19_1_40g4 = true := by decide +kernel
  private theorem pass19_1_48g4 : good 19 openCases19_1g4 set19_1_48g4 = true := by decide +kernel
  private theorem pass19_1_56g4 : good 19 openCases19_1g4 set19_1_56g4 = true := by decide +kernel
  private theorem pass19_1_64g4 : good 19 openCases19_1g4 set19_1_64g4 = true := by decide +kernel
end
def table19_1g4 := set19_1_0g4 ++ set19_1_8g4 ++ set19_1_16g4 ++ set19_1_24g4 ++ set19_1_32g4 ++ set19_1_40g4 ++ set19_1_48g4 ++ set19_1_56g4 ++ set19_1_64g4
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened19_1g4 : Eliminate 19 Classify.Pack.Term.reps19_1g4 openCases19_1g4 := by
  exact Audit.Short.finish table19_1g4 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass19_1_0g4 pass19_1_8g4) pass19_1_16g4) pass19_1_24g4) pass19_1_32g4) pass19_1_40g4) pass19_1_48g4) pass19_1_56g4) pass19_1_64g4) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained19_1g4 : List Nat := [0x69a67858947b37a35634828b25724617914513b12a08a05b049023016]
theorem final19_1g4 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 19 Classify.Pack.Term.reps19_1g4 retained19_1g4 :=
  finish19 _ _ _ screened19_1g4 (by decide +kernel) K
end Audit.Short

namespace Classify.Site
open Lean.Grind Classify.Twelve Orchard.Stage Orchard.Orbit Classify.Pack.Term
set_option maxHeartbeats 5000000 in
theorem starGroup4 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]
    : let V := Fin 12
    ∀ p : V → K × K × K,
    (∀ i j, i ≠ j → ∀ r : K, p i ≠ (r*(p j).1,r*(p j).2.1,r*(p j).2.2)) →
    let D := fun (a b c : K × K × K) =>
      (a.2.1*b.2.2-a.2.2*b.2.1)*c.1+(a.2.2*b.1-a.1*b.2.2)*c.2.1+(a.1*b.2.1-a.2.1*b.1)*c.2.2
    let E := fun i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, D (p i) (p j) (p l) = 0 ↔ l=i ∨ l=j ∨ l=k
    ∀ T : List (V × V × V), T.length = 19 →
    (∀ i j k, (i,j,k) ∈ T ↔ i<j ∧ j<k ∧ E i j k) →
    let U := T.flatMap fun (i,j,k) => [(i,j),(i,k),(j,k)]
    U.Nodup →
    (∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 1 ∧
      (∀ i j : V, i < j → ((0x3200600c020200000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
        (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) ∧
      ∃ s ∈ ([0x5b13b28b47b,0x8b15b23b47b,0x8b17b25b34b] : List Nat), ∀ a : Nat, a < 4 →
        let d := fun c : Nat => u (Fin.ofNat 12 ((s >>> (12*a+c))%16))
        let x := d 8
        let y := d 4
        let z := d 0
        (x,y,z) ∈ T ∨ (y,x,z) ∈ T ∨ (x,z,y) ∈ T ∨ (z,x,y) ∈ T ∨ (y,z,x) ∈ T ∨ (z,y,x) ∈ T) →
    ∃ r ∈ ([0x69a67858947b37a35634828b25724617914513b12a08a05b049023016] : List Nat), ∃ f : V → V, Function.Injective f ∧
    ∀ a : Nat, a < 19 →
      let d := fun b : Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
      E (d 8) (d 4) (d 0) := by
  intro V₀ p np D E T size shape U disj code
  have hp := to_packing p shape disj
  obtain ⟨u,hu,b,hb,he,s,hs,inputs⟩ := code
  have eb : b = 0 := by omega
  subst b
  have e : omission T u 0x3200600c020200000 0 := he
  have hi := iso_of_code (g := graph19_1.1) hp hu e (by decide +kernel)
  have reads : Reads T u s := inputs
  have hit : Pack.Match T 19 reps19_1g4 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · exact joined19_1_158 T hp u hi (live_row reads (by decide +kernel))
    · exact joined19_1_84 T hp u hi (live_row reads (by decide +kernel))
    · exact joined19_1_21 T hp u hi (live_row reads (by decide +kernel))
  have yes : Survives p 19 [0x69a67858947b37a35634828b25724617914513b12a08a05b049023016] :=
    result np shape size hit (Audit.Short.final19_1g4 K) (by decide +kernel)
  exact yes
end Classify.Site

theorem NineteenStars.part4 : NineteenStars.H4 :=
  Classify.Site.starGroup4 ℝ

/- Combine the cover with all three eliminations. -/
theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H4_R1.H3 :=
  NineteenStars.combine NineteenStars.part1 NineteenStars.part2
    NineteenStars.part3 NineteenStars.part4
