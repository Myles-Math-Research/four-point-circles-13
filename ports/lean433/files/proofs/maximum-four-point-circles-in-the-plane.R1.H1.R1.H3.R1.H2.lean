import OMAReductions.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H3_R1
import Mathlib.Algebra.Order.Archimedean.Real.Basic
/- SPDX-License-Identifier: MIT -/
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
namespace Audit.Short
open Lean.Grind Audit.Bridge
def Aniso (K : Type) [Lean.Grind.Field K] : Prop :=
  ∀ a b : K, a*a+b*b=0 → a=0 ∧ b=0
variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]
theorem aniso : Aniso K := by
  intro x y h
  have h1 := Lean.Grind.OrderedRing.sq_nonneg (a:=x)
  have h2 := Lean.Grind.OrderedRing.sq_nonneg (a:=y)
  have hxx : x*x=0 := by grind
  have hyy : y*y=0 := by grind
  grind
end Audit.Short

namespace Audit.Forced
open Audit.Cert Audit.Bridge Lean.Grind Lean.Grind.CommRing
open Classify.Twelve (leave)
open Audit.Short (Aniso)
variable {K : Type} [Lean.Grind.Field K] {p : I → V K} {T : List Row}
def edge (a b : I) := if a < b then (a,b) else (b,a)
def Full (p : I → V K) (T : List Row) : Prop :=
  exactOn p T ∧ ∀ {a b c : I}, (a≠b ∧ a≠c ∧ b≠c) → ¬Orchard.Appears T a b c →
    det (p a) (p b) (p c) = 0 →
    ∃ d : I, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ edge a d ∈ leave T ∧
      edge b d ∈ leave T ∧ edge c d ∈ leave T ∧ det (p a) (p b) (p d) = 0

def bezU := (((X.mul X).mulConst (-50)).combine (X.mulConst 24)).combine (.num 33)
def bezV := (((X.mul X).mulConst (-25)).combine (X.mulConst (-38))).combine (.num (-47))
def safe (T : List Row) (q : Points) (u : Poly) : Bool :=
  zeroTest (sub u ((Poly.num 2).mul X)) ||
  zeroTest (u.combine ((X.mul X).combine (.num 1))) ||
  (decide ((3,8,11) ∈ T) &&
    zeroTest (sub ((bezU.mul u).combine (bezV.mul (detP (q 3) (q 8) (q 11)))) (.num 14)))

theorem safe_ne [Lean.Grind.IsCharP K 0] (an : Aniso K) {x y : K} (hx : x ≠ 0)
    {q : Points} {u : Poly} (he : exactOn (eval (ctx x y) ∘ q) T)
    (h : safe T q u = true) : u.denote (ctx x y) ≠ 0 := by
  intro hu
  simp only [safe,Bool.or_eq_true,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  rcases h with (h|h)|⟨ha,h⟩
  · have e := isZero_sound (ctx x y) _ h
    have nz : (Poly.num 2).denote (ctx x y) ≠ 0 := by
      rw [Poly.denote,Ne,Lean.Grind.IsCharP.intCast_eq_zero_iff 0]; decide
    rw [evalSub,Poly.denote_mul,evalX,hu] at e
    grind
  · have e := isZero_sound (ctx x y) _ h
    rw [Poly.denote_combine,Poly.denote_combine,Poly.denote_mul,evalX,one,hu] at e
    have h1 := an x 1 (by grind)
    grind
  · have e := isZero_sound (ctx x y) _ h
    have h₀ : det (eval (ctx x y) (q 3)) (eval (ctx x y) (q 8)) (eval (ctx x y) (q 11)) = 0 :=
      (he 3 8 11 (.inl ha) 11).mpr (.inr (.inr rfl))
    have nz : (Poly.num 14).denote (ctx x y) ≠ 0 := by
      rw [Poly.denote,Ne,Lean.Grind.IsCharP.intCast_eq_zero_iff 0]; decide
    rw [evalSub,Poly.denote_combine,Poly.denote_mul,Poly.denote_mul,evalDet,h₀,hu] at e
    grind

def skip (T : List Row) (a b c d : I) := decide
  (d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ edge a d ∈ leave T ∧ edge b d ∈ leave T ∧ edge c d ∈ leave T)
def block (T : List Row) (q : Points) (a b c d : I) :=
  !(skip T a b c d) || safe T q (detP (q a) (q b) (q d))

set_option synthInstance.maxSize 4096 in
local instance appDec (T : List Row) (a b c : I) :
    Decidable (Orchard.Appears T a b c) := by
  change Decidable ((a,b,c) ∈ T ∨ (b,a,c) ∈ T ∨ (a,c,b) ∈ T ∨
    (c,a,b) ∈ T ∨ (b,c,a) ∈ T ∨ (c,b,a) ∈ T)
  infer_instance

def valid (f : Cert) (T : List Row) (u v w : I) : Bool :=
  decide ([f.a,f.b,f.c,f.d,f.o].Nodup ∧ Orchard.Appears T f.a f.b f.o ∧
    Orchard.Appears T f.c f.d f.o) &&
  planOK T [f.a,f.b,f.c,f.d] f.ops &&
  (f.params.length == (f.ops.map Step.cost).sum) &&
  validTarget T f.targetRow && (f.coeff != 0) && f.weights.all (validWeight T) &&
  zeroTest (sub ((f.scale.mul (target f.points f.targetRow)).mul
    (detP (f.points u) (f.points v) (f.points w))) (weighted f.points f.weights)) &&
  decide (u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ¬Orchard.Appears T u v w) &&
  (List.finRange 12).all (block T f.points u v w)


theorem reject [Lean.Grind.IsCharP K 0] (an : Aniso K) {f : Cert} {u v w : I}
    (hv : valid f T u v w = true) (hf : Full p T) : False := by
  simp only [valid,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb,hp⟩,hl⟩,ht⟩,hc⟩,hw⟩,hz⟩,⟨h₁,h₂,h₃,h₄⟩⟩,hd⟩ := hv
  have H : Base T f.a f.b f.c f.d := ⟨f.o,hb⟩
  obtain ⟨us,hlen,hu,hZ⟩ := from_packing3 hf.1 H (planOK_valid _ _ _ hp)
  obtain ⟨x,y,hx,hy,hus⟩ := parameters f us (hlen.trans hl.symm) hu
  have hq (a b c : I) :
      det (eval (ctx x y) (f.points a)) (eval (ctx x y) (f.points b))
        (eval (ctx x y) (f.points c)) = 0 ↔ det (p a) (p b) (p c) = 0 := by
    generalize hg : eval (ctx x y) ∘ f.points = q
    have he (a : I) : eval (ctx x y) (f.points a) = q a := congrFun hg a
    rw [Cert.points,evalRun,evalStart,hus] at hg
    rw [he,he,he,← hg,hZ]
  have hex : exactOn (eval (ctx x y) ∘ f.points) T := by
    intro a b c hm i
    exact (hq a b i).trans (hf.1 a b c hm i)
  have n₁ := target_ne _ hex _ ht
  have z₁ := weighted_zero _ hex _ hw
  have n₂ := scale_ne x y hx hy f hc
  have eq := isZero_sound (ctx x y) _ hz
  rw [evalSub,Poly.denote_mul,Poly.denote_mul,evalDet,z₁] at eq
  have hcol : det (p u) (p v) (p w) = 0 := (hq u v w).mp (by grind)
  obtain ⟨d,d₁,d₂,d₃,d₄,d₅,d₆,d₇⟩ := hf.2 ⟨h₁,h₂,h₃⟩ h₄ hcol
  have check := List.all_eq_true.mp hd d (List.mem_finRange d)
  have poss : skip T u v w d = true := decide_eq_true ⟨d₁,d₂,d₃,d₄,d₅,d₆⟩
  rw [block,poss,Bool.not_true,Bool.false_or] at check
  apply safe_ne an hx hex check
  rw [evalDet]
  exact (hq u v d).mpr d₇

abbrev Case := Nat × Record
def checked (r : Case) : Bool :=
  let t := Classify.Keys.triple r.1
  valid (decode r.2) (Classify.Keys.row 18 r.2.1) t.1 t.2.1 t.2.2

theorem batch [Lean.Grind.IsCharP K 0] (an : Aniso K) {cases : List Case}
    (h : cases.all checked = true) (k : Nat) (hk : k ∈ cases.map (fun r => r.2.1))
    (p : I → V K) (hf : Full p (Classify.Keys.row 18 k)) : False := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
  have hv := List.all_eq_true.mp h r hr
  unfold checked at hv
  exact reject an hv hf

end Audit.Forced

/- SPDX-License-Identifier: MIT
Generated by search_forced.py. Each index follows classify18.txt. -/

namespace Audit.Forced
open Lean.Grind Audit.Bridge
open Audit.Short (Aniso)


def cases : List Case := [
  -- Level 18, row 291, extra triple (0, 5, 10)
  (0x5a,(0x8ab67957847a45639a36b28926a24b23515914813707b068034012,0xb0724a2639915287138580614f6450f52300123412340,0x80010000,2,[0x20e21070d6309914310c1a051342071142b0614c4058282c182488110204c182408018822430d610441002860141041636b,0x1450ca204610320608c30c810070814061142080947a])),
  -- Level 18, row 320, extra triple (0, 5, 10)
  (0x5a,(0x7ab68a67957845639a34b28926b24a23515914813708b047036012,0xb0826a2439915288145770413f4560f52300123612360,0x82010124,4,[0x1428bf104a863743162186418428a22450f620a418388a16440c8304514148813c310a1843085a8420841c6110208710a30c419618e30866841a4115208840484023901182034b,0x100c4606190319818a50c27043182144110a08728423420ca08c50484823a01100f679,0x40c3206110304818020853042141140768a,0x20611030481802084304194110067ab])),
  -- Level 18, row 9750, extra triple (0, 10, 11)
  (0xab,(0x79a67856949b38934528a25724623b16a15b148137058047036012,0xb1523a162893856805145723470413f46200123612360,0x20000000,1,[])),
  -- Level 18, row 9764, extra triple (9, 10, 11)
  (0x9ab,(0x67858946937934527a25624823b16a15714b13808a05b047036012,0xa08169374681324704154b153b0523f56200123612360,0x20000000,1,[]))]

def keys : List Nat := cases.map (fun r => r.2.1)

set_option maxHeartbeats 6000000 in
theorem accepted : cases.all checked = true := by decide +kernel

theorem rejected {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (an : Aniso K)
    (k : Nat) (hk : k ∈ keys) (p : I → V K)
    (hf : Full p (Classify.Keys.row 18 k)) : False :=
  batch an accepted k hk p hf

end Audit.Forced

-- SPDX-License-Identifier: MIT
-- Generated by exactPositive.py. Each key uses Classify.Keys.row.

namespace Audit.Positive
open Lean.Grind Lean.Grind.CommRing Audit.Bridge Audit.Cert

/-- The list represents 1 + ∑ wᵢ pᵢ² with wᵢ natural numbers. -/
abbrev Squares := List (Nat × Poly)

def positive : Squares → Poly
  | [] => .num 1
  | (w,p)::L => ((p.mul p).mulConst w).combine (positive L)

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

theorem strict (C : Context K) (L : Squares) : 0 < (positive L).denote C := by
  induction L with
  | nil =>
    rw [positive,one]
    exact Lean.Grind.OrderedRing.zero_lt_one
  | cons head L ih =>
    obtain ⟨w,p⟩ := head
    rw [positive,Poly.denote_combine,Poly.denote_mulConst,Poly.denote_mul,Lean.Grind.Ring.intCast_natCast]
    have hs : 0 ≤ p.denote C * p.denote C := by
      have h := Lean.Grind.OrderedRing.sq_nonneg (a:=p.denote C)
      grind
    have hw := Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.natCast_nonneg (a:=w)) hs
    grind

set_option synthInstance.maxSize 4096 in
local instance appDec (T : List Row) (a b c : I) :
    Decidable (Orchard.Appears T a b c) := by
  change Decidable ((a,b,c) ∈ T ∨ (b,a,c) ∈ T ∨ (a,c,b) ∈ T ∨
    (c,a,b) ∈ T ∨ (b,c,a) ∈ T ∨ (c,b,a) ∈ T)
  infer_instance

/-- Check an identity
    c X^a Y^b (1 + ∑ wᵢ pᵢ²) target = ∑ hⱼ detⱼ.
    A target is either one or an outside-point determinant. -/
def verify (f : Audit.Cert.Cert) (T : List Row) (L : Squares) : Bool :=
  decide ([f.a,f.b,f.c,f.d,f.o].Nodup ∧ Orchard.Appears T f.a f.b f.o ∧
    Orchard.Appears T f.c f.d f.o) &&
  planOK T [f.a,f.b,f.c,f.d] f.ops &&
  (f.params.length == (f.ops.map Step.cost).sum) &&
  validTarget T f.targetRow && (f.coeff != 0) && f.weights.all (validWeight T) &&
  zeroTest (sub ((f.scale.mul (positive L)).mul (target f.points f.targetRow))
       (weighted f.points f.weights))

theorem reject [Lean.Grind.IsCharP K 0] {T : List Row} (f : Audit.Cert.Cert) (L : Squares)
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
  have h₁ := target_ne _ hex _ ht
  have h₂ := weighted_zero _ hex _ hw
  have h₃ := scale_ne x y hx hy f hc
  have h₄ := strict (ctx x y) L
  have bad := isZero_sound (ctx x y) _ hz
  rw [evalSub,Poly.denote_mul,Poly.denote_mul,h₂] at bad
  exact zeroBad (by grind) h₁ bad

abbrev Entry := Record × Squares
def check (r : Entry) := verify (decode r.1) (Classify.Keys.row 18 r.1.1) r.2

def Reject (key : Nat) : Prop :=
  ∀ (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] (p : I → V K),
    exactOn p (Classify.Keys.row 18 key) → False

theorem batch {cases : List Entry} (h : cases.all check = true) :
    ∀ k ∈ cases.map (fun r => r.1.1), Reject k := by
  intro k hk K _ _ _ _ _ _ _ p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
  exact reject (decode r.1) r.2 (List.all_eq_true.mp h r hr) p hp


def entries : List Entry := [
  -- packing 18, line 441
  ((0x89a67857956b46a37a35834b2ab26924714813612507b045023019,0x9012681435125366a4b5ab237b0734f72400234523450,0x60040000,2,[0x2000001678]),
    [(2,(Poly.num (1))), (1,((Poly.num (1)).combine (X.mulConst (2))))])]

def keys := entries.map (fun r => r.1.1)


set_option maxHeartbeats 6000000 in
theorem verified : entries.all check = true := by decide +kernel

theorem banned : ∀ k ∈ keys, Reject k := batch verified
end Audit.Positive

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
  ∀ k ∈ allKeys, ∀ p : I → V K, Forced.Full p (Classify.Keys.row n k) → k ∈ retained
theorem finish18 (keys retained R : List Nat) (h : Eliminate 18 keys R)
    (cov : R.all (fun k => (retained ++ Positive.keys ++ Forced.keys).contains k) = true)
    (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 keys retained := by
  intro k hk p hp
  have hyp := hp.1
  have h₀ := h k hk K orderedSign p hyp
  have hh := List.contains_iff_mem.mp (List.all_eq_true.mp cov k h₀)
  rcases (List.mem_append.mp hh).symm with ht|hh
  · exact False.elim (Forced.rejected Audit.Short.aniso k ht p hp)
  rcases (List.mem_append.mp hh).symm with ht|hh
  · exact False.elim (Positive.banned k ht K p hyp)
  exact hh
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

theorem not_blocked {a b i j : I}
    (h : ∀ x y z, Appears T x y z ↔ E p x y z)
    (ab : a≠b) (ha : i≠a) (hb : i≠b) (hc : j≠a) (hd : j≠b) (hi : i≠j)
    (h1 : det (p a) (p b) (p i) = 0)
    (h2 : det (p a) (p b) (p j) = 0) : Forced.edge a b ∈ leave T := by
  have free : ∀ k, ¬ Appears T a b k := by
    intro k f
    have e := ((h a b k).mp f).2.2.2
    have := (e i).mp h1
    have := (e j).mp h2
    grind
  have em : Forced.edge a b ∈ pairs := by
    unfold Forced.edge
    split <;> rw [mem_pairs] <;> grind
  apply List.mem_filter.mpr
  refine ⟨em,?_⟩
  have none : Forced.edge a b ∉ used T := by
    intro hh
    obtain ⟨⟨x,y,z⟩,ht,hs⟩ := List.mem_flatMap.mp hh
    have ex : Appears T x y z := .inl ht
    have ex' := appe_swap ex
    have ey := appe_swap (appe_flip ex)
    simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at hs
    unfold Forced.edge at hs
    have f : ∀ k, ¬ Appears T b a k := fun k hk => free k (appe_flip hk)
    split at hs <;> simp only [Prod.mk.injEq] at hs <;> grind
  simpa using none

theorem full (np : Nonprop p)
    (h : ∀ a b c, Appears T a b c ↔ E p a b c) : Forced.Full p T := by
  refine ⟨fun a b c hh => ((h a b c).mp hh).2.2.2,?_⟩
  intro a b c dis hn hz
  obtain ⟨ab,ac,bc⟩ := dis
  have fourth : ∃ d, d≠a ∧ d≠b ∧ d≠c ∧ det (p a) (p b) (p d) = 0 := by
    apply Classical.byContradiction
    intro no
    apply hn
    apply (h a b c).mpr
    refine ⟨ab,ac,bc,?_⟩
    intro l
    constructor
    · intro hh
      apply Classical.byContradiction
      intro ht
      exact no ⟨l,by grind,by grind,by grind,hh⟩
    · rintro (rfl|rfl|rfl)
      · simp only [det,dot,cross]; grind
      · simp only [det,dot,cross]; grind
      · exact hz
  obtain ⟨d,da,db,dc,hd⟩ := fourth
  have flip12 {i j k : I} (z : det (p i) (p j) (p k) = 0) : det (p j) (p i) (p k) = 0 := by
    have := Audit.Screen.det_rev (p i) (p j) (p k)
    grind
  have flip23 {i j k : I} (z : det (p i) (p j) (p k) = 0) : det (p i) (p k) (p j) = 0 := by
    have := Audit.Screen.det_rev2 (p i) (p j) (p k)
    grind
  have adc := through np ab hd hz
  have bdc := through np ab.symm (flip12 hd) (flip12 hz)
  refine ⟨d,da,db,dc,?_,?_,?_,hd⟩
  · exact not_blocked h da.symm ab.symm db.symm ac.symm dc.symm bc (flip23 hd) adc
  · exact not_blocked h db.symm ab da.symm bc.symm dc.symm ac (flip23 (flip12 hd)) bdc
  · exact not_blocked h dc.symm ac da.symm bc db.symm ab
      (flip23 (flip12 (flip23 adc))) (flip23 (flip12 (flip23 bdc)))

def sig3 (f : I → I) (t : Row) (i : I) : Prop :=
  i=f t.1 ∨ i=f t.2.1 ∨ i=f t.2.2

theorem map_unique {α β : Type} {A : List α} {f : α → β}
    (hn : A.Nodup) (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x=y) :
    (A.map f).Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons a A ih =>
    obtain ⟨ha,hA⟩ := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨?_,ih hA ?_⟩
    · intro ht
      obtain ⟨y,hy,he⟩ := List.mem_map.mp ht
      exact ha ((hf y (List.mem_cons_of_mem _ hy) a List.mem_cons_self he) ▸ hy)
    · exact fun x hx y hy => hf _ (List.mem_cons_of_mem a hx) _ (List.mem_cons_of_mem a hy)

theorem sig_inj {f : I → I} (hf : Function.Injective f)
    {r s : Row} (hr : r.1<r.2.1 ∧ r.2.1<r.2.2) (hs : s.1<s.2.1 ∧ s.2.1<s.2.2)
    (h : sig3 f r = sig3 f s) : r=s := by
  have e (a : I) := Iff.of_eq (congrFun h (f a))
  simp only [sig3,hf.eq_iff] at e
  obtain ⟨a,b,c⟩ := r
  obtain ⟨x,y,z⟩ := s
  have h₁ := e a
  have h₂ := e b
  have h₃ := e c
  simp only at hr hs h₁ h₂ h₃
  grind

theorem spec {f : I → I} {a b c : I} (h : Appears T (f a) (f b) (f c)) :
    sig3 f (a,b,c) ∈ T.map (sig3 id) := by
  apply List.mem_map.mpr
  rcases h with h|h|h|h|h|h
  all_goals
    refine ⟨_,h,?_⟩
    funext i
    apply propext
    simp only [sig3,id_eq] <;> grind

theorem impact {f : I → I} (hf : Function.Injective f)
    {a b c : I} (ht : (a,b,c) ∈ T) (hh : a<b ∧ b<c)
    {x y z : I} (e : sig3 f (a,b,c) = sig3 f (x,y,z)) :
    Appears T x y z := by
  have u (i : I) := Iff.of_eq (congrFun e (f i))
  simp only [sig3,hf.eq_iff] at u
  have ha := u a
  have hb := u b
  have hc := u c
  unfold Appears
  grind

theorem pullback {f : I → I} {A : List Row}
    (np : Nonprop p) (he : ∀ a b c, Appears T a b c ↔ E p a b c)
    (hf : Function.Injective f) (hm : ∀ a b c, (a,b,c) ∈ A → Appears T (f a) (f b) (f c))
    (ha : Packing A) (hl : A.length = T.length) : Forced.Full (p ∘ f) A := by
  classical
  have sorted (t : Row) (ht : t ∈ A) : t.1<t.2.1 ∧ t.2.1<t.2.2 :=
    (mem_blocks _ _ _).mp (ha.1 ht)
  have hn : A.Nodup := by
    have hq := ha.2
    rw [used,List.nodup_iff_pairwise_ne,List.pairwise_flatMap] at hq
    apply List.Pairwise.imp _ hq.2
    intro x y e hxy
    subst y
    exact e (x.1,x.2.1) List.mem_cons_self (x.1,x.2.1) List.mem_cons_self rfl
  have hs : (A.map (sig3 f)).Nodup :=
    map_unique hn (fun t ht u hu => sig_inj hf (sorted t ht) (sorted u hu))
  have sub : A.map (sig3 f) ⊆ T.map (sig3 id) := by
    intro s h
    obtain ⟨⟨a,b,c⟩,ha,rfl⟩ := List.mem_map.mp h
    exact spec (hm _ _ _ ha)
  have perm := same_length_subset hs sub (by simpa using hl)
  refine full (p:=p ∘ f) (fun i j ne => np _ _ (fun e => ne (hf e))) ?_
  intro a b c
  constructor
  · intro h
    have u : Appears T (f a) (f b) (f c) := by
      rcases h with h|h|h|h|h|h <;> have v := hm _ _ _ h <;> unfold Appears at v ⊢ <;> grind
    obtain ⟨l,r,m,d⟩ := (he _ _ _).mp u
    refine ⟨fun e => l (congrArg f e),fun e => r (congrArg f e),fun e => m (congrArg f e),?_⟩
    intro i
    simpa only [Function.comp_apply,hf.eq_iff] using d (f i)
  · rintro ⟨l,r,m,d⟩
    have h : Appears T (f a) (f b) (f c) := by
      apply (he _ _ _).mpr
      refine ⟨fun e => l (hf e),fun e => r (hf e),fun e => m (hf e),?_⟩
      intro i
      obtain ⟨j,rfl⟩ := onto hf i
      simpa only [Function.comp_apply,hf.eq_iff] using d j
    obtain ⟨⟨x,y,z⟩,hx,e⟩ := List.mem_map.mp (perm.symm.subset (spec h))
    exact impact hf hx (sorted _ hx) e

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
    (hv : ∀ k ∈ keys, Packing (Keys.row m k))
    (screen : Audit.Screen.conclusion K m keys kept)
    (sub : kept ⊆ total) : Survives p m total := by
  obtain ⟨k,hk,f,hf,hs⟩ := hm
  have ha := appears np shape
  have full := pullback np ha hf hs (hv k hk) ((Keys.Kernel.row_length m k).trans sz.symm)
  refine ⟨k,sub (screen k hk _ full),f,hf,?_⟩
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
def graph18_0 : Certificate := ([(0,5),(0,9),(0,10),(1,6),(1,10),(1,11),(2,7),(2,10),(2,11),(3,8),(4,9),(9,11)],[0,5,9,4,10,11,1,2,6,7,3,8],1312684,8)
end Orchard.Orbit
namespace Orchard.Stage
def s18_0_0 : List Triple := Classify.Keys.row 4 0x1802603b047
def s18_0_1 : List Triple := Classify.Keys.row 4 0x1802603704b
def s18_0_2 : List Triple := Classify.Keys.row 4 0x1802603407b
def s18_0_3 : List Triple := Classify.Keys.row 4 0x1802403b067
def s18_0_4 : List Triple := Classify.Keys.row 4 0x1802403706b
def s18_0_5 : List Triple := Classify.Keys.row 4 0x1802403607b
def s18_0_6 : List Triple := Classify.Keys.row 7 0x1802304b0673ab57b68b
def s18_0_7 : List Triple := Classify.Keys.row 7 0x1802304b0673ab56b78b
def s18_0_8 : List Triple := Classify.Keys.row 7 0x1802304b06737b5ab68b
def s18_0_9 : List Triple := Classify.Keys.row 7 0x1802304b06737b58b6ab
def s18_0_10 : List Triple := Classify.Keys.row 7 0x1802304b06736b5ab78b
def s18_0_11 : List Triple := Classify.Keys.row 7 0x1802304b06736b58b7ab
def s18_0_12 : List Triple := Classify.Keys.row 4 0x1802304706b
def s18_0_13 : List Triple := Classify.Keys.row 7 0x1702603b0484ab58b67b
def s18_0_14 : List Triple := Classify.Keys.row 7 0x1702603b0484ab57b68b
def s18_0_15 : List Triple := Classify.Keys.row 7 0x1702603b04847b5ab68b
def s18_0_16 : List Triple := Classify.Keys.row 7 0x1702603b04847b58b6ab
def s18_0_17 : List Triple := Classify.Keys.row 7 0x1702603b04847b56b8ab
def s18_0_18 : List Triple := Classify.Keys.row 7 0x1702603b04845b6ab78b
def s18_0_19 : List Triple := Classify.Keys.row 7 0x1702603b04845b67b8ab
def s18_0_20 : List Triple := Classify.Keys.row 4 0x1702403b068
def s18_0_21 : List Triple := Classify.Keys.row 7 0x1203b0480674ab57b68b
def s18_0_22 : List Triple := Classify.Keys.row 7 0x1203b04806747b5ab68b
def s18_0_23 : List Triple := Classify.Keys.row 7 0x1203b04806747b58b6ab
def s18_0_24 : List Triple := Classify.Keys.row 7 0x1203b04806747b56b8ab
def s18_0_25 : List Triple := Classify.Keys.row 7 0x1203b04806745b6ab78b
def s18_0_26 : List Triple := Classify.Keys.row 4 0x1203b047068
def s18_0_27 : List Triple := Classify.Keys.row 7 0x1203704b0683ab58b67b
def s18_0_28 : List Triple := Classify.Keys.row 7 0x1203704b0683ab56b78b
def s18_0_29 : List Triple := Classify.Keys.row 7 0x1203704b06836b5ab78b
def s18_0_30 : List Triple := Classify.Keys.row 7 0x1203704b06836b58b7ab
def s18_0_31 : List Triple := Classify.Keys.row 4 0x1203704806b
def s18_0_32 : List Triple := Classify.Keys.row 4 0x1802304b067
def s18_0_33 : List Triple := Classify.Keys.row 4 0x1702603b048
def s18_0_34 : List Triple := Classify.Keys.row 4 0x1203b048067
def s18_0_35 : List Triple := Classify.Keys.row 4 0x1203704b068
def s18_0_36 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_0_0 : List (List Triple) := [s18_0_6,s18_0_7,s18_0_8,s18_0_9,s18_0_10,s18_0_11]
private def maps18_0_0 : List Nat := [946051676321094254738709309554691,946051676321094254738709309554693,946051676321094254738709309554689,946151871999683390547705184124933,946051676321094254738709309554692,946051676321094254738709309554688,946151871999683390547705184124931,946051676321094254738709309554690,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_0_1 : List (List Triple) := [s18_0_13,s18_0_14,s18_0_15,s18_0_16,s18_0_17,s18_0_18,s18_0_19]
private def maps18_0_1 : List Nat := [946150711429789755855151720562694,946150711429789755855151720562693,946151871999683390547705184124933,946150711429789755855151720562692,946150711429789755855151720562691,946150711429789755855151720562690,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946150711429789755855151720562689,946151871999683390547705184124929,946150711429789755855151720562688]
def kids18_0_2 : List (List Triple) := [s18_0_21,s18_0_22,s18_0_23,s18_0_24,s18_0_25]
private def maps18_0_2 : List Nat := [946150711429789755855151720562692,946151871999683390547705184124932,946150711429789755855151720562691,946150711429789755855151720562690,946150711429789755855151720562689,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946150711429789755855151720562688,946151871999683390547705184124928]
def kids18_0_3 : List (List Triple) := [s18_0_27,s18_0_28,s18_0_29,s18_0_30]
private def maps18_0_3 : List Nat := [946051676321094254738709309554688,946051676321094254738709309554691,946051676321094254738709309554689,946151871999683390547705184124931,946051676321094254738709309554690,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_0_4 : List (List Triple) := [s18_0_0,s18_0_1,s18_0_2,s18_0_3,s18_0_4,s18_0_5,s18_0_32,s18_0_12,s18_0_33,s18_0_20,s18_0_34,s18_0_26,s18_0_35,s18_0_31]
private def maps18_0_4 : List Nat := [946052836890987889431262773116938,946051676321094254738709309554701,946052836890987889431262773116941,946052836890987889431262773116939,946150711429789755855151720562701,946150711429789755855151720562700,946051676321094254738709309554699,946151871999683390547705184124941,946051676321094254738709309554700,946150711429789755855151720562699,946151871999683390547705184124939,946150711429789755855151720562698,946052836890987889431262773116931,946052836890987889431262773116933,946052836890987889431262773116932,946052836890987889431262773116928,946052836890987889431262773116930,946052836890987889431262773116929,946150711429789755855151720562695,946052836890987889431262773116935,946150711429789755855151720562694,946051676321094254738709309554691,946051676321094254738709309554692,946051676321094254738709309554693,946051676321094254738709309554697,946150711429789755855151720562697,946150711429789755855151720562692,946150711429789755855151720562693,946150711429789755855151720562691,946051676321094254738709309554688,946051676321094254738709309554690,946051676321094254738709309554689,946052836890987889431262773116937,946151871999683390547705184124937,946052836890987889431262773116936,946150711429789755855151720562696,946150711429789755855151720562690,946150711429789755855151720562689,946150711429789755855151720562688,946051676321094254738709309554695,946151871999683390547705184124935,946051676321094254738709309554694,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_0_0 : allSteps graph18_0.1 kids18_0_0 (starPaths graph18_0.1 s18_0_32 0xa9876543210b 8) maps18_0_0 = true := by decide +kernel
  theorem branch18_0_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_0_0, Remainder graph18_0.1 B m keys) :
      Remainder graph18_0.1 s18_0_32 m keys :=
    reduce 0xa9876543210b 8 maps18_0_0 pass18_0_0 h
  private theorem pass18_0_1 : allSteps graph18_0.1 kids18_0_1 (starPaths graph18_0.1 s18_0_33 0xa9876543210b 8) maps18_0_1 = true := by decide +kernel
  theorem branch18_0_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_0_1, Remainder graph18_0.1 B m keys) :
      Remainder graph18_0.1 s18_0_33 m keys :=
    reduce 0xa9876543210b 8 maps18_0_1 pass18_0_1 h
  private theorem pass18_0_2 : allSteps graph18_0.1 kids18_0_2 (starPaths graph18_0.1 s18_0_34 0xa9876543210b 8) maps18_0_2 = true := by decide +kernel
  theorem branch18_0_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_0_2, Remainder graph18_0.1 B m keys) :
      Remainder graph18_0.1 s18_0_34 m keys :=
    reduce 0xa9876543210b 8 maps18_0_2 pass18_0_2 h
  private theorem pass18_0_3 : allSteps graph18_0.1 kids18_0_3 (starPaths graph18_0.1 s18_0_35 0xa9876543210b 8) maps18_0_3 = true := by decide +kernel
  theorem branch18_0_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_0_3, Remainder graph18_0.1 B m keys) :
      Remainder graph18_0.1 s18_0_35 m keys :=
    reduce 0xa9876543210b 8 maps18_0_3 pass18_0_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_0_4LL : allSteps graph18_0.1 kids18_0_4 (List.take 12 (List.take 24 (starPaths graph18_0.1 s18_0_36 0xba9876543210 8))) (List.take 12 (List.take 24 maps18_0_4)) = true := by decide +kernel
  private theorem pass18_0_4LR : allSteps graph18_0.1 kids18_0_4 (List.drop 12 (List.take 24 (starPaths graph18_0.1 s18_0_36 0xba9876543210 8))) (List.drop 12 (List.take 24 maps18_0_4)) = true := by decide +kernel
  private theorem pass18_0_4L : allSteps graph18_0.1 kids18_0_4 (List.take 24 (starPaths graph18_0.1 s18_0_36 0xba9876543210 8)) (List.take 24 maps18_0_4) = true := divide 12 pass18_0_4LL pass18_0_4LR
  private theorem pass18_0_4RL : allSteps graph18_0.1 kids18_0_4 (List.take 12 (List.drop 24 (starPaths graph18_0.1 s18_0_36 0xba9876543210 8))) (List.take 12 (List.drop 24 maps18_0_4)) = true := by decide +kernel
  private theorem pass18_0_4RR : allSteps graph18_0.1 kids18_0_4 (List.drop 12 (List.drop 24 (starPaths graph18_0.1 s18_0_36 0xba9876543210 8))) (List.drop 12 (List.drop 24 maps18_0_4)) = true := by decide +kernel
  private theorem pass18_0_4R : allSteps graph18_0.1 kids18_0_4 (List.drop 24 (starPaths graph18_0.1 s18_0_36 0xba9876543210 8)) (List.drop 24 maps18_0_4) = true := divide 12 pass18_0_4RL pass18_0_4RR
  private theorem pass18_0_4 : allSteps graph18_0.1 kids18_0_4 (starPaths graph18_0.1 s18_0_36 0xba9876543210 8) maps18_0_4 = true := divide 24 pass18_0_4L pass18_0_4R
  theorem branch18_0_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_0_4, Remainder graph18_0.1 B m keys) :
      Remainder graph18_0.1 s18_0_36 m keys :=
    reduce 0xba9876543210 8 maps18_0_4 pass18_0_4 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_0 : List Nat := [0x78a69a57b56846b45a3ab37925924823618914713508b067034012,0x79a5ab57856948a46b37b36a26824523918914713508b067034012,0x68a5ab57856947a46b39a37b28924523617914813508b067034012,0x89a5ab57856947a46b37b36a26824523917914813508b067034012,0x89a5ab57856947b46a37a36b26824523917914813508b067034012,0x78a68959a56b4ab45737b36a25824623917914813508b067034012,0x79a68a57b5694ab47836b35a25824623918914513708b067034012,0x78969a58a57b47a46b3ab35626824523915914813708b067034012,0x78a69a58b56746b45a3ab37925924823618914713507b068034012,0x78a69a57956b48b45a3ab36725824623918914713507b068034012,0x78a69a58b57946b45a3ab36725624823918914713507b068034012,0x8ab67959a57846a45b37a36b25624823918914713507b068034012,0x78a58b57956a4ab46739a36b26924823518914513707b068034012,0x78a69a58b5794ab46736b35a25624823918914513707b068034012,0x8ab67957856a47a46b39a35b25924823618914513707b068034012,0x8ab67959a57847a46b36a35b25624823918914513707b068034012,0x8ab67957856a47a46b39a35b28924523615914813707b068034012,0x78a67958b56a4ab45739a36b28924623515914813707b068034012,0x8ab67957856a47a45b39a36b28924623515914813707b068034012,0x8ab78969a56747a45b36b35a25824623915914813707b068034012,0x69a58a57956b48b47a3ab36728924623517814513907b068034012,0x78a69a57956b48b45a3ab36728924623515814713907b068034012,0x89a58b57956a47a46b3ab36726924823517814513907b068034012,0x89a58b57956a4ab46737a36b26924823517814513907b068034012,0x8ab78959a56746a45b37a36b26924823515814713907b068034012,0x78a67959a56b48b46a3ab35728924523615814713907b068034012,0x89a67958b56a47a46b3ab35725924823617814513907b068034012,0x8ab78969a56746b45a37a35b25924823615814713907b068034012,0x6ab67857a56948a45b39a37b28924623517915813408b047036012,0x69a67b57a56848a45b3ab37928924623517815913408b047036012,0x68a67957a56b4ab45839a37b28924623517815913408b047036012,0x6ab67957a56848a45b39a37b28924623517815913408b047036012,0x78a67b59a56846a45b3ab37926924823518915713408b047036012,0x89a67a57b56846b45a3ab37926924823517815913408b047036012,0x89a67b57a56846a45b3ab37926924823517815913408b047036012,0x79a6ab67856948a45b37b35a25824623918915713408b047036012,0x78a68967b59a46a45b3ab35725624823917915813408b047036012,0x79a68967b56a48a45b3ab35725824623917815913408b047036012,0x79a6ab68956748a45b37b35a25824623917815913408b047036012,0x79a68967b58a46a45b3ab35725624823917815913408b047036012,0x79a67857b56a48a46b3ab35926925823418914513708b047036012,0x78a67b57956a4ab46839a35b26925823418914513708b047036012,0x7ab67857956a48a46b39a35b26925823418914513708b047036012,0x7ab67957856a48a46b39a35b26825923418914513708b047036012,0x78a67b5ab57956846a39a34b26924823518914513708b047036012,0x7ab67858a57956b46a39a34b26924823518914513708b047036012,0x79a6ab67857b56948a35a34b25824623918914513708b047036012,0x7ab69a67857956b48a35a34b25824623918914513708b047036012,0x7ab68a67959a57846b35b34a25624823918914513708b047036012,0x7ab69a67858a57946b35b34a25624823918914513708b047036012,0x69a67b58a5794ab46837a35b28925623417814513908b047036012,0x89a67a57956b4ab46837b35a26925823417814513908b047036012,0x89a67b57956a4ab46837a35b26925823417814513908b047036012,0x69a67b5ab57956848a37a34b28924623517814513908b047036012,0x6ab67959a57b56848a37a34b28924623517814513908b047036012,0x79a68a5ab58956746b37b34a26924823517814513908b047036012,0x89a67a5ab57956846b37b34a26924823517814513908b047036012,0x89a67b5ab57956846a37a34b26924823517814513908b047036012,0x78a69a5ab58956746b37b34a26824523917914813508b047036012,0x89a67a5ab57856946b37b34a26824523917914813508b047036012,0x89a67b5ab57856946a37a34b26824523917914813508b047036012,0x78a6ab68959a56745b37b34a25824623917914813508b047036012,0x89a6ab67857a56945b37b34a25824623917914813508b047036012,0x89a6ab67857b56945a37a34b25824623917914813508b047036012,0x7ab78969a58a56746b35b34a26824523915914813708b047036012,0x89a7ab67957856a46b35b34a26824523915914813708b047036012,0x89a7ab67957856b46a35a34b26824523915914813708b047036012,0x7ab68a67957846b45a39a35b28925623415914813708b047036012,0x78968a67b57a4ab45639a35b26925823415914813708b047036012,0x7ab78968a56746b45a39a35b26925823415914813708b047036012,0x78a6ab67957b56845a39a34b28924623515914813708b047036012,0x7ab68a67957856b45a39a34b28924623515914813708b047036012,0x78968a67b59a4ab45637a35b26925823415714813908b047036012,0x78969a67b58a4ab45637a35b26825923415714813908b047036012,0x78a6ab67959a56845b37b34a28924623515714813908b047036012,0x79a6ab67858a56945b37b34a28924623515714813908b047036012,0x89a67b58b57a56946a3ab34726824523917914813507804b036012,0x89a6ab58b57a56946737b34a26824523917914813507804b036012,0x8ab69a58957a56b46737b34a26824523917914813507804b036012,0x7ab68b67958a46a45739a35b28925623415914813707804b036012,0x68b67a5ab56948a45739a37b28924623517915813407804b036012,0x8ab69a67b57946845a37a35b28925623415814713907804b036012,0x68a67b59a58b47a4563ab37926924823518915713407804b036012,0x79a6ab58b56948a46737b35a26824523918915713407804b036012,0x68b67a59a57b48a4563ab37926925823418914713507804b036012,0x68b67a5ab57948a45639a37b26925823418914713507804b036012,0x8ab67a57956b46845a39a37b26925823418914713507804b036012,0x69a67b58b57a48a4563ab37926825923418914713507804b036012,0x6ab67958b57a48a45639a37b26825923418914713507804b036012,0x8ab67957a56b46a45839a37b26825923418914713507804b036012,0x78a69a57956b4ab45837b35a34626823918914712508b067024013,0x78a69a5ab57946b45837b35634a26823918914712508b067024013,0x79a5ab57856948a46b37b36a34526823918914712508b067024013,0x79a6ab57856948a45b37b35a34626823918914712508b067024013,0x78a69a57b56846b45a3ab35934728923617914812508b067024013,0x78a69a5ab56846b45737b35934a28923617914812508b067024013,0x68a5ab57856947a46b39a37b34528923617914812508b067024013,0x7ab68a57856946b45a39a35b34728923617914812508b067024013,0x89a5ab57856947a46b37b36a34526823917914812508b067024013,0x89a5ab57856947b46a37a36b34526823917914812508b067024013,0x89a6ab57856947a45b37b35a34626823917914812508b067024013,0x89a7ab57856946a45b36b35a34726823917914812508b067024013,0x89a6ab57856947b45a37a35b34626823917914812508b067024013,0x89a7ab57856946b45a36a35b34726823917914812508b067024013,0x78a69a58956b47b45a3ab35734626823917914812508b067024013,0x78a69a58956b4ab45737b35a34626823917914812508b067024013,0x78a69a58957b46b45a3ab35634726823917914812508b067024013,0x78a69a5ab58946b45737b35634a26823917914812508b067024013,0x78a69a58957b4ab45636b35a34726823917914812508b067024013,0x78a69a5ab58947b45636b35734a26823917914812508b067024013,0x68a58957a56b4ab47839a37b34626923517914512808b067024013,0x78a58957b56a4ab46839a36b34726923517914512808b067024013,0x7ab68957856a48a46b39a35b34725923617914512808b067024013,0x7ab68958a56b47846a39a35734b25923617914512808b067024013,0x78a69a58957b4ab46836b35a34725623917914512808b067024013,0x78a69a5ab58947b46836b35734a25623917914512808b067024013,0x6ab68959a57848a47b37a35b34625623917914512808b067024013,0x7ab68959a57848a46b36a35b34725623917914512808b067024013,0x89a7ab57856a46845b37936b34a26923515914712808b067024013,0x89a7ab57856b46845a37936a34b26923515914712808b067024013,0x78968a57a56b4ab45839a37b34626923515914712808b067024013,0x7896ab57a56848a45b39a37b34626923515914712808b067024013,0x79a6895ab57848a46b37b36a34525623915914712808b067024013,0x79a6ab68957848a45b37b35a34625623915914712808b067024013,0x78969a58a57b4ab46837a36b34525623915914712808b067024013,0x7ab78969a58a46845b36b35734a25623915914712808b067024013,0x78a69a58b56746b45a3ab35934728923617914812507b068024013,0x8ab69a57856b46745a37a35934b28923617914812507b068024013,0x8ab67a57856946b45a39a35b34728923617914812507b068024013,0x78a6ab58b56946745a39a35734b28923617914812507b068024013,0x78a5ab58956748b46a39a36b34726923517914512807b068024013,0x8ab58957a56b47846a39a36734b26923517914512807b068024013,0x78a69a5ab58948b46736b35734a25623917914512807b068024013,0x8ab69a58957a47846b36735b34a25623917914512807b068024013,0x89a67a57856b48b45a3ab37934626923515914712807b068024013,0x89a67a5ab57848b45637936b34a26923515914712807b068024013,0x7896ab58b57a48a45639a36734b26923515914712807b068024013,0x8ab78957a56b46a45839a36734b26923515914712807b068024013,0x78969a58b57a48a46b3ab36734525623915914712807b068024013,0x8ab78969a57a46b45836735b34a25623915914712807b068024013,0x7ab69a58a57948b45636735b34a26823918914712507806b024013,0x7ab67959a58b48a45636a35734b26823918914712507806b024013,0x7ab69a58b57948a45636735a34b26823918914712507806b024013,0x79a58a57b56948b46a3ab36734526823918914712507806b024013,0x8ab67959a57b46a45837a35634b26823918914712507806b024013,0x8ab79a57b56946a45836735a34b26823918914712507806b024013,0x8ab69a57a56846745b37b35934a28923617914812507806b024013,0x8ab69a57b56846745a37a35934b28923617914812507806b024013,0x68a58b57a5694ab46739a37b34528923617914812507806b024013,0x7ab68a58b56946745a39a35734b28923617914812507806b024013,0x89a58b57a56947b46a3ab36734526823917914812507806b024013,0x89a58b57a5694ab46737b36a34526823917914812507806b024013,0x89a67a58b56947b45a3ab35734626823917914812507806b024013,0x89a7ab58b56946745a36a35734b26823917914812507806b024013,0x89a67a58b5694ab45737b35a34626823917914812507806b024013,0x89a7ab58b56946a45736735a34b26823917914812507806b024013,0x8ab69a58956747a45b37b35a34626823917914812507806b024013,0x8ab69a58956747b45a37a35b34626823917914812507806b024013,0x8ab69a58957a46745b37b35634a26823917914812507806b024013,0x8ab69a58957b46745a37a35634b26823917914812507806b024013,0x8ab69a58957a47b45636735b34a26823917914812507806b024013,0x8ab69a58957b47a45636735a34b26823917914812507806b024013,0x68a5ab58956748b47a39a37b34626923517914512807806b024013,0x8ab58957b56a47a46839a36734b26923517914512807806b024013,0x7ab68958a56748b46a39a35b34725923617914512807806b024013,0x7ab68958b56a48a46739a35734b25923617914512807806b024013,0x8ab69a58957a47b46836735b34a25623917914512807806b024013,0x8ab69a58957b47a46836735a34b25623917914512807806b024013,0x68967a59a58b48a47b3ab35734625623917914512807806b024013,0x7ab68959a58b48a46736a35734b25623917914512807806b024013,0x89a67a57b56848b45a3ab37934626923515914712807806b024013,0x89a7ab58b56746845a37936a34b26923515914712807806b024013,0x79a68958a57b48b46a3ab36734525623915914712807806b024013,0x8ab79a68957b46a45836735a34b25623915914712807806b024013,0x78a6ab59a56746845b37b36934a28923517915812408b047026013,0x6ab67859a57b48a45637a36934b28923517915812408b047026013,0x6ab67857a56948a45b39a37b34628923517915812408b047026013,0x78a6ab57b56946845a39a36734b28923517915812408b047026013,0x78a67959a56b4ab46837b36a34525823918915712408b047026013,0x78a6ab67959a46845b37b35634a25823918915712408b047026013,0x79a6785ab56948a46b37b36a34525823918915712408b047026013,0x79a6ab67856948a45b37b35a34625823918915712408b047026013,0x89a67a57856b4ab46837b36935a25923417914512808b047026013,0x89a67b57856a4ab46837a36935b25923417914512808b047026013,0x68967a5ab57848a46b39a37b35625923417914512808b047026013,0x7ab68957856a48a46b39a36735b25923417914512808b047026013,0x78a69a57b56846b45a3ab36735928923417914812508b047026013,0x69a67858a57b4ab45637a36b35928923417914812508b047026013,0x78a67b59a56846a45b3ab36935728923417914812508b047026013,0x68a67b59a5784ab45637a36935b28923417914812508b047026013,0x78a68b59a56746a45b3ab36934728923517915812407b048026013,0x8ab67859a56b46a45737a36934b28923517915812407b048026013,0x8ab79a67856946a45b36b35a34725823918915712407b048026013,0x8ab79a67856946b45a36a35b34725823918915712407b048026013,0x78a68b67959a46a45b3ab35634725823918915712407b048026013,0x78a68b67959a4ab45636a35b34725823918915712407b048026013,0x89a67858b56a47a46b3ab36935725923417914512807b048026013,0x89a68b57856a4ab46737a36935b25923417914512807b048026013,0x78a68958b56a4ab46739a36b35725923417914512807b048026013,0x8ab68957856a47a46b39a36735b25923417914512807b048026013,0x79a68b58a57b56946a3ab36734524823918914712507804b026013,0x8ab67959a57b56846a37a36b34524823918914712507804b026013,0x79a68a67b58b56945a3ab35734624823918914712507804b026013,0x8ab69a67b57956845a37a35b34624823918914712507804b026013,0x7ab68a67959a58b45636b35734a24823918914712507804b026013,0x7ab69a68b58a57945636735b34a24823918914712507804b026013,0x8ab67959a56b47a46837b36a34525823918915712407804b026013,0x8ab79a67b56946845a36a35b34725823918915712407804b026013,0x79a68b5ab56948a46737b36a34525823918915712407804b026013,0x7ab68b67959a48a45636a35b34725823918915712407804b026013,0x68b67a59a57b48a4563ab36934728923517915812407804b026013,0x8ab67a59a56b46845737b36934a28923517915812407804b026013,0x89a67b58b56a47a4683ab36935725923417914512807804b026013,0x89a6ab58b56747a46837b36935a25923417914512807804b026013,0x6ab68958b57a48a46739a37b35625923417914512807804b026013,0x7ab68958b56a48a46739a36b35725923417914512807804b026013,0x68a67959a58b4ab47837a36b34525623918915712407b046028013,0x78a68b67959a4ab45836a35b34725623918915712407b046028013,0x78a6ab68956748b45a39a35b34725923617915812407b046028013,0x8ab68967a56b47845a39a35734b25923617915812407b046028013,0x89a67a5ab56848b45737936b34a26923517815912407b046028013,0x89a68b5ab56747a45837936a34b26923517815912407b046028013,0x89a68b57856a47a45b3ab36735926923417914812507b046028013,0x89a67858b56a4ab45737a36b35926923417914812507b046028013,0x8ab67858956a47a45b39a36b35726923417914812507b046028013,0x78a68b58956a4ab45739a36735b26923417914812507b046028013,0x8ab68957a56b47846a39a37b34525923617915812406704b028013,0x78b6ab68957a48a45639a35b34725923617915812406704b028013,0x78a68b5ab58946a45739a37b35626923417914812506704b028013,0x78b68a5ab58947a45639a36b35726923417914812506704b028013,0x89a67857a56b47b46a3ab36934525924817915812308b037026014,0x89a6ab67857a47b45636935b34a25924817915812308b037026014,0x89a6ab67857b47a45636935a34b25924817915812308b037026014,0x78a68957b56a4ab46739a36b34525924817915812308b037026014,0x78a6895ab56747b46a39a36b34525924817915812308b037026014,0x78a68967b56a4ab45739a35b34625924817915812308b037026014,0x78a6ab68956747b45a39a35b34625924817915812308b037026014,0x78a68967b5ab46a45739a35634b25924817915812308b037026014,0x78a6ab68957b46745a39a35634b25924817915812308b037026014,0x89a67857a56b47b46a4583ab36925923417913512808b037026014,0x89a67a57856b47b46845a3ab36925923417913512808b037026014,0x89a67a57b56847846b45a3ab36925923417913512808b037026014]
theorem sub18_0 : reps18_0 ⊆ reps18_0 := fun _ h => h
private def u18_0_0x0 := Classify.Keys.row 5 0x01802603b047124
private def u18_0_0x0x0 := Classify.Keys.row 6 0x01802603b047124235
private def u18_0_0x0x1 := Classify.Keys.row 6 0x01802603b047124239
private def u18_0_0x1 := Classify.Keys.row 5 0x01802603b047134
private def u18_0_0x2 := Classify.Keys.row 5 0x01802603b047145
private def u18_0_1x0 := Classify.Keys.row 5 0x01802603704b147
private def u18_0_1x0x0 := Classify.Keys.row 6 0x01802603704b147123
private def u18_0_1x0x1 := Classify.Keys.row 6 0x01802603704b147125
private def u18_0_1x0x2 := Classify.Keys.row 6 0x01802603704b147129
private def u18_0_1x1 := Classify.Keys.row 5 0x01802603704b157
private def u18_0_1x2 := Classify.Keys.row 5 0x01802603704b179
private def u18_0_1x2x0 := Classify.Keys.row 6 0x01802603704b179123
private def u18_0_1x2x1 := Classify.Keys.row 6 0x01802603704b179124
private def u18_0_1x2x2 := Classify.Keys.row 6 0x01802603704b179125
private def u18_0_2x0 := Classify.Keys.row 5 0x01802603407b124
private def u18_0_2x0x0 := Classify.Keys.row 6 0x01802603407b124235
private def u18_0_2x0x1 := Classify.Keys.row 6 0x01802603407b124239
private def u18_0_2x1 := Classify.Keys.row 5 0x01802603407b145
private def u18_0_2x2 := Classify.Keys.row 5 0x01802603407b147
private def u18_0_3x0 := Classify.Keys.row 5 0x01802403b067123
private def u18_0_3x0x0 := Classify.Keys.row 6 0x01802403b067123145
private def u18_0_3x0x1 := Classify.Keys.row 6 0x01802403b067123147
private def u18_0_3x1 := Classify.Keys.row 5 0x01802403b067125
private def u18_0_3x1x0 := Classify.Keys.row 6 0x01802403b067125134
private def u18_0_3x1x1 := Classify.Keys.row 6 0x01802403b067125147
private def u18_0_3x2 := Classify.Keys.row 5 0x01802403b067129
private def u18_0_3x2x0 := Classify.Keys.row 6 0x01802403b067129235
private def u18_0_3x2x1 := Classify.Keys.row 6 0x01802403b067129236
private def u18_0_4x0 := Classify.Keys.row 5 0x01802403706b123
private def u18_0_4x0x0 := Classify.Keys.row 6 0x01802403706b123145
private def u18_0_4x0x1 := Classify.Keys.row 6 0x01802403706b123147
private def u18_0_4x1 := Classify.Keys.row 5 0x01802403706b125
private def u18_0_4x1x0 := Classify.Keys.row 6 0x01802403706b125134
private def u18_0_4x1x1 := Classify.Keys.row 6 0x01802403706b125139
private def u18_0_4x2 := Classify.Keys.row 5 0x01802403706b129
private def u18_0_5x0 := Classify.Keys.row 5 0x01802403607b123
private def u18_0_5x1 := Classify.Keys.row 5 0x01802403607b125
private def u18_0_5x2 := Classify.Keys.row 5 0x01802403607b129
private def u18_0_12x0 := Classify.Keys.row 5 0x01802304706b124
private def u18_0_12x0x0 := Classify.Keys.row 6 0x01802304706b124135
private def u18_0_12x0x1 := Classify.Keys.row 6 0x01802304706b124137
private def u18_0_12x0x2 := Classify.Keys.row 6 0x01802304706b124139
private def u18_0_12x1 := Classify.Keys.row 5 0x01802304706b125
private def u18_0_12x2 := Classify.Keys.row 5 0x01802304706b129
private def u18_0_12x2x0 := Classify.Keys.row 6 0x01802304706b129134
private def u18_0_12x2x1 := Classify.Keys.row 6 0x01802304706b129145
private def u18_0_20x0 := Classify.Keys.row 5 0x01702403b068134
private def u18_0_20x1 := Classify.Keys.row 5 0x01702403b068145
private def u18_0_20x2 := Classify.Keys.row 5 0x01702403b068148
private def u18_0_20x2x0 := Classify.Keys.row 6 0x01702403b068148258
private def u18_0_20x2x1 := Classify.Keys.row 6 0x01702403b068148289
private def u18_0_20x2x1x0 := Classify.Keys.row 7 0x01702403b068148289123
private def u18_0_20x2x1x1 := Classify.Keys.row 7 0x01702403b068148289125
private def u18_0_26x0 := Classify.Keys.row 5 0x01203b047068134
private def u18_0_26x0x0 := Classify.Keys.row 6 0x01203b047068134157
private def u18_0_26x0x1 := Classify.Keys.row 6 0x01203b047068134178
private def u18_0_26x0x2 := Classify.Keys.row 6 0x01203b047068134179
private def u18_0_26x1 := Classify.Keys.row 5 0x01203b047068145
private def u18_0_26x1x0 := Classify.Keys.row 6 0x01203b047068145137
private def u18_0_26x1x1 := Classify.Keys.row 6 0x01203b047068145139
private def u18_0_26x2 := Classify.Keys.row 5 0x01203b047068148
private def u18_0_31x0 := Classify.Keys.row 5 0x01203704806b134
private def u18_0_31x1 := Classify.Keys.row 5 0x01203704806b135
private def u18_0_31x2 := Classify.Keys.row 5 0x01203704806b139
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_0_0x0x0 : Remainder graph18_0.1 u18_0_0x0x0 18 reps18_0 :=
    close reps18_0 [x26,x12,x14,x30,x32,x33,x35,x44,x38,x39,x41,x50,x55,x59,x62,x45,x46,x47,x48,x51,x52,x56,x57] [867140421923456375765753066569830, 867140421923456375765753066569831, 867140421923456375765753066569828, 867140421923456375765753066569829, 867140421923456375765753066569826, 867140421923456375765753066569827, 867140421923456375765753066569880, 867140421923456375765753066569881, 867140421923456375765753066569878, 867140421923456375765753066569879, 867140421923456375765753066569883, 867140421923456375765753066569882, 946052836890987889431262773117107, 946052836890987889431262773117106, 946052836890987889431262773117109, 946052836890987889431262773117108] sub18_0 (by decide +kernel)
  private theorem end18_0_0x0x1 : Remainder graph18_0.1 u18_0_0x0x1 18 reps18_0 :=
    close reps18_0 [x26,x12,x18,x30,x32,x33,x36,x44,x39,x41,x43,x53,x57,x60,x63,x55,x59,x62,x65,x51,x56,x58] [946052836890987889431262773117102, 946052836890987889431262773117105, 946052836890987889431262773117104, 946052836890987889431262773117103, 867239457032151876882195477577876, 867239457032151876882195477577824, 867239457032151876882195477577877, 867239457032151876882195477577857, 867239457032151876882195477577825, 867239457032151876882195477577856] sub18_0 (by decide +kernel)
  private theorem end18_0_0x0 : Remainder graph18_0.1 u18_0_0x0 18 reps18_0 := by
    apply split_at [x21]
    have h : ends graph18_0.1 u18_0_0x0 [x21] = [u18_0_0x0x0,u18_0_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_0x0x0,List.forall_mem_cons.mpr ⟨end18_0_0x0x1,(by simp)⟩⟩
  private theorem end18_0_0x1 : Remainder graph18_0.1 u18_0_0x1 18 reps18_0 :=
    close reps18_0 [x11,x16,x21,x22,x32,x33,x35,x36,x44,x39,x43,x55,x59,x62,x65,x51,x52,x53,x54,x56,x60,x61,x63] [946052836890987889431262773117116, 946052836890987889431262773117114, 867239457032151876882195477577905, 946052836890987889431262773117115, 867239457032151876882195477577904, 946052836890987889431262773117117, 867140421923456375765753066569791, 867140421923456375765753066569790, 867240617602045511574748941140054, 867240617602045511574748941140053, 867239457032151876882195477577756, 867239457032151876882195477577808] sub18_0 (by decide +kernel)
  private theorem end18_0_0x2 : Remainder graph18_0.1 u18_0_0x2 18 reps18_0 :=
    close reps18_0 [x11,x12,x16,x22,x21,x23,x44,x30,x39,x41,x50,x55,x59,x62,x31,x32,x33,x35,x45,x46,x47,x48,x51,x52,x56,x57,x60] [946052836890987889431262773117113, 946052836890987889431262773117112, 946052836890987889431262773117110, 946052836890987889431262773117111, 867141582493350010458306530132020, 867240617602045511574748941139980, 867240617602045511574748941140013, 867141582493350010458306530132019, 867239457032151876882195477577730, 867240617602045511574748941140012, 867140421923456375765753066569804, 867141582493350010458306530131990, 867140421923456375765753066569805, 867240617602045511574748941140010, 867141582493350010458306530131991, 867240617602045511574748941140009, 867141582493350010458306530132025, 867140421923456375765753066569731, 867140421923456375765753066569788, 867140421923456375765753066569732, 867140421923456375765753066569787, 867141582493350010458306530132024] sub18_0 (by decide +kernel)
  theorem end18_0_0 : Remainder graph18_0.1 s18_0_0 18 reps18_0 := by
    apply split_at [x13]
    have h : ends graph18_0.1 s18_0_0 [x13] = [u18_0_0x0,u18_0_0x1,u18_0_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_0x0,List.forall_mem_cons.mpr ⟨end18_0_0x1,List.forall_mem_cons.mpr ⟨end18_0_0x2,(by simp)⟩⟩⟩
  private theorem end18_0_1x0x0 : Remainder graph18_0.1 u18_0_1x0x0 18 reps18_0 :=
    close reps18_0 [x18,x22,x26,x27,x30,x37,x32,x35,x39,x41,x59,x51,x56,x57,x58,x55,x62,x52,x54,x61] [867140421923456375765753066569845, 867140421923456375765753066569844, 867140421923456375765753066569896, 867140421923456375765753066569897] sub18_0 (by decide +kernel)
  private theorem end18_0_1x0x1 : Remainder graph18_0.1 u18_0_1x0x1 18 reps18_0 :=
    close reps18_0 [x12,x22,x21,x26,x38,x39,x41,x59,x46,x51,x56,x57,x37,x50,x55,x62,x31,x32,x45,x48,x53] [946052836890987889431262773117132, 946052836890987889431262773117133, 946052836890987889431262773117128, 946052836890987889431262773117129, 946052836890987889431262773117130, 946052836890987889431262773117131] sub18_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_0_1x0x2 : Remainder graph18_0.1 u18_0_1x0x2 18 reps18_0 :=
    close reps18_0 [x12,x22,x21,x26,x39,x41,x43,x57,x59,x51,x56,x58,x35,x53,x60,x63,x37,x55,x62,x65] [867141582493350010458306530132040, 867240617602045511574748941140050, 867240617602045511574748941140000, 867140421923456375765753066569764] sub18_0 (by decide +kernel)
  private theorem end18_0_1x0 : Remainder graph18_0.1 u18_0_1x0 18 reps18_0 := by
    apply split_at [x11]
    have h : ends graph18_0.1 u18_0_1x0 [x11] = [u18_0_1x0x0,u18_0_1x0x1,u18_0_1x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_1x0x0,List.forall_mem_cons.mpr ⟨end18_0_1x0x1,List.forall_mem_cons.mpr ⟨end18_0_1x0x2,(by simp)⟩⟩⟩
  private theorem end18_0_1x1 : Remainder graph18_0.1 u18_0_1x1 18 reps18_0 :=
    close reps18_0 [x13,x11,x12,x21,x22,x26,x59,x40,x51,x56,x57,x37,x50,x30,x32,x35,x38,x45,x47,x48,x52] [946052836890987889431262773117135, 946052836890987889431262773117136, 946052836890987889431262773117134, 946052836890987889431262773117137, 867240617602045511574748941140052, 867141582493350010458306530131992, 867140421923456375765753066569733, 867140421923456375765753066569789] sub18_0 (by decide +kernel)
  private theorem end18_0_1x2x0 : Remainder graph18_0.1 u18_0_1x2x0 18 reps18_0 :=
    close reps18_0 [x13,x27,x22,x35,x37,x30,x59,x40,x51,x56,x58,x53,x60,x55,x62,x52,x54,x61] [946052836890987889431262773117142, 946052836890987889431262773117143, 946052836890987889431262773117140, 946052836890987889431262773117141] sub18_0 (by decide +kernel)
  private theorem end18_0_1x2x1 : Remainder graph18_0.1 u18_0_1x2x1 18 reps18_0 :=
    close reps18_0 [x12,x27,x21,x26,x40,x30,x39,x41,x43,x59,x51,x56,x58,x53,x60,x63,x37,x55,x62,x65] [946052836890987889431262773117139, 867239457032151876882195477577917, 867239457032151876882195477577916, 946052836890987889431262773117138] sub18_0 (by decide +kernel)
  private theorem end18_0_1x2x2 : Remainder graph18_0.1 u18_0_1x2x2 18 reps18_0 :=
    close reps18_0 [x12,x27,x21,x22,x59,x40,x46,x51,x56,x48,x53,x60,x37,x50,x55,x62,x31,x32,x38,x39] [867239457032151876882195477577918, 867239457032151876882195477577919, 867239457032151876882195477577938, 867239457032151876882195477577939, 867239457032151876882195477577903, 867239457032151876882195477577902] sub18_0 (by decide +kernel)
  private theorem end18_0_1x2 : Remainder graph18_0.1 u18_0_1x2 18 reps18_0 := by
    apply split_at [x11]
    have h : ends graph18_0.1 u18_0_1x2 [x11] = [u18_0_1x2x0,u18_0_1x2x1,u18_0_1x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_1x2x0,List.forall_mem_cons.mpr ⟨end18_0_1x2x1,List.forall_mem_cons.mpr ⟨end18_0_1x2x2,(by simp)⟩⟩⟩
  theorem end18_0_1 : Remainder graph18_0.1 s18_0_1 18 reps18_0 := by
    apply split_at [x16]
    have h : ends graph18_0.1 s18_0_1 [x16] = [u18_0_1x0,u18_0_1x1,u18_0_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_1x0,List.forall_mem_cons.mpr ⟨end18_0_1x1,List.forall_mem_cons.mpr ⟨end18_0_1x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_0_2x0x0 : Remainder graph18_0.1 u18_0_2x0x0 18 reps18_0 :=
    close reps18_0 [x26,x12,x14,x37,x32,x33,x35,x44,x38,x39,x40,x41,x50,x55,x62,x45,x46,x47,x48,x51,x52,x56,x57] [867140421923456375765753066569832, 867140421923456375765753066569834, 867140421923456375765753066569833, 867140421923456375765753066569836, 867140421923456375765753066569835, 867140421923456375765753066569837, 867140421923456375765753066569885, 867140421923456375765753066569887, 867140421923456375765753066569888, 867140421923456375765753066569886, 867140421923456375765753066569889, 867140421923456375765753066569884, 946052836890987889431262773117122, 946052836890987889431262773117123, 946052836890987889431262773117120, 946052836890987889431262773117121] sub18_0 (by decide +kernel)
  private theorem end18_0_2x0x1 : Remainder graph18_0.1 u18_0_2x0x1 18 reps18_0 :=
    close reps18_0 [x26,x12,x18,x37,x32,x33,x36,x44,x39,x40,x41,x43,x53,x57,x60,x63,x55,x62,x65,x51,x56,x58] [946052836890987889431262773117118, 867239457032151876882195477577915, 867239457032151876882195477577914, 946052836890987889431262773117119, 867239457032151876882195477577874, 867239457032151876882195477577823, 867239457032151876882195477577855, 867239457032151876882195477577875, 867239457032151876882195477577854, 867239457032151876882195477577822] sub18_0 (by decide +kernel)
  private theorem end18_0_2x0 : Remainder graph18_0.1 u18_0_2x0 18 reps18_0 := by
    apply split_at [x21]
    have h : ends graph18_0.1 u18_0_2x0 [x21] = [u18_0_2x0x0,u18_0_2x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_2x0x0,List.forall_mem_cons.mpr ⟨end18_0_2x0x1,(by simp)⟩⟩
  private theorem end18_0_2x1 : Remainder graph18_0.1 u18_0_2x1 18 reps18_0 :=
    close reps18_0 [x22,x11,x12,x16,x21,x23,x44,x39,x40,x37,x50,x55,x62,x31,x32,x33,x35,x45,x46,x48,x51,x52,x56,x60] [946052836890987889431262773117124, 946052836890987889431262773117127, 946052836890987889431262773117126, 946052836890987889431262773117125, 867140421923456375765753066569806, 867240617602045511574748941140008, 867140421923456375765753066569786, 867141582493350010458306530132023] sub18_0 (by decide +kernel)
  private theorem end18_0_2x2 : Remainder graph18_0.1 u18_0_2x2 18 reps18_0 :=
    close reps18_0 [x22,x11,x12,x18,x21,x26,x27,x44,x39,x41,x33,x51,x56,x57,x58,x37,x55,x62,x65,x32,x35,x36,x52,x53,x54,x61] [867140421923456375765753066569894, 867140421923456375765753066569861, 867140421923456375765753066569895, 867140421923456375765753066569842, 867140421923456375765753066569843, 867140421923456375765753066569860] sub18_0 (by decide +kernel)
  theorem end18_0_2 : Remainder graph18_0.1 s18_0_2 18 reps18_0 := by
    apply split_at [x13]
    have h : ends graph18_0.1 s18_0_2 [x13] = [u18_0_2x0,u18_0_2x1,u18_0_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_2x0,List.forall_mem_cons.mpr ⟨end18_0_2x1,List.forall_mem_cons.mpr ⟨end18_0_2x2,(by simp)⟩⟩⟩
  private theorem end18_0_3x0x0 : Remainder graph18_0.1 u18_0_3x0x0 18 reps18_0 :=
    close reps18_0 [x16,x23,x24,x26,x30,x31,x32,x33,x35,x44,x39,x40,x41,x50,x55,x59,x62,x45,x46,x47,x48,x52,x53,x56,x60] [946052836890987889431262773117043, 946052836890987889431262773117042, 946052836890987889431262773117045, 946052836890987889431262773117044, 946052836890987889431262773117039, 946052836890987889431262773117038, 946052836890987889431262773117041, 946052836890987889431262773117040] sub18_0 (by decide +kernel)
  private theorem end18_0_3x0x1 : Remainder graph18_0.1 u18_0_3x0x1 18 reps18_0 :=
    close reps18_0 [x18,x24,x26,x27,x30,x33,x32,x35,x36,x44,x39,x41,x43,x59,x56,x57,x58,x55,x62,x65,x52,x53,x54,x60,x61] [946052836890987889431262773117053, 946052836890987889431262773117052, 946052836890987889431262773117051, 946052836890987889431262773117050, 946052836890987889431262773117048, 946052836890987889431262773117046, 946052836890987889431262773117047, 946052836890987889431262773117049] sub18_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_0_3x0 : Remainder graph18_0.1 u18_0_3x0 18 reps18_0 := by
    apply split_at [x13]
    have h : ends graph18_0.1 u18_0_3x0 [x13] = [u18_0_3x0x0,u18_0_3x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_3x0x0,List.forall_mem_cons.mpr ⟨end18_0_3x0x1,(by simp)⟩⟩
  private theorem end18_0_3x1x0 : Remainder graph18_0.1 u18_0_3x1x0 18 reps18_0 :=
    close reps18_0 [x16,x21,x24,x26,x31,x32,x33,x35,x44,x38,x39,x40,x41,x50,x55,x59,x62,x45,x46,x47,x48,x52,x53,x56,x60] [946052836890987889431262773117028, 946052836890987889431262773117029, 946052836890987889431262773117026, 946052836890987889431262773117031, 946052836890987889431262773117027, 946052836890987889431262773117030, 946052836890987889431262773117035, 946052836890987889431262773117034, 946052836890987889431262773117037, 946052836890987889431262773117032, 946052836890987889431262773117036, 946052836890987889431262773117033, 946052836890987889431262773117023, 946052836890987889431262773117022, 946052836890987889431262773117024, 946052836890987889431262773117025] sub18_0 (by decide +kernel)
  private theorem end18_0_3x1x1 : Remainder graph18_0.1 u18_0_3x1x1 18 reps18_0 :=
    close reps18_0 [x12,x21,x26,x44,x30,x38,x39,x41,x59,x33,x46,x56,x57,x50,x55,x45,x47,x52,x53] [946052836890987889431262773117021, 946052836890987889431262773117019, 946052836890987889431262773117020, 946052836890987889431262773117018] sub18_0 (by decide +kernel)
  private theorem end18_0_3x1 : Remainder graph18_0.1 u18_0_3x1 18 reps18_0 := by
    apply split_at [x13]
    have h : ends graph18_0.1 u18_0_3x1 [x13] = [u18_0_3x1x0,u18_0_3x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_3x1x0,List.forall_mem_cons.mpr ⟨end18_0_3x1x1,(by simp)⟩⟩
  private theorem end18_0_3x2x0 : Remainder graph18_0.1 u18_0_3x2x0 18 reps18_0 :=
    close reps18_0 [x24,x12,x13,x14,x35,x30,x32,x33,x48,x53,x57,x60,x44,x50,x55,x59,x62,x38,x39,x40,x41,x45,x46,x47] [867240617602045511574748941140057, 867240617602045511574748941140056, 867239457032151876882195477577759, 867239457032151876882195477577758, 867240617602045511574748941140011, 867141582493350010458306530131994, 867140421923456375765753066569793, 867140421923456375765753066569794] sub18_0 (by decide +kernel)
  private theorem end18_0_3x2x1 : Remainder graph18_0.1 u18_0_3x2x1 18 reps18_0 :=
    close reps18_0 [x26,x12,x13,x16,x35,x30,x33,x36,x53,x55,x39,x52,x54,x57,x60,x63,x44,x59,x62,x65,x40,x41,x43,x56,x58] [867239457032151876882195477577746, 867239457032151876882195477577745, 867239457032151876882195477577798, 867239457032151876882195477577799, 867239457032151876882195477577795, 867239457032151876882195477577807, 867240617602045511574748941139982, 867239457032151876882195477577744] sub18_0 (by decide +kernel)
  private theorem end18_0_3x2 : Remainder graph18_0.1 u18_0_3x2 18 reps18_0 := by
    apply split_at [x21]
    have h : ends graph18_0.1 u18_0_3x2 [x21] = [u18_0_3x2x0,u18_0_3x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_3x2x0,List.forall_mem_cons.mpr ⟨end18_0_3x2x1,(by simp)⟩⟩
  theorem end18_0_3 : Remainder graph18_0.1 s18_0_3 18 reps18_0 := by
    apply split_at [x11]
    have h : ends graph18_0.1 s18_0_3 [x11] = [u18_0_3x0,u18_0_3x1,u18_0_3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_3x0,List.forall_mem_cons.mpr ⟨end18_0_3x1,List.forall_mem_cons.mpr ⟨end18_0_3x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_0_4x0x0 : Remainder graph18_0.1 u18_0_4x0x0 18 reps18_0 :=
    close reps18_0 [x16,x23,x24,x26,x30,x37,x31,x32,x35,x44,x39,x40,x41,x50,x59,x62,x45,x46,x47,x48,x51,x52,x53,x60] [946052836890987889431262773117094, 946052836890987889431262773117095, 946052836890987889431262773117096, 946052836890987889431262773117097, 946052836890987889431262773117091, 946052836890987889431262773117090, 946052836890987889431262773117093, 946052836890987889431262773117092] sub18_0 (by decide +kernel)
  private theorem end18_0_4x0x1 : Remainder graph18_0.1 u18_0_4x0x1 18 reps18_0 :=
    close reps18_0 [x18,x24,x26,x27,x30,x37,x32,x35,x36,x44,x39,x41,x43,x59,x51,x56,x57,x58,x62,x52,x61] [946052836890987889431262773117101, 867140421923456375765753066569851, 867140421923456375765753066569850, 946052836890987889431262773117100, 946052836890987889431262773117099, 946052836890987889431262773117098] sub18_0 (by decide +kernel)
  private theorem end18_0_4x0 : Remainder graph18_0.1 u18_0_4x0 18 reps18_0 := by
    apply split_at [x13]
    have h : ends graph18_0.1 u18_0_4x0 [x13] = [u18_0_4x0x0,u18_0_4x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_4x0x0,List.forall_mem_cons.mpr ⟨end18_0_4x0x1,(by simp)⟩⟩
  private theorem end18_0_4x1x0 : Remainder graph18_0.1 u18_0_4x1x0 18 reps18_0 :=
    close reps18_0 [x16,x21,x24,x26,x37,x31,x32,x35,x44,x38,x39,x40,x41,x50,x59,x62,x45,x46,x47,x48,x51,x52,x53,x56,x60] [946052836890987889431262773117078, 946052836890987889431262773117080, 946052836890987889431262773117083, 946052836890987889431262773117081, 946052836890987889431262773117082, 946052836890987889431262773117079, 946052836890987889431262773117086, 946052836890987889431262773117084, 946052836890987889431262773117088, 946052836890987889431262773117085, 946052836890987889431262773117089, 946052836890987889431262773117087, 946052836890987889431262773117077, 946052836890987889431262773117076, 946052836890987889431262773117074, 946052836890987889431262773117075] sub18_0 (by decide +kernel)
  private theorem end18_0_4x1x1 : Remainder graph18_0.1 u18_0_4x1x1 18 reps18_0 :=
    close reps18_0 [x13,x21,x27,x37,x30,x31,x48,x53,x57,x44,x50,x59,x62,x38,x39,x41,x45,x46,x47,x51,x52,x56] [946052836890987889431262773117071, 946052836890987889431262773117068, 946052836890987889431262773117070, 946052836890987889431262773117069, 946052836890987889431262773117073, 946052836890987889431262773117072] sub18_0 (by decide +kernel)
  private theorem end18_0_4x1 : Remainder graph18_0.1 u18_0_4x1 18 reps18_0 := by
    apply split_at [x12]
    have h : ends graph18_0.1 u18_0_4x1 [x12] = [u18_0_4x1x0,u18_0_4x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_4x1x0,List.forall_mem_cons.mpr ⟨end18_0_4x1x1,(by simp)⟩⟩
  private theorem end18_0_4x2 : Remainder graph18_0.1 u18_0_4x2 18 reps18_0 :=
    close reps18_0 [x12,x13,x16,x21,x24,x26,x35,x53,x57,x60,x63,x37,x44,x59,x62,x65,x39,x40,x41,x43,x51,x52,x54] [867240617602045511574748941140055, 867141582493350010458306530131995, 867240617602045511574748941139968, 867240617602045511574748941139976, 867140421923456375765753066569765, 867140421923456375765753066569766, 867140421923456375765753066569767, 867141582493350010458306530132041] sub18_0 (by decide +kernel)
  theorem end18_0_4 : Remainder graph18_0.1 s18_0_4 18 reps18_0 := by
    apply split_at [x11]
    have h : ends graph18_0.1 s18_0_4 [x11] = [u18_0_4x0,u18_0_4x1,u18_0_4x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_4x0,List.forall_mem_cons.mpr ⟨end18_0_4x1,List.forall_mem_cons.mpr ⟨end18_0_4x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_0_5x0 : Remainder graph18_0.1 u18_0_5x0 18 reps18_0 :=
    close reps18_0 [x13,x16,x18,x24,x26,x27,x37,x30,x33,x35,x36,x44,x55,x62,x65,x39,x40,x41,x43,x51,x52,x53,x54,x56,x58,x60] [946052836890987889431262773117060, 946052836890987889431262773117061, 946052836890987889431262773117058, 946052836890987889431262773117059, 867140421923456375765753066569852, 867140421923456375765753066569853, 946052836890987889431262773117066, 946052836890987889431262773117067, 946052836890987889431262773117062, 946052836890987889431262773117063, 946052836890987889431262773117064, 946052836890987889431262773117065] sub18_0 (by decide +kernel)
  private theorem end18_0_5x1 : Remainder graph18_0.1 u18_0_5x1 18 reps18_0 :=
    close reps18_0 [x21,x12,x13,x16,x24,x37,x44,x50,x55,x62,x31,x33,x38,x39,x40,x41,x45,x46,x47,x51,x53,x56,x60] [946052836890987889431262773117054, 946052836890987889431262773117057, 946052836890987889431262773117056, 946052836890987889431262773117055] sub18_0 (by decide +kernel)
  private theorem end18_0_5x2 : Remainder graph18_0.1 u18_0_5x2 18 reps18_0 :=
    close reps18_0 [x21,x12,x13,x16,x24,x35,x53,x57,x60,x37,x44,x55,x62,x39,x40,x41,x43,x51,x56,x58] [867239457032151876882195477577757, 867140421923456375765753066569747, 867140421923456375765753066569792, 867140421923456375765753066569735] sub18_0 (by decide +kernel)
  theorem end18_0_5 : Remainder graph18_0.1 s18_0_5 18 reps18_0 := by
    apply split_at [x11]
    have h : ends graph18_0.1 s18_0_5 [x11] = [u18_0_5x0,u18_0_5x1,u18_0_5x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_5x0,List.forall_mem_cons.mpr ⟨end18_0_5x1,List.forall_mem_cons.mpr ⟨end18_0_5x2,(by simp)⟩⟩⟩
  theorem end18_0_6 : Remainder graph18_0.1 s18_0_6 18 reps18_0 :=
    close reps18_0 [x11,x12,x16,x13,x14,x24,x26,x32,x33,x30,x31,x54,x56,x58,x40,x61,x41,x47,x43,x49] [867140421923456375765753066569929, 867140421923456375765753066569872, 867140421923456375765753066569739, 867239457032151876882195477577753] sub18_0 (by decide +kernel)
  theorem end18_0_7 : Remainder graph18_0.1 s18_0_7 18 reps18_0 :=
    close reps18_0 [x32,x11,x12,x16,x13,x14,x24,x26,x22,x23,x33,x30,x31,x52,x54,x58,x61,x41,x47,x43,x49] [867240617602045511574748941140162, 867140421923456375765753066569743, 946052836890987889431262773117154, 867140421923456375765753066569934] sub18_0 (by decide +kernel)
  theorem end18_0_8 : Remainder graph18_0.1 s18_0_8 18 reps18_0 :=
    close reps18_0 [x11,x12,x16,x24,x26,x32,x36,x30,x31,x54,x39,x45,x56,x58,x40,x46,x61,x41,x47] [946150711429789755855151720562917, 946052836890987889431262773117157, 867140421923456375765753066569944, 867240617602045511574748941140184] sub18_0 (by decide +kernel)
  theorem end18_0_9 : Remainder graph18_0.1 s18_0_9 18 reps18_0 :=
    close reps18_0 [x11,x12,x16,x24,x26,x22,x23,x32,x36,x52,x39,x45,x56,x58,x40,x46,x61,x43,x49] [867140421923456375765753066569932, 946052836890987889431262773117155, 867141582493350010458306530132042, 867140421923456375765753066569776] sub18_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_0_10 : Remainder graph18_0.1 s18_0_10 18 reps18_0 :=
    close reps18_0 [x11,x12,x16,x13,x14,x24,x26,x22,x23,x33,x36,x30,x31,x52,x54,x39,x45,x58,x40,x46,x61,x41,x47] [867140421923456375765753066569906, 867140421923456375765753066569923, 946150711429789755855151720562916, 946052836890987889431262773117156, 867240617602045511574748941140185, 867140421923456375765753066569945, 867240617602045511574748941140163, 867240617602045511574748941140146] sub18_0 (by decide +kernel)
  theorem end18_0_11 : Remainder graph18_0.1 s18_0_11 18 reps18_0 :=
    close reps18_0 [x56,x11,x12,x16,x13,x14,x24,x26,x22,x23,x33,x36,x30,x31,x52,x54,x39,x45,x61,x43,x49] [867140421923456375765753066569907, 867239457032151876882195477577782, 867240617602045511574748941140109, 867240617602045511574748941140177] sub18_0 (by decide +kernel)
  private theorem end18_0_12x0x0 : Remainder graph18_0.1 u18_0_12x0x0 18 reps18_0 :=
    close reps18_0 [x16,x23,x24,x26,x30,x37,x32,x33,x35,x44,x38,x39,x41,x50,x59,x62,x45,x46,x47,x48,x51,x60] [867140421923456375765753066569930, 867140421923456375765753066569928, 946150711429789755855151720562908, 946150711429789755855151720562909] sub18_0 (by decide +kernel)
  private theorem end18_0_12x0x1 : Remainder graph18_0.1 u18_0_12x0x1 18 reps18_0 :=
    close reps18_0 [x18,x24,x26,x27,x30,x37,x32,x35,x36,x44,x39,x41,x43,x59,x51,x56,x57,x58,x62,x52,x61] [867140421923456375765753066569873, 867140421923456375765753066569821, 867140421923456375765753066569820, 867140421923456375765753066569871, 946150711429789755855151720562906, 946150711429789755855151720562907] sub18_0 (by decide +kernel)
  private theorem end18_0_12x0x2 : Remainder graph18_0.1 u18_0_12x0x2 18 reps18_0 :=
    close reps18_0 [x16,x27,x24,x26,x30,x37,x32,x33,x36,x44,x39,x41,x43,x53,x57,x60,x63,x59,x62,x65,x51,x52,x54,x56,x61] [867240617602045511574748941140059, 867240617602045511574748941140108, 867240617602045511574748941140058, 867240617602045511574748941140110, 867240617602045511574748941140173, 867240617602045511574748941140171, 946150711429789755855151720562904, 946150711429789755855151720562905] sub18_0 (by decide +kernel)
  private theorem end18_0_12x0 : Remainder graph18_0.1 u18_0_12x0 18 reps18_0 := by
    apply split_at [x12]
    have h : ends graph18_0.1 u18_0_12x0 [x12] = [u18_0_12x0x0,u18_0_12x0x1,u18_0_12x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_12x0x0,List.forall_mem_cons.mpr ⟨end18_0_12x0x1,List.forall_mem_cons.mpr ⟨end18_0_12x0x2,(by simp)⟩⟩⟩
  private theorem end18_0_12x1 : Remainder graph18_0.1 u18_0_12x1 18 reps18_0 :=
    close reps18_0 [x13,x16,x22,x24,x26,x37,x44,x50,x59,x62,x31,x32,x33,x35,x38,x39,x41,x45,x46,x47,x48,x51,x52,x53,x56,x60] [867140421923456375765753066569909, 867140421923456375765753066569908, 867140421923456375765753066569936, 867140421923456375765753066569935, 867140421923456375765753066569921, 867140421923456375765753066569920, 946150711429789755855151720562913, 946150711429789755855151720562912, 946150711429789755855151720562911, 946150711429789755855151720562910] sub18_0 (by decide +kernel)
  private theorem end18_0_12x2x0 : Remainder graph18_0.1 u18_0_12x2x0 18 reps18_0 :=
    close reps18_0 [x16,x22,x24,x26,x35,x37,x32,x33,x36,x44,x39,x41,x43,x53,x57,x60,x63,x59,x62,x65,x51,x52,x54,x56,x61] [867140421923456375765753066569774, 867140421923456375765753066569734, 867240617602045511574748941139978, 867239457032151876882195477577803, 867141582493350010458306530132049, 867140421923456375765753066569763, 867240617602045511574748941139977, 867141582493350010458306530131989] sub18_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_0_12x2x1 : Remainder graph18_0.1 u18_0_12x2x1 18 reps18_0 :=
    close reps18_0 [x12,x22,x23,x44,x30,x39,x41,x35,x48,x53,x57,x60,x37,x50,x59,x62,x31,x32,x45,x46,x47,x51,x52] [867240617602045511574748941139981, 867141582493350010458306530132018, 867240617602045511574748941140017, 867140421923456375765753066569811, 867240617602045511574748941140015, 867141582493350010458306530131988, 867141582493350010458306530132021, 867140421923456375765753066569729] sub18_0 (by decide +kernel)
  private theorem end18_0_12x2 : Remainder graph18_0.1 u18_0_12x2 18 reps18_0 := by
    apply split_at [x13]
    have h : ends graph18_0.1 u18_0_12x2 [x13] = [u18_0_12x2x0,u18_0_12x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_12x2x0,List.forall_mem_cons.mpr ⟨end18_0_12x2x1,(by simp)⟩⟩
  theorem end18_0_12 : Remainder graph18_0.1 s18_0_12 18 reps18_0 := by
    apply split_at [x11]
    have h : ends graph18_0.1 s18_0_12 [x11] = [u18_0_12x0,u18_0_12x1,u18_0_12x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_12x0,List.forall_mem_cons.mpr ⟨end18_0_12x1,List.forall_mem_cons.mpr ⟨end18_0_12x2,(by simp)⟩⟩⟩
  theorem end18_0_13 : Remainder graph18_0.1 s18_0_13 18 reps18_0 :=
    close reps18_0 [x17,x11,x13,x12,x14,x22,x26,x21,x23,x39] [] sub18_0 (by decide +kernel)
  theorem end18_0_14 : Remainder graph18_0.1 s18_0_14 18 reps18_0 :=
    close reps18_0 [x40,x11,x13,x17,x12,x14,x22,x26,x21,x23,x39,x30,x51,x54,x32,x45,x56,x58,x33,x61,x49] [867240617602045511574748941140197, 867239457032151876882195477577956, 867239457032151876882195477577858, 867240617602045511574748941140130] sub18_0 (by decide +kernel)
  theorem end18_0_15 : Remainder graph18_0.1 s18_0_15 18 reps18_0 :=
    close reps18_0 [x43,x11,x13,x17,x12,x14,x22,x26,x21,x23,x39,x30,x51,x54,x32,x45,x56,x58,x33,x46,x61] [867140421923456375765753066569951, 867239457032151876882195477577953, 867239457032151876882195477577839, 867240617602045511574748941140078] sub18_0 (by decide +kernel)
  theorem end18_0_16 : Remainder graph18_0.1 s18_0_16 18 reps18_0 :=
    close reps18_0 [x17,x11,x13,x12,x14,x22,x26,x21,x23,x39] [] sub18_0 (by decide +kernel)
  theorem end18_0_17 : Remainder graph18_0.1 s18_0_17 18 reps18_0 :=
    close reps18_0 [x39,x11,x13,x17,x12,x14,x22,x26,x21,x23,x43,x30,x51,x52,x54,x32,x56,x58,x46,x36] [867140421923456375765753066569950, 867239457032151876882195477577952, 867239457032151876882195477577891, 867240617602045511574748941140099] sub18_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_0_18 : Remainder graph18_0.1 s18_0_18 18 reps18_0 :=
    close reps18_0 [x13,x11,x17,x12,x14,x22,x26,x21,x39,x40,x43,x51,x52] [] sub18_0 (by decide +kernel)
  theorem end18_0_19 : Remainder graph18_0.1 s18_0_19 18 reps18_0 :=
    close reps18_0 [x13,x11,x17,x12,x14,x22,x26,x21,x39,x40,x52] [] sub18_0 (by decide +kernel)
  private theorem end18_0_20x0 : Remainder graph18_0.1 u18_0_20x0 18 reps18_0 :=
    close reps18_0 [x11,x17,x18,x21,x24,x26,x27,x32,x33,x35,x36,x44,x39,x40,x41,x43,x55,x59,x62,x65,x51,x53,x54,x56,x58,x60,x61] [946051676321094254738709309554919, 946051676321094254738709309554918, 867141582493350010458306530132199, 867141582493350010458306530132198, 867141582493350010458306530132200, 946051676321094254738709309554920, 946051676321094254738709309554924, 946051676321094254738709309554922, 946051676321094254738709309554925, 946051676321094254738709309554926, 946051676321094254738709309554923, 946051676321094254738709309554921, 867239457032151876882195477577864, 867239457032151876882195477577865, 867239457032151876882195477577849, 867239457032151876882195477577848] sub18_0 (by decide +kernel)
  private theorem end18_0_20x1 : Remainder graph18_0.1 u18_0_20x1 18 reps18_0 :=
    close reps18_0 [x12,x11,x17,x21,x23,x24,x26,x44,x30,x39,x40,x41,x50,x55,x59,x62,x31,x32,x33,x35,x45,x46,x47,x48,x51,x53,x56,x57,x60] [867141582493350010458306530132151, 867141582493350010458306530132165, 867141582493350010458306530132180, 867141582493350010458306530132164, 867141582493350010458306530132150, 867141582493350010458306530132181, 867240617602045511574748941140183, 867240617602045511574748941140166, 867240617602045511574748941140167, 867240617602045511574748941140153, 867240617602045511574748941140182, 867240617602045511574748941140152, 867240617602045511574748941140133, 867240617602045511574748941140080, 867240617602045511574748941140081, 867240617602045511574748941140132] sub18_0 (by decide +kernel)
  private theorem end18_0_20x2x0 : Remainder graph18_0.1 u18_0_20x2x0 18 reps18_0 :=
    close reps18_0 [x11,x12,x14,x21,x24,x62,x56,x60,x44,x30,x38,x39,x40,x50,x55,x31,x32,x33,x35,x45,x46,x51] [867240617602045511574748941140206, 867240617602045511574748941140204, 867240617602045511574748941140201, 867240617602045511574748941140203, 867240617602045511574748941140202, 867240617602045511574748941140205, 867141582493350010458306530132209, 867141582493350010458306530132208, 946051676321094254738709309554927, 946051676321094254738709309554928, 867141582493350010458306530132207, 946051676321094254738709309554929, 867239457032151876882195477577797, 867239457032151876882195477577796, 867140421923456375765753066569761, 867140421923456375765753066569762] sub18_0 (by decide +kernel)
  private theorem end18_0_20x2x1x0 : Remainder graph18_0.1 u18_0_20x2x1x0 18 reps18_0 :=
    close reps18_0 [x18,x24,x62,x56,x61,x30,x35,x32,x33,x36,x44,x39,x40,x43,x53,x57,x55] [867140421923456375765753066569863, 867140421923456375765753066569846, 867140421923456375765753066569847, 867140421923456375765753066569899, 867140421923456375765753066569862, 867140421923456375765753066569898] sub18_0 (by decide +kernel)
  private theorem end18_0_20x2x1x1 : Remainder graph18_0.1 u18_0_20x2x1x1 18 reps18_0 :=
    close reps18_0 [x18,x21,x62,x47,x56,x44,x30,x38,x39,x40,x48,x53,x57,x50,x55,x59,x31,x33] [867240617602045511574748941140195, 867140421923456375765753066569948, 867240617602045511574748941140186, 867140421923456375765753066569949, 867240617602045511574748941140187, 867240617602045511574748941140194] sub18_0 (by decide +kernel)
  private theorem end18_0_20x2x1 : Remainder graph18_0.1 u18_0_20x2x1 18 reps18_0 := by
    apply split_at [x11]
    have h : ends graph18_0.1 u18_0_20x2x1 [x11] = [u18_0_20x2x1x0,u18_0_20x2x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_20x2x1x0,List.forall_mem_cons.mpr ⟨end18_0_20x2x1x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_0_20x2 : Remainder graph18_0.1 u18_0_20x2 18 reps18_0 := by
    apply split_at [x26]
    have h : ends graph18_0.1 u18_0_20x2 [x26] = [u18_0_20x2x0,u18_0_20x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_20x2x0,List.forall_mem_cons.mpr ⟨end18_0_20x2x1,(by simp)⟩⟩
  theorem end18_0_20 : Remainder graph18_0.1 s18_0_20 18 reps18_0 := by
    apply split_at [x13]
    have h : ends graph18_0.1 s18_0_20 [x13] = [u18_0_20x0,u18_0_20x1,u18_0_20x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_20x0,List.forall_mem_cons.mpr ⟨end18_0_20x1,List.forall_mem_cons.mpr ⟨end18_0_20x2,(by simp)⟩⟩⟩
  theorem end18_0_21 : Remainder graph18_0.1 s18_0_21 18 reps18_0 :=
    close reps18_0 [x26,x13,x16,x17,x12,x14,x22,x24,x21,x39,x40,x30,x54,x32,x45,x56,x58,x33,x61,x49] [946051676321094254738709309554693, 946052836890987889431262773116934] sub18_0 (by decide +kernel)
  theorem end18_0_22 : Remainder graph18_0.1 s18_0_22 18 reps18_0 :=
    close reps18_0 [x13,x16,x17,x12,x14,x22,x24,x26,x21,x39,x43,x54,x32,x45,x56,x58,x33,x46,x61,x36] [946052836890987889431262773116932, 946051676321094254738709309554691, 946051676321094254738709309554689, 946051676321094254738709309554690] sub18_0 (by decide +kernel)
  theorem end18_0_23 : Remainder graph18_0.1 s18_0_23 18 reps18_0 :=
    close reps18_0 [x13,x16,x17,x12,x14,x22,x24,x26,x21,x23,x39,x43,x52] [] sub18_0 (by decide +kernel)
  theorem end18_0_24 : Remainder graph18_0.1 s18_0_24 18 reps18_0 :=
    close reps18_0 [x13,x16,x17,x12,x14,x22,x24,x26,x21,x23,x39,x43,x52,x54,x32,x56,x58,x33,x36] [946051676321094254738709309554688, 946051676321094254738709309554695] sub18_0 (by decide +kernel)
  theorem end18_0_25 : Remainder graph18_0.1 s18_0_25 18 reps18_0 :=
    close reps18_0 [x13,x16,x17,x12,x22,x24,x26,x21,x23,x39,x40,x43,x52] [] sub18_0 (by decide +kernel)
  private theorem end18_0_26x0x0 : Remainder graph18_0.1 u18_0_26x0x0 18 reps18_0 :=
    close reps18_0 [x17,x21,x22,x23,x24,x26,x33,x31,x32,x35,x44,x38,x39,x41,x59,x51,x56,x57,x50,x55,x62,x45,x48,x53] [946052836890987889431262773117000, 946052836890987889431262773117001, 946052836890987889431262773117003, 946052836890987889431262773117002] sub18_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_0_26x0x1 : Remainder graph18_0.1 u18_0_26x0x1 18 reps18_0 :=
    close reps18_0 [x18,x21,x22,x26,x24,x27,x33,x32,x35,x36,x41,x44,x39,x43,x59,x51,x57,x58,x62,x60,x61,x55,x53,x54] [946052836890987889431262773116997, 946052836890987889431262773116996, 946052836890987889431262773116993, 946052836890987889431262773116994, 946052836890987889431262773116992, 946052836890987889431262773116999, 946052836890987889431262773116998, 946052836890987889431262773116995] sub18_0 (by decide +kernel)
  private theorem end18_0_26x0x2 : Remainder graph18_0.1 u18_0_26x0x2 18 reps18_0 :=
    close reps18_0 [x17,x21,x22,x27,x24,x26,x33,x35,x32,x36,x44,x39,x41,x43,x59,x51,x56,x58,x53,x60,x63,x55,x65] [946052836890987889431262773116990, 946052836890987889431262773116991, 946052836890987889431262773116989, 946052836890987889431262773116987, 946052836890987889431262773116988, 946052836890987889431262773116986] sub18_0 (by decide +kernel)
  private theorem end18_0_26x0 : Remainder graph18_0.1 u18_0_26x0 18 reps18_0 := by
    apply split_at [x16]
    have h : ends graph18_0.1 u18_0_26x0 [x16] = [u18_0_26x0x0,u18_0_26x0x1,u18_0_26x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_26x0x0,List.forall_mem_cons.mpr ⟨end18_0_26x0x1,List.forall_mem_cons.mpr ⟨end18_0_26x0x2,(by simp)⟩⟩⟩
  private theorem end18_0_26x1x0 : Remainder graph18_0.1 u18_0_26x1x0 18 reps18_0 :=
    close reps18_0 [x17,x21,x22,x23,x24,x26,x30,x31,x32,x35,x44,x39,x41,x59,x46,x51,x56,x57,x50,x55,x45,x47,x48,x53] [946052836890987889431262773116984, 946052836890987889431262773116985, 946052836890987889431262773116983, 946052836890987889431262773116980, 946052836890987889431262773116979, 946052836890987889431262773116982, 946052836890987889431262773116981, 946052836890987889431262773116978] sub18_0 (by decide +kernel)
  private theorem end18_0_26x1x1 : Remainder graph18_0.1 u18_0_26x1x1 18 reps18_0 :=
    close reps18_0 [x16,x21,x22,x27,x23,x24,x30,x31,x32,x33,x44,x39,x41,x48,x53,x57,x60,x50,x55,x59,x62,x45,x47] [946052836890987889431262773116972, 946052836890987889431262773116973, 946052836890987889431262773116976, 946052836890987889431262773116977, 946052836890987889431262773116974, 946052836890987889431262773116975, 946052836890987889431262773116969, 946052836890987889431262773116970, 946052836890987889431262773116968, 946052836890987889431262773116971] sub18_0 (by decide +kernel)
  private theorem end18_0_26x1 : Remainder graph18_0.1 u18_0_26x1 18 reps18_0 := by
    apply split_at [x12]
    have h : ends graph18_0.1 u18_0_26x1 [x12] = [u18_0_26x1x0,u18_0_26x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_26x1x0,List.forall_mem_cons.mpr ⟨end18_0_26x1x1,(by simp)⟩⟩
  private theorem end18_0_26x2 : Remainder graph18_0.1 u18_0_26x2 18 reps18_0 :=
    close reps18_0 [x26,x12,x16,x18,x22,x21,x24,x44,x30,x39,x43,x62,x56,x60,x61,x55,x59,x65,x32,x33,x35,x36,x51,x53,x54,x57,x58,x63] [946052836890987889431262773116956, 946052836890987889431262773116962, 946052836890987889431262773116961, 946052836890987889431262773116959, 946052836890987889431262773116957, 946052836890987889431262773116958, 946052836890987889431262773116960, 946052836890987889431262773116964, 946052836890987889431262773116967, 946052836890987889431262773116966, 946052836890987889431262773116965, 946052836890987889431262773116963] sub18_0 (by decide +kernel)
  theorem end18_0_26 : Remainder graph18_0.1 s18_0_26 18 reps18_0 := by
    apply split_at [x13]
    have h : ends graph18_0.1 s18_0_26 [x13] = [u18_0_26x0,u18_0_26x1,u18_0_26x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_26x0,List.forall_mem_cons.mpr ⟨end18_0_26x1,List.forall_mem_cons.mpr ⟨end18_0_26x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_0_27 : Remainder graph18_0.1 s18_0_27 18 reps18_0 :=
    close reps18_0 [x26,x12,x16,x17,x13,x14,x21,x24,x22,x23,x32,x30,x31,x54,x56,x58,x40,x46,x61,x43,x49] [946052836890987889431262773117009, 946150711429789755855151720562764, 946150711429789755855151720562775, 946150711429789755855151720562770] sub18_0 (by decide +kernel)
  theorem end18_0_28 : Remainder graph18_0.1 s18_0_28 18 reps18_0 :=
    close reps18_0 [x12,x16,x17,x21,x24,x26,x22,x23,x32,x30,x31,x51,x54,x39,x58,x40,x46,x61,x43,x49] [946150711429789755855151720562772, 946052836890987889431262773117006, 946052836890987889431262773117014, 946052836890987889431262773117017] sub18_0 (by decide +kernel)
  theorem end18_0_29 : Remainder graph18_0.1 s18_0_29 18 reps18_0 :=
    close reps18_0 [x36,x12,x16,x17,x21,x24,x26,x51,x54,x39,x45,x58,x40,x46,x61] [946052836890987889431262773117008, 946052836890987889431262773117013, 946150711429789755855151720562773, 946150711429789755855151720562768] sub18_0 (by decide +kernel)
  theorem end18_0_30 : Remainder graph18_0.1 s18_0_30 18 reps18_0 :=
    close reps18_0 [x26,x12,x16,x17,x13,x14,x21,x24,x36,x51,x54,x56,x40,x46,x61] [946052836890987889431262773117007, 946150711429789755855151720562765, 946150711429789755855151720562776, 946150711429789755855151720562771] sub18_0 (by decide +kernel)
  private theorem end18_0_31x0 : Remainder graph18_0.1 u18_0_31x0 18 reps18_0 :=
    close reps18_0 [x22,x16,x17,x18,x21,x24,x26,x37,x32,x35,x44,x39,x40,x43,x59,x62,x51,x52,x53,x56,x57,x58,x60,x61,x63] [946051676321094254738709309554701, 946051676321094254738709309554703, 946051676321094254738709309554714, 946051676321094254738709309554702, 946051676321094254738709309554710, 946051676321094254738709309554711, 946051676321094254738709309554700, 946051676321094254738709309554698, 946051676321094254738709309554699, 946051676321094254738709309554715, 946051676321094254738709309554696, 946051676321094254738709309554712] sub18_0 (by decide +kernel)
  private theorem end18_0_31x1 : Remainder graph18_0.1 u18_0_31x1 18 reps18_0 :=
    close reps18_0 [x13,x17,x21,x22,x23,x24,x26,x37,x30,x32,x44,x50,x59,x62,x38,x39,x45,x47,x51,x57] [946051676321094254738709309554707, 946051676321094254738709309554697] sub18_0 (by decide +kernel)
  private theorem end18_0_31x2 : Remainder graph18_0.1 u18_0_31x2 18 reps18_0 :=
    close reps18_0 [x13,x16,x17,x21,x27,x22,x24,x26,x37,x30,x32,x36,x53,x57,x60,x63,x44,x59,x62,x65,x39,x40,x43,x51,x52,x58] [946051676321094254738709309554704, 946051676321094254738709309554713, 946051676321094254738709309554705, 946051676321094254738709309554706, 946051676321094254738709309554709, 946051676321094254738709309554708] sub18_0 (by decide +kernel)
  theorem end18_0_31 : Remainder graph18_0.1 s18_0_31 18 reps18_0 := by
    apply split_at [x12]
    have h : ends graph18_0.1 s18_0_31 [x12] = [u18_0_31x0,u18_0_31x1,u18_0_31x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_0_31x0,List.forall_mem_cons.mpr ⟨end18_0_31x1,List.forall_mem_cons.mpr ⟨end18_0_31x2,(by simp)⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_0_0 : Remainder graph18_0.1 s18_0_32 18 reps18_0 := by
    apply branch18_0_0
    unfold kids18_0_0
    exact List.forall_mem_cons.mpr ⟨end18_0_6,List.forall_mem_cons.mpr ⟨end18_0_7,List.forall_mem_cons.mpr ⟨end18_0_8,List.forall_mem_cons.mpr ⟨end18_0_9,List.forall_mem_cons.mpr ⟨end18_0_10,List.forall_mem_cons.mpr ⟨end18_0_11,(by simp)⟩⟩⟩⟩⟩⟩
  private theorem joined18_0_1 : Remainder graph18_0.1 s18_0_33 18 reps18_0 := by
    apply branch18_0_1
    unfold kids18_0_1
    exact List.forall_mem_cons.mpr ⟨end18_0_13,List.forall_mem_cons.mpr ⟨end18_0_14,List.forall_mem_cons.mpr ⟨end18_0_15,List.forall_mem_cons.mpr ⟨end18_0_16,List.forall_mem_cons.mpr ⟨end18_0_17,List.forall_mem_cons.mpr ⟨end18_0_18,List.forall_mem_cons.mpr ⟨end18_0_19,(by simp)⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_0_2 : Remainder graph18_0.1 s18_0_34 18 reps18_0 := by
    apply branch18_0_2
    unfold kids18_0_2
    exact List.forall_mem_cons.mpr ⟨end18_0_21,List.forall_mem_cons.mpr ⟨end18_0_22,List.forall_mem_cons.mpr ⟨end18_0_23,List.forall_mem_cons.mpr ⟨end18_0_24,List.forall_mem_cons.mpr ⟨end18_0_25,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_0_3 : Remainder graph18_0.1 s18_0_35 18 reps18_0 := by
    apply branch18_0_3
    unfold kids18_0_3
    exact List.forall_mem_cons.mpr ⟨end18_0_27,List.forall_mem_cons.mpr ⟨end18_0_28,List.forall_mem_cons.mpr ⟨end18_0_29,List.forall_mem_cons.mpr ⟨end18_0_30,(by simp)⟩⟩⟩⟩
  private theorem joined18_0_4 : Remainder graph18_0.1 s18_0_36 18 reps18_0 := by
    apply branch18_0_4
    unfold kids18_0_4
    exact List.forall_mem_cons.mpr ⟨end18_0_0,List.forall_mem_cons.mpr ⟨end18_0_1,List.forall_mem_cons.mpr ⟨end18_0_2,List.forall_mem_cons.mpr ⟨end18_0_3,List.forall_mem_cons.mpr ⟨end18_0_4,List.forall_mem_cons.mpr ⟨end18_0_5,List.forall_mem_cons.mpr ⟨joined18_0_0,List.forall_mem_cons.mpr ⟨end18_0_12,List.forall_mem_cons.mpr ⟨joined18_0_1,List.forall_mem_cons.mpr ⟨end18_0_20,List.forall_mem_cons.mpr ⟨joined18_0_2,List.forall_mem_cons.mpr ⟨end18_0_26,List.forall_mem_cons.mpr ⟨joined18_0_3,List.forall_mem_cons.mpr ⟨end18_0_31,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_0 : Pack.Checked graph18_0.1 18 reps18_0 :=
  Orchard.Stage.finish joined18_0_4
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_0LLLL : passes 18 ((((reps18_0.take 121).take 60).take 30).take 15) = true := by decide +kernel
  private theorem good18_0LLLR : passes 18 ((((reps18_0.take 121).take 60).take 30).drop 15) = true := by decide +kernel
  private theorem good18_0LLL : passes 18 (((reps18_0.take 121).take 60).take 30) = true := divide 15 good18_0LLLL good18_0LLLR
  private theorem good18_0LLRL : passes 18 ((((reps18_0.take 121).take 60).drop 30).take 15) = true := by decide +kernel
  private theorem good18_0LLRR : passes 18 ((((reps18_0.take 121).take 60).drop 30).drop 15) = true := by decide +kernel
  private theorem good18_0LLR : passes 18 (((reps18_0.take 121).take 60).drop 30) = true := divide 15 good18_0LLRL good18_0LLRR
  private theorem good18_0LL : passes 18 ((reps18_0.take 121).take 60) = true := divide 30 good18_0LLL good18_0LLR
  private theorem good18_0LRLL : passes 18 ((((reps18_0.take 121).drop 60).take 30).take 15) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_0LRLR : passes 18 ((((reps18_0.take 121).drop 60).take 30).drop 15) = true := by decide +kernel
  private theorem good18_0LRL : passes 18 (((reps18_0.take 121).drop 60).take 30) = true := divide 15 good18_0LRLL good18_0LRLR
  private theorem good18_0LRRL : passes 18 ((((reps18_0.take 121).drop 60).drop 30).take 15) = true := by decide +kernel
  private theorem good18_0LRRR : passes 18 ((((reps18_0.take 121).drop 60).drop 30).drop 15) = true := by decide +kernel
  private theorem good18_0LRR : passes 18 (((reps18_0.take 121).drop 60).drop 30) = true := divide 15 good18_0LRRL good18_0LRRR
  private theorem good18_0LR : passes 18 ((reps18_0.take 121).drop 60) = true := divide 30 good18_0LRL good18_0LRR
  private theorem good18_0L : passes 18 (reps18_0.take 121) = true := divide 60 good18_0LL good18_0LR
  private theorem good18_0RLLL : passes 18 ((((reps18_0.drop 121).take 60).take 30).take 15) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_0RLLR : passes 18 ((((reps18_0.drop 121).take 60).take 30).drop 15) = true := by decide +kernel
  private theorem good18_0RLL : passes 18 (((reps18_0.drop 121).take 60).take 30) = true := divide 15 good18_0RLLL good18_0RLLR
  private theorem good18_0RLRL : passes 18 ((((reps18_0.drop 121).take 60).drop 30).take 15) = true := by decide +kernel
  private theorem good18_0RLRR : passes 18 ((((reps18_0.drop 121).take 60).drop 30).drop 15) = true := by decide +kernel
  private theorem good18_0RLR : passes 18 (((reps18_0.drop 121).take 60).drop 30) = true := divide 15 good18_0RLRL good18_0RLRR
  private theorem good18_0RL : passes 18 ((reps18_0.drop 121).take 60) = true := divide 30 good18_0RLL good18_0RLR
  private theorem good18_0RRLL : passes 18 ((((reps18_0.drop 121).drop 60).take 30).take 15) = true := by decide +kernel
  private theorem good18_0RRLR : passes 18 ((((reps18_0.drop 121).drop 60).take 30).drop 15) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_0RRL : passes 18 (((reps18_0.drop 121).drop 60).take 30) = true := divide 15 good18_0RRLL good18_0RRLR
  private theorem good18_0RRRL : passes 18 ((((reps18_0.drop 121).drop 60).drop 30).take 15) = true := by decide +kernel
  private theorem good18_0RRRR : passes 18 ((((reps18_0.drop 121).drop 60).drop 30).drop 15) = true := by decide +kernel
  private theorem good18_0RRR : passes 18 (((reps18_0.drop 121).drop 60).drop 30) = true := divide 15 good18_0RRRL good18_0RRRR
  private theorem good18_0RR : passes 18 ((reps18_0.drop 121).drop 60) = true := divide 30 good18_0RRL good18_0RRR
  private theorem good18_0R : passes 18 (reps18_0.drop 121) = true := divide 60 good18_0RL good18_0RR
  private theorem good18_0 : passes 18 reps18_0 = true := divide 121 good18_0L good18_0R
end
theorem valid18_0 : ∀ k ∈ reps18_0, Packing (Keys.row 18 k) := sound good18_0
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_0 : List Nat := []
def set18_0_0 : List Pair := (Classify.Pack.Term.reps18_0.drop 0).zip [.a 0x918252013613547340aba4578f46b05687b0678b678b0 0x80020123 1 [0xc3017140b0801c20004248,0xe181008098202000004379],.s 0x11000000000010080000010c010400040000000000000204c00012000204560005,.s 0x120030010300330940081005020c0009060c2801560c440132093c00120c1829dc1100,.s 0x60003000300030012001204010621024000de21240000010200fc001200820d100110,.s 0x30003009102110813021304010401094208c20028080600ea01f4080000ea0dc20402,.s 0x10001800880c0000a3041000800904040c0000040001020012001203a248140317,.a 0x9182320146137455a37bab468b0836f84700346734670 0x100040126 9 [0xfe2011d0c08e84027c10004258,0xf180150800d830034280900804002020800007569,0x3a2004b0c0258400bc1000479a],.s 0x110006020600220012008304000053034400c8090c1100018a003c0882040040900703]
def set18_0_8 : List Pair := (Classify.Pack.Term.reps18_0.drop 8).zip [.a 0x918252013613547340aba4578f46b05678b0687b687b0 0x100000123 5 [0x61180ac0a00e4403021808f0806002023800007248,0x600c01c8400a410003379,0x840802b8200bc0000369a],.s 0x400120011001900000982041101d00104015200080002000a00fe0a88031841040330,.s 0x200000200090003000803020001020105480452002c0102010001fe0000007201de1330,.s 0x200020003010b0202000a00010400044a05c6002c010204120072000000f805481124,.s 0x100000011000004000801001100800a00010000060006052200560082001241580001,.a 0x9182320148137455a38bab478b0736f74600346834680 0x100000125 7 [0x2847030c3012c200270a06ec40005256,0x3c0c04684022c10003579,0x12d140320804883000369a],.s 0x30110001409000200000900020302010005aa00160822015c0012081a01160323,.s 0x1002701210911001106090101034601080504081609e400da040a013204180232]
def set18_0_16 : List Pair := (Classify.Pack.Term.reps18_0.drop 16).zip [.s 0x1100000007002200030001000020000000015a0004000001cc0406000a080a01960005,.s 0x11000a000000000980000000030002040201b209080400008c0400000200160234,.s 0x100150002041809090201001100020102040005b8090e00e00948001800e800841221,.s 0x110012020f000a000202000c00100004c800081802000204300012000802860026,.s 0x2010000220021082101820400020208060178003a0c44119c0000009009ea411c0015,.a 0x9132820135147585a46bab378b0748f73600346834680 0x200020123 201 [0x6912400e9d41c0b9288c04fb285021712200fc3e0c052b98400d22010008246,0x1a44020063f400002579,0xc7e8400747c1000269a],.s 0x20012001104030003081000120c800804007a00d20100054e00040612097004880935,.s 0x500030003000300110041052204020000010200fc024000de2124001200120d100110]
def set18_0_24 : List Pair := (Classify.Pack.Term.reps18_0.drop 24).zip [.s 0x1011103030023020001000003000008400108014810ce00000070001801fa00160134,.s 0x200001000000830103180008080180010005920106018a088c0028029a10ba00181313,.s 0x2001000140284001202900c0209910904017200d20304010a000406120962401e0a27,.s 0x110012020f02000c00000a00021802000204fe100c0412001000120108020c0033,.s 0x421111004211000000090000000000101a21240042004201180000010000020005,.s 0x20018005a08000083040100210300048a00140a080022418200840502008a1005,.s 0x2200221000021a0002018200000822110404e8098002000020000a060a01d600821032,.s 0x300000100902520a0808010300100100420412001208000042008a000a04d609120001]
def set18_0_32 : List Pair := (Classify.Pack.Term.reps18_0.drop 32).zip [.a 0x9182620135134575b4688b0a7b3a67fa4600364736470 0x20000123 1 [],.s 0x3030102000a010900080302000203000050044001ca00580050010a0006044000560010,.s 0x500080100000a0001000b004100210000049200140348002201c60306094601880801,.s 0x2008301000003012311010001040000da01000012008a01d8140c010209ec0006,.s 0x230020000602000402000800020142018c041c1110010a0210110c000000ee0922,.s 0x20012000a02000883040109010140009c010800080002408a008e010205300231,.s 0x20001010a0003000200000001001404c401000112000a00580006041200fe0804,.s 0x3030008020c000304880408011005040446002802080028434c00880814018a0216]
def set18_0_40 : List Pair := (Classify.Pack.Term.reps18_0.drop 40).zip [.s 0x300011200100284010000000800002100580b28000a03400112013a00880114044c1327,.s 0x100180014080500130121000b09020d0a002000ce051205c405500006095000741516,.s 0x1000110800001200230002012208020b0200d6000405b00004060c0002007e0331,.s 0x10100020003420002050200020148002020ce05520102011e00060114017e1526,.s 0x10000030005000a108440c0400200406022020020900050400000a060082036e1116,.s 0x10b00120300002308000002012201120a0a01de0012058401360a0c081200740504,.s 0x110002001300010111000311010300080000de0100001401e0046e000a010401fc0103,.s 0x220052110500041203030000040840105c0508000403600422000a0100051e0130]
def set18_0_48 : List Pair := (Classify.Pack.Term.reps18_0.drop 48).zip [.s 0x8000200050007000701240904010a08840408000401f60404030c0004007e0333,.s 0x22006b12030003000400040300104a084e002c11040372000e00060802021c1125,.a 0x9132820134145785b38aa37b4b0867f84600364736470 0x80060123 5 [0x18801430002256,0x48204400002579,0x410031004860501000469a],.s 0x10000600110003020308020902000a001a00d8010400c4050000060192055a0813,.s 0x50018000508110011000209200900000000020116024005ce24240000081205440113,.s 0x3000092101300120020020110030302094600a801f8000600c2006800880142088c1036,.s 0x10012001201f20904010600220900010000ee0852110c01280a000250013a1001,.s 0x1400180003000000730007002609120800088001ca0a0001c610000306000600260104]
def set18_0_56 : List Pair := (Classify.Pack.Term.reps18_0.drop 56).zip [.s 0x80003000300030005000609020002000200fc000400de000400000a02004a0035,.s 0x80003000300030005000609020002000200fc000400de000400000a02008a0035,.s 0x10300000300000101000600050203000401c000480050011000ca0000025603080015,.s 0x500080000008300030005080409200106011c2104000402ea093e08060b86015a0527,.s 0x500080000040300030005002408000106011c21040004006a093e00060b16019a0527,.s 0x40005112000100010100010002080401060144001201880184100c000001ee0011,.s 0x6000002030003010300000000002100540114202400120208016800000012002e0113,.a 0x9172320146135485a47ba37b6b0834f86700364736470 0xc0060000 21 [0x205015080460c0581003c10005258,0x9080360803800003569,0x10100481000289a]]
def set18_0_64 : List Pair := (Classify.Pack.Term.reps18_0.drop 64).zip [.s 0x10001400010001002000040904020601040902018800040206000400660735,.s 0x50000000202070006000702240324011200d62008000403ec0404020c0010063a0527,.s 0x500000002020700040005002400040112001020080004016c0404000a0010063c0527,.s 0x800201007000b000a000204221102081202d6000409a40404020c0010007e1133,.s 0x220028100500020880030a04220048020a02d0034201000404120c0c4600140303,.s 0x300080203000b000a000204220112021002ce000a08820136020c0100007e0414,.s 0x200012004000101101090211000200000005c201000042000c0000000c0056212c0105,.s 0x100020101300020944050400021102041202be054601240104000a0010007e1331]
def set18_0_72 : List Pair := (Classify.Pack.Term.reps18_0.drop 72).zip [.s 0xa00080309000200e101030402044a010802cc004008040140000c094000aa0231,.s 0x30a0080020a100a0022100304020042054002dc00060500004c0088014208880322,.s 0x200002004111001022000200000201090000c0010608080002006c0006005401d41000,.s 0x5003000d0111b022109010100051209040422024608c605c2103410000284002e1133,.s 0x10008002204930012080708000a41010405de00040804007848420862098200da0531,.s 0x10010003304120012000208050310080400da00040804007200980862031200d20032,.a 0x917232014513548807aba3457f56b07b3460364b364b0 0xe0020000 140 [0x39000001268,0x4000001589,0x143002c200a0100880000469a],.s 0x402000200060200030100080220000000f801060300000000060006002411ea0206]
def set18_0_80 : List Pair := (Classify.Pack.Term.reps18_0.drop 80).zip [.s 0x2000000408000000080000002210810022000241100300050001821106049609980a0f,.s 0x220400100301090603110a001001000d60034a040e01460024002a0012001e1313,.s 0x200800648008a14090028180300620442050a60ba0a00011008d8020a040641f80306,.s 0x1000202020006020300100001030104c201c60524010a007201d20462012405d21110,.s 0x2030a0008030a0022000202200450044001c80242051000220228050600680114,.s 0x280042004800020c00080200020530218c050201122810010005120002132c,.a 0x9182620134135475a46ba67b880746f7b300364b364b0 0x100040000 23 [0x248a06244009010188040668603e800006258,0x900600e02000239a,0x4884058410002579],.s 0x8002000810002020308020021000a002001d403020800404a0a0c0984008e1023]
def set18_0_88 : List Pair := (Classify.Pack.Term.reps18_0.drop 88).zip [.s 0x2030001002209000013030000010508007a00020152001a009208280006000a1437,.a 0x9182520134135473607b6a4b5a57b8f584004b784b780 0x120020123 7 [0x591807e45033d1003343011a08022810006268,0x580402600000239a,0xb42009004022800003679],.s 0x110014001d001400051120090c1800004000020c21050002d1013a00000001001a0905,.s 0x120000240048000000290808240000060402046905010400010000100081051a00a0,.s 0x10003000000114000008050904080004080100040000100088010400100860000608ae,.a 0x9182324051130470678b8a457f7b30b456a3465a465a3 0xe0000132 33 [0x50901b080368702986010c5036c401fc300a8200d010009268,0x5460164501bc40024300c0200381000679a],.s 0x1400120018001d0a0c1800000609200150030302e10004062100360000000105080227,.s 0x1040010041c028400000184042c093005900300001102050071042a0a9800e800020b90]
def set18_0_96 : List Pair := (Classify.Pack.Term.reps18_0.drop 96).zip [.s 0x10001400110014014408000500000404e0000006000c400001011000100041010e208a,.s 0x1180021020400000000000604020900028900050430112e001109190498000c,.s 0x60000009100000014000108000624000a0b40202100010089051808110c8801800028,.s 0x30000009402110815021104000404081a09420028080502e8012c080100e80596018a,.s 0x30002001002110405040100080014000008c30028080500e1002e0119006900880088,.a 0x9172324051130488b057f06716b3a4b457a3475a475a3 0x80000132 7 [0x88404000002268,0x12180508040201000004569],.s 0x30002001000050009001104000400000e08c20421000400e0052601180a480100002b,.s 0x10500110005000000000024010e0100001109000099003c02000a190108011c]
def set18_0_104 : List Pair := (Classify.Pack.Term.reps18_0.drop 104).zip [.s 0x50900000c002c000d0044000c0450241e0a0106000050069105020809020900880106,.s 0x300000c000005850408000004140202002100050220101800100081001e0181,.s 0x1400000305002c000d1400000c0414015403030421000402a8112008090009009c002a,.s 0xc0000000c03000001018c0428040a141401030021000510a9111a021106890098001e,.s 0xc0309000c000c0064000c000c0504000208210004042110220000000000160129,.s 0x80004000c0000000d0008002c000a140c0200081101011080010002010671009a00b0,.s 0x40000015000810c050105092400840170021220010b404085001200000979000e2906,.s 0x50011000300410005090509000006005200032089004504ec001e000000000102200b]
def set18_0_112 : List Pair := (Classify.Pack.Term.reps18_0.drop 112).zip [.s 0x304070a0000140225000601260132001102ec031106890c0c0619011104980a9c,.s 0x30014022504050a00000a00120126030004ec001406a5080a0a19011105880094,.s 0x5030c09000000001401240404000a00580301084800511005003e00100200000600ad,.s 0x5030000000006000000010000001c00120302044d005102040412000002000116012e,.s 0x4004311210041180500040100000010ce2200000c08501241080c00110261018c0908,.s 0x400000006010100000005020c010000c003420405000100840014001800d000000226,.s 0x140001040304280905000100200000052800030e29210100c4040a001100d80182012a,.a 0x91526240811304734b6aa45b7f468056b780678b678b0 0x20000132 1 [0xc20001235,0x3080c1000289a]]
def set18_0_120 : List Pair := (Classify.Pack.Term.reps18_0.drop 120).zip [.s 0x100010011200100005190000060904042202000a68110006c000040008007800060989,.s 0xa040b000c0201000601020430030306cd00090480040400190081038c0881,.s 0x10004002201440c05020008000224101602c00800000400650012000000f80506002e,.s 0x90100460904000f14410621010c032400d800cb0800004524c4042e140003e002100a2c,.a 0x9152324081130470678b846a5a37b4f7b503456b456b3 0x1e0000132 114 [0x3d20d00ab80c0066b4b0230d4a001a14902ace080073b0701755460030145004dc04000a256,0x1e90a0055c0900335c801186c7000d0c601567050039d8400baac300180c20026e01000a69a,0x32f0a006990900716c80155147001d20601a9885004e38400fa243002ce42003c181000a789],.s 0x1004221042409010c000100001106052805030811004902cd100c001120c1028e0220,.a 0x917282405113048347aba4578f46b05678b0687b687b0 0x100000132 2 [0x6848074200560e03b060110280ba1000806010820008236,0x20c60072281111001c86023c20005359,0x13c6005a28097100168601242000569a],.s 0x50000041d0004080d000500240022012403030600000506e900180009081001880001]
def set18_0_128 : List Pair := (Classify.Pack.Term.reps18_0.drop 128).zip [.s 0xa00190011000c000c000604040c22000300590a00040000360008090901100880,.s 0x1200180024000d0c00000a05040402090306d000050429110a00010101009c028a,.s 0x1100030000017100110a05030604020020094100c40a5104c0001200100c0004062889,.s 0x210012000309100a4406060c220102064104cc0a050cad001c00010401019c0982,.s 0x1030c040100030001012500040106098e0000085c055400e8041600890010019803a6,.s 0x403020124050608150010030a003000360249045009510a00002e061104f901980528,.a 0x915262408113047346aba4567f48b056b780687b687b0 0x20020132 1 [0xc0000189a],.a 0x91526240811304734a6bab56756478f48b00687b687b0 0x40060000 1 [0x50806081400003235,0x101000189a]]
def set18_0_136 : List Pair := (Classify.Pack.Term.reps18_0.drop 136).zip [.s 0x4000000042a05280c090014005000560432020018810000044405020a1906b0018c008c,.s 0x40400001100100844010c054400140030040002010040000400040a1806f80502200e,.s 0x100000400260024080002000014008410dc028208000001000104300a1800780416002a,.s 0x5000600060005000103120014000c00491809000500a9001a020002010012040c,.a 0x91823240511304706b78736abf64508b4a534a5b4a5b3 0x80020132 2 [0x41c088a018401c180d08030200c00007268,0x210028400810003579,0x14400418080804820080000569a],.s 0x21020303000404030504011206000a012c01430078015000c821220020122910840184,.a 0x91823240511304706b78736abf64508a4b534b5a4b5a3 0x40000132 1 [0x31008180c10003268],.s 0x1002300034003508140a0000000000148c0441040008010200113400690c28001c0123]
def set18_0_144 : List Pair := (Classify.Pack.Term.reps18_0.drop 144).zip [.s 0x200030000010c06050109010c0546050c05d00009001106d9011e0159033000020a0a,.s 0x20010000c0011060c00090814140c040c06c300210100061000240270032100800109,.a 0x91728240511304834a7ba57b85b468f467006b786b780 0x180020000 140 [0x50c040240e18071b08034702000a000005236,0x7b80c033d84003bc10003359,0x12690c07c604008b81000369a],.s 0x40012000c000c02000c14042e09200424022200680101060000220371002104840323,.s 0x20034000000300404088000220c800498082202500b000201100809380c89019e098e,.s 0x10c0005020000000000013205040021040903000480003e0319002004140b85,.a 0x917232405113048807b5f06b1b3a47a46573456745673 0x80000132 7 [0x104010181108068202000005268,0x508088203400003569],.s 0x70100040000140011080500100630040c03412421080500e80118007806200002008d]
def set18_0_152 : List Pair := (Classify.Pack.Term.reps18_0.drop 152).zip [.s 0x50004040000000008008104400414004a00022000000400700002021900a1018800af,.s 0x100005040000000000010800080800040000010000052c00180a08000402ad,.a 0x917232405113048807b5f06b1b374a745a63465a465a3 0x80000132 4 [0x10c028501620190c040403810006268,0xa20170c02040581000489a],.a 0x917232405113048807b5f06b1673a4745ab34b5a4b5a3 0x40000132 1 [0xa101000002569],.a 0x917232405113048807abf06b1b37457a4563465a465a3 0x60000000 16 [0x1c30201008202800004268,0x18200c100c0000369a],.s 0x109140209013904090c41010c0410204008030a21085004d1143008690038011c088c,.a 0x917232405113048807abf06b1b3745746a534a564a563 0x20040000 2 [0xc40001268,0xc20001589,0xc0000169a],.s 0x20906020c0008052d0044010c045c040802c20c28045004011102006803290090088e]
def set18_0_160 : List Pair := (Classify.Pack.Term.reps18_0.drop 160).zip [.s 0x400000205040000000185000e0428003001020430010102081134006806280010012a,.s 0x1030c022800000109056c0510000a010002030869085104c0110c0a69002100980525,.s 0x10045200420091082000440c240c820100000068e00600100d04020c0100a9008e0903,.s 0x800000003000301550055050601262102030300cc065100cc00120450002001002d89,.s 0x30011031300050a0500060104013200110268031106c8080e0a01000804080a84,.s 0x300050a0500110311000a001201040300046c001406e4080e060100010488008c,.s 0xc0821000500050131040c0104090c02030800080410e0000c0c390008001a03a4,.s 0xc0821000600140131020c000c000c0089080008041028000c0c390300001a0020]
def set18_0_168 : List Pair := (Classify.Pack.Term.reps18_0.drop 168).zip [.s 0x600000005000400050004000c0114001402010c09000500690812020900090088020a,.s 0xa00030001001100250600010601000141001d050502ed080600090009008e0203,.s 0x40100000000000404000500440120010000000200000400690010027000210184092b,.s 0x40001000000000400000501200024010000000200000400e10010027000110184092b,.s 0x1010304240082040400810c440304010603890009000c0269083008690521018e040d,.s 0x5000600060005000103120014000c00891809000500690812020003000012040c,.s 0x110000051200400020000400040c06004205032670004111311008000402040006008b,.s 0x410328000a12080135190005120402004108a80a590008110c000404400104048a]
def set18_0_176 : List Pair := (Classify.Pack.Term.reps18_0.drop 176).zip [.s 0x3000001111000003000804030010040408004200110040014010100008008000022084,.s 0x10000c0000011201091208001209200808000104600a111408021a0004045005360c8e,.s 0x100000c030000040404002400100082009602030865054900110118008c0810000600a8,.s 0x21000000451205110100040004210a00060000084500190258011000040a05002800a9,.s 0x210015000311060614002401041424000409c00405001900e9100805040281001808a2,.s 0x21001400c11105120c092011040f0014c800410400001008e810021404000500080aad,.s 0x14001004010003080000120008090a030000c9000404e500000009010400920224,.s 0x14000804030c2400120c02003a00300002211104cb0305012902040001091503880883]
def set18_0_184 : List Pair := (Classify.Pack.Term.reps18_0.drop 184).zip [.a 0x9172526081130453567b6b47aa48b5f57800478b478b0 0x1400a0000 49 [0x404602000a065d1009f41807ec20005234,0x3e20808d80000239a,0x1e018045c20002689],.s 0x60c05001104200018002a00280311040b030505650402060501000080081d,.s 0x1400140018041d0808180000000052092a03030008000404210136000501000194022e,.s 0xc00441028002404021062180000aa050a000342d10000010102200a84000003060210,.s 0x104001c001401250c0b088804100008085a0900444900040079111000890945039800a6,.s 0xc000c00000009000a04c300120022000a030302c800050c21021800000d0003060001,.s 0xc001200200c000208001200240120030300e00a0900210218000c080000060908,.s 0x10001000304030004030400060100000a000206f9001801c80202000500c405be0404]
def set18_0_192 : List Pair := (Classify.Pack.Term.reps18_0.drop 192).zip [.s 0x2002101191103140406000008030c000009c00005001100700210000408d100100284,.s 0x20005010901050400030400000208094601c0140100110271031a000d08d400ac0389,.s 0x50008030000050000040c000c050200560101041100010278010000090a0409920027,.s 0x1000020032503000004000100060000008a010208751151003001061205005408b20021,.s 0x800010084001208810c000008010203004049000404a80006000908050098022d,.s 0x14000404100024000008010028002000082100000000040420040000010014009800a6,.s 0x190011000500030122000a08020022090200c9061400e4000e0001080107b80880,.s 0x5050100110941000305000938010200032080065108c4001c0008000402002e8d]
def set18_0_200 : List Pair := (Classify.Pack.Term.reps18_0.drop 200).zip [.s 0x1001c020004140024000300000990008008400400080400781110026c0a110092042a,.s 0x40015000004100524000501240830011c021208200910014800160340003501a80926,.s 0x102140034101400240c03000c081004da025104000804037003121369002111920124,.s 0x4002400041000001400001024002400c6000208210101020000000a65002100880120,.a 0x260511304704b788b5a6b367a9a567f645034a574a573 0x100020000 42 [0x438c01b0500bc200670c0260400a810006189,0x21a2015e0c0a184006810004239,0x10c180f3080c282004400004248],.s 0x1034400041300020014030116000c030a04510851105103c91812036c021122980421,.s 0x504000500000000100014004e0010040000080351010801010001008402a8,.s 0x20020001810000008060c140c0a04090c04c3002001000201000800680a2000240383]
def set18_0_208 : List Pair := (Classify.Pack.Term.reps18_0.drop 208).zip [.s 0x10014041500060410001401040ca001900a030424010800f0000204600094000009a1,.s 0x102000021030501000500000a0300010400930465115103c9001a1140003011180128,.s 0x800a0060a100a12080821100204460022006120c8030104001104110c0c9101be08a2,.s 0x4010c050a0002000d0228002201140c6a000122e806590410021e02490024042e0c0c,.s 0x100000001400a5040100030808000a0072210308010205006506120260008003000889,.s 0xc00000015018000120c72080a05220022000300c90011048402140409011403080408,.s 0x480001002718030422120a00020028005004c8050010c9021408090104030a0089,.s 0x504040c00001201120012002800020003004800110401021804050024020a000a]
def set18_0_216 : List Pair := (Classify.Pack.Term.reps18_0.drop 216).zip [.a 0x9182328041130575348b847a6a37b4f36b00467b467b0 0x60000139 1 [0xc7024602c5034401c301420006256,0xc500c400c30003679],.s 0x200327000600040100020c0000018a02420c1c10180021010a120000cd002c0104,.s 0x104120000000601000a04030c09820024035340c50349009102140081044000922a04,.s 0x330012000c11090a4406060c2204040f42006d12180c1800160004080008000880,.a 0x9152628041130788b456574aba3467f36b00467b467b0 0xc0000000 19 [0x1428140301004046040082002c00006235,0x7a0806800002379,0x8c0805c0000289a],.s 0xc04000018008000040064002008240430000304210200050100060a050245009a0826,.s 0x50400040d00180803008004400912002a0303404c00150461011a00850501009e04a3,.s 0x300011001c20280008080000000808210221030004001004090122000801c5080602a2]
def set18_0_224 : List Pair := (Classify.Pack.Term.reps18_0.drop 224).zip [.s 0x130011000c000a0002000a00020c22091202c90311000806300004040808080885,.s 0x104140014004404020081090000080cba000042c10040001000020685000100982086,.s 0x9001a0017001100040a600606080405500953026501090ac105020020221008080385,.s 0x20002010600000204030a00020004035302e4014900010300006800080808208f,.s 0x1000004801440048000b0c00000211000413208d0105002102160524050100ac0289,.a 0x9172628051130488a6b7a47b557364f36b004b674b670 0xc0040000 14 [0xd8a0120c0402003820004234,0x1a8602b04080100500000439a,0x2786060080320808800004589],.s 0x22001d00140480001424820c14210000150005026400110b08010c00090e0002810110,.s 0x3000000800009100400080000002406000005006500090361010a1202028100080087]
def set18_0_232 : List Pair := (Classify.Pack.Term.reps18_0.drop 232).zip [.s 0x3000c028910050006096c0509050c080c06050871001800e90222100206950a000290,.s 0x1080009000000810810016200040c004024030018000418005802000080006100080c8b,.s 0x10001100140143000000000004080400e50a1100010111180902020003007500880101,.s 0x9003500340006000c0862030c0c2004b00f41120014590a18232a120308050098080c,.s 0x8000000050106000e00140004042400350011128001110208010603080671040c0189,.a 0x9172526031140588b0a7a46b56357bf57403704b704b3 0x40060000 2 [0x50c04081420003248,0x6080c0000239a],.s 0x10000000090004012c124406040505000405410800041810082004000a067502080c18,.s 0x28001d001104800012248808620c122100050044890012446902080009090001810010]
def set18_0_240 : List Pair := (Classify.Pack.Term.reps18_0.drop 240).zip [.s 0x1801010039081a0882090a00030003000300ca000300c402140c02019003100294,.a 0x917252608114035370abf08b1847567b5a645a6b5a6b4 0x60020000 4 [0xc2008102000003234,0x810001369]]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_0_0 : good 18 openCases18_0 set18_0_0 = true := by decide +kernel
  private theorem pass18_0_8 : good 18 openCases18_0 set18_0_8 = true := by decide +kernel
  private theorem pass18_0_16 : good 18 openCases18_0 set18_0_16 = true := by decide +kernel
  private theorem pass18_0_24 : good 18 openCases18_0 set18_0_24 = true := by decide +kernel
  private theorem pass18_0_32 : good 18 openCases18_0 set18_0_32 = true := by decide +kernel
  private theorem pass18_0_40 : good 18 openCases18_0 set18_0_40 = true := by decide +kernel
  private theorem pass18_0_48 : good 18 openCases18_0 set18_0_48 = true := by decide +kernel
  private theorem pass18_0_56 : good 18 openCases18_0 set18_0_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_0_64 : good 18 openCases18_0 set18_0_64 = true := by decide +kernel
  private theorem pass18_0_72 : good 18 openCases18_0 set18_0_72 = true := by decide +kernel
  private theorem pass18_0_80 : good 18 openCases18_0 set18_0_80 = true := by decide +kernel
  private theorem pass18_0_88 : good 18 openCases18_0 set18_0_88 = true := by decide +kernel
  private theorem pass18_0_96 : good 18 openCases18_0 set18_0_96 = true := by decide +kernel
  private theorem pass18_0_104 : good 18 openCases18_0 set18_0_104 = true := by decide +kernel
  private theorem pass18_0_112 : good 18 openCases18_0 set18_0_112 = true := by decide +kernel
  private theorem pass18_0_120 : good 18 openCases18_0 set18_0_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_0_128 : good 18 openCases18_0 set18_0_128 = true := by decide +kernel
  private theorem pass18_0_136 : good 18 openCases18_0 set18_0_136 = true := by decide +kernel
  private theorem pass18_0_144 : good 18 openCases18_0 set18_0_144 = true := by decide +kernel
  private theorem pass18_0_152 : good 18 openCases18_0 set18_0_152 = true := by decide +kernel
  private theorem pass18_0_160 : good 18 openCases18_0 set18_0_160 = true := by decide +kernel
  private theorem pass18_0_168 : good 18 openCases18_0 set18_0_168 = true := by decide +kernel
  private theorem pass18_0_176 : good 18 openCases18_0 set18_0_176 = true := by decide +kernel
  private theorem pass18_0_184 : good 18 openCases18_0 set18_0_184 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_0_192 : good 18 openCases18_0 set18_0_192 = true := by decide +kernel
  private theorem pass18_0_200 : good 18 openCases18_0 set18_0_200 = true := by decide +kernel
  private theorem pass18_0_208 : good 18 openCases18_0 set18_0_208 = true := by decide +kernel
  private theorem pass18_0_216 : good 18 openCases18_0 set18_0_216 = true := by decide +kernel
  private theorem pass18_0_224 : good 18 openCases18_0 set18_0_224 = true := by decide +kernel
  private theorem pass18_0_232 : good 18 openCases18_0 set18_0_232 = true := by decide +kernel
  private theorem pass18_0_240 : good 18 openCases18_0 set18_0_240 = true := by decide +kernel
end
def table18_0 := set18_0_0 ++ set18_0_8 ++ set18_0_16 ++ set18_0_24 ++ set18_0_32 ++ set18_0_40 ++ set18_0_48 ++ set18_0_56 ++ set18_0_64 ++ set18_0_72 ++ set18_0_80 ++ set18_0_88 ++ set18_0_96 ++ set18_0_104 ++ set18_0_112 ++ set18_0_120 ++ set18_0_128 ++ set18_0_136 ++ set18_0_144 ++ set18_0_152 ++ set18_0_160 ++ set18_0_168 ++ set18_0_176 ++ set18_0_184 ++ set18_0_192 ++ set18_0_200 ++ set18_0_208 ++ set18_0_216 ++ set18_0_224 ++ set18_0_232 ++ set18_0_240
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_0 : Eliminate 18 Classify.Pack.Term.reps18_0 openCases18_0 := by
  exact Audit.Short.finish table18_0 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_0_0 pass18_0_8) pass18_0_16) pass18_0_24) pass18_0_32) pass18_0_40) pass18_0_48) pass18_0_56) pass18_0_64) pass18_0_72) pass18_0_80) pass18_0_88) pass18_0_96) pass18_0_104) pass18_0_112) pass18_0_120) pass18_0_128) pass18_0_136) pass18_0_144) pass18_0_152) pass18_0_160) pass18_0_168) pass18_0_176) pass18_0_184) pass18_0_192) pass18_0_200) pass18_0_208) pass18_0_216) pass18_0_224) pass18_0_232) pass18_0_240) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_0 : List Nat := []
theorem final18_0 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_0 retained18_0 :=
  finish18 _ _ _ screened18_0 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_1 : Certificate := ([(0,5),(0,9),(0,10),(1,6),(1,10),(1,11),(2,7),(3,8),(4,9),(5,10),(5,11),(9,11)],[5,11,0,1,4,6,9,10,2,7,3,8],1870108,16)
end Orchard.Orbit
namespace Orchard.Stage
def s18_1_0 : List Triple := Classify.Keys.row 8 0x15925835745608b2ab36b47b
def s18_1_1 : List Triple := Classify.Keys.row 8 0x15925835745608b2ab34b67b
def s18_1_2 : List Triple := Classify.Keys.row 8 0x15925835745608b26b3ab47b
def s18_1_3 : List Triple := Classify.Keys.row 8 0x15925835745608b26b34b7ab
def s18_1_4 : List Triple := Classify.Keys.row 8 0x15925835745608b24b3ab67b
def s18_1_5 : List Triple := Classify.Keys.row 8 0x15925835745608b24b36b7ab
def s18_1_6 : List Triple := Classify.Keys.row 8 0x15925835745608b23b4ab67b
def s18_1_7 : List Triple := Classify.Keys.row 8 0x15925835745608b23b47b6ab
def s18_1_8 : List Triple := Classify.Keys.row 8 0x15925835745606b23b4ab78b
def s18_1_9 : List Triple := Classify.Keys.row 8 0x15925835745604b23b6ab78b
def s18_1_10 : List Triple := Classify.Keys.row 8 0x15925835645708b2ab37b46b
def s18_1_11 : List Triple := Classify.Keys.row 8 0x15925835645708b2ab34b67b
def s18_1_12 : List Triple := Classify.Keys.row 8 0x15925835645708b26b37b4ab
def s18_1_13 : List Triple := Classify.Keys.row 8 0x15925835645708b26b34b7ab
def s18_1_14 : List Triple := Classify.Keys.row 8 0x15925835645708b24b3ab67b
def s18_1_15 : List Triple := Classify.Keys.row 8 0x15925835645708b24b37b6ab
def s18_1_16 : List Triple := Classify.Keys.row 8 0x15925835645708b23b4ab67b
def s18_1_17 : List Triple := Classify.Keys.row 8 0x15925835645708b23b46b7ab
def s18_1_18 : List Triple := Classify.Keys.row 8 0x15925835645707b26b3ab48b
def s18_1_19 : List Triple := Classify.Keys.row 8 0x15925835645707b26b34b8ab
def s18_1_20 : List Triple := Classify.Keys.row 8 0x15925835645707b24b3ab68b
def s18_1_21 : List Triple := Classify.Keys.row 8 0x15925835645707b23b4ab68b
def s18_1_22 : List Triple := Classify.Keys.row 8 0x15925835645707b23b48b6ab
def s18_1_23 : List Triple := Classify.Keys.row 8 0x15925835645707b23b46b8ab
def s18_1_24 : List Triple := Classify.Keys.row 8 0x15925835645706b24b37b8ab
def s18_1_25 : List Triple := Classify.Keys.row 8 0x15925835645706b23b4ab78b
def s18_1_26 : List Triple := Classify.Keys.row 8 0x15925835645706b23b48b7ab
def s18_1_27 : List Triple := Classify.Keys.row 8 0x15925835645704b26b37b8ab
def s18_1_28 : List Triple := Classify.Keys.row 8 0x15925835645704b23b6ab78b
def s18_1_29 : List Triple := Classify.Keys.row 8 0x15925835645704b23b68b7ab
def s18_1_30 : List Triple := Classify.Keys.row 8 0x15925835645704b23b67b8ab
def s18_1_31 : List Triple := Classify.Keys.row 8 0x15925835645703b26b48b7ab
def s18_1_32 : List Triple := Classify.Keys.row 8 0x15925835645703b24b68b7ab
def s18_1_33 : List Triple := Classify.Keys.row 8 0x15925835645703b24b67b8ab
def s18_1_34 : List Triple := Classify.Keys.row 8 0x15925835645702b37b46b8ab
def s18_1_35 : List Triple := Classify.Keys.row 8 0x15925835645702b34b67b8ab
def s18_1_36 : List Triple := Classify.Keys.row 8 0x15825935745608b2ab36b47b
def s18_1_37 : List Triple := Classify.Keys.row 8 0x15825935745608b2ab34b67b
def s18_1_38 : List Triple := Classify.Keys.row 8 0x15825935745608b26b3ab47b
def s18_1_39 : List Triple := Classify.Keys.row 8 0x15825935745608b26b34b7ab
def s18_1_40 : List Triple := Classify.Keys.row 8 0x15825935745608b24b3ab67b
def s18_1_41 : List Triple := Classify.Keys.row 8 0x15825935745608b24b36b7ab
def s18_1_42 : List Triple := Classify.Keys.row 8 0x15825935745608b23b4ab67b
def s18_1_43 : List Triple := Classify.Keys.row 8 0x15825935745608b23b47b6ab
def s18_1_44 : List Triple := Classify.Keys.row 8 0x15825935745607b28b36b4ab
def s18_1_45 : List Triple := Classify.Keys.row 8 0x15825935745607b28b34b6ab
def s18_1_46 : List Triple := Classify.Keys.row 8 0x15825935745607b26b3ab48b
def s18_1_47 : List Triple := Classify.Keys.row 8 0x15825935745607b26b34b8ab
def s18_1_48 : List Triple := Classify.Keys.row 8 0x15825935745607b24b3ab68b
def s18_1_49 : List Triple := Classify.Keys.row 8 0x15825935745607b24b36b8ab
def s18_1_50 : List Triple := Classify.Keys.row 8 0x15825935745607b23b4ab68b
def s18_1_51 : List Triple := Classify.Keys.row 8 0x15825935745607b23b48b6ab
def s18_1_52 : List Triple := Classify.Keys.row 8 0x15825935745606b28b34b7ab
def s18_1_53 : List Triple := Classify.Keys.row 8 0x15825935745606b23b4ab78b
def s18_1_54 : List Triple := Classify.Keys.row 8 0x15825935745606b23b48b7ab
def s18_1_55 : List Triple := Classify.Keys.row 8 0x15825935745606b23b47b8ab
def s18_1_56 : List Triple := Classify.Keys.row 8 0x15825935745604b28b36b7ab
def s18_1_57 : List Triple := Classify.Keys.row 8 0x15825935745604b23b6ab78b
def s18_1_58 : List Triple := Classify.Keys.row 8 0x15825935745604b23b68b7ab
def s18_1_59 : List Triple := Classify.Keys.row 8 0x15825935745604b23b67b8ab
def s18_1_60 : List Triple := Classify.Keys.row 8 0x15825935745603b26b48b7ab
def s18_1_61 : List Triple := Classify.Keys.row 8 0x15825935745603b26b47b8ab
def s18_1_62 : List Triple := Classify.Keys.row 8 0x15825935745603b24b68b7ab
def s18_1_63 : List Triple := Classify.Keys.row 8 0x15825935745603b24b67b8ab
def s18_1_64 : List Triple := Classify.Keys.row 8 0x15825935745602b36b47b8ab
def s18_1_65 : List Triple := Classify.Keys.row 8 0x15825935745602b34b67b8ab
def s18_1_66 : List Triple := Classify.Keys.row 8 0x15825935645708b2ab37b46b
def s18_1_67 : List Triple := Classify.Keys.row 8 0x15825935645708b2ab34b67b
def s18_1_68 : List Triple := Classify.Keys.row 8 0x15825935645708b26b37b4ab
def s18_1_69 : List Triple := Classify.Keys.row 8 0x15825935645708b26b34b7ab
def s18_1_70 : List Triple := Classify.Keys.row 8 0x15825935645708b24b3ab67b
def s18_1_71 : List Triple := Classify.Keys.row 8 0x15825935645708b24b37b6ab
def s18_1_72 : List Triple := Classify.Keys.row 8 0x15825935645708b23b4ab67b
def s18_1_73 : List Triple := Classify.Keys.row 8 0x15825935645708b23b46b7ab
def s18_1_74 : List Triple := Classify.Keys.row 8 0x15825935645707b28b3ab46b
def s18_1_75 : List Triple := Classify.Keys.row 8 0x15825935645707b28b34b6ab
def s18_1_76 : List Triple := Classify.Keys.row 8 0x15825935645707b26b3ab48b
def s18_1_77 : List Triple := Classify.Keys.row 8 0x15825935645707b26b34b8ab
def s18_1_78 : List Triple := Classify.Keys.row 8 0x15825935645707b24b3ab68b
def s18_1_79 : List Triple := Classify.Keys.row 8 0x15825935645707b23b4ab68b
def s18_1_80 : List Triple := Classify.Keys.row 8 0x15825935645707b23b48b6ab
def s18_1_81 : List Triple := Classify.Keys.row 8 0x15825935645707b23b46b8ab
def s18_1_82 : List Triple := Classify.Keys.row 8 0x15825935645706b28b37b4ab
def s18_1_83 : List Triple := Classify.Keys.row 8 0x15825935645706b28b34b7ab
def s18_1_84 : List Triple := Classify.Keys.row 8 0x15825935645706b24b37b8ab
def s18_1_85 : List Triple := Classify.Keys.row 8 0x15825935645706b23b4ab78b
def s18_1_86 : List Triple := Classify.Keys.row 8 0x15825935645706b23b48b7ab
def s18_1_87 : List Triple := Classify.Keys.row 8 0x15825935645704b28b37b6ab
def s18_1_88 : List Triple := Classify.Keys.row 8 0x15825935645704b26b37b8ab
def s18_1_89 : List Triple := Classify.Keys.row 8 0x15825935645704b23b6ab78b
def s18_1_90 : List Triple := Classify.Keys.row 8 0x15825935645704b23b68b7ab
def s18_1_91 : List Triple := Classify.Keys.row 8 0x15825935645704b23b67b8ab
def s18_1_92 : List Triple := Classify.Keys.row 8 0x15825935645703b28b46b7ab
def s18_1_93 : List Triple := Classify.Keys.row 8 0x15825935645703b26b48b7ab
def s18_1_94 : List Triple := Classify.Keys.row 8 0x15825935645703b24b68b7ab
def s18_1_95 : List Triple := Classify.Keys.row 8 0x15825935645703b24b67b8ab
def s18_1_96 : List Triple := Classify.Keys.row 8 0x15825935645702b37b46b8ab
def s18_1_97 : List Triple := Classify.Keys.row 8 0x15825935645702b34b67b8ab
def s18_1_98 : List Triple := Classify.Keys.row 8 0x15825934556708b2ab37b46b
def s18_1_99 : List Triple := Classify.Keys.row 8 0x15825934556708b2ab36b47b
def s18_1_100 : List Triple := Classify.Keys.row 8 0x15825934556708b26b3ab47b
def s18_1_101 : List Triple := Classify.Keys.row 8 0x15825934556708b26b37b4ab
def s18_1_102 : List Triple := Classify.Keys.row 8 0x15825934556708b24b37b6ab
def s18_1_103 : List Triple := Classify.Keys.row 8 0x15825934556708b24b36b7ab
def s18_1_104 : List Triple := Classify.Keys.row 8 0x15825934556708b23b47b6ab
def s18_1_105 : List Triple := Classify.Keys.row 8 0x15825934556708b23b46b7ab
def s18_1_106 : List Triple := Classify.Keys.row 8 0x15825934556707b28b3ab46b
def s18_1_107 : List Triple := Classify.Keys.row 8 0x15825934556707b28b36b4ab
def s18_1_108 : List Triple := Classify.Keys.row 8 0x15825934556707b26b3ab48b
def s18_1_109 : List Triple := Classify.Keys.row 8 0x15825934556707b24b3ab68b
def s18_1_110 : List Triple := Classify.Keys.row 8 0x15825934556707b24b36b8ab
def s18_1_111 : List Triple := Classify.Keys.row 8 0x15825934556707b23b4ab68b
def s18_1_112 : List Triple := Classify.Keys.row 8 0x15825934556707b23b48b6ab
def s18_1_113 : List Triple := Classify.Keys.row 8 0x15825934556707b23b46b8ab
def s18_1_114 : List Triple := Classify.Keys.row 8 0x15825934556706b28b37b4ab
def s18_1_115 : List Triple := Classify.Keys.row 8 0x15825934556706b24b37b8ab
def s18_1_116 : List Triple := Classify.Keys.row 8 0x15825934556706b23b4ab78b
def s18_1_117 : List Triple := Classify.Keys.row 8 0x15825934556706b23b48b7ab
def s18_1_118 : List Triple := Classify.Keys.row 8 0x15825934556706b23b47b8ab
def s18_1_119 : List Triple := Classify.Keys.row 8 0x15825934556704b28b37b6ab
def s18_1_120 : List Triple := Classify.Keys.row 8 0x15825934556704b28b36b7ab
def s18_1_121 : List Triple := Classify.Keys.row 8 0x15825934556704b26b37b8ab
def s18_1_122 : List Triple := Classify.Keys.row 8 0x15825934556704b23b6ab78b
def s18_1_123 : List Triple := Classify.Keys.row 8 0x15825934556704b23b68b7ab
def s18_1_124 : List Triple := Classify.Keys.row 8 0x15825934556703b28b46b7ab
def s18_1_125 : List Triple := Classify.Keys.row 8 0x15825934556703b26b48b7ab
def s18_1_126 : List Triple := Classify.Keys.row 8 0x15825934556703b26b47b8ab
def s18_1_127 : List Triple := Classify.Keys.row 8 0x15825934556703b24b68b7ab
def s18_1_128 : List Triple := Classify.Keys.row 8 0x15825934556702b37b46b8ab
def s18_1_129 : List Triple := Classify.Keys.row 8 0x15825934556702b36b47b8ab
def s18_1_130 : List Triple := Classify.Keys.row 8 0x15825635945708b2ab37b46b
def s18_1_131 : List Triple := Classify.Keys.row 8 0x15825635945708b2ab34b67b
def s18_1_132 : List Triple := Classify.Keys.row 8 0x15825635945708b24b3ab67b
def s18_1_133 : List Triple := Classify.Keys.row 8 0x15825635945708b24b37b6ab
def s18_1_134 : List Triple := Classify.Keys.row 8 0x15825635945708b24b36b7ab
def s18_1_135 : List Triple := Classify.Keys.row 8 0x15825635945708b23b4ab67b
def s18_1_136 : List Triple := Classify.Keys.row 8 0x15825635945708b23b46b7ab
def s18_1_137 : List Triple := Classify.Keys.row 8 0x15825635945707b2ab36b48b
def s18_1_138 : List Triple := Classify.Keys.row 8 0x15825635945707b2ab34b68b
def s18_1_139 : List Triple := Classify.Keys.row 8 0x15825635945707b28b36b4ab
def s18_1_140 : List Triple := Classify.Keys.row 8 0x15825635945707b28b34b6ab
def s18_1_141 : List Triple := Classify.Keys.row 8 0x15825635945707b24b36b8ab
def s18_1_142 : List Triple := Classify.Keys.row 8 0x15825635945707b23b4ab68b
def s18_1_143 : List Triple := Classify.Keys.row 8 0x15825635945707b23b48b6ab
def s18_1_144 : List Triple := Classify.Keys.row 8 0x15825635945707b23b46b8ab
def s18_1_145 : List Triple := Classify.Keys.row 8 0x15825635945706b28b37b4ab
def s18_1_146 : List Triple := Classify.Keys.row 8 0x15825635945706b28b34b7ab
def s18_1_147 : List Triple := Classify.Keys.row 8 0x15825635945706b24b37b8ab
def s18_1_148 : List Triple := Classify.Keys.row 8 0x15825635945706b23b4ab78b
def s18_1_149 : List Triple := Classify.Keys.row 8 0x15825635945706b23b48b7ab
def s18_1_150 : List Triple := Classify.Keys.row 8 0x15825635945704b28b37b6ab
def s18_1_151 : List Triple := Classify.Keys.row 8 0x15825635945704b28b36b7ab
def s18_1_152 : List Triple := Classify.Keys.row 8 0x15825635945704b23b6ab78b
def s18_1_153 : List Triple := Classify.Keys.row 8 0x15825635945704b23b68b7ab
def s18_1_154 : List Triple := Classify.Keys.row 8 0x15825635945704b23b67b8ab
def s18_1_155 : List Triple := Classify.Keys.row 8 0x15825635945703b28b46b7ab
def s18_1_156 : List Triple := Classify.Keys.row 8 0x15825635945703b24b68b7ab
def s18_1_157 : List Triple := Classify.Keys.row 8 0x15825635945703b24b67b8ab
def s18_1_158 : List Triple := Classify.Keys.row 8 0x15825635945702b36b48b7ab
def s18_1_159 : List Triple := Classify.Keys.row 8 0x15825635945702b34b68b7ab
def s18_1_160 : List Triple := Classify.Keys.row 4 0x158245357569
def s18_1_161 : List Triple := Classify.Keys.row 8 0x14525835756908b2ab36b47b
def s18_1_162 : List Triple := Classify.Keys.row 8 0x14525835756908b2ab34b67b
def s18_1_163 : List Triple := Classify.Keys.row 8 0x14525835756908b26b3ab47b
def s18_1_164 : List Triple := Classify.Keys.row 8 0x14525835756908b26b34b7ab
def s18_1_165 : List Triple := Classify.Keys.row 8 0x14525835756908b24b3ab67b
def s18_1_166 : List Triple := Classify.Keys.row 8 0x14525835756908b24b36b7ab
def s18_1_167 : List Triple := Classify.Keys.row 8 0x14525835756908b23b4ab67b
def s18_1_168 : List Triple := Classify.Keys.row 8 0x14525835756908b23b47b6ab
def s18_1_169 : List Triple := Classify.Keys.row 8 0x14525835756908b23b46b7ab
def s18_1_170 : List Triple := Classify.Keys.row 8 0x14525835756906b23b4ab78b
def s18_1_171 : List Triple := Classify.Keys.row 8 0x14525835756904b23b6ab78b
def s18_1_172 : List Triple := Classify.Keys.row 4 0x159258357456
def s18_1_173 : List Triple := Classify.Keys.row 4 0x159258356457
def s18_1_174 : List Triple := Classify.Keys.row 4 0x158259357456
def s18_1_175 : List Triple := Classify.Keys.row 4 0x158259356457
def s18_1_176 : List Triple := Classify.Keys.row 4 0x158259345567
def s18_1_177 : List Triple := Classify.Keys.row 4 0x158256359457
def s18_1_178 : List Triple := Classify.Keys.row 4 0x145258357569
def s18_1_179 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_1_0 : List (List Triple) := [s18_1_0,s18_1_1,s18_1_2,s18_1_3,s18_1_4,s18_1_5,s18_1_6,s18_1_7,s18_1_8,s18_1_9]
private def maps18_1_0 : List Nat := [946028078078396265530629705433088,946028078078396265530629705433090,946028078078396265530629705433095,946028078078396265530629705433089,946028078078396265530629705433092,946028078078396265530629705433094,946028078078396265530629705433091,946028078078396265530629705433093,946046647196694420611485122428930,946046647196694420611485122428928,946046647196694420611485122428935,946046647196694420611485122428932,946046647196694420611485122428929,946046647196694420611485122428934,946046647196694420611485122428933,946046647196694420611485122428931,892910392652691978338434898362375,892891823534393823257579481366535,892786598731404853321359419670537,892805167849703008402214836666375,892786598731404853321359419670535,892910392652691978338434898362374,892891823534393823257579481366534,892786598731404853321359419670536,892805167849703008402214836666374,892786598731404853321359419670534,946133302881385235466849767129095,946133302881385235466849767129094,946133302881385235466849767129091,946133302881385235466849767129089,946133302881385235466849767129093,946133302881385235466849767129088,946133302881385235466849767129092,946133302881385235466849767129090,946151871999683390547705184124935,946151871999683390547705184124934,892891823534393823257579481366533,892805167849703008402214836666372,892891823534393823257579481366531,892805167849703008402214836666370,892786598731404853321359419670529,892786598731404853321359419670528]
def kids18_1_1 : List (List Triple) := [s18_1_10,s18_1_11,s18_1_12,s18_1_13,s18_1_14,s18_1_15,s18_1_16,s18_1_17,s18_1_18,s18_1_19,s18_1_20,s18_1_21,s18_1_22,s18_1_23,s18_1_24,s18_1_25,s18_1_26,s18_1_27,s18_1_28,s18_1_29,s18_1_30,s18_1_31,s18_1_32,s18_1_33,s18_1_34,s18_1_35]
private def maps18_1_1 : List Nat := [892786598731404853321359419670553,892786598731404853321359419670551,892786598731404853321359419670548,892786598731404853321359419670552,892786598731404853321359419670545,892786598731404853321359419670542,892786598731404853321359419670541,892786598731404853321359419670537,946151871999683390547705184124951,892786598731404853321359419670550,892786598731404853321359419670547,892786598731404853321359419670549,892786598731404853321359419670544,892786598731404853321359419670535,892786598731404853321359419670531,946151871999683390547705184124948,946151871999683390547705184124947,892786598731404853321359419670546,946151871999683390547705184124945,892786598731404853321359419670540,892786598731404853321359419670533,946151871999683390547705184124944,892786598731404853321359419670543,946151871999683390547705184124942,892786598731404853321359419670539,892786598731404853321359419670534,892786598731404853321359419670530,946151871999683390547705184124941,946151871999683390547705184124940,946151871999683390547705184124939,892786598731404853321359419670538,946151871999683390547705184124937,892786598731404853321359419670536,892786598731404853321359419670532,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,892786598731404853321359419670529,892786598731404853321359419670528]
def kids18_1_2 : List (List Triple) := [s18_1_36,s18_1_37,s18_1_38,s18_1_39,s18_1_40,s18_1_41,s18_1_42,s18_1_43,s18_1_44,s18_1_45,s18_1_46,s18_1_47,s18_1_48,s18_1_49,s18_1_50,s18_1_51,s18_1_52,s18_1_53,s18_1_54,s18_1_55,s18_1_56,s18_1_57,s18_1_58,s18_1_59,s18_1_60,s18_1_61,s18_1_62,s18_1_63,s18_1_64,s18_1_65]
private def maps18_1_2 : List Nat := [892786598731404853321359419670557,892786598731404853321359419670555,892786598731404853321359419670551,892786598731404853321359419670556,892786598731404853321359419670553,892786598731404853321359419670547,892786598731404853321359419670541,892786598731404853321359419670539,946151871999683390547705184124955,892786598731404853321359419670554,892786598731404853321359419670550,946151871999683390547705184124953,892786598731404853321359419670552,892786598731404853321359419670546,892786598731404853321359419670548,892786598731404853321359419670544,892786598731404853321359419670533,892786598731404853321359419670531,946151871999683390547705184124951,946151871999683390547705184124950,892786598731404853321359419670549,892786598731404853321359419670543,946151871999683390547705184124948,892786598731404853321359419670537,892786598731404853321359419670535,946151871999683390547705184124947,946151871999683390547705184124946,892786598731404853321359419670545,892786598731404853321359419670542,946151871999683390547705184124944,892786598731404853321359419670536,892786598731404853321359419670534,946151871999683390547705184124943,946151871999683390547705184124942,946151871999683390547705184124941,892786598731404853321359419670540,946151871999683390547705184124939,892786598731404853321359419670538,946151871999683390547705184124937,946151871999683390547705184124936,892786598731404853321359419670532,892786598731404853321359419670530,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,892786598731404853321359419670529,892786598731404853321359419670528]
def kids18_1_3 : List (List Triple) := [s18_1_66,s18_1_67,s18_1_68,s18_1_69,s18_1_70,s18_1_71,s18_1_72,s18_1_73,s18_1_74,s18_1_75,s18_1_76,s18_1_77,s18_1_78,s18_1_79,s18_1_80,s18_1_81,s18_1_82,s18_1_83,s18_1_84,s18_1_85,s18_1_86,s18_1_87,s18_1_88,s18_1_89,s18_1_90,s18_1_91,s18_1_92,s18_1_93,s18_1_94,s18_1_95,s18_1_96,s18_1_97]
private def maps18_1_3 : List Nat := [892786598731404853321359419670559,892786598731404853321359419670557,892786598731404853321359419670553,892786598731404853321359419670558,892786598731404853321359419670550,892786598731404853321359419670546,892786598731404853321359419670543,892786598731404853321359419670539,946151871999683390547705184124957,892786598731404853321359419670556,892786598731404853321359419670552,892786598731404853321359419670555,892786598731404853321359419670548,892786598731404853321359419670554,892786598731404853321359419670545,892786598731404853321359419670535,892786598731404853321359419670531,946151871999683390547705184124953,946151871999683390547705184124952,892786598731404853321359419670551,946151871999683390547705184124950,892786598731404853321359419670542,892786598731404853321359419670549,892786598731404853321359419670537,892786598731404853321359419670533,946151871999683390547705184124948,892786598731404853321359419670547,946151871999683390547705184124946,892786598731404853321359419670541,946151871999683390547705184124945,892786598731404853321359419670544,892786598731404853321359419670534,892786598731404853321359419670530,946151871999683390547705184124943,946151871999683390547705184124942,946151871999683390547705184124941,892786598731404853321359419670540,946151871999683390547705184124939,892786598731404853321359419670538,946151871999683390547705184124937,892786598731404853321359419670536,892786598731404853321359419670532,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,892786598731404853321359419670529,892786598731404853321359419670528]
def kids18_1_4 : List (List Triple) := [s18_1_98,s18_1_99,s18_1_100,s18_1_101,s18_1_102,s18_1_103,s18_1_104,s18_1_105,s18_1_106,s18_1_107,s18_1_108,s18_1_109,s18_1_110,s18_1_111,s18_1_112,s18_1_113,s18_1_114,s18_1_115,s18_1_116,s18_1_117,s18_1_118,s18_1_119,s18_1_120,s18_1_121,s18_1_122,s18_1_123,s18_1_124,s18_1_125,s18_1_126,s18_1_127,s18_1_128,s18_1_129]
private def maps18_1_4 : List Nat := [892786598731404853321359419670559,892786598731404853321359419670556,892786598731404853321359419670548,892786598731404853321359419670558,892786598731404853321359419670551,892786598731404853321359419670545,892786598731404853321359419670543,892786598731404853321359419670540,892786598731404853321359419670557,892786598731404853321359419670553,946151871999683390547705184124956,892786598731404853321359419670555,892786598731404853321359419670547,892786598731404853321359419670554,892786598731404853321359419670550,892786598731404853321359419670535,892786598731404853321359419670533,946151871999683390547705184124953,892786598731404853321359419670552,946151871999683390547705184124951,892786598731404853321359419670542,946151871999683390547705184124950,892786598731404853321359419670549,892786598731404853321359419670534,892786598731404853321359419670532,946151871999683390547705184124948,946151871999683390547705184124947,892786598731404853321359419670546,946151871999683390547705184124945,892786598731404853321359419670541,892786598731404853321359419670544,892786598731404853321359419670537,892786598731404853321359419670531,946151871999683390547705184124943,946151871999683390547705184124942,946151871999683390547705184124941,946151871999683390547705184124940,892786598731404853321359419670539,892786598731404853321359419670538,946151871999683390547705184124937,892786598731404853321359419670536,892786598731404853321359419670530,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,892786598731404853321359419670529,892786598731404853321359419670528]
def kids18_1_5 : List (List Triple) := [s18_1_130,s18_1_131,s18_1_132,s18_1_133,s18_1_134,s18_1_135,s18_1_136,s18_1_137,s18_1_138,s18_1_139,s18_1_140,s18_1_141,s18_1_142,s18_1_143,s18_1_144,s18_1_145,s18_1_146,s18_1_147,s18_1_148,s18_1_149,s18_1_150,s18_1_151,s18_1_152,s18_1_153,s18_1_154,s18_1_155,s18_1_156,s18_1_157,s18_1_158,s18_1_159]
private def maps18_1_5 : List Nat := [892805167849703008402214836666394,892805167849703008402214836666397,892805167849703008402214836666391,892805167849703008402214836666396,892805167849703008402214836666387,892805167849703008402214836666393,892805167849703008402214836666389,892805167849703008402214836666384,892805167849703008402214836666374,892805167849703008402214836666372,892805167849703008402214836666395,946151871999683390547705184124954,892805167849703008402214836666392,946151871999683390547705184124953,892805167849703008402214836666385,892805167849703008402214836666382,892805167849703008402214836666379,946151871999683390547705184124952,946151871999683390547705184124951,892805167849703008402214836666390,946151871999683390547705184124949,892805167849703008402214836666388,892805167849703008402214836666371,892805167849703008402214836666381,892805167849703008402214836666378,946151871999683390547705184124947,892805167849703008402214836666386,946151871999683390547705184124945,892805167849703008402214836666373,946151871999683390547705184124944,892805167849703008402214836666383,892805167849703008402214836666380,892805167849703008402214836666377,946151871999683390547705184124942,946151871999683390547705184124941,946151871999683390547705184124940,946151871999683390547705184124939,892805167849703008402214836666369,946151871999683390547705184124938,946151871999683390547705184124937,892805167849703008402214836666368,892805167849703008402214836666376,892805167849703008402214836666375,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,892805167849703008402214836666370,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_1_6 : List (List Triple) := [s18_1_161,s18_1_162,s18_1_163,s18_1_164,s18_1_165,s18_1_166,s18_1_167,s18_1_168,s18_1_169,s18_1_170,s18_1_171]
private def maps18_1_6 : List Nat := [946028078078396265530629705433088,946028078078396265530629705433090,946028078078396265530629705433095,946028078078396265530629705433089,946028078078396265530629705433092,946028078078396265530629705433094,946028078078396265530629705433096,946028078078396265530629705433091,946028078078396265530629705433093,946046647196694420611485122428930,946046647196694420611485122428928,946046647196694420611485122428935,946046647196694420611485122428932,946046647196694420611485122428929,946046647196694420611485122428934,946046647196694420611485122428936,946046647196694420611485122428933,946046647196694420611485122428931,892910392652691978338434898362375,892891823534393823257579481366535,892786598731404853321359419670538,892805167849703008402214836666375,892786598731404853321359419670535,892910392652691978338434898362374,892891823534393823257579481366534,892786598731404853321359419670537,892805167849703008402214836666374,892786598731404853321359419670534,946133302881385235466849767129096,946133302881385235466849767129095,946133302881385235466849767129094,946133302881385235466849767129091,946133302881385235466849767129089,946133302881385235466849767129093,946133302881385235466849767129088,946133302881385235466849767129092,946133302881385235466849767129090,892891823534393823257579481366536,946151871999683390547705184124935,946151871999683390547705184124934,892891823534393823257579481366533,892805167849703008402214836666372,892891823534393823257579481366531,892805167849703008402214836666370,892786598731404853321359419670529,892786598731404853321359419670528]
def kids18_1_7 : List (List Triple) := [s18_1_172,s18_1_173,s18_1_174,s18_1_175,s18_1_176,s18_1_177,s18_1_160,s18_1_178]
private def maps18_1_7 : List Nat := [946028078078396265530629705433091,946028078078396265530629705433093,946127113187091766317218942681094,946028078078396265530629705433092,946127113187091766317218942681093,946028078078396265530629705433090,946028078078396265530629705433094,946127113187091766317218942681090,946127113187091766317218942681092,946127113187091766317218942681091,946046647196694420611485122428933,946046647196694420611485122428931,946052836890987889431262773116934,946052836890987889431262773116933,946046647196694420611485122428932,946046647196694420611485122428930,946046647196694420611485122428934,946052836890987889431262773116930,946052836890987889431262773116931,946052836890987889431262773116932,892904202958398509518657247674374,892792788425698322470990244118534,946052836890987889431262773116935,892910392652691978338434898362374,892811357543996477221992487354374,892891823534393823257579481366534,892786598731404853321359419670535,892805167849703008402214836666374,892885633840100354107948656918534,892786598731404853321359419670534,946034267772689734680260529881090,946034267772689734680260529881094,946034267772689734680260529881092,946133302881385235466849767129092,946034267772689734680260529881091,946133302881385235466849767129091,946133302881385235466849767129094,946133302881385235466849767129090,946034267772689734680260529881093,946133302881385235466849767129093,946145682305389921727927533436930,946145682305389921727927533436934,946145682305389921727927533436931,946151871999683390547705184124934,946145682305389921727927533436933,946145682305389921727927533436932,892805167849703008402214836666373,892786598731404853321359419670532,892786598731404853321359419670531,892786598731404853321359419670530,946052836890987889431262773116928,946052836890987889431262773116929,946127113187091766317218942681089,946145682305389921727927533436929,946046647196694420611485122428929,946034267772689734680260529881089,946133302881385235466849767129089,946028078078396265530629705433089,892786598731404853321359419670529,892786598731404853321359419670528]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_1_0LL : allSteps graph18_1.1 kids18_1_0 (List.take 10 (List.take 21 (starPaths graph18_1.1 s18_1_172 0xa9876543210b 8))) (List.take 10 (List.take 21 maps18_1_0)) = true := by decide +kernel
  private theorem pass18_1_0LR : allSteps graph18_1.1 kids18_1_0 (List.drop 10 (List.take 21 (starPaths graph18_1.1 s18_1_172 0xa9876543210b 8))) (List.drop 10 (List.take 21 maps18_1_0)) = true := by decide +kernel
  private theorem pass18_1_0L : allSteps graph18_1.1 kids18_1_0 (List.take 21 (starPaths graph18_1.1 s18_1_172 0xa9876543210b 8)) (List.take 21 maps18_1_0) = true := divide 10 pass18_1_0LL pass18_1_0LR
  private theorem pass18_1_0RL : allSteps graph18_1.1 kids18_1_0 (List.take 10 (List.drop 21 (starPaths graph18_1.1 s18_1_172 0xa9876543210b 8))) (List.take 10 (List.drop 21 maps18_1_0)) = true := by decide +kernel
  private theorem pass18_1_0RR : allSteps graph18_1.1 kids18_1_0 (List.drop 10 (List.drop 21 (starPaths graph18_1.1 s18_1_172 0xa9876543210b 8))) (List.drop 10 (List.drop 21 maps18_1_0)) = true := by decide +kernel
  private theorem pass18_1_0R : allSteps graph18_1.1 kids18_1_0 (List.drop 21 (starPaths graph18_1.1 s18_1_172 0xa9876543210b 8)) (List.drop 21 maps18_1_0) = true := divide 10 pass18_1_0RL pass18_1_0RR
  private theorem pass18_1_0 : allSteps graph18_1.1 kids18_1_0 (starPaths graph18_1.1 s18_1_172 0xa9876543210b 8) maps18_1_0 = true := divide 21 pass18_1_0L pass18_1_0R
  theorem branch18_1_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_1_0, Remainder graph18_1.1 B m keys) :
      Remainder graph18_1.1 s18_1_172 m keys :=
    reduce 0xa9876543210b 8 maps18_1_0 pass18_1_0 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_1_1LL : allSteps graph18_1.1 kids18_1_1 (List.take 10 (List.take 21 (starPaths graph18_1.1 s18_1_173 0xa9876543210b 8))) (List.take 10 (List.take 21 maps18_1_1)) = true := by decide +kernel
  private theorem pass18_1_1LR : allSteps graph18_1.1 kids18_1_1 (List.drop 10 (List.take 21 (starPaths graph18_1.1 s18_1_173 0xa9876543210b 8))) (List.drop 10 (List.take 21 maps18_1_1)) = true := by decide +kernel
  private theorem pass18_1_1L : allSteps graph18_1.1 kids18_1_1 (List.take 21 (starPaths graph18_1.1 s18_1_173 0xa9876543210b 8)) (List.take 21 maps18_1_1) = true := divide 10 pass18_1_1LL pass18_1_1LR
  private theorem pass18_1_1RL : allSteps graph18_1.1 kids18_1_1 (List.take 10 (List.drop 21 (starPaths graph18_1.1 s18_1_173 0xa9876543210b 8))) (List.take 10 (List.drop 21 maps18_1_1)) = true := by decide +kernel
  private theorem pass18_1_1RR : allSteps graph18_1.1 kids18_1_1 (List.drop 10 (List.drop 21 (starPaths graph18_1.1 s18_1_173 0xa9876543210b 8))) (List.drop 10 (List.drop 21 maps18_1_1)) = true := by decide +kernel
  private theorem pass18_1_1R : allSteps graph18_1.1 kids18_1_1 (List.drop 21 (starPaths graph18_1.1 s18_1_173 0xa9876543210b 8)) (List.drop 21 maps18_1_1) = true := divide 10 pass18_1_1RL pass18_1_1RR
  private theorem pass18_1_1 : allSteps graph18_1.1 kids18_1_1 (starPaths graph18_1.1 s18_1_173 0xa9876543210b 8) maps18_1_1 = true := divide 21 pass18_1_1L pass18_1_1R
  theorem branch18_1_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_1_1, Remainder graph18_1.1 B m keys) :
      Remainder graph18_1.1 s18_1_173 m keys :=
    reduce 0xa9876543210b 8 maps18_1_1 pass18_1_1 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_1_2LL : allSteps graph18_1.1 kids18_1_2 (List.take 12 (List.take 25 (starPaths graph18_1.1 s18_1_174 0xa9876543210b 8))) (List.take 12 (List.take 25 maps18_1_2)) = true := by decide +kernel
  private theorem pass18_1_2LR : allSteps graph18_1.1 kids18_1_2 (List.drop 12 (List.take 25 (starPaths graph18_1.1 s18_1_174 0xa9876543210b 8))) (List.drop 12 (List.take 25 maps18_1_2)) = true := by decide +kernel
  private theorem pass18_1_2L : allSteps graph18_1.1 kids18_1_2 (List.take 25 (starPaths graph18_1.1 s18_1_174 0xa9876543210b 8)) (List.take 25 maps18_1_2) = true := divide 12 pass18_1_2LL pass18_1_2LR
  private theorem pass18_1_2RL : allSteps graph18_1.1 kids18_1_2 (List.take 12 (List.drop 25 (starPaths graph18_1.1 s18_1_174 0xa9876543210b 8))) (List.take 12 (List.drop 25 maps18_1_2)) = true := by decide +kernel
  private theorem pass18_1_2RR : allSteps graph18_1.1 kids18_1_2 (List.drop 12 (List.drop 25 (starPaths graph18_1.1 s18_1_174 0xa9876543210b 8))) (List.drop 12 (List.drop 25 maps18_1_2)) = true := by decide +kernel
  private theorem pass18_1_2R : allSteps graph18_1.1 kids18_1_2 (List.drop 25 (starPaths graph18_1.1 s18_1_174 0xa9876543210b 8)) (List.drop 25 maps18_1_2) = true := divide 12 pass18_1_2RL pass18_1_2RR
  private theorem pass18_1_2 : allSteps graph18_1.1 kids18_1_2 (starPaths graph18_1.1 s18_1_174 0xa9876543210b 8) maps18_1_2 = true := divide 25 pass18_1_2L pass18_1_2R
  theorem branch18_1_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_1_2, Remainder graph18_1.1 B m keys) :
      Remainder graph18_1.1 s18_1_174 m keys :=
    reduce 0xa9876543210b 8 maps18_1_2 pass18_1_2 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_1_3LL : allSteps graph18_1.1 kids18_1_3 (List.take 12 (List.take 25 (starPaths graph18_1.1 s18_1_175 0xa9876543210b 8))) (List.take 12 (List.take 25 maps18_1_3)) = true := by decide +kernel
  private theorem pass18_1_3LR : allSteps graph18_1.1 kids18_1_3 (List.drop 12 (List.take 25 (starPaths graph18_1.1 s18_1_175 0xa9876543210b 8))) (List.drop 12 (List.take 25 maps18_1_3)) = true := by decide +kernel
  private theorem pass18_1_3L : allSteps graph18_1.1 kids18_1_3 (List.take 25 (starPaths graph18_1.1 s18_1_175 0xa9876543210b 8)) (List.take 25 maps18_1_3) = true := divide 12 pass18_1_3LL pass18_1_3LR
  private theorem pass18_1_3RL : allSteps graph18_1.1 kids18_1_3 (List.take 12 (List.drop 25 (starPaths graph18_1.1 s18_1_175 0xa9876543210b 8))) (List.take 12 (List.drop 25 maps18_1_3)) = true := by decide +kernel
  private theorem pass18_1_3RR : allSteps graph18_1.1 kids18_1_3 (List.drop 12 (List.drop 25 (starPaths graph18_1.1 s18_1_175 0xa9876543210b 8))) (List.drop 12 (List.drop 25 maps18_1_3)) = true := by decide +kernel
  private theorem pass18_1_3R : allSteps graph18_1.1 kids18_1_3 (List.drop 25 (starPaths graph18_1.1 s18_1_175 0xa9876543210b 8)) (List.drop 25 maps18_1_3) = true := divide 12 pass18_1_3RL pass18_1_3RR
  private theorem pass18_1_3 : allSteps graph18_1.1 kids18_1_3 (starPaths graph18_1.1 s18_1_175 0xa9876543210b 8) maps18_1_3 = true := divide 25 pass18_1_3L pass18_1_3R
  theorem branch18_1_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_1_3, Remainder graph18_1.1 B m keys) :
      Remainder graph18_1.1 s18_1_175 m keys :=
    reduce 0xa9876543210b 8 maps18_1_3 pass18_1_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_1_4LL : allSteps graph18_1.1 kids18_1_4 (List.take 12 (List.take 25 (starPaths graph18_1.1 s18_1_176 0xa9876543210b 8))) (List.take 12 (List.take 25 maps18_1_4)) = true := by decide +kernel
  private theorem pass18_1_4LR : allSteps graph18_1.1 kids18_1_4 (List.drop 12 (List.take 25 (starPaths graph18_1.1 s18_1_176 0xa9876543210b 8))) (List.drop 12 (List.take 25 maps18_1_4)) = true := by decide +kernel
  private theorem pass18_1_4L : allSteps graph18_1.1 kids18_1_4 (List.take 25 (starPaths graph18_1.1 s18_1_176 0xa9876543210b 8)) (List.take 25 maps18_1_4) = true := divide 12 pass18_1_4LL pass18_1_4LR
  private theorem pass18_1_4RL : allSteps graph18_1.1 kids18_1_4 (List.take 12 (List.drop 25 (starPaths graph18_1.1 s18_1_176 0xa9876543210b 8))) (List.take 12 (List.drop 25 maps18_1_4)) = true := by decide +kernel
  private theorem pass18_1_4RR : allSteps graph18_1.1 kids18_1_4 (List.drop 12 (List.drop 25 (starPaths graph18_1.1 s18_1_176 0xa9876543210b 8))) (List.drop 12 (List.drop 25 maps18_1_4)) = true := by decide +kernel
  private theorem pass18_1_4R : allSteps graph18_1.1 kids18_1_4 (List.drop 25 (starPaths graph18_1.1 s18_1_176 0xa9876543210b 8)) (List.drop 25 maps18_1_4) = true := divide 12 pass18_1_4RL pass18_1_4RR
  private theorem pass18_1_4 : allSteps graph18_1.1 kids18_1_4 (starPaths graph18_1.1 s18_1_176 0xa9876543210b 8) maps18_1_4 = true := divide 25 pass18_1_4L pass18_1_4R
  theorem branch18_1_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_1_4, Remainder graph18_1.1 B m keys) :
      Remainder graph18_1.1 s18_1_176 m keys :=
    reduce 0xa9876543210b 8 maps18_1_4 pass18_1_4 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_1_5LL : allSteps graph18_1.1 kids18_1_5 (List.take 12 (List.take 25 (starPaths graph18_1.1 s18_1_177 0xa9876543210b 8))) (List.take 12 (List.take 25 maps18_1_5)) = true := by decide +kernel
  private theorem pass18_1_5LR : allSteps graph18_1.1 kids18_1_5 (List.drop 12 (List.take 25 (starPaths graph18_1.1 s18_1_177 0xa9876543210b 8))) (List.drop 12 (List.take 25 maps18_1_5)) = true := by decide +kernel
  private theorem pass18_1_5L : allSteps graph18_1.1 kids18_1_5 (List.take 25 (starPaths graph18_1.1 s18_1_177 0xa9876543210b 8)) (List.take 25 maps18_1_5) = true := divide 12 pass18_1_5LL pass18_1_5LR
  private theorem pass18_1_5RL : allSteps graph18_1.1 kids18_1_5 (List.take 12 (List.drop 25 (starPaths graph18_1.1 s18_1_177 0xa9876543210b 8))) (List.take 12 (List.drop 25 maps18_1_5)) = true := by decide +kernel
  private theorem pass18_1_5RR : allSteps graph18_1.1 kids18_1_5 (List.drop 12 (List.drop 25 (starPaths graph18_1.1 s18_1_177 0xa9876543210b 8))) (List.drop 12 (List.drop 25 maps18_1_5)) = true := by decide +kernel
  private theorem pass18_1_5R : allSteps graph18_1.1 kids18_1_5 (List.drop 25 (starPaths graph18_1.1 s18_1_177 0xa9876543210b 8)) (List.drop 25 maps18_1_5) = true := divide 12 pass18_1_5RL pass18_1_5RR
  private theorem pass18_1_5 : allSteps graph18_1.1 kids18_1_5 (starPaths graph18_1.1 s18_1_177 0xa9876543210b 8) maps18_1_5 = true := divide 25 pass18_1_5L pass18_1_5R
  theorem branch18_1_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_1_5, Remainder graph18_1.1 B m keys) :
      Remainder graph18_1.1 s18_1_177 m keys :=
    reduce 0xa9876543210b 8 maps18_1_5 pass18_1_5 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_1_6LL : allSteps graph18_1.1 kids18_1_6 (List.take 11 (List.take 23 (starPaths graph18_1.1 s18_1_178 0xa9876543210b 8))) (List.take 11 (List.take 23 maps18_1_6)) = true := by decide +kernel
  private theorem pass18_1_6LR : allSteps graph18_1.1 kids18_1_6 (List.drop 11 (List.take 23 (starPaths graph18_1.1 s18_1_178 0xa9876543210b 8))) (List.drop 11 (List.take 23 maps18_1_6)) = true := by decide +kernel
  private theorem pass18_1_6L : allSteps graph18_1.1 kids18_1_6 (List.take 23 (starPaths graph18_1.1 s18_1_178 0xa9876543210b 8)) (List.take 23 maps18_1_6) = true := divide 11 pass18_1_6LL pass18_1_6LR
  private theorem pass18_1_6RL : allSteps graph18_1.1 kids18_1_6 (List.take 11 (List.drop 23 (starPaths graph18_1.1 s18_1_178 0xa9876543210b 8))) (List.take 11 (List.drop 23 maps18_1_6)) = true := by decide +kernel
  private theorem pass18_1_6RR : allSteps graph18_1.1 kids18_1_6 (List.drop 11 (List.drop 23 (starPaths graph18_1.1 s18_1_178 0xa9876543210b 8))) (List.drop 11 (List.drop 23 maps18_1_6)) = true := by decide +kernel
  private theorem pass18_1_6R : allSteps graph18_1.1 kids18_1_6 (List.drop 23 (starPaths graph18_1.1 s18_1_178 0xa9876543210b 8)) (List.drop 23 maps18_1_6) = true := divide 11 pass18_1_6RL pass18_1_6RR
  private theorem pass18_1_6 : allSteps graph18_1.1 kids18_1_6 (starPaths graph18_1.1 s18_1_178 0xa9876543210b 8) maps18_1_6 = true := divide 23 pass18_1_6L pass18_1_6R
  theorem branch18_1_6 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_1_6, Remainder graph18_1.1 B m keys) :
      Remainder graph18_1.1 s18_1_178 m keys :=
    reduce 0xa9876543210b 8 maps18_1_6 pass18_1_6 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_1_7LL : allSteps graph18_1.1 kids18_1_7 (List.take 15 (List.take 30 (starPaths graph18_1.1 s18_1_179 0xba9876432105 8))) (List.take 15 (List.take 30 maps18_1_7)) = true := by decide +kernel
  private theorem pass18_1_7LR : allSteps graph18_1.1 kids18_1_7 (List.drop 15 (List.take 30 (starPaths graph18_1.1 s18_1_179 0xba9876432105 8))) (List.drop 15 (List.take 30 maps18_1_7)) = true := by decide +kernel
  private theorem pass18_1_7L : allSteps graph18_1.1 kids18_1_7 (List.take 30 (starPaths graph18_1.1 s18_1_179 0xba9876432105 8)) (List.take 30 maps18_1_7) = true := divide 15 pass18_1_7LL pass18_1_7LR
  private theorem pass18_1_7RL : allSteps graph18_1.1 kids18_1_7 (List.take 15 (List.drop 30 (starPaths graph18_1.1 s18_1_179 0xba9876432105 8))) (List.take 15 (List.drop 30 maps18_1_7)) = true := by decide +kernel
  private theorem pass18_1_7RR : allSteps graph18_1.1 kids18_1_7 (List.drop 15 (List.drop 30 (starPaths graph18_1.1 s18_1_179 0xba9876432105 8))) (List.drop 15 (List.drop 30 maps18_1_7)) = true := by decide +kernel
  private theorem pass18_1_7R : allSteps graph18_1.1 kids18_1_7 (List.drop 30 (starPaths graph18_1.1 s18_1_179 0xba9876432105 8)) (List.drop 30 maps18_1_7) = true := divide 15 pass18_1_7RL pass18_1_7RR
  private theorem pass18_1_7 : allSteps graph18_1.1 kids18_1_7 (starPaths graph18_1.1 s18_1_179 0xba9876432105 8) maps18_1_7 = true := divide 30 pass18_1_7L pass18_1_7R
  theorem branch18_1_7 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_1_7, Remainder graph18_1.1 B m keys) :
      Remainder graph18_1.1 s18_1_179 m keys :=
    reduce 0xba9876432105 8 maps18_1_7 pass18_1_7 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_1 : List Nat := [0x79a57856948a46b37b36a2ab26824523918914713508b067034012,0x7ab57856948a46b37936a29a26824523b18914713508b067034012,0x79a5785694ab46837b36a28a26b24523918914713508b067034012,0x79a68a5784ab45637b36926b25924823a18914713508b067034012,0x79a6ab57848a45637b36926825924b23a18914713508b067034012,0x7ab69a57848a45637936b26825924b23a18914713508b067034012,0x89a57856947b46a37a36b2ab26824523917914813508b067034012,0x89a6ab57847b45637a36926825924a23b17914813508b067034012,0x68a57856947a46b39a37b2ab28924523617914813508b067034012,0x89a57856947a46b37b36a2ab26824523917914813508b067034012,0x6ab68957847a45639a37b28a25924b23617914813508b067034012,0x89a6ab57847a45637b36926825924b23a17914813508b067034012,0x78a57956847b46a39a36b2ab26924823518914513708b067034012,0x78a57956847b46a3ab36929a26b24823518914513708b067034012,0x7ab57956847846a39a36b28a26924b23518914513708b067034012,0x78a69a57947b4683ab35626b25824a23918914513708b067034012,0x78a6ab57947b46839a35626925824a23b18914513708b067034012,0x7ab68a57947846b39a35626925824a23b18914513708b067034012,0x79a68a57847b4563ab36928926b24a23515914813708b067034012,0x7ab78956846a45739a36b28a26924b23515914813708b067034012,0x79a68957847b46a3ab35628a26b24523915914813708b067034012,0x7ab78968a46b45739a35626925824a23b15914813708b067034012,0x89a57956847a46b37b36a2ab26924823517814513908b067034012,0x89a6ab57947a46837b35626925824b23a17814513908b067034012,0x69a57956848a47b37a36b2ab28924623517814513908b067034012,0x89a57956847b46a37a36b2ab26924823517814513908b067034012,0x6ab68957948a47b37a35629a25824623b17814513908b067034012,0x89a6ab57947b46837a35626925824a23b17814513908b067034012,0x78a69a5794ab46837b35628926b24523a15814713908b067034012,0x7ab78956948a46b36a35729a26824523b15814713908b067034012,0x78a6895794ab45637b36a29a26b24823515814713908b067034012,0x7ab78969a48a45636b35726825924b23a15814713908b067034012,0x79a57856948b46a3ab36728a26b24523918914713507b068034012,0x67a57856948a46b3ab37929a28b24523618914713507b068034012,0x79a57856948a46b3ab36728b26a24523918914713507b068034012,0x78a69a57946b4583ab36728b25624a23918914713507b068034012,0x78a69a57948b4563ab36726b25824a23918914713507b068034012,0x78a6ab57948b45639a36726925824a23b18914713507b068034012,0x78a69a56746b4583ab37928b25924a23618914713507b068034012,0x78a69a5674ab45837936b28b25924623a18914713507b068034012,0x89a57856947a46b3ab36728b26a24523917914813507b068034012,0x78a69a58946b4573ab36728b25624a23917914813507b068034012,0x8ab57856947a46b39a36728926a24523b17914813507b068034012,0x89a5785694ab46737a36b28b26a24523917914813507b068034012,0x78a69a57948b4673ab35626b25824a23918914513707b068034012,0x78a6ab57948b46739a35626925824a23b18914513707b068034012,0x8ab79a56747846a36b35926925824b23a18914513707b068034012,0x6ab67957848b47a39a35628a25924623b18914513707b068034012,0x8ab67957847a45639a36b28926a24b23515914813707b068034012,0x89a67957847a46b3ab35628b26a24523915914813707b068034012,0x8ab67957847a46b39a35628926a24523b15914813707b068034012,0x89a6ab57948b46737a35626925824a23b17814513907b068034012,0x78967a56948a46b3ab35729a28b24523615814713907b068034012,0x78a69a57948b4563ab36728926b24a23515814713907b068034012,0x79a68a5674ab45837b36928b25924623a18914713507806b034012,0x8ab79a56746a45837b36926825924b23a18914713507806b034012,0x7ab57956848b46a39a36728a26924523b18914713507806b034012,0x7ab68a57948b45639a36726925824a23b18914713507806b034012,0x89a67a5684ab45737b36928b25924623a17914813507806b034012,0x8ab58956747b46a37a36929a26824523b17914813507806b034012,0x7ab68a57948b46739a35626925824a23b18914513707806b034012,0x67a57956848a47b3ab36929a28b24623518914513707806b034012,0x89a7ab67948b45636a35726825924a23b15814713907806b034012,0x8ab67958947b46a37a35629a26824523b15714813907806b034012,0x78a67b56946a4583ab37929a26824b23518915713408b047036012,0x79a6ab67848a45637b35926925824b23a18915713408b047036012,0x78a69a5674ab46837b35928926b24523a17915813408b047036012,0x79a68967b46a4583ab35728a25624b23917815913408b047036012,0x79a68967b48a4563ab35726a25824b23917815913408b047036012,0x7ab68a67946b45839a35728925624a23b17815913408b047036012,0x78a67b57956846a39a34b2ab26924823518914513708b047036012,0x79a6ab58956746837b34a28a26924b23517814513908b047036012,0x69a67b57956848a37a34b2ab28924623517814513908b047036012,0x89a67b57956846a37a34b2ab26924823517814513908b047036012,0x89a7ab67956846a35734b26b25924823a17814513908b047036012,0x89a67b57856946a37a34b2ab26824523917914813508b047036012,0x78a69a58956746b37b34a2ab26824523917914813508b047036012,0x7ab68a67957845639a34b28926b24a23515914813708b047036012,0x7ab68a67957846b39a34528925624a23b15914813708b047036012,0x79a68967b57846a3ab34528a25624b23915914813708b047036012,0x78a6ab67958945637b34a29a26824b23515714813908b047036012,0x79a6ab67858945637b34a28a26924b23515714813908b047036012,0x78969a67b5684ab37a34528a25924623b15714813908b047036012,0x7ab68b58956746a39a34728a26924523b17914813507804b036012,0x89a6ab56747a46837b35928b26924523a17915813407804b036012,0x8ab69a56747a46837b35928926b24523a17915813407804b036012,0x8ab68967b46a45737a35929a25624823b17915813407804b036012,0x8ab69a67b46845737a35928925624a23b17915813407804b036012,0x8ab79a68956746a37b34526b25924823a15814713907804b036012,0x8ab68967b57946a37a34529a25624823b15814713907804b036012,0x8ab69a67b57946837a34528925624a23b15814713907804b036012,0x79a6ab56848a46737b35928b26924523a18915713407804b036012,0x7ab69a68b56745837934a28a25924623b18914713507804b036012,0x7ab69a67848a45736b35928925624b23a17915813408b046037012,0x7ab69a67857945836b34a28a25624b23918914713508b046037012,0x78a69a58956747b36b34a2ab26824523917914813508b046037012,0x7ab69a67858945736b34a28a25624b23917914813508b046037012,0x7ab69a67857948a35634b28926b24523a15814713908b046037012,0x7ab69a67857948a36b34528925624b23a15814713908b046037012,0x7ab78969a56748a36b34526825924b23a15814713908b046037012,0x78969a67b56847a3ab34528a25924b23615714813908b046037012,0x69a57956848a47b37a36b3452ab28924617813912508b067023014,0x78969a56848a47b37a36b3452ab25924615713912808b067023014]
theorem sub18_1 : reps18_1 ⊆ reps18_1 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_0 : Remainder graph18_1.1 s18_1_0 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x22] [] sub18_1 (by decide +kernel)
  theorem end18_1_1 : Remainder graph18_1.1 s18_1_1 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x21,x24,x32,x35,x40,x41,x52,x56,x57] [946127113187091766317218942681136, 946145682305389921727927533437005] sub18_1 (by decide +kernel)
  theorem end18_1_2 : Remainder graph18_1.1 s18_1_2 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x27,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_3 : Remainder graph18_1.1 s18_1_3 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x27,x35] [] sub18_1 (by decide +kernel)
  theorem end18_1_4 : Remainder graph18_1.1 s18_1_4 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x21,x24,x27,x32,x40,x41,x52,x56,x57] [946145682305389921727927533436946, 946151871999683390547705184124996] sub18_1 (by decide +kernel)
  theorem end18_1_5 : Remainder graph18_1.1 s18_1_5 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x27,x35] [] sub18_1 (by decide +kernel)
  theorem end18_1_6 : Remainder graph18_1.1 s18_1_6 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x16,x22,x27,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_7 : Remainder graph18_1.1 s18_1_7 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x11,x12] [] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_8 : Remainder graph18_1.1 s18_1_8 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x6] [] sub18_1 (by decide +kernel)
  theorem end18_1_9 : Remainder graph18_1.1 s18_1_9 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x6] [] sub18_1 (by decide +kernel)
  theorem end18_1_10 : Remainder graph18_1.1 s18_1_10 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x22] [] sub18_1 (by decide +kernel)
  theorem end18_1_11 : Remainder graph18_1.1 s18_1_11 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x16,x22] [] sub18_1 (by decide +kernel)
  theorem end18_1_12 : Remainder graph18_1.1 s18_1_12 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x11,x12] [] sub18_1 (by decide +kernel)
  theorem end18_1_13 : Remainder graph18_1.1 s18_1_13 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x11,x12] [] sub18_1 (by decide +kernel)
  theorem end18_1_14 : Remainder graph18_1.1 s18_1_14 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x21,x24,x27,x30,x33,x39,x41,x52,x56,x57] [946145682305389921727927533436948, 892805167849703008402214836666435] sub18_1 (by decide +kernel)
  theorem end18_1_15 : Remainder graph18_1.1 s18_1_15 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x3,x11,x12,x13,x27,x35] [] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_16 : Remainder graph18_1.1 s18_1_16 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x16,x22] [] sub18_1 (by decide +kernel)
  theorem end18_1_17 : Remainder graph18_1.1 s18_1_17 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x22,x24,x35,x52,x56] [946151871999683390547705184124949] sub18_1 (by decide +kernel)
  theorem end18_1_18 : Remainder graph18_1.1 s18_1_18 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x11,x12,x13,x27,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_19 : Remainder graph18_1.1 s18_1_19 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x5,x11,x12,x27,x35] [] sub18_1 (by decide +kernel)
  theorem end18_1_20 : Remainder graph18_1.1 s18_1_20 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x13] [] sub18_1 (by decide +kernel)
  theorem end18_1_21 : Remainder graph18_1.1 s18_1_21 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x5,x11,x12,x16,x27,x30,x35] [] sub18_1 (by decide +kernel)
  theorem end18_1_22 : Remainder graph18_1.1 s18_1_22 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x5,x11,x12,x13,x27,x35] [] sub18_1 (by decide +kernel)
  theorem end18_1_23 : Remainder graph18_1.1 s18_1_23 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x5,x11,x12,x13,x16,x22,x24,x27,x30,x33,x35,x51,x52,x56] [946133302881385235466849767129157, 892885633840100354107948656918577] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_24 : Remainder graph18_1.1 s18_1_24 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x3,x6,x11,x12] [] sub18_1 (by decide +kernel)
  theorem end18_1_25 : Remainder graph18_1.1 s18_1_25 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x3,x6,x11,x12,x16] [] sub18_1 (by decide +kernel)
  theorem end18_1_26 : Remainder graph18_1.1 s18_1_26 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x3,x6,x11,x12,x13] [] sub18_1 (by decide +kernel)
  theorem end18_1_27 : Remainder graph18_1.1 s18_1_27 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x5,x11,x12] [] sub18_1 (by decide +kernel)
  theorem end18_1_28 : Remainder graph18_1.1 s18_1_28 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x5,x6,x11,x12,x16] [] sub18_1 (by decide +kernel)
  theorem end18_1_29 : Remainder graph18_1.1 s18_1_29 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x5,x6,x11,x12,x16] [] sub18_1 (by decide +kernel)
  theorem end18_1_30 : Remainder graph18_1.1 s18_1_30 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x5,x6,x11,x12,x16,x22,x24,x27,x35,x39] [] sub18_1 (by decide +kernel)
  theorem end18_1_31 : Remainder graph18_1.1 s18_1_31 18 reps18_1 :=
    close reps18_1 [x1,x0,x3,x5,x6,x11,x12,x13,x16] [] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_32 : Remainder graph18_1.1 s18_1_32 18 reps18_1 :=
    close reps18_1 [x1,x0,x3,x5,x6,x11,x12,x13,x16,x21,x24,x30,x33,x39,x51,x60] [892792788425698322470990244118547, 946052836890987889431262773116947] sub18_1 (by decide +kernel)
  theorem end18_1_33 : Remainder graph18_1.1 s18_1_33 18 reps18_1 :=
    close reps18_1 [x1,x0,x3,x5,x6,x11,x12,x13,x16,x21,x24,x30,x52,x57] [892904202958398509518657247674447] sub18_1 (by decide +kernel)
  theorem end18_1_34 : Remainder graph18_1.1 s18_1_34 18 reps18_1 :=
    close reps18_1 [x2,x0,x3,x5,x11,x12,x13,x16,x21,x22,x24,x30,x35,x51,x52,x56,x57] [946127113187091766317218942681166, 946145682305389921727927533436978] sub18_1 (by decide +kernel)
  theorem end18_1_35 : Remainder graph18_1.1 s18_1_35 18 reps18_1 :=
    close reps18_1 [x2,x0,x3,x5,x6,x11,x12,x13,x16,x22,x24,x27,x35,x39] [] sub18_1 (by decide +kernel)
  theorem end18_1_36 : Remainder graph18_1.1 s18_1_36 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x21] [] sub18_1 (by decide +kernel)
  theorem end18_1_37 : Remainder graph18_1.1 s18_1_37 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x21] [] sub18_1 (by decide +kernel)
  theorem end18_1_38 : Remainder graph18_1.1 s18_1_38 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13] [] sub18_1 (by decide +kernel)
  theorem end18_1_39 : Remainder graph18_1.1 s18_1_39 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13] [] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_40 : Remainder graph18_1.1 s18_1_40 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x21] [] sub18_1 (by decide +kernel)
  theorem end18_1_41 : Remainder graph18_1.1 s18_1_41 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x21,x24,x41,x53,x56] [946151871999683390547705184124959] sub18_1 (by decide +kernel)
  theorem end18_1_42 : Remainder graph18_1.1 s18_1_42 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x22,x24,x26,x30,x32,x35,x40,x52,x56,x57] [946145682305389921727927533436958, 892891823534393823257579481366585] sub18_1 (by decide +kernel)
  theorem end18_1_43 : Remainder graph18_1.1 s18_1_43 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x11,x12,x13,x26,x32] [] sub18_1 (by decide +kernel)
  theorem end18_1_44 : Remainder graph18_1.1 s18_1_44 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x21,x22,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_45 : Remainder graph18_1.1 s18_1_45 18 reps18_1 :=
    close reps18_1 [x7,x0,x1,x2,x11,x12,x13,x16,x21,x22,x32,x40,x51,x60] [946133302881385235466849767129153] sub18_1 (by decide +kernel)
  theorem end18_1_46 : Remainder graph18_1.1 s18_1_46 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x21,x22,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_47 : Remainder graph18_1.1 s18_1_47 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x21,x22,x35,x40,x51,x52] [892885633840100354107948656918581] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_48 : Remainder graph18_1.1 s18_1_48 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x21,x24,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_49 : Remainder graph18_1.1 s18_1_49 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x21,x24] [] sub18_1 (by decide +kernel)
  theorem end18_1_50 : Remainder graph18_1.1 s18_1_50 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x22,x26,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_51 : Remainder graph18_1.1 s18_1_51 18 reps18_1 :=
    close reps18_1 [x7,x0,x1,x2,x3,x11,x12,x13,x22,x24] [] sub18_1 (by decide +kernel)
  theorem end18_1_52 : Remainder graph18_1.1 s18_1_52 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x6,x11,x12,x24,x32] [] sub18_1 (by decide +kernel)
  theorem end18_1_53 : Remainder graph18_1.1 s18_1_53 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x6,x11,x12,x16,x24,x30,x32] [] sub18_1 (by decide +kernel)
  theorem end18_1_54 : Remainder graph18_1.1 s18_1_54 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x6,x11,x12,x13,x16,x22,x24,x30,x32,x51,x60] [892792788425698322470990244118531, 946151871999683390547705184124990] sub18_1 (by decide +kernel)
  theorem end18_1_55 : Remainder graph18_1.1 s18_1_55 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x6,x11,x12,x13,x24,x32] [] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_56 : Remainder graph18_1.1 s18_1_56 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x5,x6,x11,x12,x16,x21,x24,x30,x40,x51,x60] [892792788425698322470990244118535] sub18_1 (by decide +kernel)
  theorem end18_1_57 : Remainder graph18_1.1 s18_1_57 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x5,x6,x11,x12,x16,x24] [] sub18_1 (by decide +kernel)
  theorem end18_1_58 : Remainder graph18_1.1 s18_1_58 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x5,x6,x11,x12,x13,x16,x22,x24,x26,x30,x32,x35,x40,x51,x60] [892792788425698322470990244118532, 892792788425698322470990244118538, 892792788425698322470990244118539] sub18_1 (by decide +kernel)
  theorem end18_1_59 : Remainder graph18_1.1 s18_1_59 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x5,x6,x11,x12,x13,x16,x22,x24,x26,x30,x35,x40,x52,x57] [892891823534393823257579481366565, 892904202958398509518657247674449, 892904202958398509518657247674448] sub18_1 (by decide +kernel)
  theorem end18_1_60 : Remainder graph18_1.1 s18_1_60 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x3,x11,x12,x13,x16,x21,x22,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_61 : Remainder graph18_1.1 s18_1_61 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x3,x11,x12,x13,x16,x21,x22,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_62 : Remainder graph18_1.1 s18_1_62 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x3,x6,x11,x12,x13,x16,x21,x24,x26,x30,x32,x35,x40,x53,x56,x60] [946052836890987889431262773116933, 892792788425698322470990244118533] sub18_1 (by decide +kernel)
  theorem end18_1_63 : Remainder graph18_1.1 s18_1_63 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x3,x6,x11,x12,x13,x16,x21,x24,x26] [] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_64 : Remainder graph18_1.1 s18_1_64 18 reps18_1 :=
    close reps18_1 [x2,x0,x3,x5,x11,x12,x13,x16,x21,x24,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_65 : Remainder graph18_1.1 s18_1_65 18 reps18_1 :=
    close reps18_1 [x2,x0,x3,x5,x6,x11,x12,x13,x16,x21,x22,x24,x26,x35,x40,x52,x53,x56] [892891823534393823257579481366564, 946046647196694420611485122428964] sub18_1 (by decide +kernel)
  theorem end18_1_66 : Remainder graph18_1.1 s18_1_66 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x21] [] sub18_1 (by decide +kernel)
  theorem end18_1_67 : Remainder graph18_1.1 s18_1_67 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x22,x24,x33,x35,x39,x41,x52,x53,x56] [892885633840100354107948656918625, 946145682305389921727927533437025] sub18_1 (by decide +kernel)
  theorem end18_1_68 : Remainder graph18_1.1 s18_1_68 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x11,x12,x13,x26,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_69 : Remainder graph18_1.1 s18_1_69 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x11,x12,x13,x26,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_70 : Remainder graph18_1.1 s18_1_70 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x21,x26,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_71 : Remainder graph18_1.1 s18_1_71 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x3,x11,x12,x13] [] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_72 : Remainder graph18_1.1 s18_1_72 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x22,x24,x26,x33,x35,x39,x52,x53,x56] [946145682305389921727927533436956, 892891823534393823257579481366584] sub18_1 (by decide +kernel)
  theorem end18_1_73 : Remainder graph18_1.1 s18_1_73 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x26,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_74 : Remainder graph18_1.1 s18_1_74 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x21] [] sub18_1 (by decide +kernel)
  theorem end18_1_75 : Remainder graph18_1.1 s18_1_75 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x5,x11,x16,x21,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_76 : Remainder graph18_1.1 s18_1_76 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x11,x12,x13,x16,x21] [] sub18_1 (by decide +kernel)
  theorem end18_1_77 : Remainder graph18_1.1 s18_1_77 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x5,x11,x16,x21,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_78 : Remainder graph18_1.1 s18_1_78 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11] [] sub18_1 (by decide +kernel)
  theorem end18_1_79 : Remainder graph18_1.1 s18_1_79 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x5,x11,x16,x24,x26,x30] [] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_80 : Remainder graph18_1.1 s18_1_80 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x5,x11,x12,x13,x16,x24] [] sub18_1 (by decide +kernel)
  theorem end18_1_81 : Remainder graph18_1.1 s18_1_81 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x5,x11,x12,x13,x16,x26] [] sub18_1 (by decide +kernel)
  theorem end18_1_82 : Remainder graph18_1.1 s18_1_82 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x3,x11,x12,x13,x24,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_83 : Remainder graph18_1.1 s18_1_83 18 reps18_1 :=
    close reps18_1 [x7,x0,x1,x2,x11,x12,x13,x24,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_84 : Remainder graph18_1.1 s18_1_84 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x3,x11,x12,x13] [] sub18_1 (by decide +kernel)
  theorem end18_1_85 : Remainder graph18_1.1 s18_1_85 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x3,x11,x12,x13,x16,x22,x24,x26,x33,x35,x39,x51,x52,x60] [892792788425698322470990244118586, 946052836890987889431262773116986] sub18_1 (by decide +kernel)
  theorem end18_1_86 : Remainder graph18_1.1 s18_1_86 18 reps18_1 :=
    close reps18_1 [x7,x0,x1,x2,x3,x11,x12,x13,x24,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_87 : Remainder graph18_1.1 s18_1_87 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x5,x6,x11,x12,x16,x21,x24,x30] [] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_88 : Remainder graph18_1.1 s18_1_88 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x5,x11,x12,x16,x21,x26,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_89 : Remainder graph18_1.1 s18_1_89 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x5,x6,x11,x12,x13,x16,x22,x24,x26,x35,x41] [] sub18_1 (by decide +kernel)
  theorem end18_1_90 : Remainder graph18_1.1 s18_1_90 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x5,x6,x11,x16,x24,x26,x30,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_91 : Remainder graph18_1.1 s18_1_91 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x5,x6,x11,x12,x13,x16,x22,x24,x26,x35,x39] [] sub18_1 (by decide +kernel)
  theorem end18_1_92 : Remainder graph18_1.1 s18_1_92 18 reps18_1 :=
    close reps18_1 [x18,x0,x1,x3,x5,x6,x11,x12,x13,x21,x22,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_93 : Remainder graph18_1.1 s18_1_93 18 reps18_1 :=
    close reps18_1 [x18,x0,x1,x3,x5,x6,x11,x12,x13,x21,x22,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_94 : Remainder graph18_1.1 s18_1_94 18 reps18_1 :=
    close reps18_1 [x11,x0,x1,x3,x5,x6,x12,x13,x16,x21,x24,x26,x30,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_95 : Remainder graph18_1.1 s18_1_95 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x3,x11,x12,x13,x16,x21,x24,x26,x33] [] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_96 : Remainder graph18_1.1 s18_1_96 18 reps18_1 :=
    close reps18_1 [x2,x0,x3,x5,x11,x12,x13,x16,x21,x24,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_97 : Remainder graph18_1.1 s18_1_97 18 reps18_1 :=
    close reps18_1 [x2,x0,x3,x5,x6,x11,x16,x21,x22,x24,x26,x33,x35,x39] [] sub18_1 (by decide +kernel)
  theorem end18_1_98 : Remainder graph18_1.1 s18_1_98 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x21] [] sub18_1 (by decide +kernel)
  theorem end18_1_99 : Remainder graph18_1.1 s18_1_99 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x22,x24,x33,x35,x39,x41,x52,x53,x56] [892885633840100354107948656918626, 946145682305389921727927533437026] sub18_1 (by decide +kernel)
  theorem end18_1_100 : Remainder graph18_1.1 s18_1_100 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x26,x32] [] sub18_1 (by decide +kernel)
  theorem end18_1_101 : Remainder graph18_1.1 s18_1_101 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x26,x32,x40,x52,x57] [892904202958398509518657247674431] sub18_1 (by decide +kernel)
  theorem end18_1_102 : Remainder graph18_1.1 s18_1_102 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x3,x11,x12,x13] [] sub18_1 (by decide +kernel)
  theorem end18_1_103 : Remainder graph18_1.1 s18_1_103 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x21,x24,x26,x35,x39,x40,x41,x52,x53,x56] [892891823534393823257579481366622, 946151871999683390547705184125027] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_104 : Remainder graph18_1.1 s18_1_104 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x3,x11,x12,x13] [] sub18_1 (by decide +kernel)
  theorem end18_1_105 : Remainder graph18_1.1 s18_1_105 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x26,x32,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_106 : Remainder graph18_1.1 s18_1_106 18 reps18_1 :=
    close reps18_1 [x7,x0,x1,x2,x11,x12,x13,x16,x21] [] sub18_1 (by decide +kernel)
  theorem end18_1_107 : Remainder graph18_1.1 s18_1_107 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x5,x11,x16,x21,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_108 : Remainder graph18_1.1 s18_1_108 18 reps18_1 :=
    close reps18_1 [x7,x0,x1,x2,x3,x11,x16,x21,x22,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_109 : Remainder graph18_1.1 s18_1_109 18 reps18_1 :=
    close reps18_1 [x7,x0,x1,x2,x3,x11,x12,x13,x16,x21,x24,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_110 : Remainder graph18_1.1 s18_1_110 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x5,x11] [] sub18_1 (by decide +kernel)
  theorem end18_1_111 : Remainder graph18_1.1 s18_1_111 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x5,x11,x12,x13,x16,x22,x24,x26,x32,x33,x39,x40,x53,x56,x60] [892792788425698322470990244118583, 946052836890987889431262773116967] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_112 : Remainder graph18_1.1 s18_1_112 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x5,x11,x16,x24] [] sub18_1 (by decide +kernel)
  theorem end18_1_113 : Remainder graph18_1.1 s18_1_113 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x5,x11,x12,x13,x16,x22,x24,x26,x33,x53,x56] [946052836890987889431262773116966] sub18_1 (by decide +kernel)
  theorem end18_1_114 : Remainder graph18_1.1 s18_1_114 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x6,x11,x12,x24,x32] [] sub18_1 (by decide +kernel)
  theorem end18_1_115 : Remainder graph18_1.1 s18_1_115 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x6,x11] [] sub18_1 (by decide +kernel)
  theorem end18_1_116 : Remainder graph18_1.1 s18_1_116 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x6,x11,x12,x13,x16,x22,x24,x26,x32,x33,x39,x52,x57,x60] [892792788425698322470990244118582, 946052836890987889431262773116982] sub18_1 (by decide +kernel)
  theorem end18_1_117 : Remainder graph18_1.1 s18_1_117 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x6,x11,x16,x24,x32,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_118 : Remainder graph18_1.1 s18_1_118 18 reps18_1 :=
    close reps18_1 [x2,x0,x1,x3,x6,x11,x12,x13] [] sub18_1 (by decide +kernel)
  theorem end18_1_119 : Remainder graph18_1.1 s18_1_119 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x5,x11,x12,x13,x16,x21,x22,x24,x32,x39,x40,x41,x52,x57,x60] [892805167849703008402214836666459, 946133302881385235466849767129179] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_120 : Remainder graph18_1.1 s18_1_120 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x6,x11,x12,x13,x16,x21,x22,x24,x33,x41,x53,x56] [946052836890987889431262773117020] sub18_1 (by decide +kernel)
  theorem end18_1_121 : Remainder graph18_1.1 s18_1_121 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x6,x11,x12,x13,x21,x22,x26,x39,x40,x52,x53,x56,x57] [946151871999683390547705184125016, 946145682305389921727927533437018, 946145682305389921727927533437017] sub18_1 (by decide +kernel)
  theorem end18_1_122 : Remainder graph18_1.1 s18_1_122 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x5,x11,x12,x13,x22,x24,x26,x32] [] sub18_1 (by decide +kernel)
  theorem end18_1_123 : Remainder graph18_1.1 s18_1_123 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x6,x11,x12,x13,x16,x22,x24,x26,x32,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_124 : Remainder graph18_1.1 s18_1_124 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x3,x6,x11,x12,x13,x16,x21,x22,x32,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_125 : Remainder graph18_1.1 s18_1_125 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x3,x6,x11,x12,x13,x21,x22,x32] [] sub18_1 (by decide +kernel)
  theorem end18_1_126 : Remainder graph18_1.1 s18_1_126 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x3,x6,x11,x12,x13,x21,x32] [] sub18_1 (by decide +kernel)
  theorem end18_1_127 : Remainder graph18_1.1 s18_1_127 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x3,x6,x11,x12,x13,x16,x21,x24,x26,x32,x33] [] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_128 : Remainder graph18_1.1 s18_1_128 18 reps18_1 :=
    close reps18_1 [x2,x0,x3,x5,x6,x11,x12,x13,x16,x21,x22,x24,x26,x35,x40,x52,x53,x56] [892891823534393823257579481366563, 946046647196694420611485122428963] sub18_1 (by decide +kernel)
  theorem end18_1_129 : Remainder graph18_1.1 s18_1_129 18 reps18_1 :=
    close reps18_1 [x2,x0,x3,x5,x6,x11,x16,x21,x22,x24,x26,x33,x35,x39] [] sub18_1 (by decide +kernel)
  theorem end18_1_130 : Remainder graph18_1.1 s18_1_130 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x21] [] sub18_1 (by decide +kernel)
  theorem end18_1_131 : Remainder graph18_1.1 s18_1_131 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13] [] sub18_1 (by decide +kernel)
  theorem end18_1_132 : Remainder graph18_1.1 s18_1_132 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x3,x5,x11,x12,x16,x21,x26,x32] [] sub18_1 (by decide +kernel)
  theorem end18_1_133 : Remainder graph18_1.1 s18_1_133 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x3,x5,x11,x12,x26,x32] [] sub18_1 (by decide +kernel)
  theorem end18_1_134 : Remainder graph18_1.1 s18_1_134 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x3,x5,x11,x12,x13,x16,x21,x26,x30,x33,x39,x41,x51,x53,x56] [946151871999683390547705184125021, 892792788425698322470990244118630] sub18_1 (by decide +kernel)
  theorem end18_1_135 : Remainder graph18_1.1 s18_1_135 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x3,x5,x11,x12,x16,x22,x26,x27,x32,x33,x39,x52,x53,x56] [892910392652691978338434898362427, 946145682305389921727927533436994] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_136 : Remainder graph18_1.1 s18_1_136 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x3,x5,x11,x12,x13,x26,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_137 : Remainder graph18_1.1 s18_1_137 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x11,x12,x13,x16,x21,x22] [] sub18_1 (by decide +kernel)
  theorem end18_1_138 : Remainder graph18_1.1 s18_1_138 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x21,x22] [] sub18_1 (by decide +kernel)
  theorem end18_1_139 : Remainder graph18_1.1 s18_1_139 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x11,x12,x13,x22] [] sub18_1 (by decide +kernel)
  theorem end18_1_140 : Remainder graph18_1.1 s18_1_140 18 reps18_1 :=
    close reps18_1 [x7,x0,x1,x2,x11,x12,x13,x22,x32] [] sub18_1 (by decide +kernel)
  theorem end18_1_141 : Remainder graph18_1.1 s18_1_141 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x11,x12,x13,x26] [] sub18_1 (by decide +kernel)
  theorem end18_1_142 : Remainder graph18_1.1 s18_1_142 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x22,x27,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_143 : Remainder graph18_1.1 s18_1_143 18 reps18_1 :=
    close reps18_1 [x7,x0,x1,x2,x3,x11,x12,x13,x16,x22,x27,x30,x32,x52,x56] [892910392652691978338434898362451] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_144 : Remainder graph18_1.1 s18_1_144 18 reps18_1 :=
    close reps18_1 [x5,x0,x1,x2,x3,x11,x12,x13,x16,x22,x26,x30,x33,x51,x53] [946052836890987889431262773116969] sub18_1 (by decide +kernel)
  theorem end18_1_145 : Remainder graph18_1.1 s18_1_145 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x3,x11,x12,x13,x22] [] sub18_1 (by decide +kernel)
  theorem end18_1_146 : Remainder graph18_1.1 s18_1_146 18 reps18_1 :=
    close reps18_1 [x7,x0,x1,x2,x11,x12,x13,x22,x32,x39,x51,x60] [892792788425698322470990244118610] sub18_1 (by decide +kernel)
  theorem end18_1_147 : Remainder graph18_1.1 s18_1_147 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x3,x11,x12,x13,x26] [] sub18_1 (by decide +kernel)
  theorem end18_1_148 : Remainder graph18_1.1 s18_1_148 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x3,x11,x12,x16,x22] [] sub18_1 (by decide +kernel)
  theorem end18_1_149 : Remainder graph18_1.1 s18_1_149 18 reps18_1 :=
    close reps18_1 [x7,x0,x1,x2,x3,x11,x12,x13] [] sub18_1 (by decide +kernel)
  theorem end18_1_150 : Remainder graph18_1.1 s18_1_150 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x5,x6,x11,x12,x16,x21,x22,x32] [] sub18_1 (by decide +kernel)
  theorem end18_1_151 : Remainder graph18_1.1 s18_1_151 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x5,x11,x12,x16,x21,x22,x33] [] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_152 : Remainder graph18_1.1 s18_1_152 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x5,x6,x11,x12,x13,x16,x22,x26,x27,x30,x32,x33,x39,x41,x51,x52,x60] [892811357543996477221992487354452, 946145682305389921727927533437012] sub18_1 (by decide +kernel)
  theorem end18_1_153 : Remainder graph18_1.1 s18_1_153 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x5,x6,x11,x12,x13,x16,x22,x26,x27,x30,x32,x33] [] sub18_1 (by decide +kernel)
  theorem end18_1_154 : Remainder graph18_1.1 s18_1_154 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x5,x6,x11,x12,x13,x16,x22,x26,x27,x32,x33,x39,x52,x53,x56] [946151871999683390547705184125014, 946151871999683390547705184125015, 946145682305389921727927533437013] sub18_1 (by decide +kernel)
  theorem end18_1_155 : Remainder graph18_1.1 s18_1_155 18 reps18_1 :=
    close reps18_1 [x1,x0,x3,x5,x11,x12,x13,x16,x21,x22,x32,x41,x53,x56] [946046647196694420611485122429004] sub18_1 (by decide +kernel)
  theorem end18_1_156 : Remainder graph18_1.1 s18_1_156 18 reps18_1 :=
    close reps18_1 [x1,x0,x3,x5,x6,x11,x12,x13,x16,x21,x26,x27,x30,x32,x33,x41,x53,x56] [946052836890987889431262773117024, 892891823534393823257579481366629, 946046647196694420611485122429023] sub18_1 (by decide +kernel)
  theorem end18_1_157 : Remainder graph18_1.1 s18_1_157 18 reps18_1 :=
    close reps18_1 [x1,x0,x3,x5,x6,x11,x12,x13,x16,x21,x26,x32] [] sub18_1 (by decide +kernel)
  theorem end18_1_158 : Remainder graph18_1.1 s18_1_158 18 reps18_1 :=
    close reps18_1 [x7,x0,x2,x3,x11,x12,x13,x16,x21,x22,x26,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_159 : Remainder graph18_1.1 s18_1_159 18 reps18_1 :=
    close reps18_1 [x7,x0,x2,x3,x5,x11,x12,x13,x16,x21,x22,x26,x27,x32,x33,x39,x41,x51,x53,x60] [946127113187091766317218942681188, 892792788425698322470990244118628] sub18_1 (by decide +kernel)
end
private def u18_1_160x0 := Classify.Keys.row 5 0x158245357569129
private def u18_1_160x1 := Classify.Keys.row 5 0x158245357569139
private def u18_1_160x2 := Classify.Keys.row 5 0x158245357569179
private def u18_1_160x2x0 := Classify.Keys.row 6 0x158245357569179012
private def u18_1_160x2x1 := Classify.Keys.row 6 0x158245357569179123
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_1_160x0 : Remainder graph18_1.1 u18_1_160x0 18 reps18_1 :=
    close reps18_1 [x35,x0,x12,x13,x57,x1,x21,x24,x26,x28,x2,x3,x5,x6,x7,x30,x32,x39,x40,x41,x43,x51,x52,x58,x61] [892885633840100354107948656918589, 892885633840100354107948656918541, 892891823534393823257579481366554, 946127113187091766317218942681152, 892885633840100354107948656918542, 892891823534393823257579481366551, 892885633840100354107948656918598, 892885633840100354107948656918540, 892891823534393823257579481366555, 892891823534393823257579481366579] sub18_1 (by decide +kernel)
  private theorem end18_1_160x1 : Remainder graph18_1.1 u18_1_160x1 18 reps18_1 :=
    close reps18_1 [x11,x13,x27,x57,x2,x21,x30,x32,x36,x3,x5,x6,x7,x24,x26,x28,x39,x41,x43,x51,x52,x56,x58,x61] [946052836890987889431262773116960, 946052836890987889431262773116962, 892904202958398509518657247674439, 892805167849703008402214836666414, 946052836890987889431262773116928, 946052836890987889431262773116930, 946151871999683390547705184124980, 946151871999683390547705184124957, 946052836890987889431262773116961, 946052836890987889431262773116929] sub18_1 (by decide +kernel)
  private theorem end18_1_160x2x0 : Remainder graph18_1.1 u18_1_160x2x0 18 reps18_1 :=
    close reps18_1 [x12,x27,x35,x60,x6,x2,x3,x5,x7,x21,x24,x26,x28,x40,x51,x56,x58,x32,x36,x39,x41,x43,x52,x61] [946052836890987889431262773116936, 892792788425698322470990244118575, 892786598731404853321359419670602, 946052836890987889431262773116970, 892891823534393823257579481366545, 892891823534393823257579481366588, 892885633840100354107948656918550, 946052836890987889431262773117003, 946052836890987889431262773116937, 946052836890987889431262773116934, 892891823534393823257579481366544, 892891823534393823257579481366573, 892885633840100354107948656918601, 892885633840100354107948656918553, 946052836890987889431262773116971, 946052836890987889431262773116968] sub18_1 (by decide +kernel)
  private theorem end18_1_160x2x1 : Remainder graph18_1.1 u18_1_160x2x1 18 reps18_1 :=
    close reps18_1 [x0,x27,x35,x1,x24,x28,x2,x30,x6,x40,x51,x58,x39,x41,x52,x61] [892885633840100354107948656918600, 892885633840100354107948656918552, 892891823534393823257579481366543, 892891823534393823257579481366572] sub18_1 (by decide +kernel)
  private theorem end18_1_160x2 : Remainder graph18_1.1 u18_1_160x2 18 reps18_1 := by
    apply split_at [x11]
    have h : ends graph18_1.1 u18_1_160x2 [x11] = [u18_1_160x2x0,u18_1_160x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_1_160x2x0,List.forall_mem_cons.mpr ⟨end18_1_160x2x1,(by simp)⟩⟩
  theorem end18_1_160 : Remainder graph18_1.1 s18_1_160 18 reps18_1 := by
    apply split_at [x18]
    have h : ends graph18_1.1 s18_1_160 [x18] = [u18_1_160x0,u18_1_160x1,u18_1_160x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_1_160x0,List.forall_mem_cons.mpr ⟨end18_1_160x1,List.forall_mem_cons.mpr ⟨end18_1_160x2,(by simp)⟩⟩⟩
  theorem end18_1_161 : Remainder graph18_1.1 s18_1_161 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x3,x11,x12,x16,x17,x21,x22] [] sub18_1 (by decide +kernel)
  theorem end18_1_162 : Remainder graph18_1.1 s18_1_162 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x3,x11,x12,x16,x17,x21,x24] [] sub18_1 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_1_163 : Remainder graph18_1.1 s18_1_163 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x3,x11,x12,x16,x17,x21,x27,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_164 : Remainder graph18_1.1 s18_1_164 18 reps18_1 :=
    close reps18_1 [x17,x0,x1,x2,x3,x5,x11,x12,x21,x22,x27,x32,x35] [] sub18_1 (by decide +kernel)
  theorem end18_1_165 : Remainder graph18_1.1 s18_1_165 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x3,x11,x12,x16,x17,x21,x27,x32] [] sub18_1 (by decide +kernel)
  theorem end18_1_166 : Remainder graph18_1.1 s18_1_166 18 reps18_1 :=
    close reps18_1 [x17,x0,x1,x2,x3,x5,x11,x12,x21,x24,x27,x30,x35] [] sub18_1 (by decide +kernel)
  theorem end18_1_167 : Remainder graph18_1.1 s18_1_167 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x11,x12,x16,x22,x27,x30] [] sub18_1 (by decide +kernel)
  theorem end18_1_168 : Remainder graph18_1.1 s18_1_168 18 reps18_1 :=
    close reps18_1 [x6,x0,x1,x2,x11,x12,x16,x22,x24,x27,x32] [] sub18_1 (by decide +kernel)
  theorem end18_1_169 : Remainder graph18_1.1 s18_1_169 18 reps18_1 :=
    close reps18_1 [x11,x0,x1,x2,x3,x5,x12,x16,x22,x24,x30,x32] [] sub18_1 (by decide +kernel)
  theorem end18_1_170 : Remainder graph18_1.1 s18_1_170 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x6] [] sub18_1 (by decide +kernel)
  theorem end18_1_171 : Remainder graph18_1.1 s18_1_171 18 reps18_1 :=
    close reps18_1 [x1,x0,x2,x6] [] sub18_1 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_1_0 : Remainder graph18_1.1 s18_1_172 18 reps18_1 := by
    apply branch18_1_0
    unfold kids18_1_0
    exact List.forall_mem_cons.mpr ⟨end18_1_0,List.forall_mem_cons.mpr ⟨end18_1_1,List.forall_mem_cons.mpr ⟨end18_1_2,List.forall_mem_cons.mpr ⟨end18_1_3,List.forall_mem_cons.mpr ⟨end18_1_4,List.forall_mem_cons.mpr ⟨end18_1_5,List.forall_mem_cons.mpr ⟨end18_1_6,List.forall_mem_cons.mpr ⟨end18_1_7,List.forall_mem_cons.mpr ⟨end18_1_8,List.forall_mem_cons.mpr ⟨end18_1_9,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_1_1 : Remainder graph18_1.1 s18_1_173 18 reps18_1 := by
    apply branch18_1_1
    unfold kids18_1_1
    exact List.forall_mem_cons.mpr ⟨end18_1_10,List.forall_mem_cons.mpr ⟨end18_1_11,List.forall_mem_cons.mpr ⟨end18_1_12,List.forall_mem_cons.mpr ⟨end18_1_13,List.forall_mem_cons.mpr ⟨end18_1_14,List.forall_mem_cons.mpr ⟨end18_1_15,List.forall_mem_cons.mpr ⟨end18_1_16,List.forall_mem_cons.mpr ⟨end18_1_17,List.forall_mem_cons.mpr ⟨end18_1_18,List.forall_mem_cons.mpr ⟨end18_1_19,List.forall_mem_cons.mpr ⟨end18_1_20,List.forall_mem_cons.mpr ⟨end18_1_21,List.forall_mem_cons.mpr ⟨end18_1_22,List.forall_mem_cons.mpr ⟨end18_1_23,List.forall_mem_cons.mpr ⟨end18_1_24,List.forall_mem_cons.mpr ⟨end18_1_25,List.forall_mem_cons.mpr ⟨end18_1_26,List.forall_mem_cons.mpr ⟨end18_1_27,List.forall_mem_cons.mpr ⟨end18_1_28,List.forall_mem_cons.mpr ⟨end18_1_29,List.forall_mem_cons.mpr ⟨end18_1_30,List.forall_mem_cons.mpr ⟨end18_1_31,List.forall_mem_cons.mpr ⟨end18_1_32,List.forall_mem_cons.mpr ⟨end18_1_33,List.forall_mem_cons.mpr ⟨end18_1_34,List.forall_mem_cons.mpr ⟨end18_1_35,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_1_2 : Remainder graph18_1.1 s18_1_174 18 reps18_1 := by
    apply branch18_1_2
    unfold kids18_1_2
    exact List.forall_mem_cons.mpr ⟨end18_1_36,List.forall_mem_cons.mpr ⟨end18_1_37,List.forall_mem_cons.mpr ⟨end18_1_38,List.forall_mem_cons.mpr ⟨end18_1_39,List.forall_mem_cons.mpr ⟨end18_1_40,List.forall_mem_cons.mpr ⟨end18_1_41,List.forall_mem_cons.mpr ⟨end18_1_42,List.forall_mem_cons.mpr ⟨end18_1_43,List.forall_mem_cons.mpr ⟨end18_1_44,List.forall_mem_cons.mpr ⟨end18_1_45,List.forall_mem_cons.mpr ⟨end18_1_46,List.forall_mem_cons.mpr ⟨end18_1_47,List.forall_mem_cons.mpr ⟨end18_1_48,List.forall_mem_cons.mpr ⟨end18_1_49,List.forall_mem_cons.mpr ⟨end18_1_50,List.forall_mem_cons.mpr ⟨end18_1_51,List.forall_mem_cons.mpr ⟨end18_1_52,List.forall_mem_cons.mpr ⟨end18_1_53,List.forall_mem_cons.mpr ⟨end18_1_54,List.forall_mem_cons.mpr ⟨end18_1_55,List.forall_mem_cons.mpr ⟨end18_1_56,List.forall_mem_cons.mpr ⟨end18_1_57,List.forall_mem_cons.mpr ⟨end18_1_58,List.forall_mem_cons.mpr ⟨end18_1_59,List.forall_mem_cons.mpr ⟨end18_1_60,List.forall_mem_cons.mpr ⟨end18_1_61,List.forall_mem_cons.mpr ⟨end18_1_62,List.forall_mem_cons.mpr ⟨end18_1_63,List.forall_mem_cons.mpr ⟨end18_1_64,List.forall_mem_cons.mpr ⟨end18_1_65,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_1_3 : Remainder graph18_1.1 s18_1_175 18 reps18_1 := by
    apply branch18_1_3
    unfold kids18_1_3
    exact List.forall_mem_cons.mpr ⟨end18_1_66,List.forall_mem_cons.mpr ⟨end18_1_67,List.forall_mem_cons.mpr ⟨end18_1_68,List.forall_mem_cons.mpr ⟨end18_1_69,List.forall_mem_cons.mpr ⟨end18_1_70,List.forall_mem_cons.mpr ⟨end18_1_71,List.forall_mem_cons.mpr ⟨end18_1_72,List.forall_mem_cons.mpr ⟨end18_1_73,List.forall_mem_cons.mpr ⟨end18_1_74,List.forall_mem_cons.mpr ⟨end18_1_75,List.forall_mem_cons.mpr ⟨end18_1_76,List.forall_mem_cons.mpr ⟨end18_1_77,List.forall_mem_cons.mpr ⟨end18_1_78,List.forall_mem_cons.mpr ⟨end18_1_79,List.forall_mem_cons.mpr ⟨end18_1_80,List.forall_mem_cons.mpr ⟨end18_1_81,List.forall_mem_cons.mpr ⟨end18_1_82,List.forall_mem_cons.mpr ⟨end18_1_83,List.forall_mem_cons.mpr ⟨end18_1_84,List.forall_mem_cons.mpr ⟨end18_1_85,List.forall_mem_cons.mpr ⟨end18_1_86,List.forall_mem_cons.mpr ⟨end18_1_87,List.forall_mem_cons.mpr ⟨end18_1_88,List.forall_mem_cons.mpr ⟨end18_1_89,List.forall_mem_cons.mpr ⟨end18_1_90,List.forall_mem_cons.mpr ⟨end18_1_91,List.forall_mem_cons.mpr ⟨end18_1_92,List.forall_mem_cons.mpr ⟨end18_1_93,List.forall_mem_cons.mpr ⟨end18_1_94,List.forall_mem_cons.mpr ⟨end18_1_95,List.forall_mem_cons.mpr ⟨end18_1_96,List.forall_mem_cons.mpr ⟨end18_1_97,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_1_4 : Remainder graph18_1.1 s18_1_176 18 reps18_1 := by
    apply branch18_1_4
    unfold kids18_1_4
    exact List.forall_mem_cons.mpr ⟨end18_1_98,List.forall_mem_cons.mpr ⟨end18_1_99,List.forall_mem_cons.mpr ⟨end18_1_100,List.forall_mem_cons.mpr ⟨end18_1_101,List.forall_mem_cons.mpr ⟨end18_1_102,List.forall_mem_cons.mpr ⟨end18_1_103,List.forall_mem_cons.mpr ⟨end18_1_104,List.forall_mem_cons.mpr ⟨end18_1_105,List.forall_mem_cons.mpr ⟨end18_1_106,List.forall_mem_cons.mpr ⟨end18_1_107,List.forall_mem_cons.mpr ⟨end18_1_108,List.forall_mem_cons.mpr ⟨end18_1_109,List.forall_mem_cons.mpr ⟨end18_1_110,List.forall_mem_cons.mpr ⟨end18_1_111,List.forall_mem_cons.mpr ⟨end18_1_112,List.forall_mem_cons.mpr ⟨end18_1_113,List.forall_mem_cons.mpr ⟨end18_1_114,List.forall_mem_cons.mpr ⟨end18_1_115,List.forall_mem_cons.mpr ⟨end18_1_116,List.forall_mem_cons.mpr ⟨end18_1_117,List.forall_mem_cons.mpr ⟨end18_1_118,List.forall_mem_cons.mpr ⟨end18_1_119,List.forall_mem_cons.mpr ⟨end18_1_120,List.forall_mem_cons.mpr ⟨end18_1_121,List.forall_mem_cons.mpr ⟨end18_1_122,List.forall_mem_cons.mpr ⟨end18_1_123,List.forall_mem_cons.mpr ⟨end18_1_124,List.forall_mem_cons.mpr ⟨end18_1_125,List.forall_mem_cons.mpr ⟨end18_1_126,List.forall_mem_cons.mpr ⟨end18_1_127,List.forall_mem_cons.mpr ⟨end18_1_128,List.forall_mem_cons.mpr ⟨end18_1_129,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_1_5 : Remainder graph18_1.1 s18_1_177 18 reps18_1 := by
    apply branch18_1_5
    unfold kids18_1_5
    exact List.forall_mem_cons.mpr ⟨end18_1_130,List.forall_mem_cons.mpr ⟨end18_1_131,List.forall_mem_cons.mpr ⟨end18_1_132,List.forall_mem_cons.mpr ⟨end18_1_133,List.forall_mem_cons.mpr ⟨end18_1_134,List.forall_mem_cons.mpr ⟨end18_1_135,List.forall_mem_cons.mpr ⟨end18_1_136,List.forall_mem_cons.mpr ⟨end18_1_137,List.forall_mem_cons.mpr ⟨end18_1_138,List.forall_mem_cons.mpr ⟨end18_1_139,List.forall_mem_cons.mpr ⟨end18_1_140,List.forall_mem_cons.mpr ⟨end18_1_141,List.forall_mem_cons.mpr ⟨end18_1_142,List.forall_mem_cons.mpr ⟨end18_1_143,List.forall_mem_cons.mpr ⟨end18_1_144,List.forall_mem_cons.mpr ⟨end18_1_145,List.forall_mem_cons.mpr ⟨end18_1_146,List.forall_mem_cons.mpr ⟨end18_1_147,List.forall_mem_cons.mpr ⟨end18_1_148,List.forall_mem_cons.mpr ⟨end18_1_149,List.forall_mem_cons.mpr ⟨end18_1_150,List.forall_mem_cons.mpr ⟨end18_1_151,List.forall_mem_cons.mpr ⟨end18_1_152,List.forall_mem_cons.mpr ⟨end18_1_153,List.forall_mem_cons.mpr ⟨end18_1_154,List.forall_mem_cons.mpr ⟨end18_1_155,List.forall_mem_cons.mpr ⟨end18_1_156,List.forall_mem_cons.mpr ⟨end18_1_157,List.forall_mem_cons.mpr ⟨end18_1_158,List.forall_mem_cons.mpr ⟨end18_1_159,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_1_6 : Remainder graph18_1.1 s18_1_178 18 reps18_1 := by
    apply branch18_1_6
    unfold kids18_1_6
    exact List.forall_mem_cons.mpr ⟨end18_1_161,List.forall_mem_cons.mpr ⟨end18_1_162,List.forall_mem_cons.mpr ⟨end18_1_163,List.forall_mem_cons.mpr ⟨end18_1_164,List.forall_mem_cons.mpr ⟨end18_1_165,List.forall_mem_cons.mpr ⟨end18_1_166,List.forall_mem_cons.mpr ⟨end18_1_167,List.forall_mem_cons.mpr ⟨end18_1_168,List.forall_mem_cons.mpr ⟨end18_1_169,List.forall_mem_cons.mpr ⟨end18_1_170,List.forall_mem_cons.mpr ⟨end18_1_171,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_1_7 : Remainder graph18_1.1 s18_1_179 18 reps18_1 := by
    apply branch18_1_7
    unfold kids18_1_7
    exact List.forall_mem_cons.mpr ⟨joined18_1_0,List.forall_mem_cons.mpr ⟨joined18_1_1,List.forall_mem_cons.mpr ⟨joined18_1_2,List.forall_mem_cons.mpr ⟨joined18_1_3,List.forall_mem_cons.mpr ⟨joined18_1_4,List.forall_mem_cons.mpr ⟨joined18_1_5,List.forall_mem_cons.mpr ⟨end18_1_160,List.forall_mem_cons.mpr ⟨joined18_1_6,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_1 : Pack.Checked graph18_1.1 18 reps18_1 :=
  Orchard.Stage.finish joined18_1_7
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_1LL : passes 18 ((reps18_1.take 51).take 25) = true := by decide +kernel
  private theorem good18_1LR : passes 18 ((reps18_1.take 51).drop 25) = true := by decide +kernel
  private theorem good18_1L : passes 18 (reps18_1.take 51) = true := divide 25 good18_1LL good18_1LR
  private theorem good18_1RL : passes 18 ((reps18_1.drop 51).take 26) = true := by decide +kernel
  private theorem good18_1RR : passes 18 ((reps18_1.drop 51).drop 26) = true := by decide +kernel
  private theorem good18_1R : passes 18 (reps18_1.drop 51) = true := divide 26 good18_1RL good18_1RR
  private theorem good18_1 : passes 18 reps18_1 = true := divide 51 good18_1L good18_1R
end
theorem valid18_1 : ∀ k ∈ reps18_1, Packing (Keys.row 18 k) := sound good18_1
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_1 : List Nat := [0x8ab67957847a45639a36b28926a24b23515914813707b068034012,0x7ab68a67957845639a34b28926b24a23515914813708b047036012]
def set18_1_0 : List Pair := (Classify.Pack.Term.reps18_1.drop 0).zip [.s 0x600910000001200020a02061200360c840006111000020000091809000a0a05840030,.s 0x1010300530053002309000e000c140022001c0022050601f80c34051208da059c1113,.s 0x6021203030002090000100010002402040410111c0010000801200010081a00c200a2,.s 0x4000200090002002000120412020605020408100a00020402013a0012006205de0236,.a 0x918255136412047706b3682aba2348f24b00348b348b0 0x40000129 1 [0x6201430002578],.s 0x2000e000a0008006302110022020c0518003208180000050a0020031002e201500395,.s 0x50491001208030003002200020006090608022114090601ea081008120092011a0d02,.s 0x300000400000203000201120212000e002e00420832024401a00100010200e0001e0184]
def set18_1_8 : List Pair := (Classify.Pack.Term.reps18_1.drop 8).zip [.s 0x2009100210100000003000802004209420012015800440122093c091209ca01181110,.s 0x830200000200030802000200060100001e00180100018a0918081200aa01580d04,.s 0x900c10903012a03000a02090c0542003201020050084a093e0902040a00101295,.a 0x9172551364120488b02623a4bb376afa4700346734670 0x3c0040123 45580 [0x1781434080072f05290c00fec80ce1000745677410004369,0x136ac852402902fbce4011b184b2c70337b79b88c0486b06a31402f963d922000b71f0ec30007578,0x9b564286006a544db0800a3c0872080043219dc0000489a],.s 0x800030022001202520602040200060c46102200380904003201040012005225501027,.a 0x918a251423120372486b8b0a7b3a47fa4600346734670 0x20000125 1 [],.s 0x101030053090008400501020309000402000a002c00460c3401f8000008ea21401022,.s 0x9000a0005011200300003000004060002180a05280506002004d60000008001081016]
def set18_1_16 : List Pair := (Classify.Pack.Term.reps18_1.drop 16).zip [.s 0x1000040047011001820a0a0361030c11060042092000140134048e050204d201920790,.s 0x1030201030313002003030201010c0012006a01200056002200f8051004ea01880494,.s 0x60003000900880012002103000622000a0018000600a4010e0100040201041010,.s 0x2000b000a0240002a060200000022045200100136050214020032001005f2214e02a5,.s 0x100010003011302830401030101140024011e0000000a00cc00ec019004e041c61101,.s 0x100030004000002010009017303100314000001000008010600fa001201ca00180720,.s 0x1110091001208800030008206000800001000060b04051e00140a12063801840915,.s 0x6000201000202020100020101010a0028000a203a0006000c21180012006a00500404]
def set18_1_24 : List Pair := (Classify.Pack.Term.reps18_1.drop 24).zip [.s 0x306000000920100008005110800044000420040041608440108094809920a10099a0197,.s 0x302800000000200020802000600020188042e0004010a00040912000201560035,.a 0x913a251482120788b0a4a37b6b2347f24600346734670 0x20040123 1 [0x800001356],.s 0x600060000001002800028004a000a002e0028082802020100210005000612008e0110,.s 0x40002010000020001002a028a001002260004100a0004000e00100310027a01d400a3,.s 0x10043010022010021020101012100055600000020000c10dc0058051001f800482494,.s 0x11030b014b000b02e301120601091406060822001c110604dc007c001202a805dc2203,.s 0x10042210e2209016200020201011e051a01020928050810c2094c001021c8018c05a2]
def set18_1_32 : List Pair := (Classify.Pack.Term.reps18_1.drop 32).zip [.s 0x800200081200800600008000120284100600280100000001000a0005aa41521001,.s 0x200920233010200020020094203060804002a016a0846012009340a1000e800cc2183,.s 0x830203000200030002010008060006000a002c0102018a003c081200aa01581130,.s 0x30000030900030123000203020026010c01120030050605f800360102000a0150129b,.s 0x30000000300030103000201800206011401120004000201da013c02120008014a0227,.s 0x5000c0009020900a1000001530408052e09000830010204d80138011203a2001e132c,.s 0x60002800802000a00220042000600060042203e0000000000000a12050000840000,.s 0x600890002010000110832020600040432080a00020400041c0a00038800ce0032]
def set18_1_40 : List Pair := (Classify.Pack.Term.reps18_1.drop 40).zip [.s 0x30000001200010003000208030106002200040034090401e805080012018200581937,.s 0x400000009000b00a1021000d301000506008200100502048a01340690029201961a30,.s 0x1600c2002209400012055204200a060222082e20220642010001000c1209ca24520101,.s 0x604100000000208000020000000040024040021200002010008000002091a00d601b5,.s 0x2010002000600020181020100030400001200aa052c0102000004da04900062019c1024,.s 0x20204000600120082000a0040000a001c0018089200000102050005920510010e019e,.a 0x91826514821203723a4ba46b8b0736f78400346834680 0x20020000 1 [0x800001567],.s 0x500c40a020900004101320a00032001020032031618240d480902020a009413ae]
def set18_1_48 : List Pair := (Classify.Pack.Term.reps18_1.drop 48).zip [.k,.s 0x2000201840212001102020012091204b4001200280000018a04140c82027201101104,.s 0x6000101040000000000420113020200220002202000080002041c00020338010000a7,.s 0x4000e000000000491002a015b01020200080a0818060200042108051206680544042b,.s 0x5010a0003000300a204000012000604040030004e0308085811140092048041880280,.s 0x60000000902910012018000120402000a00160104008809000210050800000286,.a 0x918255138412047780b38b2a6a23b4f24600346b346b0 0x160060123 122 [0x398300b74200a2010003369,0x22c800d30701e046022e8501abc400b8830006567,0x22c1002680000279a],.a 0x918255138412047780b3826aba2346f24b00346b346b0 0x40000129 1 [0x6281440002567]]
def set18_1_56 : List Pair := (Classify.Pack.Term.reps18_1.drop 56).zip [.s 0x2000083081000220042020106060012101e000002000102011400380c22018e0101,.s 0x300020a02020320030002010516012e0060002201520402011400380022018e1626,.s 0x30000000a00030000002000000304002004040022000405f0000202000002010411b6,.s 0x20003004102020a0208020003000600460430003200000002083c0050003201c60095,.s 0x1020602060012031100090053001002200028010a0102000004da04780512010c1030,.a 0x918a251423120372468b807a4ab367f7b400346b346b0 0x20000125 1 [],.s 0x3000f000905b20002001a0518050a01120018030c09c8090c030005000344040d,.s 0xa0303001000400001000205000030012200080006001200640100050201ca218d]
def set18_1_64 : List Pair := (Classify.Pack.Term.reps18_1.drop 64).zip [.s 0x6000a01410a000008000003610a300530080801280312012200080004080600261680,.s 0x60002018b0000003110000533051a062c00281018031a0212020e1106089608d81426,.s 0x600080006001200a10020003206220004001e101203000302001c0602010204620a85,.s 0x301000200030302000302000006011a010a01200000002a01c60006000601bc0325,.s 0xb00280003033000030011000606080922010c1212050a01d81100080000220302,.a 0xa2439915288b01770435f5620b2346f41300123612360 0x121030000 7 [0x284405090c1284300c90c228440e0808210430c980833002046908091010a0e0412c0100480431d0008da00119800011458,0x284300500821e0204690803e0104b00401201087400119800009679,0xa00822401080268a,0x141082164108027ab],.s 0x130212004201b300020a0300020036094400b22138091200020152090601d0001a1413,.s 0x50002001100010a040004003203120800020801040044041c10140004000603e61086]
def set18_1_72 : List Pair := (Classify.Pack.Term.reps18_1.drop 72).zip [.s 0x82000302030002100602801200000201da01380004001c00040006034009160137,.a 0x9132651423120788b024f2ab0b3467a37460364736470 0x40020123 12 [0x10606080e080c00004568,0x6080800002579],.s 0x11000700120041080208050012001628080094101201c607160020010401d4054009a6,.s 0x5000804000000020300200a2000140182010221000006026809020300081403d80516,.s 0x3030000030301000402060000002200140114004c00520012013a0000028603060121,.k,.s 0x101120004210c4000512020011000c182801420200000003c80400080600d222500001,.s 0x300010120120000050047000003220900020201100008004801e81202008202a012a0]
def set18_1_80 : List Pair := (Classify.Pack.Term.reps18_1.drop 80).zip [.s 0x400280048030900251022081111000126082203180100040a006403000ad409102601,.s 0x800090003010200040920030000020a00013200080a4c000400000a0203c41026,.s 0x31200800044100610050219080c09404046020202020300004c008000460d8a03b6,.s 0x120012001201c008440604001200300d460536001800100300010603000000026e0428,.s 0x2001800c00812021208200011020400200900002202020000010206660932001001a5,.s 0x2001200c2080000020801091200320824091a00280308011001820148013005860b3e,.a 0x917a2581621203423b48807aba3746f7b600364b364b0 0xe0060000 21 [0x2841020000002359,0xa820001457,0x140700e060290500f840070302242015c10007689],.s 0xa0208002a0238000305000408002c090a0012040801100248042c091200800327]
def set18_1_88 : List Pair := (Classify.Pack.Term.reps18_1.drop 88).zip [.s 0x200020103000200000002001000060018028a0030020200000028006a002201140010,.s 0x220020010000006000600130006080a02380010020003000100112c00100324019a,.s 0x2a020011050127110203180508092c090a0010030e02400434000200100a7a11b6,.s 0x2001800c708120312002303210a020014112e0012020a010a0086066c080204060390,.s 0x20202000201230202000200060516006600280402000001300028002200e40222,.s 0x2002201611203000200000003110a01360010013a000a003a01500002111401d21282,.s 0x30000020001030003000403000024000c03100104000401e0012200020300003e00a0,.s 0x800000003000200030022120200060204011c00040002108201320200001402540132]
def set18_1_96 : List Pair := (Classify.Pack.Term.reps18_1.drop 96).zip [.s 0x800000105030a00270020112003000004102000340504077a03100304010209d819b7,.a 0x91328581241204723a6ba48b7b0834f86700374637460 0x60020000 1 [0xc501c40243018000c201810006356,0xc300c200c10100000469a],.s 0x300000025100600030020010611080b1001300012000e01ca0420030602160d2e1225,.s 0x410002000002022203000600020016001203220022000010c0010021000302002e0105,.a 0x9132557134120488b0a2ab347b2467f23600374637460 0x80060000 3 [0xd0c058403c40003568,0x704058003c2000369a,0x30405410002789],.s 0x110030010000840500020400010404090002800842002110210090001005821115,.s 0x100100044080000840400020412140404090000840003001400100090007105880010]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_1_0 : good 18 openCases18_1 set18_1_0 = true := by decide +kernel
  private theorem pass18_1_8 : good 18 openCases18_1 set18_1_8 = true := by decide +kernel
  private theorem pass18_1_16 : good 18 openCases18_1 set18_1_16 = true := by decide +kernel
  private theorem pass18_1_24 : good 18 openCases18_1 set18_1_24 = true := by decide +kernel
  private theorem pass18_1_32 : good 18 openCases18_1 set18_1_32 = true := by decide +kernel
  private theorem pass18_1_40 : good 18 openCases18_1 set18_1_40 = true := by decide +kernel
  private theorem pass18_1_48 : good 18 openCases18_1 set18_1_48 = true := by decide +kernel
  private theorem pass18_1_56 : good 18 openCases18_1 set18_1_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_1_64 : good 18 openCases18_1 set18_1_64 = true := by decide +kernel
  private theorem pass18_1_72 : good 18 openCases18_1 set18_1_72 = true := by decide +kernel
  private theorem pass18_1_80 : good 18 openCases18_1 set18_1_80 = true := by decide +kernel
  private theorem pass18_1_88 : good 18 openCases18_1 set18_1_88 = true := by decide +kernel
  private theorem pass18_1_96 : good 18 openCases18_1 set18_1_96 = true := by decide +kernel
end
def table18_1 := set18_1_0 ++ set18_1_8 ++ set18_1_16 ++ set18_1_24 ++ set18_1_32 ++ set18_1_40 ++ set18_1_48 ++ set18_1_56 ++ set18_1_64 ++ set18_1_72 ++ set18_1_80 ++ set18_1_88 ++ set18_1_96
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_1 : Eliminate 18 Classify.Pack.Term.reps18_1 openCases18_1 := by
  exact Audit.Short.finish table18_1 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_1_0 pass18_1_8) pass18_1_16) pass18_1_24) pass18_1_32) pass18_1_40) pass18_1_48) pass18_1_56) pass18_1_64) pass18_1_72) pass18_1_80) pass18_1_88) pass18_1_96) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_1 : List Nat := []
theorem final18_1 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_1 retained18_1 :=
  finish18 _ _ _ screened18_1 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_2 : Certificate := ([(0,5),(0,9),(0,10),(1,6),(1,10),(1,11),(2,7),(3,8),(4,9),(6,10),(6,11),(9,11)],[0,4,5,9,10,11,1,6,2,7,3,8],2127500,32)
end Orchard.Orbit
namespace Orchard.Stage
def s18_2_0 : List Triple := Classify.Keys.row 4 0x1802b037046
def s18_2_1 : List Triple := Classify.Keys.row 7 0x1802b0360473ab48b57b
def s18_2_2 : List Triple := Classify.Keys.row 7 0x1802b0360473ab45b78b
def s18_2_3 : List Triple := Classify.Keys.row 7 0x1802b03604737b4ab58b
def s18_2_4 : List Triple := Classify.Keys.row 7 0x1802b03604737b48b5ab
def s18_2_5 : List Triple := Classify.Keys.row 7 0x1802b03604735b48b7ab
def s18_2_6 : List Triple := Classify.Keys.row 4 0x1802b034067
def s18_2_7 : List Triple := Classify.Keys.row 7 0x1802603704b2ab35b78b
def s18_2_8 : List Triple := Classify.Keys.row 7 0x1802603704b28b3ab57b
def s18_2_9 : List Triple := Classify.Keys.row 7 0x1802603704b25b3ab78b
def s18_2_10 : List Triple := Classify.Keys.row 7 0x1802603704b23b5ab78b
def s18_2_11 : List Triple := Classify.Keys.row 4 0x1802b036047
def s18_2_12 : List Triple := Classify.Keys.row 4 0x1802603704b
def s18_2_13 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_2_0 : List (List Triple) := [s18_2_1,s18_2_2,s18_2_3,s18_2_4,s18_2_5]
private def maps18_2_0 : List Nat := [946052450035094547630026669948928,946052450035094547630026669948932,946052450035094547630026669948931,946151871999683390547705184124932,946052450035094547630026669948930,946052450035094547630026669948929,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_2_1 : List (List Triple) := [s18_2_7,s18_2_8,s18_2_9,s18_2_10]
private def maps18_2_1 : List Nat := [946027691222502923729393602265088,946027691222502923729393602265090,946027691222502923729393602265091,946151871999683390547705184124930,946027691222502923729393602265089,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_2_2 : List (List Triple) := [s18_2_0,s18_2_11,s18_2_6,s18_2_12]
private def maps18_2_2 : List Nat := [946028078078396265530629705433089,946145295449496579926691430268930,946028078078396265530629705433090,946046260340801078810249019260930,946127113187091766317218942681091,946028078078396265530629705433088,946028078078396265530629705433091,946127113187091766317218942681088,946127113187091766317218942681090,946127113187091766317218942681089,946033880916796392879024426713090,946046647196694420611485122428929,946027691222502923729393602265090,946046647196694420611485122428930,946052836890987889431262773116931,946046647196694420611485122428928,946046647196694420611485122428931,946052836890987889431262773116928,946052836890987889431262773116929,946052836890987889431262773116930,946033880916796392879024426713088,946145295449496579926691430268928,946027691222502923729393602265088,946126726331198424515982839513088,946046260340801078810249019260928,946132916025491893665613663961088,946052450035094547630026669948928,946151485143790048746469080956928,946034267772689734680260529881088,946034267772689734680260529881091,946034267772689734680260529881090,946133302881385235466849767129090,946034267772689734680260529881089,946133302881385235466849767129089,946133302881385235466849767129091,946133302881385235466849767129088,946151485143790048746469080956930,946052450035094547630026669948930,946145682305389921727927533436928,946145682305389921727927533436931,946145682305389921727927533436929,946132916025491893665613663961090,946145682305389921727927533436930,946027691222502923729393602265091,946126726331198424515982839513090,946151871999683390547705184124930,946052450035094547630026669948929,946151871999683390547705184124928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_2_0 : allSteps graph18_2.1 kids18_2_0 (starPaths graph18_2.1 s18_2_11 0xa9876543210b 8) maps18_2_0 = true := by decide +kernel
  theorem branch18_2_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_2_0, Remainder graph18_2.1 B m keys) :
      Remainder graph18_2.1 s18_2_11 m keys :=
    reduce 0xa9876543210b 8 maps18_2_0 pass18_2_0 h
  private theorem pass18_2_1 : allSteps graph18_2.1 kids18_2_1 (starPaths graph18_2.1 s18_2_12 0xa9876543210b 8) maps18_2_1 = true := by decide +kernel
  theorem branch18_2_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_2_1, Remainder graph18_2.1 B m keys) :
      Remainder graph18_2.1 s18_2_12 m keys :=
    reduce 0xa9876543210b 8 maps18_2_1 pass18_2_1 h
  private theorem pass18_2_2LL : allSteps graph18_2.1 kids18_2_2 (List.take 12 (List.take 24 (starPaths graph18_2.1 s18_2_13 0xba9876543210 8))) (List.take 12 (List.take 24 maps18_2_2)) = true := by decide +kernel
  private theorem pass18_2_2LR : allSteps graph18_2.1 kids18_2_2 (List.drop 12 (List.take 24 (starPaths graph18_2.1 s18_2_13 0xba9876543210 8))) (List.drop 12 (List.take 24 maps18_2_2)) = true := by decide +kernel
  private theorem pass18_2_2L : allSteps graph18_2.1 kids18_2_2 (List.take 24 (starPaths graph18_2.1 s18_2_13 0xba9876543210 8)) (List.take 24 maps18_2_2) = true := divide 12 pass18_2_2LL pass18_2_2LR
  private theorem pass18_2_2RL : allSteps graph18_2.1 kids18_2_2 (List.take 12 (List.drop 24 (starPaths graph18_2.1 s18_2_13 0xba9876543210 8))) (List.take 12 (List.drop 24 maps18_2_2)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_2_2RR : allSteps graph18_2.1 kids18_2_2 (List.drop 12 (List.drop 24 (starPaths graph18_2.1 s18_2_13 0xba9876543210 8))) (List.drop 12 (List.drop 24 maps18_2_2)) = true := by decide +kernel
  private theorem pass18_2_2R : allSteps graph18_2.1 kids18_2_2 (List.drop 24 (starPaths graph18_2.1 s18_2_13 0xba9876543210 8)) (List.drop 24 maps18_2_2) = true := divide 12 pass18_2_2RL pass18_2_2RR
  private theorem pass18_2_2 : allSteps graph18_2.1 kids18_2_2 (starPaths graph18_2.1 s18_2_13 0xba9876543210 8) maps18_2_2 = true := divide 24 pass18_2_2L pass18_2_2R
  theorem branch18_2_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_2_2, Remainder graph18_2.1 B m keys) :
      Remainder graph18_2.1 s18_2_13 m keys :=
    reduce 0xba9876543210 8 maps18_2_2 pass18_2_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_2 : List Nat := [0x78a57b56946845a3ab37929a25824b23618914713508b067034012,0x79a5ab57848a45637b36926825924b23a18914713508b067034012,0x6895ab57847a45639a37b28a25924b23617914813508b067034012,0x89a5ab57847a45637b36926825924b23a17914813508b067034012,0x78a59a5684ab45737b36928925b24623a17914813508b067034012,0x89a5ab57847b45637a36926825924a23b17914813508b067034012,0x78958a57b47a4563ab36929a26824b23515914813708b067034012,0x78a58b5794ab45639a36726925a24823b18914713507b068034012,0x79a57856948a45b3ab36728b25a24623918914713507b068034012,0x79a57856948b45a3ab36728a25b24623918914713507b068034012,0x89a57856947a45b3ab36728b25a24623917914813507b068034012,0x78a58b5694ab45739a36728925a24623b17914813507b068034012,0x8ab57856947a45b39a36728925a24623b17914813507b068034012,0x8ab59a57846745b37a36928925624a23b17914813507b068034012,0x67959a57848b47a3ab35628a25b24623918914513707b068034012,0x67958b57a4ab47839a35628a25924623b18914513707b068034012,0x6795ab57848b47a39a35628a25924623b18914513707b068034012,0x78a58b5794ab46739a35626925a24823b18914513707b068034012,0x8ab67957847a45639a35b28925a24b23615914813707b068034012,0x89a67957847a45b3ab35628b25a24623915914813707b068034012,0x78a67958b4ab45739a35628925a24623b15914813707b068034012,0x8ab67957847a45b39a35628925a24623b15914813707b068034012,0x78958b57a4ab46739a35628a26924523b15914813707b068034012,0x8ab78957a46745b39a35626925824a23b15914813707b068034012,0x78958a56747a45b3ab36929a28b24623515914813707b068034012,0x8ab78956747a45b36935a29a25824623b15914813707b068034012,0x8ab79a57846745a36935b28925624b23a15914813707b068034012,0x8ab79a57846745b36935a28925624a23b15914813707b068034012,0x79a58a56948b4673ab35728925b24a23617814513907b068034012,0x79a58b56948a4673ab35728925a24b23617814513907b068034012,0x78957a56948a45b3ab36729a28b24623515814713907b068034012,0x78a67959a48b4563ab35728925b24a23615814713907b068034012,0x78958a56947a45b3ab36729a28b24623515714813907b068034012,0x8ab78956947a45b36735a29a25824623b15714813907b068034012,0x78959a58b47a4563ab36728a26924b23515714813907b068034012,0x8ab78959a47a45636735b26925824b23a15714813907b068034012,0x78958a5694ab46737a35b29a28b24523615714813907b068034012,0x8ab78956946745a37a35b29a25824b23615714813907b068034012,0x78959a58b4ab46737a35628a26924523b15714813907b068034012,0x8ab78959a46745b37a35626925824a23b15714813907b068034012,0x89a58b57a56946737b34a2ab26824523917914813507804b036012,0x79a58b56948a46737b35a2ab26824523918915713407804b036012,0x7ab58b56948a46737935a29a26824523b18915713407804b036012,0x8ab79a56946745837b35a26825b24a23918915713407804b036012,0x7ab59a56848a46737935b28b26924523a18915713407804b036012,0x7ab59a58b56746837934a28a26924523b18914713507804b036012,0x67857a56948a47b39a35b2ab28924523617915813408b046037012,0x67957a56848a47b39a35b2ab28924523617815913408b046037012,0x89a67957a47b4583ab35626825b24a23917815913408b046037012,0x67858a57b56947a39a34b2ab28924523617914813508b046037012,0x79a67857b56948a35a34b2ab28924523615814713908b046037012,0x79a67858a56947b35b34a2ab28924523615714813908b046037012]
theorem sub18_2 : reps18_2 ⊆ reps18_2 := fun _ h => h
private def u18_2_0x0 := Classify.Keys.row 5 0x01802b037046147
private def u18_2_0x0x0 := Classify.Keys.row 6 0x01802b037046147123
private def u18_2_0x0x1 := Classify.Keys.row 6 0x01802b037046147125
private def u18_2_0x0x2 := Classify.Keys.row 6 0x01802b037046147129
private def u18_2_0x1 := Classify.Keys.row 5 0x01802b037046157
private def u18_2_0x2 := Classify.Keys.row 5 0x01802b037046179
private def u18_2_0x2x0 := Classify.Keys.row 6 0x01802b037046179567
private def u18_2_0x2x1 := Classify.Keys.row 6 0x01802b037046179678
private def u18_2_6x0 := Classify.Keys.row 5 0x01802b034067124
private def u18_2_6x0x0 := Classify.Keys.row 6 0x01802b034067124456
private def u18_2_6x0x1 := Classify.Keys.row 6 0x01802b034067124468
private def u18_2_6x1 := Classify.Keys.row 5 0x01802b034067145
private def u18_2_6x2 := Classify.Keys.row 5 0x01802b034067147
private def u18_2_6x2x0 := Classify.Keys.row 6 0x01802b034067147123
private def u18_2_6x2x1 := Classify.Keys.row 6 0x01802b034067147125
private def u18_2_6x2x2 := Classify.Keys.row 6 0x01802b034067147129
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_2_0x0x0 : Remainder graph18_2.1 u18_2_0x0x0 18 reps18_2 :=
    close reps18_2 [x18,x22,x24,x26,x27,x28,x30,x32,x37,x35,x36,x44,x41,x43,x51,x59,x56,x57,x62,x61] [867215471933560545543026596528176, 946028078078396265530629705433136, 867221661627854014692657420976175, 946028078078396265530629705433135] sub18_2 (by decide +kernel)
  private theorem end18_2_0x0x1 : Remainder graph18_2.1 u18_2_0x0x1 18 reps18_2 :=
    close reps18_2 [x12,x22,x24,x21,x26,x27,x44,x30,x38,x41,x51,x32,x45,x52,x59,x46,x56,x57,x37,x50,x62,x31,x47,x48,x60] [867135005943163199837292776275994, 867135005943163199837292776275995, 867141195637456668657070426963993, 867141195637456668657070426963992, 867215858789453887344262699696138, 946028078078396265530629705433134, 867222048483747356493893524144174, 867215858789453887344262699696168] sub18_2 (by decide +kernel)
  private theorem end18_2_0x0x2 : Remainder graph18_2.1 u18_2_0x0x2 18 reps18_2 :=
    close reps18_2 [x12,x22,x24,x21,x26,x28,x44,x30,x41,x43,x51,x53,x32,x52,x57,x59,x56,x58,x35,x60,x63,x37,x62,x65] [867141582493350010458306530132001, 867141582493350010458306530132005, 867240617602045511574748941140010, 867141582493350010458306530132004, 867215471933560545543026596528147, 867141582493350010458306530132000] sub18_2 (by decide +kernel)
  private theorem end18_2_0x0 : Remainder graph18_2.1 u18_2_0x0 18 reps18_2 := by
    apply split_at [x11]
    have h : ends graph18_2.1 u18_2_0x0 [x11] = [u18_2_0x0x0,u18_2_0x0x1,u18_2_0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_2_0x0x0,List.forall_mem_cons.mpr ⟨end18_2_0x0x1,List.forall_mem_cons.mpr ⟨end18_2_0x0x2,(by simp)⟩⟩⟩
  private theorem end18_2_0x1 : Remainder graph18_2.1 u18_2_0x1 18 reps18_2 :=
    close reps18_2 [x13,x11,x12,x51,x24,x32,x45,x59,x40,x56,x57,x37,x44,x50,x62,x21,x22,x23,x26,x27,x30,x31,x35,x38,x41,x47,x60] [946028078078396265530629705433137, 867222048483747356493893524144177, 867222048483747356493893524144139, 867222048483747356493893524144140, 867141582493350010458306530131998, 867240617602045511574748941139968] sub18_2 (by decide +kernel)
  private theorem end18_2_0x2x0 : Remainder graph18_2.1 u18_2_0x2x0 18 reps18_2 :=
    close reps18_2 [x32,x11,x12,x13,x53,x24,x59,x40,x56,x27,x35,x48,x60,x37,x44,x50,x62,x21,x22,x26,x31,x38,x47] [867122626519158513906068183728150, 867122626519158513906068183728151, 867234427907752042754971290451976, 867234427907752042754971290451977, 867221661627854014692657420976146, 867221661627854014692657420976148, 867221661627854014692657420976149] sub18_2 (by decide +kernel)
  private theorem end18_2_0x2x1 : Remainder graph18_2.1 u18_2_0x2x1 18 reps18_2 :=
    close reps18_2 [x11,x12,x13,x53,x24,x32,x59,x40,x58,x60,x62,x26,x41,x61,x27,x35,x63,x37,x21,x22,x28,x30,x36] [867141195637456668657070426963974, 867135392799056541638528879443997, 867135392799056541638528879443996, 867234427907752042754971290452011, 867234427907752042754971290452009, 946028078078396265530629705433139, 867135392799056541638528879444019, 946028078078396265530629705433138, 867135392799056541638528879444018] sub18_2 (by decide +kernel)
  private theorem end18_2_0x2 : Remainder graph18_2.1 u18_2_0x2 18 reps18_2 := by
    apply split_at [x51]
    have h : ends graph18_2.1 u18_2_0x2 [x51] = [u18_2_0x2x0,u18_2_0x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_2_0x2x0,List.forall_mem_cons.mpr ⟨end18_2_0x2x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_2_0 : Remainder graph18_2.1 s18_2_0 18 reps18_2 := by
    apply split_at [x16]
    have h : ends graph18_2.1 s18_2_0 [x16] = [u18_2_0x0,u18_2_0x1,u18_2_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_2_0x0,List.forall_mem_cons.mpr ⟨end18_2_0x1,List.forall_mem_cons.mpr ⟨end18_2_0x2,(by simp)⟩⟩⟩
  theorem end18_2_1 : Remainder graph18_2.1 s18_2_1 18 reps18_2 :=
    close reps18_2 [x16,x12,x13,x11,x14,x30,x33,x21,x31,x39] [] sub18_2 (by decide +kernel)
  theorem end18_2_2 : Remainder graph18_2.1 s18_2_2 18 reps18_2 :=
    close reps18_2 [x13,x12,x16,x11,x14,x30,x33,x21,x39,x41,x43,x51] [] sub18_2 (by decide +kernel)
  theorem end18_2_3 : Remainder graph18_2.1 s18_2_3 18 reps18_2 :=
    close reps18_2 [x16,x12,x13,x11,x30,x36,x21,x31,x39,x41,x22,x51,x52,x24,x56,x58,x61,x26,x49] [946028078078396265530629705433092, 867234427907752042754971290451969] sub18_2 (by decide +kernel)
  theorem end18_2_4 : Remainder graph18_2.1 s18_2_4 18 reps18_2 :=
    close reps18_2 [x16,x12,x13,x11,x30,x36,x21,x31,x39,x43,x51,x52,x24,x45,x56,x58,x61,x26,x47,x28] [946028078078396265530629705433089, 946028078078396265530629705433090, 946028078078396265530629705433091, 946126726331198424515982839513093] sub18_2 (by decide +kernel)
  theorem end18_2_5 : Remainder graph18_2.1 s18_2_5 18 reps18_2 :=
    close reps18_2 [x33,x12,x13,x16,x11,x14,x30,x36,x21,x39,x43,x51,x52,x24,x45,x56,x61,x26,x28] [946028078078396265530629705433094, 946028078078396265530629705433088] sub18_2 (by decide +kernel)
  private theorem end18_2_6x0x0 : Remainder graph18_2.1 u18_2_6x0x0 18 reps18_2 :=
    close reps18_2 [x32,x12,x14,x16,x44,x40,x41,x24,x52,x21,x23,x26,x27,x37,x50,x59,x62,x31,x33,x35,x46,x47,x56,x57,x60] [867122626519158513906068183728145, 946145295449496579926691430268945, 867222048483747356493893524144130, 867221661627854014692657420976143, 867221661627854014692657420976144, 946145295449496579926691430268957, 946145295449496579926691430268956] sub18_2 (by decide +kernel)
  private theorem end18_2_6x0x1 : Remainder graph18_2.1 u18_2_6x0x1 18 reps18_2 :=
    close reps18_2 [x12,x16,x18,x44,x40,x43,x24,x32,x53,x26,x21,x27,x28,x62,x56,x60,x61,x37,x33,x35,x36,x57,x63] [946145295449496579926691430268951, 946145295449496579926691430268967, 946145295449496579926691430268950, 946145295449496579926691430268966, 946145295449496579926691430268965, 946145295449496579926691430268964, 946145295449496579926691430268955, 946145295449496579926691430268941, 946145295449496579926691430268954] sub18_2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_2_6x0 : Remainder graph18_2.1 u18_2_6x0 18 reps18_2 := by
    apply split_at [x39]
    have h : ends graph18_2.1 u18_2_6x0 [x39] = [u18_2_6x0x0,u18_2_6x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_2_6x0x0,List.forall_mem_cons.mpr ⟨end18_2_6x0x1,(by simp)⟩⟩
  private theorem end18_2_6x1 : Remainder graph18_2.1 u18_2_6x1 18 reps18_2 :=
    close reps18_2 [x11,x12,x16,x39,x44,x22,x40,x41,x24,x32,x45,x52,x37,x50,x59,x62,x21,x23,x26,x27,x31,x33,x35,x46,x48,x56] [867122626519158513906068183728135, 946145295449496579926691430268935, 946145295449496579926691430268963, 946145295449496579926691430268962, 946145295449496579926691430268959, 946145295449496579926691430268946] sub18_2 (by decide +kernel)
  private theorem end18_2_6x2x0 : Remainder graph18_2.1 u18_2_6x2x0 18 reps18_2 :=
    close reps18_2 [x18,x22,x24,x26,x27,x28,x32,x33,x37,x35,x36,x39,x44,x41,x43,x52,x59,x56,x57,x58,x62,x60,x61] [946145295449496579926691430268939, 946145295449496579926691430268936, 946145295449496579926691430268937, 946145295449496579926691430268958, 946145295449496579926691430268960, 946145295449496579926691430268961, 946145295449496579926691430268938, 946145295449496579926691430268940] sub18_2 (by decide +kernel)
  private theorem end18_2_6x2x1 : Remainder graph18_2.1 u18_2_6x2x1 18 reps18_2 :=
    close reps18_2 [x12,x22,x24,x21,x26,x27,x39,x44,x38,x41,x32,x45,x52,x59,x33,x46,x56,x57,x37,x50,x62,x31,x47] [867215858789453887344262699696131, 867215858789453887344262699696133, 946145295449496579926691430268953, 946145295449496579926691430268952] sub18_2 (by decide +kernel)
  private theorem end18_2_6x2x2 : Remainder graph18_2.1 u18_2_6x2x2 18 reps18_2 :=
    close reps18_2 [x12,x22,x24,x21,x26,x28,x39,x44,x41,x43,x53,x32,x52,x57,x59,x33,x56,x58,x35,x60,x63,x37,x62,x65] [946145295449496579926691430268948, 946145295449496579926691430268943, 946145295449496579926691430268942, 946145295449496579926691430268944, 946145295449496579926691430268947, 946145295449496579926691430268949] sub18_2 (by decide +kernel)
  private theorem end18_2_6x2 : Remainder graph18_2.1 u18_2_6x2 18 reps18_2 := by
    apply split_at [x11]
    have h : ends graph18_2.1 u18_2_6x2 [x11] = [u18_2_6x2x0,u18_2_6x2x1,u18_2_6x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_2_6x2x0,List.forall_mem_cons.mpr ⟨end18_2_6x2x1,List.forall_mem_cons.mpr ⟨end18_2_6x2x2,(by simp)⟩⟩⟩
  theorem end18_2_6 : Remainder graph18_2.1 s18_2_6 18 reps18_2 := by
    apply split_at [x13]
    have h : ends graph18_2.1 s18_2_6 [x13] = [u18_2_6x0,u18_2_6x1,u18_2_6x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_2_6x0,List.forall_mem_cons.mpr ⟨end18_2_6x1,List.forall_mem_cons.mpr ⟨end18_2_6x2,(by simp)⟩⟩⟩
  theorem end18_2_7 : Remainder graph18_2.1 s18_2_7 18 reps18_2 :=
    close reps18_2 [x32,x11,x12,x16,x13,x14,x21,x26,x22,x23,x36,x51,x52,x58,x61] [946052450035094547630026669948968, 867122626519158513906068183728162, 946052450035094547630026669948969, 867221661627854014692657420976159] sub18_2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_2_8 : Remainder graph18_2.1 s18_2_8 18 reps18_2 :=
    close reps18_2 [x16,x11,x12,x13,x14,x21,x28,x22,x23,x32,x30,x31,x51,x52,x39,x45,x56,x58,x61,x41,x47,x43,x49] [867135005943163199837292776275981, 867141582493350010458306530132003, 946034267772689734680260529881130, 946034267772689734680260529881133] sub18_2 (by decide +kernel)
  theorem end18_2_9 : Remainder graph18_2.1 s18_2_9 18 reps18_2 :=
    close reps18_2 [x11,x12,x16,x13,x14,x21,x26,x28,x22,x32,x30,x31,x51,x52,x58,x61,x41,x47,x43,x49] [946052450035094547630026669948971, 867234427907752042754971290451982, 946034267772689734680260529881132, 867141582493350010458306530132007] sub18_2 (by decide +kernel)
  theorem end18_2_10 : Remainder graph18_2.1 s18_2_10 18 reps18_2 :=
    close reps18_2 [x36,x11,x12,x16,x26,x28,x22,x23,x32,x51,x52,x58,x41,x47] [867222048483747356493893524144132, 867141582493350010458306530132006, 867122626519158513906068183728166, 867135005943163199837292776275972] sub18_2 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_2_0 : Remainder graph18_2.1 s18_2_11 18 reps18_2 := by
    apply branch18_2_0
    unfold kids18_2_0
    exact List.forall_mem_cons.mpr ⟨end18_2_1,List.forall_mem_cons.mpr ⟨end18_2_2,List.forall_mem_cons.mpr ⟨end18_2_3,List.forall_mem_cons.mpr ⟨end18_2_4,List.forall_mem_cons.mpr ⟨end18_2_5,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_2_1 : Remainder graph18_2.1 s18_2_12 18 reps18_2 := by
    apply branch18_2_1
    unfold kids18_2_1
    exact List.forall_mem_cons.mpr ⟨end18_2_7,List.forall_mem_cons.mpr ⟨end18_2_8,List.forall_mem_cons.mpr ⟨end18_2_9,List.forall_mem_cons.mpr ⟨end18_2_10,(by simp)⟩⟩⟩⟩
  private theorem joined18_2_2 : Remainder graph18_2.1 s18_2_13 18 reps18_2 := by
    apply branch18_2_2
    unfold kids18_2_2
    exact List.forall_mem_cons.mpr ⟨end18_2_0,List.forall_mem_cons.mpr ⟨joined18_2_0,List.forall_mem_cons.mpr ⟨end18_2_6,List.forall_mem_cons.mpr ⟨joined18_2_1,(by simp)⟩⟩⟩⟩
end
theorem checked18_2 : Pack.Checked graph18_2.1 18 reps18_2 :=
  Orchard.Stage.finish joined18_2_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_2L : passes 18 (reps18_2.take 26) = true := by decide +kernel
  private theorem good18_2R : passes 18 (reps18_2.drop 26) = true := by decide +kernel
  private theorem good18_2 : passes 18 reps18_2 = true := divide 26 good18_2L good18_2R
end
theorem valid18_2 : ∀ k ∈ reps18_2, Packing (Keys.row 18 k) := sound good18_2
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_2 : List Nat := []
def set18_2_0 : List Pair := (Classify.Pack.Term.reps18_2.drop 0).zip [.a 0xb0824a2945918378254670614f6230f51300123412340 0x181810000 704 [0x31f802125c00c1ca00a37a0020b00009604108063ab,0x5f3004473001151800c2c0002b00044580821960410807569,0xeee08a99c0440728039bc4010f7a00d28a0052500018dec0096ee0860e40471c902323e81082c00021600412c004196042081057b,0x3900107240063bf0021bd80085840000578a],.a 0xb0824a2348918258265770614f6450f51300123412340 0x11e0850126 5244259398802272134546027614765478181139 [0x156a79c81140f4fd509bb1873f479700469d051458dd615690edca336941fadc5f7355ad296471525383b56fd8244cbf098203548a47a0b92e051064357a271a394b952616dd8b77c4fc81dc4850c16b5bb8b17785e022873e6208a54ef61dc4471001724bf49dbb5b70e5cb560b7b4065ca1ea0818aef927c32ae9087e578f84456d4832f672d061818a68a8eb98b1c23942565e97ae2e20db9f0614064e5d2ddcdaef17747bd976cc3c6885eae481452bea2a9713c9e449fc36c4dacc57f02d38c610027e8a24a19f5b3f01ed1fd22235b4d3958081005e86b9ac96beef317779960750a9197ccfc60c026500267a3a35b3acce886a85a785e645f870c01237b0a21c1c0184702cedd9425eaec4eb480c08ab3d78c2d16dfdfca4dd2f0f621f1e83786080090fddd6202c55932e9258b328e9ec6748c7080a7e67f5cd744323b1d0098d28a802932d2850885db403f35182a6f66bdeb3e2e8ed19cd48840c308286272b80aab4f855c7ef9b279f5c7fa84081ee48c114c326369acf96df47405c9b038f84107a5a97002c4519020410df4b65b9f8f3c3e441406f3cd906afbea7dc13ba60aebfde0d2e7d07182ebada06d706cbf9e74b80e5b048f76a1c1451876a1f29235681aefaa963ac4a9f188f8e70c309648f0370d1abd62517458e5d299703b384c430d4e70bb7775d6e5d837eb5e9611085a53137c311ab512a3c0a947d56499524339a6acef5dc9431408b4679d37501a297fbff83fb34608f4b1e440409679b4da1db82204f6c8319bc402109e3685040beb5390ab9eb6b26f284dc269816cbbd634304011b8d7dd9481791f9206c818cd72f61d63c60402bc3efce8e22c0bebf618f750b67018c9c080801d0d0d0ba63a8ba157592c6c973a4337ba07040004df831459409d8581e494466613fad14491400220c6f68112a33c1d1fd4d749433c7e7c09100000b9b6b94b6c3546697fa56670f4e3e38090c00eab4757533171c9017068b20d1d7016aa090800eab4757533171c9017068b20d1d7016aa080433e2ac8ab0b8a771eb73aa3f3f5850cd07b82080744f05c07fb5f3c445eed237646e4dca9c820480eb9535881175ab3f984a88adc9fbc06f8820c523811ef5f43a2acd31ceaf35d0e51d0bba021023a457fb8aef4dc1393f64fa70e2aa670c044240c3ab8fa88783e695c74e583c3fe495a4f40624a82f8e3bda73bdfe2b04c5378c0827325ee0420bb8d1b3d01066abc362dc76d257110ba098041c41001675858eb8b7e9f10b303203654b0e846200002b2c939f303b91bbb4d2e1c08bb219a407280008185badd90b2b5331e78a541a3164cec45280144707b4bf8b86925c8ccf87f82426a1f8452400179c11ca2a28e687e18ab54710ee8ce3407242fb7d8418a438275fdbfd2638581ed1c7ea052007ae3a17e7c507a6c723922732669f959544721116bb906fb0f691c0d05e77cf461bfb8d3e451c0bb8fa017248474ff18affa17ba2e34f960461c310956284bd2d9cd8771cb934ff57129a80071e58023b6964f1f00fd6f973d4c0e5aafefcc441978cd9fc643a1ff0a7a7d4bbcea69fbab961031c4fedde8cb54c19c8a22cbe1910450e2dd460318495368a623d4833c1e3b143f11d63b180ae432002f0bc761a95adf5573a9effaad432e59280324007c1b59bcca1b21ab56c93e391f004020a46280174520d365e516502045bbaab5d00c061e04289c32e4badc04c0b5fb82ddb204b36ba9cb40218daf0874a513fa5b64f1e878d8c9b1f53448421c258494ab2265a3f14036badead2a489df1002200174520d365e516502045bbaab5d00c061e42243014a42a4726e1a2931f920c37811c33f8e021400022dce496ecd3f0ed3bf3b28183e59bc84824003804a0fe5d73dfe146030ea833ca596e80820014670b04cec90540cc6cc8652de763bb38481c47369,0x35a983cb4232ead446d1ba9da40fc159e43481852bc023fe14919e093385338be7023b8a8b48145368e925db29b4ae0ab2c263771c13c1a4f4714f49a176abc6225c80e16301d29724aced040718343e8178a8598e677417289982e95a2cde645163143d28d3fda91d2ed137c5a6fed2306637051300bdf0cc79482999fa8bf724a41eb76ca7e850c2c0a6d6780698369eae45ab8a496504702108114a96d1ff550443acdd698a78c8004fddab047103aab5383b87d7bd5c02ffd50a47182a2a8fc504243907eef14dc26ce31d1ebfec0a79dea76880c07188555d78c53b7c2616fd21529fecc2d4070c7e0661a4b32f420ceed46851f24ecce3644850802b3dd21d64eab276d103dfd87b8c80b00e09180799bd2ffe2bdfb712f34da08c82868d50849143c185ac8195828d8e4f9897849164bd15ae081df98277c7d1f4dbc4ec79d94e482a84b189b8614d078d8215ba8233665428e8ddb8cbcef5f306114e6dc83b686f9d74b48faaa954f031633e8c60c089cf61092a8ca7f6a7acde40d1ca2850860910626566c1175d5410b6a3e26107db4ebee5d46080251e521cf45f1d4b9cc6fe19e3e224aa5d490c05955c2630400d8daeff15f1838d171474948081df29268c4008c7092aa9526734d97ae0b407081893de38aab9d9277ed4fe87d50fb2a5610860402f732b5c15319a7761e6039f75d62af585090807d5b48dbe2840ac15926ff1253f195c2a088040fa5f5d0ae2e79487fa326d6211503d6103c705129cc89f0eb7f47b88b3728c2ee87696ef70408be8eb40437b390f60e27cb1493f5722ff630405587a8d56299b2c8ead5de75b22cc3b741e2440d3ae83e489d524a023424829b960c5ad3ad244103900e3e5888e1e4ac3c6b81c63dda8a0c60461b5aa5d1dda6d1533fbec6a852a3760c519064414101a47f01ef16058fd477ce465b5a628427471cede53b9113fd88732258808d57b59fceffdc30418be833e467ecfe6b81b4ea4317227fcab34301f28bf9eefa0a75c861f6a0aa0f5481958a043087dbef6e0ac4168cc0d3b72c1d51831c383b430e5d7e8c79f7bee0c6001c4b6515f512b932f451804d192044829372e45025376b8850bebe87c4000c896abec99ec860d1c462a7f6c056cefa7c60016387e2b31050406df4ad5a8fa49de56239050004bd2f1f4e0f6906240b920f1fbe77c8cd7870000ee92d8ebea3066546601353290ebece0c09040004981a3002857f0ab87a4f783009cf59a08000004df831459409d8581e494466613fad144a140026ebf27c6a6ad14753e1e1bafa47c2b900a10002152b8aec5bdfe7b687da80e233ee40444a0c00e9fabebbe7aae749ad86e5ba60e21d8720a0800eab4757533171c9017068b20d1d7016aa4a0400eab4757533171c9017068b20d1d7016aa4901681fb4883ed3c37df0c0739b044844ee3884310566bdd3e884caae2653752abebe25fe40e38204108539cf16a9bb67384f9e2273d5511a76b0200bb1a08fc426adfffd40a8d6000ed1cc6e220208203913f63c79e51766c5b092a0f21618d04020cea1cb0f88d3ec3897e921488c5cd59f7bf10210006732112c92f5f43f308bb70e16ccd4d7a472804f28d1b64dfcc6bdf7d3bbe5f7731cf90a07244efda17a69f68c64f959a476e6d98f47d6a46240cb04ae968f5f1cddb50711084d48e8d3a606280bb5616cb56eb7d168e79165f68dd2eb5ee44243920fa8e4910644cc0442756144417181a80420379809d0766b361e9d83d5af5db0cea79c9441c1390017aedfaa4db9eb26b3755a6f67fb2447206f68b691aaaa60117d611a8fb484e76e3de06209f10a04d9239414393ce324868b4940cd19461e91df13b2a9faedf9a7c9661dc887299f4190418000084faf084367a0ce78df2f3f07cc7ddc0828004f1bb7d803664c5c3fffd0fb543c1e74008240002b2c939f303b91bbb4d2e1c08bb219a4072c1a33b2865f96de5afac46801a8aa8765cf80524af2c982d9fb8eb4727ef5f4ad643891ebcc452157b20c3c572e0b92855bdae0646a592f712051c094ad4e5d9859c7e698d2a22ecd289c4d004820ff263736d21ab7047a84361d353fe483917431a8ec066e0165a70104bcb0c8a72e85cce1a803145dca5a2a2ff20253692574c9ce52c405e20031c0d2700b0b1da057d4f309ff285e2188a268432000fae97cb38739fc7268dfaa8e46bba1db84528007c1b59bcca1b21ab56c93e391f004020a0324007c1b59bcca1b21ab56c93e391f004020a462d2824562abe04d5bc4ac6a6f8d50fdc87b2a4214322f7a0217758e4ce4109192f9ed60e7f6e021801f06d66f3286c86ad5b24f8e47c0100828421c007c1b59bcca1b21ab56c93e391f004020a042800022dce496ecd3f0ed3bf3b28183e59bc84924003a326f47cc411ef019c249d04c08b32b00920017e75514b4a0433ee0ccf94fb124095220491c5a37b,0x58ebffdfcdf98c0bf9c7a89932a5919d9d24310165475bff39e2004687fd2cc72fe6804f64430c01724bf49dbb5b70e5cb560b7b4065ca1ea0414064e5d2ddcdaef17747bd976cc3c6885eae4410027e8a24a19f5b3f01ed1fd22235b4d3958040c028939ba0e2da48741dd04a82d8e9859d83830801237b0a21c1c0184702cedd9425eaec4eb4408022fd939b6e1ec31c3c56dbb9657db21aed830406d452948d11d3fcea92e6270f469d89238c2085191616969397b9f0e77e64e1260c90dfdec20c072dbef9c0b5aa4e1c7d2f90916e0e4617f02100fc08efd4200928cbe1b425da809ea78406820406f3cd906afbea7dc13ba60aebfde0d2e7d031427dc73fffa623e1e88f2ebbad54b4ebcad60108bd320d325af79649699406e6a8d9a131768010c4fec2ca111d7b71b1d86fd6066412397ee001100ebc82716e97ff62d1a2869802e3e5f4d76c10403a350c47a7d75f2fa5c66a8014b45bf0f5010001da5774394fc9647d6c69330a9a7cabc97c20002bc3efce8e22c0bebf618f750b67018c9c040402bb85462f96bfd6a58c9951ea457b34e6403000004df831459409d8581e494466613fad14451000220c6f68112a33c1d1fd4d749433c7e7c050c0000b9b6b94b6c3546697fa56670f4e3e38050800eab4757533171c9017068b20d1d7016aa050400eab4757533171c9017068b20d1d7016aa0400235d72bb9a0eec0ab3240c1ccb82ffb291080042a7fb7f6ffc4cac8da60f7dcc1e79bdc615000868e1f70ce3273d5300eda26ca3decaf6268400c06c9a59f0fb497db5cf9784771c2958ce1300000c342f8fac2bd6ac2ff9a7d24bb58e4d19c0220405a3660d3e52a5754f2c13f618044987f8421c0002b2c939f303b91bbb4d2e1c08bb219a4032400179c11ca2a28e687e18ab54710ee8ce34032007ae3a17e7c507a6c723922732669f95954431c0f5447715ab0846c36996225cc0a7ba94204218310956284bd2d9cd8771cb934ff57129a800318b2099af0b72e8a7cfc2ab9e18c2aee191b3021485fdf0a5ff5be35a3dd416ea36e80bd1712411818c4c60b9d1e94683036a6a3355efce8a22011c00fae97cb38739fc7268dfaa8e46bba1db84120172bb5a94846cdac1adf06d5050fa5830b20114007c1b59bcca1b21ab56c93e391f004020a42244d33cee06cc53005fba81f6b4874bd346e200180caae556f50fea5ba3d9d6b44cc3184a05e401c007c1b59bcca1b21ab56c93e391f004020a00204de9cc3db13a02d3830f36d6c119ee4df3d40140fdb90340aacfc8b2c59e179968f061b28a001000022dce496ecd3f0ed3bf3b28183e59bc84420003804a0fe5d73dfe146030ea833ca596e8041c014670b04cec90540cc6cc8652de763bb3844183379a],.s 0x20003004b090300020303020309060052001600320140054201da001000a2000619a7,.a 0xb0824a2347917257068581426f6450f51300123412340 0xe0870127 4 [0x1c7058480e34708246081490c248096c604449101c70c54914cc810787102460c5050c8850440814486101c40c544049440810714245101c30c5c3041430840508146140c4100820c10204102081f369,0x4c600447041860454708906084850428500345081c4041c4002440814304103001030808204082001037b,0xc60020604286082450824500084000c4081830008308095ab,0x100400105004050450508284044c304a4300444081820430200143081010430100102080c004140001089a],.s 0x503090008000a01220022001200080426040a114206400410014803080308001600a5,.s 0x300000900800a09012203010603000c052e04500110004401a001e60802000a04520381,.s 0x2002801a2030a00280a0304000022001000a041a80500050001c6091805b204040302,.s 0x10000030a0201032000000203041c000600200090010404f0010c01820030008e1039]
def set18_2_8 : List Pair := (Classify.Pack.Term.reps18_2.drop 8).zip [.s 0x3000202000001018006030002000a0590000400380104006000c2000a002a40d01225,.a 0xb0725a2845918238065771436f6240f51300123412340 0x80830127 19 [0x20108808910412041a82040548b,0x282190108a083a04028412c20006569,0x2801140040279a],.a 0xb0728a2547917237368580614f6240f51300123412340 0x141030000 35 [0x3b70c1052102398104033ab,0x5f02065f44096c8618bf10416c1880dc3093086084d0c06121042ac204c40400d908306c1084a8108a10208460401700860bc1101245b,0x8ec3085f061c5c0824c0102130200550209890400101062e8108a180084700005e0864540080d89a],.s 0x10000012102080081030301030808054400120090005201100062058209320198032c,.s 0x50012010003030003034209010208005600102002005201c0050600020922011001a1,.s 0x3030008000a01020303000000040404005601020040050000c000080008008001b4,.a 0xb0725a28479182380657f713062435f51400123412340 0x140830000 126 [0xb44208860408f00c187a08405c104f002184c0012f000659c008093ab,0x600616090c11e22041e0504ff04138b08132e20235820c3c0618b604209a08217810c0c48b,0x1e0300cb8400790810be0827441000559a,0xf00208e78409690c12da08296410eae0210fd0013ae0065b000809679],.s 0x40000000000220141004200210606030200000012020400220910050000300100022a]
def set18_2_16 : List Pair := (Classify.Pack.Term.reps18_2.drop 16).zip [.s 0x20024004502200022000a01120c060326013a04200104013604040c1003a8018e12a7,.s 0x800000005021001c300000023020400061120009001040122050e05820030008e1039,.s 0x50008010f03030029004102220208001401060010050204ce0450000a013201960321,.s 0x1400000006020200810440001203002414001221042102018404000082030241501324,.s 0x100040000020800810009002101000606000000900006002209520582003000881018,.s 0x420000110000001109002200040300082a00000040010000420000000201140334,.s 0x900000187080200230309002000140642404800120042110a057009820100018e010d,.s 0x90306002b00100009043206000204001400100000110a057405020208028a0198]
def set18_2_24 : List Pair := (Classify.Pack.Term.reps18_2.drop 24).zip [.s 0xa020b000a02010000030300060102042800d8000a04800104001a008200941081,.s 0xc00080000000a0540030000040402000000400100040000000002035c2116,.s 0x50018000400221213040a02210102020601142006120400e00484010a002805c2112b,.s 0x11000203000202000912030000021c0006000612000008046c000a010800800000,.s 0x50001021100000102000201000000041a0404008e0504000a051201900232,.s 0x20400060002021200020193000a00060032041c0600010a0500031a058201520189,.s 0x1202090311030a012302020902002405a60122051e11c40488000c01880000008c1309,.s 0x1000200000000021002000003010200040182003c04060052002000800538014011a7]
def set18_2_32 : List Pair := (Classify.Pack.Term.reps18_2.drop 32).zip [.s 0x50000000300000003000001110000010400120026000e009011140010038000001086,.s 0x3000c030500490003001906010500004200340022060011c0144c0000030003482101,.s 0x600030003030000090000061200220010001200f805c6000c1104010002000500022e,.s 0x500030300000000120210000a000c00140014024001101114030a03020010010c,.s 0x50006001202c1050a0030000602040020041e0046010c05000610018209100187,.s 0x10301030202030003000012002801140012010c03400106003c0300003a0118010a,.s 0x60000008008020303022201020a220012411a0002010e01001100008a000a00900283,.s 0x900030022021003000011050803080014001404401014001c050a03020098063a]
def set18_2_40 : List Pair := (Classify.Pack.Term.reps18_2.drop 40).zip [.s 0x2020002030012080402060003003600c2055600240800010000420068033003080015,.s 0x300020021000001120200030000240c0601de003009000178010604080014010a1301,.a 0xa2935918378072671546f5240b0423f41300123612360 0xe0010785 21 [0x104005640000248a,0x11c1084410d9c10403569,0x10431100309c020ca82084410d1c109a8104580044000afc2059c0016430d60305601000e58b,0x400092c004027ab],.s 0x9010800310100000000020100000000200508009a00060404001401081236,.s 0x10003010002000121042101030006050401200024021a00da088a02660114001e0527,.s 0x200420001001109010023000008240106047001100a120010008c0b4c00160122049e,.s 0x302120356004102030c01000100240506006204380818002a21d80000000201e61007,.s 0x3020600410022050300220006050201580410040a0062205a0600001600101136]
def set18_2_48 : List Pair := (Classify.Pack.Term.reps18_2.drop 48).zip [.s 0x50003010602020083004a01010116061600062108015a002a01160604011604d40cb3,.s 0x4010110083004118000a0300230846004009c801020002020220fe038a0910000e01a6,.s 0x10092100000030105030202a0020400060072001c0940004001141286000201ec0284,.s 0x3020100050003020500260006002200240028000e014e018c00140200011003960305]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_2_0 : good 18 openCases18_2 set18_2_0 = true := by decide +kernel
  private theorem pass18_2_8 : good 18 openCases18_2 set18_2_8 = true := by decide +kernel
  private theorem pass18_2_16 : good 18 openCases18_2 set18_2_16 = true := by decide +kernel
  private theorem pass18_2_24 : good 18 openCases18_2 set18_2_24 = true := by decide +kernel
  private theorem pass18_2_32 : good 18 openCases18_2 set18_2_32 = true := by decide +kernel
  private theorem pass18_2_40 : good 18 openCases18_2 set18_2_40 = true := by decide +kernel
  private theorem pass18_2_48 : good 18 openCases18_2 set18_2_48 = true := by decide +kernel
end
def table18_2 := set18_2_0 ++ set18_2_8 ++ set18_2_16 ++ set18_2_24 ++ set18_2_32 ++ set18_2_40 ++ set18_2_48
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_2 : Eliminate 18 Classify.Pack.Term.reps18_2 openCases18_2 := by
  exact Audit.Short.finish table18_2 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_2_0 pass18_2_8) pass18_2_16) pass18_2_24) pass18_2_32) pass18_2_40) pass18_2_48) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_2 : List Nat := []
theorem final18_2 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_2 retained18_2 :=
  finish18 _ _ _ screened18_2 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_3 : Certificate := ([(0,5),(0,9),(0,10),(1,6),(2,7),(3,8),(4,9),(4,10),(4,11),(5,10),(5,11),(9,11)],[0,4,5,9,10,11,1,6,2,7,3,8],2471052,576)
end Orchard.Orbit
namespace Orchard.Stage
def s18_3_0 : List Triple := Classify.Keys.row 8 0x1b02803704619a269359789
def s18_3_1 : List Triple := Classify.Keys.row 8 0x1b02803704619a239569789
def s18_3_2 : List Triple := Classify.Keys.row 8 0x1b02803704618929a369579
def s18_3_3 : List Triple := Classify.Keys.row 8 0x1b02803704618929a359679
def s18_3_4 : List Triple := Classify.Keys.row 8 0x1b02803704618926939a579
def s18_3_5 : List Triple := Classify.Keys.row 8 0x1b02803704618926935979a
def s18_3_6 : List Triple := Classify.Keys.row 8 0x1b02803704618925939a679
def s18_3_7 : List Triple := Classify.Keys.row 8 0x1b02803704618925936979a
def s18_3_8 : List Triple := Classify.Keys.row 8 0x1b02803704618923957969a
def s18_3_9 : List Triple := Classify.Keys.row 8 0x1b02803704615923969a789
def s18_3_10 : List Triple := Classify.Keys.row 8 0x1b02803604719a269379589
def s18_3_11 : List Triple := Classify.Keys.row 8 0x1b02803604719a269359789
def s18_3_12 : List Triple := Classify.Keys.row 8 0x1b02803604719a259379689
def s18_3_13 : List Triple := Classify.Keys.row 8 0x1b02803604719a239589679
def s18_3_14 : List Triple := Classify.Keys.row 8 0x1b02803604719a239579689
def s18_3_15 : List Triple := Classify.Keys.row 8 0x1b02803604719a239569789
def s18_3_16 : List Triple := Classify.Keys.row 8 0x1b02803604718929a379569
def s18_3_17 : List Triple := Classify.Keys.row 8 0x1b02803604718929a359679
def s18_3_18 : List Triple := Classify.Keys.row 8 0x1b02803604718926935979a
def s18_3_19 : List Triple := Classify.Keys.row 8 0x1b02803604718925939a679
def s18_3_20 : List Triple := Classify.Keys.row 8 0x1b02803604718925937969a
def s18_3_21 : List Triple := Classify.Keys.row 8 0x1b02803604718923956979a
def s18_3_22 : List Triple := Classify.Keys.row 8 0x1b02803604717929a359689
def s18_3_23 : List Triple := Classify.Keys.row 8 0x1b02803604717926939a589
def s18_3_24 : List Triple := Classify.Keys.row 8 0x1b02803604717926935989a
def s18_3_25 : List Triple := Classify.Keys.row 8 0x1b02803604717925939a689
def s18_3_26 : List Triple := Classify.Keys.row 8 0x1b02803604715926939a789
def s18_3_27 : List Triple := Classify.Keys.row 8 0x1b02803604715923969a789
def s18_3_28 : List Triple := Classify.Keys.row 8 0x1b02803604715923968979a
def s18_3_29 : List Triple := Classify.Keys.row 8 0x1b02803604715923967989a
def s18_3_30 : List Triple := Classify.Keys.row 8 0x1b02803604713929a589679
def s18_3_31 : List Triple := Classify.Keys.row 8 0x1b02803604713929a569789
def s18_3_32 : List Triple := Classify.Keys.row 8 0x1b02803604713925969a789
def s18_3_33 : List Triple := Classify.Keys.row 8 0x1b02803604713925967989a
def s18_3_34 : List Triple := Classify.Keys.row 8 0x1b02803604712939a589679
def s18_3_35 : List Triple := Classify.Keys.row 8 0x1b02803604712935967989a
def s18_3_36 : List Triple := Classify.Keys.row 4 0x1b028037046
def s18_3_37 : List Triple := Classify.Keys.row 4 0x1b028036047
def s18_3_38 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_3_0 : List (List Triple) := [s18_3_0,s18_3_1,s18_3_2,s18_3_3,s18_3_4,s18_3_5,s18_3_6,s18_3_7,s18_3_8,s18_3_9]
private def maps18_3_0 : List Nat := [946028078078396265530629705433090,946028078078396265530629705433092,946028078078396265530629705433096,946028078078396265530629705433091,946028078078396265530629705433094,352891030531113157779664336846848,946028078078396265530629705433093,946028078078396265530629705433095,946046647196694420611485122428932,946046647196694420611485122428930,946046647196694420611485122428936,946046647196694420611485122428934,946046647196694420611485122428931,352872461412815002698808919851008,946046647196694420611485122428935,946046647196694420611485122428933,352872461412815002698808919851016,352891030531113157779664336846856,352767236609826032762588858155017,352767236609826032762588858155016,352785805728124187843444275150856,352785805728124187843444275150848,946133302881385235466849767129096,946133302881385235466849767129093,946133302881385235466849767129091,946133302881385235466849767129095,946133302881385235466849767129090,946133302881385235466849767129094,946133302881385235466849767129092,352767236609826032762588858155008,946151871999683390547705184124936,352785805728124187843444275150855,352872461412815002698808919851014,352767236609826032762588858155013,352767236609826032762588858155012,352872461412815002698808919851011,352785805728124187843444275150850,352767236609826032762588858155009,946028078078396265530629705433088,946046647196694420611485122428928,946133302881385235466849767129088,946151871999683390547705184124928]
def kids18_3_1 : List (List Triple) := [s18_3_10,s18_3_11,s18_3_12,s18_3_13,s18_3_14,s18_3_15,s18_3_16,s18_3_17,s18_3_18,s18_3_19,s18_3_20,s18_3_21,s18_3_22,s18_3_23,s18_3_24,s18_3_25,s18_3_26,s18_3_27,s18_3_28,s18_3_29,s18_3_30,s18_3_31,s18_3_32,s18_3_33,s18_3_34,s18_3_35]
private def maps18_3_1 : List Nat := [352784645158230553150890811588633,352784645158230553150890811588627,352784645158230553150890811588631,352784645158230553150890811588615,352784645158230553150890811588617,352784645158230553150890811588628,352784645158230553150890811588611,352784645158230553150890811588632,946151871999683390547705184124951,352784645158230553150890811588625,352784645158230553150890811588630,352784645158230553150890811588609,352784645158230553150890811588624,352784645158230553150890811588629,352784645158230553150890811588613,946151871999683390547705184124948,946151871999683390547705184124947,352784645158230553150890811588626,946151871999683390547705184124945,352784645158230553150890811588616,946151871999683390547705184124944,352784645158230553150890811588619,352784645158230553150890811588620,352784645158230553150890811588623,946151871999683390547705184124943,352784645158230553150890811588622,352784645158230553150890811588621,946151871999683390547705184124940,946151871999683390547705184124939,352784645158230553150890811588610,352784645158230553150890811588618,946151871999683390547705184124937,946151871999683390547705184124936,352784645158230553150890811588608,946151871999683390547705184124935,352784645158230553150890811588614,946151871999683390547705184124933,352784645158230553150890811588612,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_3_2 : List (List Triple) := [s18_3_36,s18_3_37]
private def maps18_3_2 : List Nat := [946008348390204475839684236279808,946025756938608996434144187383809,946033880916796392879024426713089,946012990658710968083208908832769,946124792047304497220733424631809,946008348390204475839684236279809,946132916025491893665613663961089,946107383498899976605657650167809,946112025767406468849182322720769,946107383498899976605657650167808,946007187820310841415136358432769,946045486626800785939547482226688,946145295449496579926691430268929,946013377514604310234914009120769,946124405191411155069028324343809,946045486626800785939547482226689,946151485143790048746469080956929,946051676321094254738709309554689,946051676321094254738709309554688,946130594885704623868190151671809,946014151228604603167463134199809,946144134879602945234137966706689,946052450035094547630026669948928,946007961534311134017832309751809,946106996643006634783805723639809,946045099770907444117695555698689,946151485143790048746469080956928,946113186337300103933436548087809,946051289465200912916857383026689,946150324573896414033299794034689,946014538084497944989315060727809,946126726331198424515982839513089,946006800964417499263431258144769,946105836073113000029404672032769,946014538084497944989315060727808,946113573193193445755288474615808,946027691222502923729393602265089,946113573193193445755288474615809,946031946632902465233306014711809,946130981741597966019895251959809,946144521735496287055989893234689,946052450035094547630026669948929,946144521735496287055989893234688,946046260340801078810249019260929,946106222929006342181109772320769,946025370082715654282439087095809,946112412623299811000887423008769,946031559777009123081600914423809,946150711429789755855151720562688,946150711429789755855151720562689,946052836890987889431262773116928,946052836890987889431262773116929,946127113187091766317218942681089,946145682305389921727927533436929,946046647196694420611485122428929,946034267772689734680260529881089,946133302881385235466849767129089,946028078078396265530629705433089,352784645158230553150890811588609,352767236609826032762588858155008]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_3_0LL : allSteps graph18_3.1 kids18_3_0 (List.take 10 (List.take 21 (starPaths graph18_3.1 s18_3_36 0xba8765432109 8))) (List.take 10 (List.take 21 maps18_3_0)) = true := by decide +kernel
  private theorem pass18_3_0LR : allSteps graph18_3.1 kids18_3_0 (List.drop 10 (List.take 21 (starPaths graph18_3.1 s18_3_36 0xba8765432109 8))) (List.drop 10 (List.take 21 maps18_3_0)) = true := by decide +kernel
  private theorem pass18_3_0L : allSteps graph18_3.1 kids18_3_0 (List.take 21 (starPaths graph18_3.1 s18_3_36 0xba8765432109 8)) (List.take 21 maps18_3_0) = true := divide 10 pass18_3_0LL pass18_3_0LR
  private theorem pass18_3_0RL : allSteps graph18_3.1 kids18_3_0 (List.take 10 (List.drop 21 (starPaths graph18_3.1 s18_3_36 0xba8765432109 8))) (List.take 10 (List.drop 21 maps18_3_0)) = true := by decide +kernel
  private theorem pass18_3_0RR : allSteps graph18_3.1 kids18_3_0 (List.drop 10 (List.drop 21 (starPaths graph18_3.1 s18_3_36 0xba8765432109 8))) (List.drop 10 (List.drop 21 maps18_3_0)) = true := by decide +kernel
  private theorem pass18_3_0R : allSteps graph18_3.1 kids18_3_0 (List.drop 21 (starPaths graph18_3.1 s18_3_36 0xba8765432109 8)) (List.drop 21 maps18_3_0) = true := divide 10 pass18_3_0RL pass18_3_0RR
  private theorem pass18_3_0 : allSteps graph18_3.1 kids18_3_0 (starPaths graph18_3.1 s18_3_36 0xba8765432109 8) maps18_3_0 = true := divide 21 pass18_3_0L pass18_3_0R
  theorem branch18_3_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_3_0, Remainder graph18_3.1 B m keys) :
      Remainder graph18_3.1 s18_3_36 m keys :=
    reduce 0xba8765432109 8 maps18_3_0 pass18_3_0 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_3_1LL : allSteps graph18_3.1 kids18_3_1 (List.take 10 (List.take 21 (starPaths graph18_3.1 s18_3_37 0xba8765432109 8))) (List.take 10 (List.take 21 maps18_3_1)) = true := by decide +kernel
  private theorem pass18_3_1LR : allSteps graph18_3.1 kids18_3_1 (List.drop 10 (List.take 21 (starPaths graph18_3.1 s18_3_37 0xba8765432109 8))) (List.drop 10 (List.take 21 maps18_3_1)) = true := by decide +kernel
  private theorem pass18_3_1L : allSteps graph18_3.1 kids18_3_1 (List.take 21 (starPaths graph18_3.1 s18_3_37 0xba8765432109 8)) (List.take 21 maps18_3_1) = true := divide 10 pass18_3_1LL pass18_3_1LR
  private theorem pass18_3_1RL : allSteps graph18_3.1 kids18_3_1 (List.take 10 (List.drop 21 (starPaths graph18_3.1 s18_3_37 0xba8765432109 8))) (List.take 10 (List.drop 21 maps18_3_1)) = true := by decide +kernel
  private theorem pass18_3_1RR : allSteps graph18_3.1 kids18_3_1 (List.drop 10 (List.drop 21 (starPaths graph18_3.1 s18_3_37 0xba8765432109 8))) (List.drop 10 (List.drop 21 maps18_3_1)) = true := by decide +kernel
  private theorem pass18_3_1R : allSteps graph18_3.1 kids18_3_1 (List.drop 21 (starPaths graph18_3.1 s18_3_37 0xba8765432109 8)) (List.drop 21 maps18_3_1) = true := divide 10 pass18_3_1RL pass18_3_1RR
  private theorem pass18_3_1 : allSteps graph18_3.1 kids18_3_1 (starPaths graph18_3.1 s18_3_37 0xba8765432109 8) maps18_3_1 = true := divide 21 pass18_3_1L pass18_3_1R
  theorem branch18_3_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_3_1, Remainder graph18_3.1 B m keys) :
      Remainder graph18_3.1 s18_3_37 m keys :=
    reduce 0xba8765432109 8 maps18_3_1 pass18_3_1 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_3_2LL : allSteps graph18_3.1 kids18_3_2 (List.take 15 (List.take 30 (starPaths graph18_3.1 s18_3_38 0xba9876543210 8))) (List.take 15 (List.take 30 maps18_3_2)) = true := by decide +kernel
  private theorem pass18_3_2LR : allSteps graph18_3.1 kids18_3_2 (List.drop 15 (List.take 30 (starPaths graph18_3.1 s18_3_38 0xba9876543210 8))) (List.drop 15 (List.take 30 maps18_3_2)) = true := by decide +kernel
  private theorem pass18_3_2L : allSteps graph18_3.1 kids18_3_2 (List.take 30 (starPaths graph18_3.1 s18_3_38 0xba9876543210 8)) (List.take 30 maps18_3_2) = true := divide 15 pass18_3_2LL pass18_3_2LR
  private theorem pass18_3_2RL : allSteps graph18_3.1 kids18_3_2 (List.take 15 (List.drop 30 (starPaths graph18_3.1 s18_3_38 0xba9876543210 8))) (List.take 15 (List.drop 30 maps18_3_2)) = true := by decide +kernel
  private theorem pass18_3_2RR : allSteps graph18_3.1 kids18_3_2 (List.drop 15 (List.drop 30 (starPaths graph18_3.1 s18_3_38 0xba9876543210 8))) (List.drop 15 (List.drop 30 maps18_3_2)) = true := by decide +kernel
  private theorem pass18_3_2R : allSteps graph18_3.1 kids18_3_2 (List.drop 30 (starPaths graph18_3.1 s18_3_38 0xba9876543210 8)) (List.drop 30 maps18_3_2) = true := divide 15 pass18_3_2RL pass18_3_2RR
  private theorem pass18_3_2 : allSteps graph18_3.1 kids18_3_2 (starPaths graph18_3.1 s18_3_38 0xba9876543210 8) maps18_3_2 = true := divide 30 pass18_3_2L pass18_3_2R
  theorem branch18_3_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_3_2, Remainder graph18_3.1 B m keys) :
      Remainder graph18_3.1 s18_3_38 m keys :=
    reduce 0xba9876543210 8 maps18_3_2 pass18_3_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_3 : List Nat := [0x79a57856946837b36a28a26b2452391ab18914713508b067034012,0x79a68a57845637b36926b25924823a1ab18914713508b067034012,0x7896ab56845737a36928a25924623b19a17b14813508b067034012,0x89a57856946737a36b28b26a2452391ab17914813507b068034012]
theorem sub18_3 : reps18_3 ⊆ reps18_3 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_3_0 : Remainder graph18_3.1 s18_3_0 18 reps18_3 :=
    close reps18_3 [x12,x11,x13,x14,x16,x22,x28,x30] [] sub18_3 (by decide +kernel)
  theorem end18_3_1 : Remainder graph18_3.1 s18_3_1 18 reps18_3 :=
    close reps18_3 [x11,x12,x16] [] sub18_3 (by decide +kernel)
  theorem end18_3_2 : Remainder graph18_3.1 s18_3_2 18 reps18_3 :=
    close reps18_3 [x16,x11,x12,x13,x14,x21,x22,x23,x24,x30,x31] [] sub18_3 (by decide +kernel)
  theorem end18_3_3 : Remainder graph18_3.1 s18_3_3 18 reps18_3 :=
    close reps18_3 [x19,x11,x12,x13,x14,x21,x22,x23,x24,x30,x32] [] sub18_3 (by decide +kernel)
  theorem end18_3_4 : Remainder graph18_3.1 s18_3_4 18 reps18_3 :=
    close reps18_3 [x16,x11,x12,x13,x14,x21,x22,x23,x30] [] sub18_3 (by decide +kernel)
  theorem end18_3_5 : Remainder graph18_3.1 s18_3_5 18 reps18_3 :=
    close reps18_3 [x16,x11,x12,x13,x14,x21,x22,x23,x28,x32,x38,x40,x45,x51,x52,x56,x61] [946124405191411155069028324343810, 946012990658710968083208908832768] sub18_3 (by decide +kernel)
  theorem end18_3_6 : Remainder graph18_3.1 s18_3_6 18 reps18_3 :=
    close reps18_3 [x19,x11,x12,x13,x14,x21,x22,x24,x28,x30,x32] [] sub18_3 (by decide +kernel)
  theorem end18_3_7 : Remainder graph18_3.1 s18_3_7 18 reps18_3 :=
    close reps18_3 [x16,x11,x12,x13,x14,x21,x22,x24,x30,x36,x38,x40,x45,x51,x52,x56,x61] [867201931939662224960480305102849, 946012990658710968083208908832769] sub18_3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_3_8 : Remainder graph18_3.1 s18_3_8 18 reps18_3 :=
    close reps18_3 [x16,x11,x12,x22,x23,x24,x28,x30] [] sub18_3 (by decide +kernel)
  theorem end18_3_9 : Remainder graph18_3.1 s18_3_9 18 reps18_3 :=
    close reps18_3 [x11,x12,x16] [] sub18_3 (by decide +kernel)
  theorem end18_3_10 : Remainder graph18_3.1 s18_3_10 18 reps18_3 :=
    close reps18_3 [x16,x11,x12,x13,x21,x22,x23,x28,x30] [] sub18_3 (by decide +kernel)
  theorem end18_3_11 : Remainder graph18_3.1 s18_3_11 18 reps18_3 :=
    close reps18_3 [x16,x11,x12,x13,x14,x21,x22,x23,x28,x30,x36] [] sub18_3 (by decide +kernel)
  theorem end18_3_12 : Remainder graph18_3.1 s18_3_12 18 reps18_3 :=
    close reps18_3 [x11,x12,x13,x14,x16,x21,x22,x24,x28,x30,x36] [] sub18_3 (by decide +kernel)
  theorem end18_3_13 : Remainder graph18_3.1 s18_3_13 18 reps18_3 :=
    close reps18_3 [x11,x12,x13,x14,x16,x22,x23,x28,x30,x31,x36] [] sub18_3 (by decide +kernel)
  theorem end18_3_14 : Remainder graph18_3.1 s18_3_14 18 reps18_3 :=
    close reps18_3 [x11,x12,x13,x14,x16,x22,x23,x28,x30,x31,x36] [] sub18_3 (by decide +kernel)
  theorem end18_3_15 : Remainder graph18_3.1 s18_3_15 18 reps18_3 :=
    close reps18_3 [x11,x12,x13,x14,x16,x22,x23,x28,x30,x36] [] sub18_3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_3_16 : Remainder graph18_3.1 s18_3_16 18 reps18_3 :=
    close reps18_3 [x16,x11,x12,x13,x21,x22,x23,x24,x30,x31] [] sub18_3 (by decide +kernel)
  theorem end18_3_17 : Remainder graph18_3.1 s18_3_17 18 reps18_3 :=
    close reps18_3 [x19,x11,x12,x13,x14,x21,x22,x23,x30,x33] [] sub18_3 (by decide +kernel)
  theorem end18_3_18 : Remainder graph18_3.1 s18_3_18 18 reps18_3 :=
    close reps18_3 [x16,x11,x12,x13,x14,x21,x22,x23,x33] [] sub18_3 (by decide +kernel)
  theorem end18_3_19 : Remainder graph18_3.1 s18_3_19 18 reps18_3 :=
    close reps18_3 [x19,x11,x12,x13,x14,x21,x22,x24,x28,x30,x31] [] sub18_3 (by decide +kernel)
  theorem end18_3_20 : Remainder graph18_3.1 s18_3_20 18 reps18_3 :=
    close reps18_3 [x16,x11,x12,x13,x21,x22,x24,x28,x30,x31] [] sub18_3 (by decide +kernel)
  theorem end18_3_21 : Remainder graph18_3.1 s18_3_21 18 reps18_3 :=
    close reps18_3 [x16,x11,x12,x13,x14,x22,x23,x24,x31] [] sub18_3 (by decide +kernel)
  theorem end18_3_22 : Remainder graph18_3.1 s18_3_22 18 reps18_3 :=
    close reps18_3 [x19,x11,x12,x13,x14,x21,x22,x23,x24,x30,x33,x38,x45,x46,x51,x54,x56,x61] [425980253000813338660574131273731, 784426200613501097976349904683009] sub18_3 (by decide +kernel)
  theorem end18_3_23 : Remainder graph18_3.1 s18_3_23 18 reps18_3 :=
    close reps18_3 [x17,x11,x12,x13,x14,x21,x22,x23,x30] [] sub18_3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_3_24 : Remainder graph18_3.1 s18_3_24 18 reps18_3 :=
    close reps18_3 [x17,x11,x12,x13,x14,x21,x22,x23,x28,x33,x38,x39,x45,x46,x51,x52,x54,x56] [867239070176258535060343551049728, 454476469101125735197373641064450] sub18_3 (by decide +kernel)
  theorem end18_3_25 : Remainder graph18_3.1 s18_3_25 18 reps18_3 :=
    close reps18_3 [x19,x11,x12,x13,x14,x21,x22,x24,x28,x30,x31,x33,x38,x46,x51,x61] [893861286251472133340957659004928] sub18_3 (by decide +kernel)
  theorem end18_3_26 : Remainder graph18_3.1 s18_3_26 18 reps18_3 :=
    close reps18_3 [x16,x11,x12,x13,x17,x21,x22,x23,x28,x30] [] sub18_3 (by decide +kernel)
  theorem end18_3_27 : Remainder graph18_3.1 s18_3_27 18 reps18_3 :=
    close reps18_3 [x11,x12,x13,x16,x17,x22,x23,x24,x28,x30,x36] [] sub18_3 (by decide +kernel)
  theorem end18_3_28 : Remainder graph18_3.1 s18_3_28 18 reps18_3 :=
    close reps18_3 [x11,x12,x13,x16,x17,x22,x23,x24,x28,x30,x31,x33,x36,x39] [] sub18_3 (by decide +kernel)
  theorem end18_3_29 : Remainder graph18_3.1 s18_3_29 18 reps18_3 :=
    close reps18_3 [x11,x12,x13,x16,x17,x22,x23,x24,x28,x30,x31,x33,x36,x39,x45,x46] [] sub18_3 (by decide +kernel)
  theorem end18_3_30 : Remainder graph18_3.1 s18_3_30 18 reps18_3 :=
    close reps18_3 [x11,x13,x14,x16,x17,x21,x22,x23,x24,x30,x31,x33,x36,x38,x39,x52,x54,x56] [59092493876957147055979219304449, 946106996643006634783805723639811] sub18_3 (by decide +kernel)
  theorem end18_3_31 : Remainder graph18_3.1 s18_3_31 18 reps18_3 :=
    close reps18_3 [x11,x13,x14,x16,x17,x21,x22,x23,x24,x30,x31,x33,x36,x38] [] sub18_3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_3_32 : Remainder graph18_3.1 s18_3_32 18 reps18_3 :=
    close reps18_3 [x11,x13,x14,x16,x17,x21,x22,x24,x30,x31,x33,x39,x45,x51,x61] [858683974539354040923720031469571, 328072034399528474587705828343811] sub18_3 (by decide +kernel)
  theorem end18_3_33 : Remainder graph18_3.1 s18_3_33 18 reps18_3 :=
    close reps18_3 [x11,x13,x14,x16,x17,x21,x22,x24,x30,x31,x33,x36,x39,x45,x54,x56] [58968699955670022451220325777408] sub18_3 (by decide +kernel)
  theorem end18_3_34 : Remainder graph18_3.1 s18_3_34 18 reps18_3 :=
    close reps18_3 [x19,x12,x13,x14,x21,x22,x23,x24,x28,x30,x31,x33,x38] [] sub18_3 (by decide +kernel)
  theorem end18_3_35 : Remainder graph18_3.1 s18_3_35 18 reps18_3 :=
    close reps18_3 [x19,x12,x13,x14,x16,x21,x22,x23,x24,x28,x30,x33,x38,x39,x45,x46] [] sub18_3 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_3_0 : Remainder graph18_3.1 s18_3_36 18 reps18_3 := by
    apply branch18_3_0
    unfold kids18_3_0
    exact List.forall_mem_cons.mpr ⟨end18_3_0,List.forall_mem_cons.mpr ⟨end18_3_1,List.forall_mem_cons.mpr ⟨end18_3_2,List.forall_mem_cons.mpr ⟨end18_3_3,List.forall_mem_cons.mpr ⟨end18_3_4,List.forall_mem_cons.mpr ⟨end18_3_5,List.forall_mem_cons.mpr ⟨end18_3_6,List.forall_mem_cons.mpr ⟨end18_3_7,List.forall_mem_cons.mpr ⟨end18_3_8,List.forall_mem_cons.mpr ⟨end18_3_9,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_3_1 : Remainder graph18_3.1 s18_3_37 18 reps18_3 := by
    apply branch18_3_1
    unfold kids18_3_1
    exact List.forall_mem_cons.mpr ⟨end18_3_10,List.forall_mem_cons.mpr ⟨end18_3_11,List.forall_mem_cons.mpr ⟨end18_3_12,List.forall_mem_cons.mpr ⟨end18_3_13,List.forall_mem_cons.mpr ⟨end18_3_14,List.forall_mem_cons.mpr ⟨end18_3_15,List.forall_mem_cons.mpr ⟨end18_3_16,List.forall_mem_cons.mpr ⟨end18_3_17,List.forall_mem_cons.mpr ⟨end18_3_18,List.forall_mem_cons.mpr ⟨end18_3_19,List.forall_mem_cons.mpr ⟨end18_3_20,List.forall_mem_cons.mpr ⟨end18_3_21,List.forall_mem_cons.mpr ⟨end18_3_22,List.forall_mem_cons.mpr ⟨end18_3_23,List.forall_mem_cons.mpr ⟨end18_3_24,List.forall_mem_cons.mpr ⟨end18_3_25,List.forall_mem_cons.mpr ⟨end18_3_26,List.forall_mem_cons.mpr ⟨end18_3_27,List.forall_mem_cons.mpr ⟨end18_3_28,List.forall_mem_cons.mpr ⟨end18_3_29,List.forall_mem_cons.mpr ⟨end18_3_30,List.forall_mem_cons.mpr ⟨end18_3_31,List.forall_mem_cons.mpr ⟨end18_3_32,List.forall_mem_cons.mpr ⟨end18_3_33,List.forall_mem_cons.mpr ⟨end18_3_34,List.forall_mem_cons.mpr ⟨end18_3_35,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_3_2 : Remainder graph18_3.1 s18_3_38 18 reps18_3 := by
    apply branch18_3_2
    unfold kids18_3_2
    exact List.forall_mem_cons.mpr ⟨joined18_3_0,List.forall_mem_cons.mpr ⟨joined18_3_1,(by simp)⟩⟩
end
theorem checked18_3 : Pack.Checked graph18_3.1 18 reps18_3 :=
  Orchard.Stage.finish joined18_3_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_3 : passes 18 reps18_3 = true := by decide +kernel
theorem valid18_3 : ∀ k ∈ reps18_3, Packing (Keys.row 18 k) := sound good18_3
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_3 : List Nat := []
def set18_3_0 : List Pair := (Classify.Pack.Term.reps18_3.drop 0).zip [.s 0x92000008c008100581040005000418000002100000010208000c920a8a041e0511,.a 0xb081aa2368918258245770614f6450f51300123412340 0x4a1830128 5525667840 [0x27b5b1d07440c2514897cc18403f508e0745100451a4a1d14331210914344102c3e09e1810205d142c8446141ef780a481450a3d29546060c12e836ee9142043652563430c5ad0511f90c217d955c8003042606b9601101043d3d2c046080f5c5aa0114100ecbd000471000e99cf001c5006626840470c0bd4b6e001c202f52db800604403371ecd08430eebe6fb020c1416c738004501dbf238401100f6683b210431680c7da041080715207690c7000ec351105200104cf2b110801b2febb7041c005587bc10c806528917a431800d84f644149001d704bc442408a6e09e9147096087f9704180459b3220087027955431021827edf45cd0850b0dbd1eb031400e0182b9146031cf5eba0414010c16a901880018a38d5462405a9ae7bc18703709bb7b4618c679b4c580c4282776d92020835d6fa00108100e8dfc3401183326b,0x1474b33b14714382bd4c7020552f50f0cfc61458ff9171d144894b669f404100f4c1f36624619a707c99471813616c2b62061199504a3061c26473ff681c72e794092205180659a7bd218630fe22a4205141291b03961c42be74ba53c41a044c4d74a1052eb231cb1c6103a63e3b8c18312cc96706440c0ab8e8a0924703c7d42d8c81c11083e98c245013fba3ba481038286c548143139888b5d470de08ff27910c50c3698dccc310ccfce56ac0c31586638800508ee7d59d010c21109549c00408309725e0118200a37be0009100453f0c8120301eb8b540470801d97a001286001d339e00a1c00cc4d081285017a96dc00a100bd4b6e00243017a96dc0080816a70dd550c638b62dafb02147f46a15900446429cf5fec2107e588e29f10701f698a86421c73e7617800c710003a07641188959e81c8086113f8879e4114b7dc6e84004300d89c885062407242f0371c902d30eedd452400e2c8a98108074869b13832000f85630820a001813e8bc62800613df3b1ca000eb825e052c00e1e8e1318b006f53a168428025c0e53514a02794cb78042408c8fa7fe188000eb825e4328011b9e6b40c9058a2964c4520100f2cab41470002665f3882c00ceb5e761cb007712604082412a563a781c80028214344224099b8c87f08802d768edac82000860b54824a000c51c6ac92c02d4d73de24901b84ddbdc9218e7d4d7b508321a65c40002080030562c8048023ce08d2411c55369,0x418e5a4b31820605acaf9870c3f88dffc11830c957ec7e4510393e6b25d1430bf5de3b9450973fd344be10331472c29904082422c356814125b185d8844040d00f0f891c40c98d440f061016df39c0c1c205b560e4306040a680b2480c2473cbad86030468bcc1a001002a80dfec0430004072b400140068e632a04704196d3fa0118000765e800480c0074ce780204003313420480805ea5b700201017a96dc00701d2cbb5beb0c33fecb6d0e820cb2061167308212149ed5c821017ffaf5410440c6d3c446410c04a53b7510424cf6a632b42048704af1c0041044d14c92851801749b5b71870036bedefc51c00b0a1c6810800571cb8a041c10c4542ff106002012e68031c0c8de5f2c0c610d35195fc4143514a953e0c5003fff4080620017f57adf14803347d823c6181247d8f4214500383dfcc42180f7a66fbf08510bed58da43101ad656f7a104050ce68e1861400860b5481c7000c51c6ac72002d4d73de1c601b84ddbdc71450c27700008002dedfeb201143c37b,0x4a2912f9c51007ea11c0e1040107d8943840c50fca06860c40f0d67f83830c1c5500f0d0c202e8a164205140f7bc0525105051e94aa3450c0299eb774102041ef440ec20c41c7148fc0820becaae40420413035cb000c1021e9e960050807ae2d50010100765e80006100074ce781185003313420060c05ea5b701182017a96dc045044fb5bc8660440ef6df8bdc10c07ffe51c10050424696c24010018c692710030b4063ed00008001d86a23108002099e560320043a0236f0c7000ab0f78022004164d8b408704198a0fd0218006c27b23109000eb825e03240453704f4107043ded2cbc318004afd51104700f88c258c1181570dcbe604503cb8a1f5c21400700c15c10600f8ae8a3031400860b549148000c51c6a852402d4d73df14701b84ddbd851881075312d08415e76b6c941081aeb7d00004100f4f54e600183379a],.a 0xb0817a1928925368145670645f6240f51300123412340 0x200016ab1 21675 [0x5ef862002502102926106a04f085064d02183dc8110416e08e1b790462f9b0228c97821c039a09031640860b5e863000d012401a020c50c80c50af4863800d422400aa110011004a02200838088032002221140fb110502148820a16030e28121041d100421030881ca66030b24d21032d280411950881195003042223b,0x18bd841958c810cce8208802000060cf50020820811801b800e356e005003e8228341421401a018a0f89086001a824002f011c022201004400c601100438044412475c01080fb10c4021486184224208f7c208487290031030861273a02044822082531a0021950860aa55c0041e37a,0xdc00502100020044401805c6006070e0020248000832a4000076ab,0x11af0419944410c336a08c17e40450262042803443141ba010c04410c621090220d4742101f6018804280c303b40412442010840c0184839908112088208ca8030412789],.a 0xb071aa26379172374685f6801f8140513240123412340 0xc081012a 6 [0x1020850812c0801020228000d0020e084e00040828b,0x2204012104502055021370411a1004000548000d0430c0062c0080b36b,0x220821a1021030c68611b083101823c10410210a0430c1081c1100b569,0x24104a020390001a004980040589a]]
set_option maxHeartbeats 4000000 in
private theorem pass18_3_0 : good 18 openCases18_3 set18_3_0 = true := by decide +kernel
def table18_3 := set18_3_0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_3 : Eliminate 18 Classify.Pack.Term.reps18_3 openCases18_3 := by
  exact Audit.Short.finish table18_3 pass18_3_0 (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_3 : List Nat := []
theorem final18_3 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_3 retained18_3 :=
  finish18 _ _ _ screened18_3 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_4 : Certificate := ([(0,6),(0,8),(0,10),(1,7),(1,9),(1,11),(2,8),(3,9),(4,10),(5,11),(8,10),(9,11)],[0,6,8,2,10,4,1,7,3,5,9,11],1339836,72)
end Orchard.Orbit
namespace Orchard.Stage
def s18_4_0 : List Triple := Classify.Keys.row 4 0x1502b037049
def s18_4_1 : List Triple := Classify.Keys.row 4 0x1502b034079
def s18_4_2 : List Triple := Classify.Keys.row 7 0x1502903407b48959a679
def s18_4_3 : List Triple := Classify.Keys.row 7 0x1502903407b48957969a
def s18_4_4 : List Triple := Classify.Keys.row 7 0x1502903407b47959a689
def s18_4_5 : List Triple := Classify.Keys.row 7 0x1502903407b47958969a
def s18_4_6 : List Triple := Classify.Keys.row 7 0x1502903407b46959a789
def s18_4_7 : List Triple := Classify.Keys.row 9 0x1502403b07916a26b368469567
def s18_4_8 : List Triple := Classify.Keys.row 9 0x1502403b07916a26b368467569
def s18_4_9 : List Triple := Classify.Keys.row 9 0x1502403b07916a26b367469568
def s18_4_10 : List Triple := Classify.Keys.row 9 0x1502403b07916a26b367468569
def s18_4_11 : List Triple := Classify.Keys.row 9 0x1502403b07916a26b367456689
def s18_4_12 : List Triple := Classify.Keys.row 9 0x1502403b07916a26b356469678
def s18_4_13 : List Triple := Classify.Keys.row 9 0x1502403b07916a26b356467689
def s18_4_14 : List Triple := Classify.Keys.row 9 0x1502403b07916a26b346569678
def s18_4_15 : List Triple := Classify.Keys.row 9 0x1502403b07916a26b346567689
def s18_4_16 : List Triple := Classify.Keys.row 9 0x1502403b07916a26936846b567
def s18_4_17 : List Triple := Classify.Keys.row 9 0x1502403b07916a26936845667b
def s18_4_18 : List Triple := Classify.Keys.row 9 0x1502403b07916a26936746b568
def s18_4_19 : List Triple := Classify.Keys.row 9 0x1502403b07916a26936745668b
def s18_4_20 : List Triple := Classify.Keys.row 9 0x1502403b07916a26935646b678
def s18_4_21 : List Triple := Classify.Keys.row 9 0x1502403b07916a26935646867b
def s18_4_22 : List Triple := Classify.Keys.row 9 0x1502403b07916a26935646768b
def s18_4_23 : List Triple := Classify.Keys.row 9 0x1502403b07916a26934656867b
def s18_4_24 : List Triple := Classify.Keys.row 9 0x1502403b07916a26934656768b
def s18_4_25 : List Triple := Classify.Keys.row 9 0x1502403b07916a26736846b569
def s18_4_26 : List Triple := Classify.Keys.row 9 0x1502403b07916a26734656968b
def s18_4_27 : List Triple := Classify.Keys.row 9 0x1502403b07916a25636846967b
def s18_4_28 : List Triple := Classify.Keys.row 9 0x1502403b07916a23646b569678
def s18_4_29 : List Triple := Classify.Keys.row 9 0x1502403b07916a23646956867b
def s18_4_30 : List Triple := Classify.Keys.row 9 0x1502403b07916a23646856967b
def s18_4_31 : List Triple := Classify.Keys.row 9 0x1502403b07916a23646756968b
def s18_4_32 : List Triple := Classify.Keys.row 9 0x1502403b07914626b36a569678
def s18_4_33 : List Triple := Classify.Keys.row 9 0x1502403b07914626b36856967a
def s18_4_34 : List Triple := Classify.Keys.row 9 0x1502403b07914626a36856967b
def s18_4_35 : List Triple := Classify.Keys.row 9 0x1502403b07913626a46856967b
def s18_4_36 : List Triple := Classify.Keys.row 4 0x1502903407b
def s18_4_37 : List Triple := Classify.Keys.row 4 0x1502403b079
def s18_4_38 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_4_0 : List (List Triple) := [s18_4_2,s18_4_3,s18_4_4,s18_4_5,s18_4_6]
private def maps18_4_0 : List Nat := [134853021645679547196723866370050,134853021645679547196723866370051,134853021645679547196723866370052,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,134853021645679547196723866370048,134853021645679547196723866370049,946151871999683390547705184124928]
def kids18_4_1 : List (List Triple) := [s18_4_7,s18_4_8,s18_4_9,s18_4_10,s18_4_11,s18_4_12,s18_4_13,s18_4_14,s18_4_15,s18_4_16,s18_4_17,s18_4_18,s18_4_19,s18_4_20,s18_4_21,s18_4_22,s18_4_23,s18_4_24,s18_4_25,s18_4_26,s18_4_27,s18_4_28,s18_4_29,s18_4_30,s18_4_31,s18_4_32,s18_4_33,s18_4_34,s18_4_35]
private def sub18_4_1b2 : List Triple := Classify.Keys.row 5 0x1502403b079126
private def maps18_4_1b2 : List Nat := [135484371103348745883031412932620,781354808494821294094893883588614,781354808494821294094893883588609,135484371103348745883031412932618,125382779780678280385913124814868,771253217172150828597775595470866,135484371103348745883031412932625,781354808494821294094893883588612,781354808494821294094893883588611,135484371103348745883031412932617,125382779780678280385913124814848,781354808494821294094893883588610,771253217172150828597775595470859,135484371103348745883031412932623,781354808494821294094893883588616,135484371103348745883031412932622,135484371103348745883031412932621,125382779780678280385913124814853,781354808494821294094893883588608,771253217172150828597775595470857,781354808494821294094893883588615,135484371103348745883031412932624,135484371103348745883031412932619,781354808494821294094893883588633,781354808494821294094893883588613,936050280677012925050586896007193,771253217172150828597775595470869,125382779780678280385913124814870,936050280677012925050586896007195,125382779780678280385913124814850,781354808494821294094893883588634,771253217172150828597775595470861,936050280677012925050586896007194]
private def sub18_4_1b3 : List Triple := Classify.Keys.row 5 0x1502403b079136
private def maps18_4_1b3 : List Nat := [135484371103348745883031412932627,125382779780678280385913124814872,781354808494821294094893883588631,135484371103348745883031412932626,125382779780678280385913124814849,781354808494821294094893883588630,771253217172150828597775595470864,135484371103348745883031412932632,125382779780678280385913124814867,135484371103348745883031412932631,135484371103348745883031412932629,125382779780678280385913124814855,781354808494821294094893883588628,771253217172150828597775595470858,135484371103348745883031412932609,125382779780678280385913124814866,135484371103348745883031412932615,125382779780678280385913124814869,135484371103348745883031412932611,771253217172150828597775595470875,135484371103348745883031412932633,135484371103348745883031412932634,771253217172150828597775595470871,125382779780678280385913124814871,125382779780678280385913124814876,125382779780678280385913124814851,781354808494821294094893883588635,771253217172150828597775595470862,135484371103348745883031412932635,781354808494821294094893883588624,771253217172150828597775595470870,781354808494821294094893883588618,771253217172150828597775595470868,781354808494821294094893883588622,125382779780678280385913124814875,125382779780678280385913124814874,125382779780678280385913124814873]
private def sub18_4_1b4 : List Triple := Classify.Keys.row 5 0x1502403b079146
private def maps18_4_1b4 : List Nat := [771253217172150828597775595470854,125382779780678280385913124814860,781354808494821294094893883588626,135484371103348745883031412932628,125382779780678280385913124814858,771253217172150828597775595470849,771253217172150828597775595470856,125382779780678280385913124814863,781354808494821294094893883588629,771253217172150828597775595470855,771253217172150828597775595470852,125382779780678280385913124814865,135484371103348745883031412932630,125382779780678280385913124814864,135484371103348745883031412932608,125382779780678280385913124814857,135484371103348745883031412932613,125382779780678280385913124814861,135484371103348745883031412932610,771253217172150828597775595470874,125382779780678280385913124814859,771253217172150828597775595470873,771253217172150828597775595470851,125382779780678280385913124814862,946151871999683390547705184124955,781354808494821294094893883588619,771253217172150828597775595470850,781354808494821294094893883588617,771253217172150828597775595470848,781354808494821294094893883588621,946151871999683390547705184124954,771253217172150828597775595470853,946151871999683390547705184124953]
private def sub18_4_1b8 : List Triple := Classify.Keys.row 5 0x1502403b079168
private def maps18_4_1b8 : List Nat := [781354808494821294094893883588627,936050280677012925050586896007187,936050280677012925050586896007185,936050280677012925050586896007184,936050280677012925050586896007176,936050280677012925050586896007175,781354808494821294094893883588632,936050280677012925050586896007180,936050280677012925050586896007172,936050280677012925050586896007178,936050280677012925050586896007192,936050280677012925050586896007183,936050280677012925050586896007174,936050280677012925050586896007169,135484371103348745883031412932612,936050280677012925050586896007190,135484371103348745883031412932616,936050280677012925050586896007173,135484371103348745883031412932614,936050280677012925050586896007170,936050280677012925050586896007188,936050280677012925050586896007168,936050280677012925050586896007191,936050280677012925050586896007182,936050280677012925050586896007171,781354808494821294094893883588623,936050280677012925050586896007189,781354808494821294094893883588620,936050280677012925050586896007181,781354808494821294094893883588625,936050280677012925050586896007179,936050280677012925050586896007186,936050280677012925050586896007177]
private def sub18_4_1b10 : List Triple := Classify.Keys.row 5 0x1502403b07916a
private def maps18_4_1b10 : List Nat := [771253217172150828597775595470872,946151871999683390547705184124952,946151871999683390547705184124951,125382779780678280385913124814852,946151871999683390547705184124950,771253217172150828597775595470863,946151871999683390547705184124949,771253217172150828597775595470867,125382779780678280385913124814854,771253217172150828597775595470865,946151871999683390547705184124948,946151871999683390547705184124947,125382779780678280385913124814856,771253217172150828597775595470860,946151871999683390547705184124946,946151871999683390547705184124945,946151871999683390547705184124944,946151871999683390547705184124943,946151871999683390547705184124942,946151871999683390547705184124941,946151871999683390547705184124940,946151871999683390547705184124939,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
private def first18_4_1 : List (List Triple) := [sub18_4_1b2,sub18_4_1b3,sub18_4_1b4,sub18_4_1b8,sub18_4_1b10]
private def id18_4_1 : List Nat := [946151871999683390547705184124928,946151871999683390547705184124929,946151871999683390547705184124930,946151871999683390547705184124931,946151871999683390547705184124932]
def kids18_4_2 : List (List Triple) := [s18_4_0,s18_4_1,s18_4_36,s18_4_37]
private def maps18_4_2 : List Nat := [134853021645679547196723866370049,134853021645679547196723866370048,781354808494821294094893883588608,933510027792547475237975751917568,781354808494821294094893883588609,943611619115217940735094040035330,125382779780678280385913124814848,784526410836955942593812574240771,774424819514285477096694286123009,774424819514285477096694286123010,933510027792547475237975751917569,784526410836955942593812574240769,784526410836955942593812574240768,784526410836955942593812574240770,943611619115217940735094040035329,774424819514285477096694286123008,124751430323009081699605578252289,771253217172150828597775595470849,933510027792547475237975751917570,124751430323009081699605578252288,135484371103348745883031412932608,771253217172150828597775595470848,943611619115217940735094040035328,936050280677012925050586896007170,936050280677012925050586896007169,125382779780678280385913124814851,125382779780678280385913124814849,134853021645679547196723866370050,936050280677012925050586896007168,135484371103348745883031412932609,946151871999683390547705184124929,946151871999683390547705184124928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_4_0 : allSteps graph18_4.1 kids18_4_0 (starPaths graph18_4.1 s18_4_36 0xba8765432109 8) maps18_4_0 = true := by decide +kernel
  theorem branch18_4_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_4_0, Remainder graph18_4.1 B m keys) :
      Remainder graph18_4.1 s18_4_36 m keys :=
    reduce 0xba8765432109 8 maps18_4_0 pass18_4_0 h
  private theorem pass18_4_1b2LL : allSteps graph18_4.1 kids18_4_1 (List.take 8 (List.take 16 (starPaths graph18_4.1 sub18_4_1b2 0xba9875432106 10))) (List.take 8 (List.take 16 maps18_4_1b2)) = true := by decide +kernel
  private theorem pass18_4_1b2LR : allSteps graph18_4.1 kids18_4_1 (List.drop 8 (List.take 16 (starPaths graph18_4.1 sub18_4_1b2 0xba9875432106 10))) (List.drop 8 (List.take 16 maps18_4_1b2)) = true := by decide +kernel
  private theorem pass18_4_1b2L : allSteps graph18_4.1 kids18_4_1 (List.take 16 (starPaths graph18_4.1 sub18_4_1b2 0xba9875432106 10)) (List.take 16 maps18_4_1b2) = true := divide 8 pass18_4_1b2LL pass18_4_1b2LR
  private theorem pass18_4_1b2RL : allSteps graph18_4.1 kids18_4_1 (List.take 8 (List.drop 16 (starPaths graph18_4.1 sub18_4_1b2 0xba9875432106 10))) (List.take 8 (List.drop 16 maps18_4_1b2)) = true := by decide +kernel
  private theorem pass18_4_1b2RR : allSteps graph18_4.1 kids18_4_1 (List.drop 8 (List.drop 16 (starPaths graph18_4.1 sub18_4_1b2 0xba9875432106 10))) (List.drop 8 (List.drop 16 maps18_4_1b2)) = true := by decide +kernel
  private theorem pass18_4_1b2R : allSteps graph18_4.1 kids18_4_1 (List.drop 16 (starPaths graph18_4.1 sub18_4_1b2 0xba9875432106 10)) (List.drop 16 maps18_4_1b2) = true := divide 8 pass18_4_1b2RL pass18_4_1b2RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_4_1b2 : allSteps graph18_4.1 kids18_4_1 (starPaths graph18_4.1 sub18_4_1b2 0xba9875432106 10) maps18_4_1b2 = true := divide 16 pass18_4_1b2L pass18_4_1b2R
  private theorem pass18_4_1b3LL : allSteps graph18_4.1 kids18_4_1 (List.take 9 (List.take 18 (starPaths graph18_4.1 sub18_4_1b3 0xba9875432106 10))) (List.take 9 (List.take 18 maps18_4_1b3)) = true := by decide +kernel
  private theorem pass18_4_1b3LR : allSteps graph18_4.1 kids18_4_1 (List.drop 9 (List.take 18 (starPaths graph18_4.1 sub18_4_1b3 0xba9875432106 10))) (List.drop 9 (List.take 18 maps18_4_1b3)) = true := by decide +kernel
  private theorem pass18_4_1b3L : allSteps graph18_4.1 kids18_4_1 (List.take 18 (starPaths graph18_4.1 sub18_4_1b3 0xba9875432106 10)) (List.take 18 maps18_4_1b3) = true := divide 9 pass18_4_1b3LL pass18_4_1b3LR
  private theorem pass18_4_1b3RL : allSteps graph18_4.1 kids18_4_1 (List.take 9 (List.drop 18 (starPaths graph18_4.1 sub18_4_1b3 0xba9875432106 10))) (List.take 9 (List.drop 18 maps18_4_1b3)) = true := by decide +kernel
  private theorem pass18_4_1b3RR : allSteps graph18_4.1 kids18_4_1 (List.drop 9 (List.drop 18 (starPaths graph18_4.1 sub18_4_1b3 0xba9875432106 10))) (List.drop 9 (List.drop 18 maps18_4_1b3)) = true := by decide +kernel
  private theorem pass18_4_1b3R : allSteps graph18_4.1 kids18_4_1 (List.drop 18 (starPaths graph18_4.1 sub18_4_1b3 0xba9875432106 10)) (List.drop 18 maps18_4_1b3) = true := divide 9 pass18_4_1b3RL pass18_4_1b3RR
  private theorem pass18_4_1b3 : allSteps graph18_4.1 kids18_4_1 (starPaths graph18_4.1 sub18_4_1b3 0xba9875432106 10) maps18_4_1b3 = true := divide 18 pass18_4_1b3L pass18_4_1b3R
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_4_1b4LL : allSteps graph18_4.1 kids18_4_1 (List.take 8 (List.take 16 (starPaths graph18_4.1 sub18_4_1b4 0xba9875432106 10))) (List.take 8 (List.take 16 maps18_4_1b4)) = true := by decide +kernel
  private theorem pass18_4_1b4LR : allSteps graph18_4.1 kids18_4_1 (List.drop 8 (List.take 16 (starPaths graph18_4.1 sub18_4_1b4 0xba9875432106 10))) (List.drop 8 (List.take 16 maps18_4_1b4)) = true := by decide +kernel
  private theorem pass18_4_1b4L : allSteps graph18_4.1 kids18_4_1 (List.take 16 (starPaths graph18_4.1 sub18_4_1b4 0xba9875432106 10)) (List.take 16 maps18_4_1b4) = true := divide 8 pass18_4_1b4LL pass18_4_1b4LR
  private theorem pass18_4_1b4RL : allSteps graph18_4.1 kids18_4_1 (List.take 8 (List.drop 16 (starPaths graph18_4.1 sub18_4_1b4 0xba9875432106 10))) (List.take 8 (List.drop 16 maps18_4_1b4)) = true := by decide +kernel
  private theorem pass18_4_1b4RR : allSteps graph18_4.1 kids18_4_1 (List.drop 8 (List.drop 16 (starPaths graph18_4.1 sub18_4_1b4 0xba9875432106 10))) (List.drop 8 (List.drop 16 maps18_4_1b4)) = true := by decide +kernel
  private theorem pass18_4_1b4R : allSteps graph18_4.1 kids18_4_1 (List.drop 16 (starPaths graph18_4.1 sub18_4_1b4 0xba9875432106 10)) (List.drop 16 maps18_4_1b4) = true := divide 8 pass18_4_1b4RL pass18_4_1b4RR
  private theorem pass18_4_1b4 : allSteps graph18_4.1 kids18_4_1 (starPaths graph18_4.1 sub18_4_1b4 0xba9875432106 10) maps18_4_1b4 = true := divide 16 pass18_4_1b4L pass18_4_1b4R
  private theorem pass18_4_1b8LL : allSteps graph18_4.1 kids18_4_1 (List.take 8 (List.take 16 (starPaths graph18_4.1 sub18_4_1b8 0xba9875432106 10))) (List.take 8 (List.take 16 maps18_4_1b8)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_4_1b8LR : allSteps graph18_4.1 kids18_4_1 (List.drop 8 (List.take 16 (starPaths graph18_4.1 sub18_4_1b8 0xba9875432106 10))) (List.drop 8 (List.take 16 maps18_4_1b8)) = true := by decide +kernel
  private theorem pass18_4_1b8L : allSteps graph18_4.1 kids18_4_1 (List.take 16 (starPaths graph18_4.1 sub18_4_1b8 0xba9875432106 10)) (List.take 16 maps18_4_1b8) = true := divide 8 pass18_4_1b8LL pass18_4_1b8LR
  private theorem pass18_4_1b8RL : allSteps graph18_4.1 kids18_4_1 (List.take 8 (List.drop 16 (starPaths graph18_4.1 sub18_4_1b8 0xba9875432106 10))) (List.take 8 (List.drop 16 maps18_4_1b8)) = true := by decide +kernel
  private theorem pass18_4_1b8RR : allSteps graph18_4.1 kids18_4_1 (List.drop 8 (List.drop 16 (starPaths graph18_4.1 sub18_4_1b8 0xba9875432106 10))) (List.drop 8 (List.drop 16 maps18_4_1b8)) = true := by decide +kernel
  private theorem pass18_4_1b8R : allSteps graph18_4.1 kids18_4_1 (List.drop 16 (starPaths graph18_4.1 sub18_4_1b8 0xba9875432106 10)) (List.drop 16 maps18_4_1b8) = true := divide 8 pass18_4_1b8RL pass18_4_1b8RR
  private theorem pass18_4_1b8 : allSteps graph18_4.1 kids18_4_1 (starPaths graph18_4.1 sub18_4_1b8 0xba9875432106 10) maps18_4_1b8 = true := divide 16 pass18_4_1b8L pass18_4_1b8R
  private theorem pass18_4_1b10LL : allSteps graph18_4.1 kids18_4_1 (List.take 8 (List.take 16 (starPaths graph18_4.1 sub18_4_1b10 0xba9875432106 10))) (List.take 8 (List.take 16 maps18_4_1b10)) = true := by decide +kernel
  private theorem pass18_4_1b10LR : allSteps graph18_4.1 kids18_4_1 (List.drop 8 (List.take 16 (starPaths graph18_4.1 sub18_4_1b10 0xba9875432106 10))) (List.drop 8 (List.take 16 maps18_4_1b10)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_4_1b10L : allSteps graph18_4.1 kids18_4_1 (List.take 16 (starPaths graph18_4.1 sub18_4_1b10 0xba9875432106 10)) (List.take 16 maps18_4_1b10) = true := divide 8 pass18_4_1b10LL pass18_4_1b10LR
  private theorem pass18_4_1b10RL : allSteps graph18_4.1 kids18_4_1 (List.take 8 (List.drop 16 (starPaths graph18_4.1 sub18_4_1b10 0xba9875432106 10))) (List.take 8 (List.drop 16 maps18_4_1b10)) = true := by decide +kernel
  private theorem pass18_4_1b10RR : allSteps graph18_4.1 kids18_4_1 (List.drop 8 (List.drop 16 (starPaths graph18_4.1 sub18_4_1b10 0xba9875432106 10))) (List.drop 8 (List.drop 16 maps18_4_1b10)) = true := by decide +kernel
  private theorem pass18_4_1b10R : allSteps graph18_4.1 kids18_4_1 (List.drop 16 (starPaths graph18_4.1 sub18_4_1b10 0xba9875432106 10)) (List.drop 16 maps18_4_1b10) = true := divide 8 pass18_4_1b10RL pass18_4_1b10RR
  private theorem pass18_4_1b10 : allSteps graph18_4.1 kids18_4_1 (starPaths graph18_4.1 sub18_4_1b10 0xba9875432106 10) maps18_4_1b10 = true := divide 16 pass18_4_1b10L pass18_4_1b10R
  private theorem front18_4_1 : allSteps graph18_4.1 first18_4_1 (starPaths graph18_4.1 s18_4_37 0xba9875432106 1) id18_4_1 = true := by decide +kernel
  theorem branch18_4_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_4_1, Remainder graph18_4.1 B m keys) :
      Remainder graph18_4.1 s18_4_37 m keys :=
    by apply reduce 0xba9875432106 1 id18_4_1 front18_4_1
       unfold first18_4_1
       exact List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_4_1b2 pass18_4_1b2 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_4_1b3 pass18_4_1b3 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_4_1b4 pass18_4_1b4 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_4_1b8 pass18_4_1b8 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_4_1b10 pass18_4_1b10 h,(by simp)⟩⟩⟩⟩⟩
  private theorem pass18_4_2LL : allSteps graph18_4.1 kids18_4_2 (List.take 8 (List.take 16 (starPaths graph18_4.1 s18_4_38 0xba9876543210 8))) (List.take 8 (List.take 16 maps18_4_2)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_4_2LR : allSteps graph18_4.1 kids18_4_2 (List.drop 8 (List.take 16 (starPaths graph18_4.1 s18_4_38 0xba9876543210 8))) (List.drop 8 (List.take 16 maps18_4_2)) = true := by decide +kernel
  private theorem pass18_4_2L : allSteps graph18_4.1 kids18_4_2 (List.take 16 (starPaths graph18_4.1 s18_4_38 0xba9876543210 8)) (List.take 16 maps18_4_2) = true := divide 8 pass18_4_2LL pass18_4_2LR
  private theorem pass18_4_2RL : allSteps graph18_4.1 kids18_4_2 (List.take 8 (List.drop 16 (starPaths graph18_4.1 s18_4_38 0xba9876543210 8))) (List.take 8 (List.drop 16 maps18_4_2)) = true := by decide +kernel
  private theorem pass18_4_2RR : allSteps graph18_4.1 kids18_4_2 (List.drop 8 (List.drop 16 (starPaths graph18_4.1 s18_4_38 0xba9876543210 8))) (List.drop 8 (List.drop 16 maps18_4_2)) = true := by decide +kernel
  private theorem pass18_4_2R : allSteps graph18_4.1 kids18_4_2 (List.drop 16 (starPaths graph18_4.1 s18_4_38 0xba9876543210 8)) (List.drop 16 maps18_4_2) = true := divide 8 pass18_4_2RL pass18_4_2RR
  private theorem pass18_4_2 : allSteps graph18_4.1 kids18_4_2 (starPaths graph18_4.1 s18_4_38 0xba9876543210 8) maps18_4_2 = true := divide 16 pass18_4_2L pass18_4_2R
  theorem branch18_4_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_4_2, Remainder graph18_4.1 B m keys) :
      Remainder graph18_4.1 s18_4_38 m keys :=
    reduce 0xba9876543210 8 maps18_4_2 pass18_4_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_4 : List Nat := [0x69a58957a47846b38b3672ab27925623416814513a07b049035012,0x69a58957a48b46737836b2ab27925623416814513a07b049035012,0x69a58956747846b38b37a2ab27924523616815a13407b049035012,0x78957a56848b4693ab36729a26b24723516a14513807b059034012,0x79a68957848b46736b35a2ab25624923716a14513807b059034012,0x78969a57a48b46736b3582ab25624923716814513a07b059034012,0x79a57856a48946b38b3672ab26924723516814513a07b059034012,0x79a6ab57848946738b35626925a24b23716814513a07b059034012,0x78969a56848b45737a36b2ab26724923515a14613807b059034012,0x78969a56848b4573ab36727a26b24923515a14613807b059034012,0x79a68956a48b45737836b2ab26724923515814613a07b059034012,0x6ab68957847945638b37a29a26724b23515a14813607b059034012,0x7896ab56846945738b37a29a26724b23515a14813607b059034012,0x78969a56846b45738b37a2ab26724923515a14813607b059034012]
theorem sub18_4 : reps18_4 ⊆ reps18_4 := fun _ h => h
private def u18_4_0x0 := Classify.Keys.row 5 0x01502b037049138
private def u18_4_0x0x0 := Classify.Keys.row 6 0x01502b037049138124
private def u18_4_0x0x1 := Classify.Keys.row 6 0x01502b037049138146
private def u18_4_0x1 := Classify.Keys.row 5 0x01502b037049148
private def u18_4_0x1x0 := Classify.Keys.row 6 0x01502b037049148123
private def u18_4_0x1x1 := Classify.Keys.row 6 0x01502b037049148126
private def u18_4_0x1x2 := Classify.Keys.row 6 0x01502b03704914812a
private def u18_4_0x2 := Classify.Keys.row 5 0x01502b037049168
private def u18_4_1x0 := Classify.Keys.row 5 0x01502b034079124
private def u18_4_1x0x0 := Classify.Keys.row 6 0x01502b034079124138
private def u18_4_1x0x1 := Classify.Keys.row 6 0x01502b034079124168
private def u18_4_1x1 := Classify.Keys.row 5 0x01502b034079146
private def u18_4_1x2 := Classify.Keys.row 5 0x01502b034079148
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_4_0x0x0 : Remainder graph18_4.1 u18_4_0x0x0 18 reps18_4 :=
    close reps18_4 [x19,x21,x27,x23,x25,x28,x30,x37,x31,x36,x41,x44,x38,x40,x60,x62,x47,x56,x48,x57,x63,x59,x46] [654291323604536821951310609399810, 7828996096501555357358590967813, 867095546566779620290475015159815, 867095546566779620290475015159814, 704838735946385665254707567935491, 8460345554168600760158473863172, 895485153193662475256163073425418, 654291323604536821951310609399821] sub18_4 (by decide +kernel)
  private theorem end18_4_0x0x1 : Remainder graph18_4.1 u18_4_0x0x1 18 reps18_4 :=
    close reps18_4 [x11,x30,x37,x21,x31,x32,x41,x44,x22,x38,x60,x62,x47,x52,x27,x48,x53,x57,x55,x59,x23,x24,x45,x46,x51] [125184554634294864854730706649092, 8460345554168600760158473863178, 134853021645679547196723866370048, 654291323604536821951310609399808, 7828996096501555357358590967821, 7828996096501555357358590967816, 895445693852558150338268851765256, 781196042689542203481605687083019, 134853021645679547196723866370050, 135325605298069655269743216427013] sub18_4 (by decide +kernel)
  private theorem end18_4_0x0 : Remainder graph18_4.1 u18_4_0x0 18 reps18_4 := by
    apply split_at [x13]
    have h : ends graph18_4.1 u18_4_0x0 [x13] = [u18_4_0x0x0,u18_4_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_4_0x0x0,List.forall_mem_cons.mpr ⟨end18_4_0x0x1,(by simp)⟩⟩
  private theorem end18_4_0x1x0 : Remainder graph18_4.1 u18_4_0x1x0 18 reps18_4 :=
    close reps18_4 [x19,x22,x27,x23,x25,x28,x30,x34,x37,x31,x36,x44,x38,x40,x60,x62,x47,x56,x48,x57,x46] [708169104093797251083406791426056, 708169104093797251083406791426057, 935852055530629509519404477841420, 935852055530629509519404477841419] sub18_4 (by decide +kernel)
  private theorem end18_4_0x1x1 : Remainder graph18_4.1 u18_4_0x1x1 18 reps18_4 :=
    close reps18_4 [x12,x22,x27,x21,x23,x25,x44,x30,x38,x60,x62,x34,x47,x52,x48,x53,x57,x37,x55,x59,x31,x46] [730688089688800378803351772889095, 704838735946385665254707567935500] sub18_4 (by decide +kernel)
  private theorem end18_4_0x1x2 : Remainder graph18_4.1 u18_4_0x1x2 18 reps18_4 :=
    close reps18_4 [x12,x22,x27,x21,x23,x25,x44,x30,x38,x60,x62,x34,x47,x56,x63,x65,x36,x49,x58] [816548134224930776987078056624131, 774226594367902061565511867957253, 816548134224930776987078056624137, 134853021645679547196723866370049, 48195898433466438439908445175815, 774226594367902061565511867957248, 895445693852558150338268851765250, 654291323604536821951310609399814] sub18_4 (by decide +kernel)
  private theorem end18_4_0x1 : Remainder graph18_4.1 u18_4_0x1 18 reps18_4 := by
    apply split_at [x11]
    have h : ends graph18_4.1 u18_4_0x1 [x11] = [u18_4_0x1x0,u18_4_0x1x1,u18_4_0x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_4_0x1x0,List.forall_mem_cons.mpr ⟨end18_4_0x1x1,List.forall_mem_cons.mpr ⟨end18_4_0x1x2,(by simp)⟩⟩⟩
  private theorem end18_4_0x2 : Remainder graph18_4.1 u18_4_0x2 18 reps18_4 :=
    close reps18_4 [x13,x11,x12,x60,x62,x34,x41,x27,x48,x53,x57,x37,x44,x55,x59,x21,x22,x23,x24,x25,x30,x31,x32,x38,x45,x46] [730688089688800378803351772889094, 730648630347696053885457551228931, 48195898433466438439908445175819, 48195898433466438439908445175820, 698067512771126247265363457753098, 784367645031676851980524377735172, 895445693852558150338268851765261, 7828996096501555357358590967817] sub18_4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_4_0 : Remainder graph18_4.1 s18_4_0 18 reps18_4 := by
    apply split_at [x17]
    have h : ends graph18_4.1 s18_4_0 [x17] = [u18_4_0x0,u18_4_0x1,u18_4_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_4_0x0,List.forall_mem_cons.mpr ⟨end18_4_0x1,List.forall_mem_cons.mpr ⟨end18_4_0x2,(by simp)⟩⟩⟩
  private theorem end18_4_1x0x0 : Remainder graph18_4.1 u18_4_1x0x0 18 reps18_4 :=
    close reps18_4 [x19,x21,x27,x23,x25,x28,x37,x31,x33,x36,x41,x42,x44,x38,x40,x60,x62,x47,x56,x48,x59] [771054992025767413066593177305097, 134853021645679547196723866370055, 134853021645679547196723866370059, 134853021645679547196723866370060] sub18_4 (by decide +kernel)
  private theorem end18_4_1x0x1 : Remainder graph18_4.1 u18_4_1x0x1 18 reps18_4 :=
    close reps18_4 [x12,x27,x21,x23,x24,x25,x41,x42,x44,x38,x39,x60,x62,x34,x47,x48,x53,x37,x55,x59,x32,x45] [84817652297327830591489302233100, 8460345554168600760158473863179] sub18_4 (by decide +kernel)
  private theorem end18_4_1x0 : Remainder graph18_4.1 u18_4_1x0 18 reps18_4 := by
    apply split_at [x17]
    have h : ends graph18_4.1 u18_4_1x0 [x17] = [u18_4_1x0x0,u18_4_1x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_4_1x0x0,List.forall_mem_cons.mpr ⟨end18_4_1x0x1,(by simp)⟩⟩
  private theorem end18_4_1x1 : Remainder graph18_4.1 u18_4_1x1 18 reps18_4 :=
    close reps18_4 [x17,x11,x42,x44,x22,x38,x27,x48,x53,x60,x37,x55,x59,x62,x21,x23,x24,x31,x32,x33,x46,x51] [134853021645679547196723866370061, 134853021645679547196723866370054] sub18_4 (by decide +kernel)
  private theorem end18_4_1x2 : Remainder graph18_4.1 u18_4_1x2 18 reps18_4 :=
    close reps18_4 [x44,x11,x12,x19,x42,x22,x38,x60,x62,x34,x47,x56,x27,x48,x63,x37,x59,x65,x21,x23,x25,x31,x33,x46,x49,x58] [708169104093797251083406791426052, 857152721049387715546461600104460, 857152721049387715546461600104461, 134853021645679547196723866370057, 857152721049387715546461600104459, 134853021645679547196723866370056, 134853021645679547196723866370058, 708169104093797251083406791426051, 84817652297327830591489302233101, 134853021645679547196723866370051, 134853021645679547196723866370053, 134853021645679547196723866370052] sub18_4 (by decide +kernel)
  theorem end18_4_1 : Remainder graph18_4.1 s18_4_1 18 reps18_4 := by
    apply split_at [x13]
    have h : ends graph18_4.1 s18_4_1 [x13] = [u18_4_1x0,u18_4_1x1,u18_4_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_4_1x0,List.forall_mem_cons.mpr ⟨end18_4_1x1,List.forall_mem_cons.mpr ⟨end18_4_1x2,(by simp)⟩⟩⟩
  theorem end18_4_2 : Remainder graph18_4.1 s18_4_2 18 reps18_4 :=
    close reps18_4 [x13,x17,x19,x38,x40,x44,x47,x23,x56] [] sub18_4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_4_3 : Remainder graph18_4.1 s18_4_3 18 reps18_4 :=
    close reps18_4 [x13,x17,x19,x38,x40] [] sub18_4 (by decide +kernel)
  theorem end18_4_4 : Remainder graph18_4.1 s18_4_4 18 reps18_4 :=
    close reps18_4 [x17,x13,x19,x11,x12,x38,x41,x44,x46,x47,x23,x31,x56,x58,x25,x33,x62,x65,x29,x37] [7828996096501555357358590967808, 781196042689542203481605687083008, 59127064360190064936183465689095, 7828996096501555357358590967810, 943452853309938850121805843529730, 84778192956223505673595080572938, 84817652297327830591489302233096, 708169104093797251083406791426054] sub18_4 (by decide +kernel)
  theorem end18_4_5 : Remainder graph18_4.1 s18_4_5 18 reps18_4 :=
    close reps18_4 [x19,x13,x17,x11,x12,x38,x41,x44,x46,x49,x23,x31,x56,x58,x25,x62,x65,x29,x37] [694697685282608183235262348935172, 694697685282608183235262348935178, 694697685282608183235262348935176, 694697685282608183235262348935173] sub18_4 (by decide +kernel)
  theorem end18_4_6 : Remainder graph18_4.1 s18_4_6 18 reps18_4 :=
    close reps18_4 [x13,x17,x19,x11,x12,x38,x40,x41,x44,x47,x23,x58,x25,x33,x62,x65,x29,x37] [708169104093797251083406791426049, 708169104093797251083406791426048, 84817652297327830591489302233091, 84778192956223505673595080572934, 49025473037519061118140132016130, 774226594367902061565511867957255, 84817652297327830591489302233097, 708169104093797251083406791426053] sub18_4 (by decide +kernel)
  theorem end18_4_7 : Remainder graph18_4.1 s18_4_7 18 reps18_4 :=
    close reps18_4 [x11,x13,x27,x48,x60,x44,x62] [] sub18_4 (by decide +kernel)
  theorem end18_4_8 : Remainder graph18_4.1 s18_4_8 18 reps18_4 :=
    close reps18_4 [x11,x13,x27,x42] [] sub18_4 (by decide +kernel)
  theorem end18_4_9 : Remainder graph18_4.1 s18_4_9 18 reps18_4 :=
    close reps18_4 [x60] [] sub18_4 (by decide +kernel)
  theorem end18_4_10 : Remainder graph18_4.1 s18_4_10 18 reps18_4 :=
    close reps18_4 [x42] [] sub18_4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_4_11 : Remainder graph18_4.1 s18_4_11 18 reps18_4 :=
    close reps18_4 [x42] [] sub18_4 (by decide +kernel)
  theorem end18_4_12 : Remainder graph18_4.1 s18_4_12 18 reps18_4 :=
    close reps18_4 [x11,x13,x27,x48,x60,x44,x62] [] sub18_4 (by decide +kernel)
  theorem end18_4_13 : Remainder graph18_4.1 s18_4_13 18 reps18_4 :=
    close reps18_4 [x11,x13,x27,x42,x44] [] sub18_4 (by decide +kernel)
  theorem end18_4_14 : Remainder graph18_4.1 s18_4_14 18 reps18_4 :=
    close reps18_4 [x11,x13,x27,x42] [] sub18_4 (by decide +kernel)
  theorem end18_4_15 : Remainder graph18_4.1 s18_4_15 18 reps18_4 :=
    close reps18_4 [x11,x13,x27,x42,x44,x62] [] sub18_4 (by decide +kernel)
  theorem end18_4_16 : Remainder graph18_4.1 s18_4_16 18 reps18_4 :=
    close reps18_4 [x11,x13,x42,x60] [] sub18_4 (by decide +kernel)
  theorem end18_4_17 : Remainder graph18_4.1 s18_4_17 18 reps18_4 :=
    close reps18_4 [x11,x13,x42] [] sub18_4 (by decide +kernel)
  theorem end18_4_18 : Remainder graph18_4.1 s18_4_18 18 reps18_4 :=
    close reps18_4 [x11,x13,x42,x60] [] sub18_4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_4_19 : Remainder graph18_4.1 s18_4_19 18 reps18_4 :=
    close reps18_4 [x11,x13,x42] [] sub18_4 (by decide +kernel)
  theorem end18_4_20 : Remainder graph18_4.1 s18_4_20 18 reps18_4 :=
    close reps18_4 [x62] [] sub18_4 (by decide +kernel)
  theorem end18_4_21 : Remainder graph18_4.1 s18_4_21 18 reps18_4 :=
    close reps18_4 [x44] [] sub18_4 (by decide +kernel)
  theorem end18_4_22 : Remainder graph18_4.1 s18_4_22 18 reps18_4 :=
    close reps18_4 [x44] [] sub18_4 (by decide +kernel)
  theorem end18_4_23 : Remainder graph18_4.1 s18_4_23 18 reps18_4 :=
    close reps18_4 [x11,x13,x42,x60] [] sub18_4 (by decide +kernel)
  theorem end18_4_24 : Remainder graph18_4.1 s18_4_24 18 reps18_4 :=
    close reps18_4 [x11,x13,x42,x60] [] sub18_4 (by decide +kernel)
  theorem end18_4_25 : Remainder graph18_4.1 s18_4_25 18 reps18_4 :=
    close reps18_4 [x11,x13,x27,x42] [] sub18_4 (by decide +kernel)
  theorem end18_4_26 : Remainder graph18_4.1 s18_4_26 18 reps18_4 :=
    close reps18_4 [x11,x13,x27,x42] [] sub18_4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_4_27 : Remainder graph18_4.1 s18_4_27 18 reps18_4 :=
    close reps18_4 [x11,x13,x27,x48,x29] [] sub18_4 (by decide +kernel)
  theorem end18_4_28 : Remainder graph18_4.1 s18_4_28 18 reps18_4 :=
    close reps18_4 [x11] [] sub18_4 (by decide +kernel)
  theorem end18_4_29 : Remainder graph18_4.1 s18_4_29 18 reps18_4 :=
    close reps18_4 [x11] [] sub18_4 (by decide +kernel)
  theorem end18_4_30 : Remainder graph18_4.1 s18_4_30 18 reps18_4 :=
    close reps18_4 [x11] [] sub18_4 (by decide +kernel)
  theorem end18_4_31 : Remainder graph18_4.1 s18_4_31 18 reps18_4 :=
    close reps18_4 [x11] [] sub18_4 (by decide +kernel)
  theorem end18_4_32 : Remainder graph18_4.1 s18_4_32 18 reps18_4 :=
    close reps18_4 [x17,x11,x27] [] sub18_4 (by decide +kernel)
  theorem end18_4_33 : Remainder graph18_4.1 s18_4_33 18 reps18_4 :=
    close reps18_4 [x17] [] sub18_4 (by decide +kernel)
  theorem end18_4_34 : Remainder graph18_4.1 s18_4_34 18 reps18_4 :=
    close reps18_4 [x17] [] sub18_4 (by decide +kernel)
  theorem end18_4_35 : Remainder graph18_4.1 s18_4_35 18 reps18_4 :=
    close reps18_4 [x11] [] sub18_4 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_4_0 : Remainder graph18_4.1 s18_4_36 18 reps18_4 := by
    apply branch18_4_0
    unfold kids18_4_0
    exact List.forall_mem_cons.mpr ⟨end18_4_2,List.forall_mem_cons.mpr ⟨end18_4_3,List.forall_mem_cons.mpr ⟨end18_4_4,List.forall_mem_cons.mpr ⟨end18_4_5,List.forall_mem_cons.mpr ⟨end18_4_6,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_4_1 : Remainder graph18_4.1 s18_4_37 18 reps18_4 := by
    apply branch18_4_1
    unfold kids18_4_1
    exact List.forall_mem_cons.mpr ⟨end18_4_7,List.forall_mem_cons.mpr ⟨end18_4_8,List.forall_mem_cons.mpr ⟨end18_4_9,List.forall_mem_cons.mpr ⟨end18_4_10,List.forall_mem_cons.mpr ⟨end18_4_11,List.forall_mem_cons.mpr ⟨end18_4_12,List.forall_mem_cons.mpr ⟨end18_4_13,List.forall_mem_cons.mpr ⟨end18_4_14,List.forall_mem_cons.mpr ⟨end18_4_15,List.forall_mem_cons.mpr ⟨end18_4_16,List.forall_mem_cons.mpr ⟨end18_4_17,List.forall_mem_cons.mpr ⟨end18_4_18,List.forall_mem_cons.mpr ⟨end18_4_19,List.forall_mem_cons.mpr ⟨end18_4_20,List.forall_mem_cons.mpr ⟨end18_4_21,List.forall_mem_cons.mpr ⟨end18_4_22,List.forall_mem_cons.mpr ⟨end18_4_23,List.forall_mem_cons.mpr ⟨end18_4_24,List.forall_mem_cons.mpr ⟨end18_4_25,List.forall_mem_cons.mpr ⟨end18_4_26,List.forall_mem_cons.mpr ⟨end18_4_27,List.forall_mem_cons.mpr ⟨end18_4_28,List.forall_mem_cons.mpr ⟨end18_4_29,List.forall_mem_cons.mpr ⟨end18_4_30,List.forall_mem_cons.mpr ⟨end18_4_31,List.forall_mem_cons.mpr ⟨end18_4_32,List.forall_mem_cons.mpr ⟨end18_4_33,List.forall_mem_cons.mpr ⟨end18_4_34,List.forall_mem_cons.mpr ⟨end18_4_35,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_4_2 : Remainder graph18_4.1 s18_4_38 18 reps18_4 := by
    apply branch18_4_2
    unfold kids18_4_2
    exact List.forall_mem_cons.mpr ⟨end18_4_0,List.forall_mem_cons.mpr ⟨end18_4_1,List.forall_mem_cons.mpr ⟨joined18_4_0,List.forall_mem_cons.mpr ⟨joined18_4_1,(by simp)⟩⟩⟩⟩
end
theorem checked18_4 : Pack.Checked graph18_4.1 18 reps18_4 :=
  Orchard.Stage.finish joined18_4_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_4 : passes 18 reps18_4 = true := by decide +kernel
theorem valid18_4 : ∀ k ∈ reps18_4, Packing (Keys.row 18 k) := sound good18_4
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_4 : List Nat := []
def set18_4_0 : List Pair := (Classify.Pack.Term.reps18_4.drop 0).zip [.s 0x220082081100220413068009000808011a14860306090400800a220010000c4725,.a 0xb072aa13579042781637f7460f6250451230123512350 0x20030000 1 [0x3000c1000236b,0x3040800002589,0x81000169a],.a 0xb072aa15379042781647f7560f6230413520123512350 0x40010000 1 [0xc0000138b,0x100000146b,0x80000169a],.s 0x1000030093080000000000080200020800010004780004104e010600301110001a0167,.s 0x12000a0087091000830001110300000014080e00660006104804840c00110200b60022,.s 0x2000a08000100004303010002010800c6080a003200840900008000a20012003c4189,.s 0x910303011102200c12088000120502010014600a24003e000c0a12012010980527,.s 0x100107000500020203030b0083000c110a002a040e008400180984009211120034028b]
def set18_4_8 : List Pair := (Classify.Pack.Term.reps18_4.drop 8).zip [.s 0x2000303030100014105030011001003960118005005160068018e03200012083207c9,.s 0x2120009000900830000010000140110004201220800048a0006051009480006048a,.s 0x2000300030001010003010113011202d601180044001200b400840390001200b24141,.s 0x9000a0203024200620103050304020032090200320410088401c200200550081c01cd,.s 0x800090003004201610103050304020002090201340410108400c400200550091a01cd,.s 0x202120300010b01ca0101050300140492005201660d120082009005300958088a0223]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_4_0 : good 18 openCases18_4 set18_4_0 = true := by decide +kernel
  private theorem pass18_4_8 : good 18 openCases18_4 set18_4_8 = true := by decide +kernel
end
def table18_4 := set18_4_0 ++ set18_4_8
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_4 : Eliminate 18 Classify.Pack.Term.reps18_4 openCases18_4 := by
  exact Audit.Short.finish table18_4 (Audit.Short.merge pass18_4_0 pass18_4_8) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_4 : List Nat := []
theorem final18_4 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_4 retained18_4 :=
  finish18 _ _ _ screened18_4 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_5 : Certificate := ([(0,6),(0,8),(0,10),(1,7),(1,10),(1,11),(2,8),(3,9),(4,9),(5,10),(8,11),(9,11)],[9,11,0,1,6,7,8,2,5,10,3,4],1074108,4)
end Orchard.Orbit
namespace Orchard.Stage
def s18_5_0 : List Triple := Classify.Keys.row 8 0x7918929a56905b27b3ab46b
def s18_5_1 : List Triple := Classify.Keys.row 8 0x7918929a56905b27b34b6ab
def s18_5_2 : List Triple := Classify.Keys.row 8 0x7918929a56905b26b3ab47b
def s18_5_3 : List Triple := Classify.Keys.row 8 0x7918929a56905b26b34b7ab
def s18_5_4 : List Triple := Classify.Keys.row 8 0x7918929a56905b24b3ab67b
def s18_5_5 : List Triple := Classify.Keys.row 8 0x7918929a56905b24b37b6ab
def s18_5_6 : List Triple := Classify.Keys.row 8 0x7918929a56905b24b36b7ab
def s18_5_7 : List Triple := Classify.Keys.row 8 0x7918929a56904b26b3ab57b
def s18_5_8 : List Triple := Classify.Keys.row 8 0x7918929a56904b26b35b7ab
def s18_5_9 : List Triple := Classify.Keys.row 8 0x7918929a56904b25b3ab67b
def s18_5_10 : List Triple := Classify.Keys.row 8 0x7918929a56904b25b36b7ab
def s18_5_11 : List Triple := Classify.Keys.row 8 0x7918929a56902b36b45b7ab
def s18_5_12 : List Triple := Classify.Keys.row 7 0x7918925969a01502b034
def s18_5_13 : List Triple := Classify.Keys.row 7 0x7918925969a01502403b
def s18_5_14 : List Triple := Classify.Keys.row 7 0x7918925969a01402b035
def s18_5_15 : List Triple := Classify.Keys.row 7 0x7918925969a01402305b
def s18_5_16 : List Triple := Classify.Keys.row 7 0x7918925969a01203b045
def s18_5_17 : List Triple := Classify.Keys.row 7 0x7918925969a01203405b
def s18_5_18 : List Triple := Classify.Keys.row 8 0x7916929a58905b27b3ab46b
def s18_5_19 : List Triple := Classify.Keys.row 8 0x7916929a58905b27b34b6ab
def s18_5_20 : List Triple := Classify.Keys.row 8 0x7916929a58905b26b3ab47b
def s18_5_21 : List Triple := Classify.Keys.row 8 0x7916929a58905b26b34b7ab
def s18_5_22 : List Triple := Classify.Keys.row 8 0x7916929a58905b24b3ab67b
def s18_5_23 : List Triple := Classify.Keys.row 8 0x7916929a58905b24b37b6ab
def s18_5_24 : List Triple := Classify.Keys.row 8 0x7916929a58905b24b36b7ab
def s18_5_25 : List Triple := Classify.Keys.row 8 0x7916929a58904b27b3ab56b
def s18_5_26 : List Triple := Classify.Keys.row 8 0x7916929a58904b26b3ab57b
def s18_5_27 : List Triple := Classify.Keys.row 8 0x7916929a58904b26b35b7ab
def s18_5_28 : List Triple := Classify.Keys.row 8 0x7916929a58904b25b3ab67b
def s18_5_29 : List Triple := Classify.Keys.row 8 0x7916929a58904b25b36b7ab
def s18_5_30 : List Triple := Classify.Keys.row 8 0x7916929a58904b23b56b7ab
def s18_5_31 : List Triple := Classify.Keys.row 8 0x7916929a58902b36b45b7ab
def s18_5_32 : List Triple := Classify.Keys.row 8 0x7916929a58902b34b56b7ab
def s18_5_33 : List Triple := Classify.Keys.row 7 0x7916925989a01502b034
def s18_5_34 : List Triple := Classify.Keys.row 7 0x7916925989a01502403b
def s18_5_35 : List Triple := Classify.Keys.row 7 0x7916925989a01402b035
def s18_5_36 : List Triple := Classify.Keys.row 7 0x7916925989a01402305b
def s18_5_37 : List Triple := Classify.Keys.row 7 0x7916925989a01203b045
def s18_5_38 : List Triple := Classify.Keys.row 7 0x7916925989a01203405b
def s18_5_39 : List Triple := Classify.Keys.row 8 0x7915929a68905b27b3ab46b
def s18_5_40 : List Triple := Classify.Keys.row 8 0x7915929a68905b27b34b6ab
def s18_5_41 : List Triple := Classify.Keys.row 8 0x7915929a68905b26b3ab47b
def s18_5_42 : List Triple := Classify.Keys.row 8 0x7915929a68905b26b34b7ab
def s18_5_43 : List Triple := Classify.Keys.row 8 0x7915929a68905b24b3ab67b
def s18_5_44 : List Triple := Classify.Keys.row 8 0x7915929a68905b24b37b6ab
def s18_5_45 : List Triple := Classify.Keys.row 8 0x7915929a68905b24b36b7ab
def s18_5_46 : List Triple := Classify.Keys.row 8 0x7915929a68904b27b3ab56b
def s18_5_47 : List Triple := Classify.Keys.row 8 0x7915929a68904b26b3ab57b
def s18_5_48 : List Triple := Classify.Keys.row 8 0x7915929a68904b26b35b7ab
def s18_5_49 : List Triple := Classify.Keys.row 8 0x7915929a68904b25b3ab67b
def s18_5_50 : List Triple := Classify.Keys.row 8 0x7915929a68904b25b36b7ab
def s18_5_51 : List Triple := Classify.Keys.row 8 0x7915929a68904b23b56b7ab
def s18_5_52 : List Triple := Classify.Keys.row 8 0x7915929a68902b36b45b7ab
def s18_5_53 : List Triple := Classify.Keys.row 8 0x7915929a68902b34b56b7ab
def s18_5_54 : List Triple := Classify.Keys.row 7 0x7915926989a01402b035
def s18_5_55 : List Triple := Classify.Keys.row 7 0x7915926989a01402503b
def s18_5_56 : List Triple := Classify.Keys.row 7 0x7915926989a01402305b
def s18_5_57 : List Triple := Classify.Keys.row 7 0x7915926989a01203b045
def s18_5_58 : List Triple := Classify.Keys.row 7 0x7915926989a01203405b
def s18_5_59 : List Triple := Classify.Keys.row 7 0x7912958969a01502b034
def s18_5_60 : List Triple := Classify.Keys.row 7 0x7912958969a01502403b
def s18_5_61 : List Triple := Classify.Keys.row 7 0x7912958969a01402b035
def s18_5_62 : List Triple := Classify.Keys.row 7 0x7912958969a01402503b
def s18_5_63 : List Triple := Classify.Keys.row 7 0x7912958969a01402305b
def s18_5_64 : List Triple := Classify.Keys.row 7 0x7912956989a01502b034
def s18_5_65 : List Triple := Classify.Keys.row 7 0x7912956989a01502403b
def s18_5_66 : List Triple := Classify.Keys.row 7 0x7912956989a01402b035
def s18_5_67 : List Triple := Classify.Keys.row 7 0x7912956989a01402503b
def s18_5_68 : List Triple := Classify.Keys.row 7 0x7912956989a01402305b
def s18_5_69 : List Triple := Classify.Keys.row 8 0x5918927969a07b2ab36b45b
def s18_5_70 : List Triple := Classify.Keys.row 8 0x5918927969a07b2ab34b56b
def s18_5_71 : List Triple := Classify.Keys.row 8 0x5918927969a07b26b3ab45b
def s18_5_72 : List Triple := Classify.Keys.row 8 0x5918927969a07b25b3ab46b
def s18_5_73 : List Triple := Classify.Keys.row 8 0x5918927969a07b24b3ab56b
def s18_5_74 : List Triple := Classify.Keys.row 8 0x5918927969a04b26b3ab57b
def s18_5_75 : List Triple := Classify.Keys.row 8 0x5918927969a04b26b35b7ab
def s18_5_76 : List Triple := Classify.Keys.row 8 0x5918927969a04b25b3ab67b
def s18_5_77 : List Triple := Classify.Keys.row 8 0x5918927969a04b25b36b7ab
def s18_5_78 : List Triple := Classify.Keys.row 8 0x5918927969a04b23b56b7ab
def s18_5_79 : List Triple := Classify.Keys.row 8 0x5918927969a02b36b45b7ab
def s18_5_80 : List Triple := Classify.Keys.row 8 0x5918927969a02b34b56b7ab
def s18_5_81 : List Triple := Classify.Keys.row 7 0x5918926979a01402b037
def s18_5_82 : List Triple := Classify.Keys.row 7 0x5918926979a01402703b
def s18_5_83 : List Triple := Classify.Keys.row 7 0x5918926979a01402307b
def s18_5_84 : List Triple := Classify.Keys.row 7 0x5918926979a01203b047
def s18_5_85 : List Triple := Classify.Keys.row 7 0x5918926979a01203407b
def s18_5_86 : List Triple := Classify.Keys.row 7 0x5916927989a01402b037
def s18_5_87 : List Triple := Classify.Keys.row 7 0x5916927989a01402307b
def s18_5_88 : List Triple := Classify.Keys.row 7 0x5916927989a01203b047
def s18_5_89 : List Triple := Classify.Keys.row 7 0x5916927989a01203407b
def s18_5_90 : List Triple := Classify.Keys.row 8 0x5912969a78907b2ab36b45b
def s18_5_91 : List Triple := Classify.Keys.row 8 0x5912969a78907b2ab34b56b
def s18_5_92 : List Triple := Classify.Keys.row 8 0x5912969a78907b26b3ab45b
def s18_5_93 : List Triple := Classify.Keys.row 8 0x5912969a78907b25b3ab46b
def s18_5_94 : List Triple := Classify.Keys.row 8 0x5912969a78907b24b3ab56b
def s18_5_95 : List Triple := Classify.Keys.row 8 0x5912969a78904b27b3ab56b
def s18_5_96 : List Triple := Classify.Keys.row 8 0x5912969a78904b26b3ab57b
def s18_5_97 : List Triple := Classify.Keys.row 8 0x5912969a78904b26b35b7ab
def s18_5_98 : List Triple := Classify.Keys.row 8 0x5912969a78904b25b3ab67b
def s18_5_99 : List Triple := Classify.Keys.row 8 0x5912969a78904b25b36b7ab
def s18_5_100 : List Triple := Classify.Keys.row 8 0x5912969a78904b23b56b7ab
def s18_5_101 : List Triple := Classify.Keys.row 8 0x5912969a78902b36b45b7ab
def s18_5_102 : List Triple := Classify.Keys.row 8 0x5912969a78902b34b56b7ab
def s18_5_103 : List Triple := Classify.Keys.row 7 0x5912968979a01402b037
def s18_5_104 : List Triple := Classify.Keys.row 7 0x5912968979a01402703b
def s18_5_105 : List Triple := Classify.Keys.row 7 0x5912968979a01402307b
def s18_5_106 : List Triple := Classify.Keys.row 7 0x5912967989a01402b037
def s18_5_107 : List Triple := Classify.Keys.row 7 0x5912967989a01402703b
def s18_5_108 : List Triple := Classify.Keys.row 7 0x5912967989a01402307b
def s18_5_109 : List Triple := Classify.Keys.row 8 0x2918956979a07b2ab36b45b
def s18_5_110 : List Triple := Classify.Keys.row 8 0x2918956979a07b26b3ab45b
def s18_5_111 : List Triple := Classify.Keys.row 8 0x2918956979a07b25b3ab46b
def s18_5_112 : List Triple := Classify.Keys.row 8 0x2918956979a07b25b34b6ab
def s18_5_113 : List Triple := Classify.Keys.row 8 0x2918956979a07b24b35b6ab
def s18_5_114 : List Triple := Classify.Keys.row 8 0x2918956979a05b27b3ab46b
def s18_5_115 : List Triple := Classify.Keys.row 8 0x2918956979a05b27b34b6ab
def s18_5_116 : List Triple := Classify.Keys.row 8 0x2918956979a05b26b3ab47b
def s18_5_117 : List Triple := Classify.Keys.row 8 0x2918956979a05b24b3ab67b
def s18_5_118 : List Triple := Classify.Keys.row 8 0x2918956979a05b24b37b6ab
def s18_5_119 : List Triple := Classify.Keys.row 8 0x2918956979a04b26b3ab57b
def s18_5_120 : List Triple := Classify.Keys.row 8 0x2918956979a04b25b3ab67b
def s18_5_121 : List Triple := Classify.Keys.row 8 0x2916958979a07b2ab36b45b
def s18_5_122 : List Triple := Classify.Keys.row 8 0x2916958979a07b2ab34b56b
def s18_5_123 : List Triple := Classify.Keys.row 8 0x2916958979a07b26b3ab45b
def s18_5_124 : List Triple := Classify.Keys.row 8 0x2916958979a07b25b3ab46b
def s18_5_125 : List Triple := Classify.Keys.row 8 0x2916958979a07b25b34b6ab
def s18_5_126 : List Triple := Classify.Keys.row 8 0x2916958979a07b24b3ab56b
def s18_5_127 : List Triple := Classify.Keys.row 8 0x2916958979a07b24b35b6ab
def s18_5_128 : List Triple := Classify.Keys.row 8 0x2916958979a05b27b3ab46b
def s18_5_129 : List Triple := Classify.Keys.row 8 0x2916958979a05b27b34b6ab
def s18_5_130 : List Triple := Classify.Keys.row 8 0x2916958979a05b26b3ab47b
def s18_5_131 : List Triple := Classify.Keys.row 8 0x2916958979a05b24b3ab67b
def s18_5_132 : List Triple := Classify.Keys.row 8 0x2916958979a05b24b37b6ab
def s18_5_133 : List Triple := Classify.Keys.row 8 0x2916958979a04b27b3ab56b
def s18_5_134 : List Triple := Classify.Keys.row 8 0x2916958979a04b26b3ab57b
def s18_5_135 : List Triple := Classify.Keys.row 8 0x2916958979a04b25b3ab67b
def s18_5_136 : List Triple := Classify.Keys.row 7 0x2916957989a01503b047
def s18_5_137 : List Triple := Classify.Keys.row 7 0x2916957989a01503407b
def s18_5_138 : List Triple := Classify.Keys.row 7 0x2916957989a01403705b
def s18_5_139 : List Triple := Classify.Keys.row 7 0x2916957989a01403507b
def s18_5_140 : List Triple := Classify.Keys.row 8 0x2915968979a07b2ab36b45b
def s18_5_141 : List Triple := Classify.Keys.row 8 0x2915968979a07b2ab34b56b
def s18_5_142 : List Triple := Classify.Keys.row 8 0x2915968979a07b26b3ab45b
def s18_5_143 : List Triple := Classify.Keys.row 8 0x2915968979a07b25b3ab46b
def s18_5_144 : List Triple := Classify.Keys.row 8 0x2915968979a07b25b34b6ab
def s18_5_145 : List Triple := Classify.Keys.row 8 0x2915968979a07b24b3ab56b
def s18_5_146 : List Triple := Classify.Keys.row 8 0x2915968979a07b24b35b6ab
def s18_5_147 : List Triple := Classify.Keys.row 8 0x2915968979a05b27b3ab46b
def s18_5_148 : List Triple := Classify.Keys.row 8 0x2915968979a05b27b34b6ab
def s18_5_149 : List Triple := Classify.Keys.row 8 0x2915968979a05b26b3ab47b
def s18_5_150 : List Triple := Classify.Keys.row 8 0x2915968979a05b24b3ab67b
def s18_5_151 : List Triple := Classify.Keys.row 8 0x2915968979a05b24b37b6ab
def s18_5_152 : List Triple := Classify.Keys.row 8 0x2915968979a04b27b3ab56b
def s18_5_153 : List Triple := Classify.Keys.row 8 0x2915968979a04b26b3ab57b
def s18_5_154 : List Triple := Classify.Keys.row 8 0x2915968979a04b25b3ab67b
def s18_5_155 : List Triple := Classify.Keys.row 7 0x2915967989a01403b057
def s18_5_156 : List Triple := Classify.Keys.row 7 0x2915967989a01403705b
def s18_5_157 : List Triple := Classify.Keys.row 7 0x2915967989a01403507b
def s18_5_158 : List Triple := Classify.Keys.row 8 0x1927956989a07b2ab36b45b
def s18_5_159 : List Triple := Classify.Keys.row 8 0x1927956989a07b26b3ab45b
def s18_5_160 : List Triple := Classify.Keys.row 8 0x1927956989a07b25b3ab46b
def s18_5_161 : List Triple := Classify.Keys.row 8 0x1927956989a07b25b34b6ab
def s18_5_162 : List Triple := Classify.Keys.row 8 0x1927956989a07b24b35b6ab
def s18_5_163 : List Triple := Classify.Keys.row 8 0x1927956989a05b26b3ab47b
def s18_5_164 : List Triple := Classify.Keys.row 8 0x1927956989a05b26b34b7ab
def s18_5_165 : List Triple := Classify.Keys.row 8 0x1927956989a05b24b3ab67b
def s18_5_166 : List Triple := Classify.Keys.row 8 0x1927956989a05b24b37b6ab
def s18_5_167 : List Triple := Classify.Keys.row 8 0x1927956989a05b24b36b7ab
def s18_5_168 : List Triple := Classify.Keys.row 8 0x1927956989a04b26b3ab57b
def s18_5_169 : List Triple := Classify.Keys.row 8 0x1927956989a04b26b35b7ab
def s18_5_170 : List Triple := Classify.Keys.row 8 0x1927956989a04b25b3ab67b
def s18_5_171 : List Triple := Classify.Keys.row 8 0x1927956989a04b25b36b7ab
def s18_5_172 : List Triple := Classify.Keys.row 8 0x1927956989a02b36b45b7ab
def s18_5_173 : List Triple := Classify.Keys.row 8 0x1926957989a07b2ab36b45b
def s18_5_174 : List Triple := Classify.Keys.row 8 0x1926957989a07b2ab34b56b
def s18_5_175 : List Triple := Classify.Keys.row 8 0x1926957989a07b25b3ab46b
def s18_5_176 : List Triple := Classify.Keys.row 8 0x1926957989a07b25b34b6ab
def s18_5_177 : List Triple := Classify.Keys.row 8 0x1926957989a07b24b3ab56b
def s18_5_178 : List Triple := Classify.Keys.row 8 0x1926957989a07b24b35b6ab
def s18_5_179 : List Triple := Classify.Keys.row 8 0x1926957989a05b27b3ab46b
def s18_5_180 : List Triple := Classify.Keys.row 8 0x1926957989a05b27b34b6ab
def s18_5_181 : List Triple := Classify.Keys.row 8 0x1926957989a05b24b3ab67b
def s18_5_182 : List Triple := Classify.Keys.row 8 0x1926957989a05b24b37b6ab
def s18_5_183 : List Triple := Classify.Keys.row 8 0x1926957989a05b24b36b7ab
def s18_5_184 : List Triple := Classify.Keys.row 8 0x1926957989a04b27b3ab56b
def s18_5_185 : List Triple := Classify.Keys.row 8 0x1926957989a04b25b3ab67b
def s18_5_186 : List Triple := Classify.Keys.row 8 0x1926957989a04b25b36b7ab
def s18_5_187 : List Triple := Classify.Keys.row 8 0x1926957989a04b23b56b7ab
def s18_5_188 : List Triple := Classify.Keys.row 8 0x1926957989a02b36b45b7ab
def s18_5_189 : List Triple := Classify.Keys.row 8 0x1926957989a02b34b56b7ab
def s18_5_190 : List Triple := Classify.Keys.row 8 0x1925967989a07b2ab36b45b
def s18_5_191 : List Triple := Classify.Keys.row 8 0x1925967989a07b2ab34b56b
def s18_5_192 : List Triple := Classify.Keys.row 8 0x1925967989a07b26b3ab45b
def s18_5_193 : List Triple := Classify.Keys.row 8 0x1925967989a07b24b3ab56b
def s18_5_194 : List Triple := Classify.Keys.row 8 0x1925967989a07b24b35b6ab
def s18_5_195 : List Triple := Classify.Keys.row 8 0x1925967989a05b27b3ab46b
def s18_5_196 : List Triple := Classify.Keys.row 8 0x1925967989a05b27b34b6ab
def s18_5_197 : List Triple := Classify.Keys.row 8 0x1925967989a05b26b3ab47b
def s18_5_198 : List Triple := Classify.Keys.row 8 0x1925967989a05b26b34b7ab
def s18_5_199 : List Triple := Classify.Keys.row 8 0x1925967989a05b24b37b6ab
def s18_5_200 : List Triple := Classify.Keys.row 8 0x1925967989a05b24b36b7ab
def s18_5_201 : List Triple := Classify.Keys.row 8 0x1925967989a04b27b3ab56b
def s18_5_202 : List Triple := Classify.Keys.row 8 0x1925967989a04b26b3ab57b
def s18_5_203 : List Triple := Classify.Keys.row 8 0x1925967989a04b26b35b7ab
def s18_5_204 : List Triple := Classify.Keys.row 8 0x1925967989a04b23b56b7ab
def s18_5_205 : List Triple := Classify.Keys.row 8 0x1925967989a02b36b45b7ab
def s18_5_206 : List Triple := Classify.Keys.row 8 0x1925967989a02b34b56b7ab
def s18_5_207 : List Triple := Classify.Keys.row 4 0x7918929a569
def s18_5_208 : List Triple := Classify.Keys.row 4 0x7918925969a
def s18_5_209 : List Triple := Classify.Keys.row 4 0x7916929a589
def s18_5_210 : List Triple := Classify.Keys.row 4 0x7916925989a
def s18_5_211 : List Triple := Classify.Keys.row 4 0x7915929a689
def s18_5_212 : List Triple := Classify.Keys.row 4 0x7915926989a
def s18_5_213 : List Triple := Classify.Keys.row 4 0x7912958969a
def s18_5_214 : List Triple := Classify.Keys.row 4 0x7912956989a
def s18_5_215 : List Triple := Classify.Keys.row 4 0x5918927969a
def s18_5_216 : List Triple := Classify.Keys.row 4 0x5918926979a
def s18_5_217 : List Triple := Classify.Keys.row 4 0x5916927989a
def s18_5_218 : List Triple := Classify.Keys.row 4 0x5912969a789
def s18_5_219 : List Triple := Classify.Keys.row 4 0x5912968979a
def s18_5_220 : List Triple := Classify.Keys.row 4 0x5912967989a
def s18_5_221 : List Triple := Classify.Keys.row 4 0x2918956979a
def s18_5_222 : List Triple := Classify.Keys.row 4 0x2916958979a
def s18_5_223 : List Triple := Classify.Keys.row 4 0x2916957989a
def s18_5_224 : List Triple := Classify.Keys.row 4 0x2915968979a
def s18_5_225 : List Triple := Classify.Keys.row 4 0x2915967989a
def s18_5_226 : List Triple := Classify.Keys.row 4 0x1927956989a
def s18_5_227 : List Triple := Classify.Keys.row 4 0x1926957989a
def s18_5_228 : List Triple := Classify.Keys.row 4 0x1925967989a
def s18_5_229 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_5_0 : List (List Triple) := [s18_5_0,s18_5_1,s18_5_2,s18_5_3,s18_5_4,s18_5_5,s18_5_6,s18_5_7,s18_5_8,s18_5_9,s18_5_10,s18_5_11]
private def maps18_5_0 : List Nat := [895300936476874051256944362160131,946151871716341401575525464670219,895300936476874051256944362160134,895300936476874051256944362160138,895300936193532062284764642705419,895300936476874051256944362160136,895300936193532062284764642705414,895300936193532062284764642705418,895300936193532062284764642705416,895300936476874051256944362160130,946151871716341401575525464670218,895300936476874051256944362160132,946151871716341401575525464670217,946151871716341401575525464670216,946151871716341401575525464670215,895300936476874051256944362160128,895300936193532062284764642705410,946151871999683390547705184124938,895300936193532062284764642705412,895300936193532062284764642705417,946151871999683390547705184124936,895300936193532062284764642705415,895300936193532062284764642705408,946151871716341401575525464670214,946151871716341401575525464670213,946151871716341401575525464670212,946151871999683390547705184124934,895300936193532062284764642705413,946151871999683390547705184124932,946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124930,895300936193532062284764642705409,946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_5_1 : List (List Triple) := [s18_5_12,s18_5_13,s18_5_14,s18_5_15,s18_5_16,s18_5_17]
private def maps18_5_1 : List Nat := [946151871716341401575525464670213,946151871716341401575525464670212,946151871999683390547705184124932,946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124931,946151871999683390547705184124930,946151871716341401575525464670209,946151871999683390547705184124929,946151871716341401575525464670208]
def kids18_5_2 : List (List Triple) := [s18_5_18,s18_5_19,s18_5_20,s18_5_21,s18_5_22,s18_5_23,s18_5_24,s18_5_25,s18_5_26,s18_5_27,s18_5_28,s18_5_29,s18_5_30,s18_5_31,s18_5_32]
private def maps18_5_2 : List Nat := [895300936193532062284764642705422,895300936476874051256944362160131,946151871716341401575525464670221,895300936476874051256944362160134,895300936476874051256944362160139,895300936193532062284764642705421,895300936476874051256944362160137,895300936193532062284764642705414,895300936476874051256944362160140,895300936193532062284764642705419,895300936193532062284764642705417,895300936193532062284764642705420,946151871716341401575525464670220,895300936476874051256944362160130,946151871716341401575525464670219,895300936476874051256944362160132,946151871716341401575525464670218,946151871716341401575525464670217,946151871716341401575525464670216,895300936476874051256944362160128,946151871716341401575525464670215,946151871999683390547705184124940,895300936193532062284764642705410,946151871999683390547705184124939,895300936193532062284764642705412,895300936193532062284764642705418,946151871999683390547705184124937,895300936193532062284764642705416,895300936193532062284764642705408,895300936193532062284764642705415,946151871716341401575525464670214,946151871716341401575525464670213,946151871716341401575525464670212,946151871999683390547705184124934,895300936193532062284764642705413,946151871999683390547705184124932,946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124930,895300936193532062284764642705409,946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_5_3 : List (List Triple) := [s18_5_33,s18_5_34,s18_5_35,s18_5_36,s18_5_37,s18_5_38]
private def maps18_5_3 : List Nat := [946151871716341401575525464670213,946151871716341401575525464670212,946151871999683390547705184124932,946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124931,946151871999683390547705184124930,946151871716341401575525464670209,946151871999683390547705184124929,946151871716341401575525464670208]
def kids18_5_4 : List (List Triple) := [s18_5_39,s18_5_40,s18_5_41,s18_5_42,s18_5_43,s18_5_44,s18_5_45,s18_5_46,s18_5_47,s18_5_48,s18_5_49,s18_5_50,s18_5_51,s18_5_52,s18_5_53]
private def maps18_5_4 : List Nat := [895300936193532062284764642705422,895300936476874051256944362160131,946151871716341401575525464670221,895300936476874051256944362160134,895300936476874051256944362160139,895300936193532062284764642705421,895300936476874051256944362160137,895300936193532062284764642705414,895300936476874051256944362160140,895300936193532062284764642705419,895300936193532062284764642705417,895300936193532062284764642705420,946151871716341401575525464670220,895300936476874051256944362160130,946151871716341401575525464670219,895300936476874051256944362160132,946151871716341401575525464670218,946151871716341401575525464670217,946151871716341401575525464670216,895300936476874051256944362160128,946151871716341401575525464670215,946151871999683390547705184124940,895300936193532062284764642705410,946151871999683390547705184124939,895300936193532062284764642705412,895300936193532062284764642705418,946151871999683390547705184124937,895300936193532062284764642705416,895300936193532062284764642705408,895300936193532062284764642705415,946151871716341401575525464670214,946151871716341401575525464670213,946151871716341401575525464670212,946151871999683390547705184124934,895300936193532062284764642705413,946151871999683390547705184124932,946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124930,895300936193532062284764642705409,946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_5_5 : List (List Triple) := [s18_5_54,s18_5_55,s18_5_56,s18_5_57,s18_5_58]
private def maps18_5_5 : List Nat := [946151871716341401575525464670212,946151871716341401575525464670211,946151871999683390547705184124931,946151871716341401575525464670210,946151871716341401575525464670209,946151871716341401575525464670208,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_5_6 : List (List Triple) := [s18_5_59,s18_5_60,s18_5_61,s18_5_62,s18_5_63]
private def maps18_5_6 : List Nat := [946151871716341401575525464670212,946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151871716341401575525464670209,946151871999683390547705184124929,946151871716341401575525464670208]
def kids18_5_7 : List (List Triple) := [s18_5_64,s18_5_65,s18_5_66,s18_5_67,s18_5_68]
private def maps18_5_7 : List Nat := [946151871716341401575525464670212,946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151871716341401575525464670209,946151871999683390547705184124929,946151871716341401575525464670208]
def kids18_5_8 : List (List Triple) := [s18_5_69,s18_5_70,s18_5_71,s18_5_72,s18_5_73,s18_5_74,s18_5_75,s18_5_76,s18_5_77,s18_5_78,s18_5_79,s18_5_80]
private def maps18_5_8 : List Nat := [895300936193532062284764642705419,946151871716341401575525464670218,895300936476874051256944362160136,895300936193532062284764642705418,895300936476874051256944362160134,895300936476874051256944362160137,895300936193532062284764642705416,895300936193532062284764642705414,895300936193532062284764642705417,946151871716341401575525464670217,946151871716341401575525464670216,946151871716341401575525464670215,946151871716341401575525464670214,946151871716341401575525464670213,895300936476874051256944362160131,895300936476874051256944362160130,895300936476874051256944362160132,946151871999683390547705184124937,946151871999683390547705184124936,895300936193532062284764642705415,946151871999683390547705184124934,895300936193532062284764642705413,895300936193532062284764642705411,895300936193532062284764642705410,895300936193532062284764642705412,946151871716341401575525464670212,946151871999683390547705184124932,946151871716341401575525464670211,946151871999683390547705184124931,946151871716341401575525464670210,946151871999683390547705184124930,895300936193532062284764642705409,946151871716341401575525464670208,895300936193532062284764642705408]
def kids18_5_9 : List (List Triple) := [s18_5_81,s18_5_82,s18_5_83,s18_5_84,s18_5_85]
private def maps18_5_9 : List Nat := [946151871716341401575525464670212,946151871716341401575525464670211,946151871999683390547705184124931,946151871716341401575525464670210,946151871716341401575525464670209,946151871716341401575525464670208,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_5_10 : List (List Triple) := [s18_5_86,s18_5_87,s18_5_88,s18_5_89]
private def maps18_5_10 : List Nat := [946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124930,946151871716341401575525464670209,946151871716341401575525464670208,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_5_11 : List (List Triple) := [s18_5_90,s18_5_91,s18_5_92,s18_5_93,s18_5_94,s18_5_95,s18_5_96,s18_5_97,s18_5_98,s18_5_99,s18_5_100,s18_5_101,s18_5_102]
private def maps18_5_11 : List Nat := [895300936193532062284764642705420,946151871716341401575525464670219,895300936476874051256944362160137,895300936193532062284764642705419,895300936476874051256944362160135,895300936476874051256944362160138,895300936193532062284764642705417,895300936193532062284764642705415,895300936193532062284764642705418,946151871716341401575525464670218,946151871716341401575525464670217,946151871716341401575525464670216,946151871716341401575525464670215,946151871716341401575525464670214,946151871716341401575525464670213,895300936476874051256944362160131,895300936476874051256944362160130,895300936476874051256944362160132,946151871999683390547705184124938,946151871999683390547705184124937,895300936193532062284764642705416,946151871999683390547705184124935,895300936193532062284764642705414,895300936193532062284764642705413,895300936193532062284764642705411,895300936193532062284764642705410,895300936193532062284764642705412,946151871716341401575525464670212,946151871999683390547705184124932,946151871716341401575525464670211,946151871999683390547705184124931,946151871716341401575525464670210,946151871999683390547705184124930,895300936193532062284764642705409,946151871716341401575525464670208,895300936193532062284764642705408]
def kids18_5_12 : List (List Triple) := [s18_5_103,s18_5_104,s18_5_105]
private def maps18_5_12 : List Nat := [946151871716341401575525464670210,946151871716341401575525464670209,946151871716341401575525464670208,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_5_13 : List (List Triple) := [s18_5_106,s18_5_107,s18_5_108]
private def maps18_5_13 : List Nat := [946151871716341401575525464670210,946151871716341401575525464670209,946151871716341401575525464670208,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_5_14 : List (List Triple) := [s18_5_109,s18_5_110,s18_5_111,s18_5_112,s18_5_113,s18_5_114,s18_5_115,s18_5_116,s18_5_117,s18_5_118,s18_5_119,s18_5_120]
private def maps18_5_14 : List Nat := [895300936476874051256944362160135,895300936476874051256944362160136,946151871716341401575525464670219,946151871716341401575525464670218,895300936476874051256944362160133,895300936476874051256944362160130,895300936476874051256944362160129,895300936193532062284764642705415,895300936193532062284764642705416,895300936193532062284764642705419,895300936193532062284764642705418,895300936193532062284764642705413,895300936193532062284764642705410,895300936193532062284764642705409,946151871716341401575525464670217,946151871716341401575525464670216,895300936193532062284764642705417,946151871999683390547705184124936,946151871716341401575525464670215,946151871999683390547705184124935,895300936193532062284764642705414,946151871716341401575525464670213,946151871999683390547705184124933,895300936476874051256944362160131,895300936476874051256944362160132,895300936193532062284764642705412,946151871716341401575525464670212,946151871999683390547705184124932,946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124930,946151871716341401575525464670209,946151871999683390547705184124929,946151871716341401575525464670208,895300936193532062284764642705408]
def kids18_5_15 : List (List Triple) := [s18_5_121,s18_5_122,s18_5_123,s18_5_124,s18_5_125,s18_5_126,s18_5_127,s18_5_128,s18_5_129,s18_5_130,s18_5_131,s18_5_132,s18_5_133,s18_5_134,s18_5_135]
private def maps18_5_15 : List Nat := [895300936476874051256944362160137,895300936476874051256944362160138,946151871716341401575525464670222,946151871716341401575525464670221,895300936476874051256944362160135,946151871716341401575525464670220,895300936476874051256944362160131,895300936476874051256944362160130,895300936476874051256944362160133,895300936193532062284764642705417,895300936193532062284764642705418,895300936193532062284764642705422,895300936193532062284764642705421,895300936193532062284764642705415,895300936193532062284764642705420,895300936193532062284764642705411,895300936193532062284764642705410,895300936193532062284764642705413,946151871716341401575525464670219,946151871716341401575525464670218,895300936193532062284764642705419,946151871999683390547705184124938,946151871716341401575525464670217,946151871999683390547705184124937,895300936193532062284764642705416,946151871716341401575525464670215,946151871999683390547705184124935,895300936476874051256944362160132,895300936476874051256944362160134,895300936193532062284764642705414,946151871716341401575525464670214,946151871716341401575525464670213,946151871999683390547705184124934,946151871999683390547705184124933,946151871716341401575525464670212,946151871716341401575525464670211,946151871999683390547705184124931,946151871716341401575525464670210,946151871999683390547705184124930,895300936193532062284764642705409,946151871716341401575525464670208,895300936193532062284764642705408]
def kids18_5_16 : List (List Triple) := [s18_5_136,s18_5_137,s18_5_138,s18_5_139]
private def maps18_5_16 : List Nat := [946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124931,946151871999683390547705184124930,946151871716341401575525464670209,946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_5_17 : List (List Triple) := [s18_5_140,s18_5_141,s18_5_142,s18_5_143,s18_5_144,s18_5_145,s18_5_146,s18_5_147,s18_5_148,s18_5_149,s18_5_150,s18_5_151,s18_5_152,s18_5_153,s18_5_154]
private def maps18_5_17 : List Nat := [895300936476874051256944362160137,895300936476874051256944362160138,946151871716341401575525464670222,946151871716341401575525464670221,895300936476874051256944362160135,946151871716341401575525464670220,895300936476874051256944362160131,895300936476874051256944362160130,895300936476874051256944362160133,895300936193532062284764642705417,895300936193532062284764642705418,895300936193532062284764642705422,895300936193532062284764642705421,895300936193532062284764642705415,895300936193532062284764642705420,895300936193532062284764642705411,895300936193532062284764642705410,895300936193532062284764642705413,946151871716341401575525464670219,946151871716341401575525464670218,895300936193532062284764642705419,946151871999683390547705184124938,946151871716341401575525464670217,946151871999683390547705184124937,895300936193532062284764642705416,946151871716341401575525464670215,946151871999683390547705184124935,895300936476874051256944362160132,895300936476874051256944362160134,895300936193532062284764642705414,946151871716341401575525464670214,946151871716341401575525464670213,946151871999683390547705184124934,946151871999683390547705184124933,946151871716341401575525464670212,946151871716341401575525464670211,946151871999683390547705184124931,946151871716341401575525464670210,946151871999683390547705184124930,895300936193532062284764642705409,946151871716341401575525464670208,895300936193532062284764642705408]
def kids18_5_18 : List (List Triple) := [s18_5_155,s18_5_156,s18_5_157]
private def maps18_5_18 : List Nat := [946151871716341401575525464670210,946151871716341401575525464670209,946151871716341401575525464670208,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_5_19 : List (List Triple) := [s18_5_158,s18_5_159,s18_5_160,s18_5_161,s18_5_162,s18_5_163,s18_5_164,s18_5_165,s18_5_166,s18_5_167,s18_5_168,s18_5_169,s18_5_170,s18_5_171,s18_5_172]
private def maps18_5_19 : List Nat := [895300936476874051256944362160134,946151871716341401575525464670222,895300936476874051256944362160137,895300936476874051256944362160141,895300936193532062284764642705422,895300936476874051256944362160139,895300936193532062284764642705417,895300936193532062284764642705421,895300936193532062284764642705419,895300936476874051256944362160133,946151871716341401575525464670221,895300936476874051256944362160135,946151871716341401575525464670220,946151871716341401575525464670219,946151871716341401575525464670218,895300936476874051256944362160130,895300936476874051256944362160129,895300936193532062284764642705413,946151871999683390547705184124941,895300936193532062284764642705415,895300936193532062284764642705420,946151871999683390547705184124939,895300936193532062284764642705418,895300936193532062284764642705410,895300936193532062284764642705409,946151871716341401575525464670217,946151871716341401575525464670216,946151871716341401575525464670215,946151871999683390547705184124937,895300936193532062284764642705416,946151871999683390547705184124935,946151871716341401575525464670214,946151871716341401575525464670213,946151871999683390547705184124933,895300936476874051256944362160131,895300936476874051256944362160132,895300936193532062284764642705412,946151871716341401575525464670212,946151871999683390547705184124932,946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124930,946151871716341401575525464670209,946151871999683390547705184124929,946151871716341401575525464670208,895300936193532062284764642705408]
def kids18_5_20 : List (List Triple) := [s18_5_173,s18_5_174,s18_5_175,s18_5_176,s18_5_177,s18_5_178,s18_5_179,s18_5_180,s18_5_181,s18_5_182,s18_5_183,s18_5_184,s18_5_185,s18_5_186,s18_5_187,s18_5_188,s18_5_189]
private def maps18_5_20 : List Nat := [895300936193532062284764642705424,946151871716341401575525464670223,895300936476874051256944362160138,895300936476874051256944362160141,895300936193532062284764642705423,895300936193532062284764642705418,895300936476874051256944362160142,895300936193532062284764642705421,895300936193532062284764642705422,946151871716341401575525464670222,946151871716341401575525464670221,895300936476874051256944362160136,946151871716341401575525464670220,895300936476874051256944362160134,946151871716341401575525464670219,895300936476874051256944362160130,895300936476874051256944362160132,946151871999683390547705184124942,946151871999683390547705184124941,895300936193532062284764642705416,895300936193532062284764642705420,895300936193532062284764642705414,895300936193532062284764642705419,895300936193532062284764642705410,895300936193532062284764642705412,946151871716341401575525464670218,946151871716341401575525464670217,946151871716341401575525464670216,946151871999683390547705184124938,895300936193532062284764642705417,946151871999683390547705184124936,895300936193532062284764642705415,946151871716341401575525464670214,946151871999683390547705184124934,895300936476874051256944362160131,895300936476874051256944362160133,895300936193532062284764642705413,946151871716341401575525464670213,946151871716341401575525464670212,946151871999683390547705184124933,946151871999683390547705184124932,946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124930,895300936193532062284764642705409,946151871716341401575525464670208,895300936193532062284764642705408]
def kids18_5_21 : List (List Triple) := [s18_5_190,s18_5_191,s18_5_192,s18_5_193,s18_5_194,s18_5_195,s18_5_196,s18_5_197,s18_5_198,s18_5_199,s18_5_200,s18_5_201,s18_5_202,s18_5_203,s18_5_204,s18_5_205,s18_5_206]
private def maps18_5_21 : List Nat := [895300936193532062284764642705424,895300936476874051256944362160136,946151871716341401575525464670223,895300936476874051256944362160138,895300936193532062284764642705423,895300936476874051256944362160141,895300936193532062284764642705418,895300936476874051256944362160142,895300936193532062284764642705421,895300936193532062284764642705422,946151871716341401575525464670222,895300936476874051256944362160135,946151871716341401575525464670221,946151871716341401575525464670220,895300936476874051256944362160133,946151871716341401575525464670219,895300936476874051256944362160130,895300936476874051256944362160131,946151871999683390547705184124942,895300936193532062284764642705415,946151871999683390547705184124941,895300936193532062284764642705420,895300936193532062284764642705413,895300936193532062284764642705419,895300936193532062284764642705410,895300936193532062284764642705411,946151871716341401575525464670218,946151871716341401575525464670217,946151871999683390547705184124938,895300936193532062284764642705417,946151871716341401575525464670216,946151871716341401575525464670215,946151871999683390547705184124935,895300936193532062284764642705414,946151871716341401575525464670213,946151871999683390547705184124933,895300936476874051256944362160132,895300936193532062284764642705412,946151871716341401575525464670212,946151871716341401575525464670211,946151871999683390547705184124932,946151871999683390547705184124931,946151871716341401575525464670210,946151871999683390547705184124930,895300936193532062284764642705409,946151871716341401575525464670208,895300936193532062284764642705408]
def kids18_5_22 : List (List Triple) := [s18_5_207,s18_5_208,s18_5_209,s18_5_210,s18_5_211,s18_5_212,s18_5_213,s18_5_214,s18_5_215,s18_5_216,s18_5_217,s18_5_218,s18_5_219,s18_5_220,s18_5_221,s18_5_222,s18_5_223,s18_5_224,s18_5_225,s18_5_226,s18_5_227,s18_5_228]
private def maps18_5_22 : List Nat := [895300936193532062284764642705429,895300936476874051256944362160146,895300936476874051256944362160141,895300936193532062284764642705428,895300936476874051256944362160144,895300936193532062284764642705427,895300936476874051256944362160138,895300936476874051256944362160135,895300936476874051256944362160133,895300936476874051256944362160131,946151871716341401575525464670226,895300936193532062284764642705425,895300936476874051256944362160140,946151871716341401575525464670224,895300936193532062284764642705423,895300936193532062284764642705422,895300936476874051256944362160137,946151871716341401575525464670221,946151871716341401575525464670220,895300936193532062284764642705419,946151871716341401575525464670218,895300936476874051256944362160134,946151871716341401575525464670217,895300936193532062284764642705416,895300936476874051256944362160129,946151871716341401575525464670215,946151871716341401575525464670214,946151871716341401575525464670213,895300936193532062284764642705412,946151871716341401575525464670211,895300936193532062284764642705410,946151871716341401575525464670209,895300936193532062284764642705408]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_0LL : allSteps graph18_5.1 kids18_5_0 (List.take 8 (List.take 17 (starPaths graph18_5.1 s18_5_207 0xa9876543210b 8))) (List.take 8 (List.take 17 maps18_5_0)) = true := by decide +kernel
  private theorem pass18_5_0LR : allSteps graph18_5.1 kids18_5_0 (List.drop 8 (List.take 17 (starPaths graph18_5.1 s18_5_207 0xa9876543210b 8))) (List.drop 8 (List.take 17 maps18_5_0)) = true := by decide +kernel
  private theorem pass18_5_0L : allSteps graph18_5.1 kids18_5_0 (List.take 17 (starPaths graph18_5.1 s18_5_207 0xa9876543210b 8)) (List.take 17 maps18_5_0) = true := divide 8 pass18_5_0LL pass18_5_0LR
  private theorem pass18_5_0RL : allSteps graph18_5.1 kids18_5_0 (List.take 9 (List.drop 17 (starPaths graph18_5.1 s18_5_207 0xa9876543210b 8))) (List.take 9 (List.drop 17 maps18_5_0)) = true := by decide +kernel
  private theorem pass18_5_0RR : allSteps graph18_5.1 kids18_5_0 (List.drop 9 (List.drop 17 (starPaths graph18_5.1 s18_5_207 0xa9876543210b 8))) (List.drop 9 (List.drop 17 maps18_5_0)) = true := by decide +kernel
  private theorem pass18_5_0R : allSteps graph18_5.1 kids18_5_0 (List.drop 17 (starPaths graph18_5.1 s18_5_207 0xa9876543210b 8)) (List.drop 17 maps18_5_0) = true := divide 9 pass18_5_0RL pass18_5_0RR
  private theorem pass18_5_0 : allSteps graph18_5.1 kids18_5_0 (starPaths graph18_5.1 s18_5_207 0xa9876543210b 8) maps18_5_0 = true := divide 17 pass18_5_0L pass18_5_0R
  theorem branch18_5_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_0, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_207 m keys :=
    reduce 0xa9876543210b 8 maps18_5_0 pass18_5_0 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_1 : allSteps graph18_5.1 kids18_5_1 (starPaths graph18_5.1 s18_5_208 0xba9876543210 8) maps18_5_1 = true := by decide +kernel
  theorem branch18_5_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_1, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_208 m keys :=
    reduce 0xba9876543210 8 maps18_5_1 pass18_5_1 h
  private theorem pass18_5_2LL : allSteps graph18_5.1 kids18_5_2 (List.take 10 (List.take 21 (starPaths graph18_5.1 s18_5_209 0xa9876543210b 8))) (List.take 10 (List.take 21 maps18_5_2)) = true := by decide +kernel
  private theorem pass18_5_2LR : allSteps graph18_5.1 kids18_5_2 (List.drop 10 (List.take 21 (starPaths graph18_5.1 s18_5_209 0xa9876543210b 8))) (List.drop 10 (List.take 21 maps18_5_2)) = true := by decide +kernel
  private theorem pass18_5_2L : allSteps graph18_5.1 kids18_5_2 (List.take 21 (starPaths graph18_5.1 s18_5_209 0xa9876543210b 8)) (List.take 21 maps18_5_2) = true := divide 10 pass18_5_2LL pass18_5_2LR
  private theorem pass18_5_2RL : allSteps graph18_5.1 kids18_5_2 (List.take 10 (List.drop 21 (starPaths graph18_5.1 s18_5_209 0xa9876543210b 8))) (List.take 10 (List.drop 21 maps18_5_2)) = true := by decide +kernel
  private theorem pass18_5_2RR : allSteps graph18_5.1 kids18_5_2 (List.drop 10 (List.drop 21 (starPaths graph18_5.1 s18_5_209 0xa9876543210b 8))) (List.drop 10 (List.drop 21 maps18_5_2)) = true := by decide +kernel
  private theorem pass18_5_2R : allSteps graph18_5.1 kids18_5_2 (List.drop 21 (starPaths graph18_5.1 s18_5_209 0xa9876543210b 8)) (List.drop 21 maps18_5_2) = true := divide 10 pass18_5_2RL pass18_5_2RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_2 : allSteps graph18_5.1 kids18_5_2 (starPaths graph18_5.1 s18_5_209 0xa9876543210b 8) maps18_5_2 = true := divide 21 pass18_5_2L pass18_5_2R
  theorem branch18_5_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_2, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_209 m keys :=
    reduce 0xa9876543210b 8 maps18_5_2 pass18_5_2 h
  private theorem pass18_5_3 : allSteps graph18_5.1 kids18_5_3 (starPaths graph18_5.1 s18_5_210 0xba9876543210 8) maps18_5_3 = true := by decide +kernel
  theorem branch18_5_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_3, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_210 m keys :=
    reduce 0xba9876543210 8 maps18_5_3 pass18_5_3 h
  private theorem pass18_5_4LL : allSteps graph18_5.1 kids18_5_4 (List.take 10 (List.take 21 (starPaths graph18_5.1 s18_5_211 0xa9876543210b 8))) (List.take 10 (List.take 21 maps18_5_4)) = true := by decide +kernel
  private theorem pass18_5_4LR : allSteps graph18_5.1 kids18_5_4 (List.drop 10 (List.take 21 (starPaths graph18_5.1 s18_5_211 0xa9876543210b 8))) (List.drop 10 (List.take 21 maps18_5_4)) = true := by decide +kernel
  private theorem pass18_5_4L : allSteps graph18_5.1 kids18_5_4 (List.take 21 (starPaths graph18_5.1 s18_5_211 0xa9876543210b 8)) (List.take 21 maps18_5_4) = true := divide 10 pass18_5_4LL pass18_5_4LR
  private theorem pass18_5_4RL : allSteps graph18_5.1 kids18_5_4 (List.take 10 (List.drop 21 (starPaths graph18_5.1 s18_5_211 0xa9876543210b 8))) (List.take 10 (List.drop 21 maps18_5_4)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_4RR : allSteps graph18_5.1 kids18_5_4 (List.drop 10 (List.drop 21 (starPaths graph18_5.1 s18_5_211 0xa9876543210b 8))) (List.drop 10 (List.drop 21 maps18_5_4)) = true := by decide +kernel
  private theorem pass18_5_4R : allSteps graph18_5.1 kids18_5_4 (List.drop 21 (starPaths graph18_5.1 s18_5_211 0xa9876543210b 8)) (List.drop 21 maps18_5_4) = true := divide 10 pass18_5_4RL pass18_5_4RR
  private theorem pass18_5_4 : allSteps graph18_5.1 kids18_5_4 (starPaths graph18_5.1 s18_5_211 0xa9876543210b 8) maps18_5_4 = true := divide 21 pass18_5_4L pass18_5_4R
  theorem branch18_5_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_4, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_211 m keys :=
    reduce 0xa9876543210b 8 maps18_5_4 pass18_5_4 h
  private theorem pass18_5_5 : allSteps graph18_5.1 kids18_5_5 (starPaths graph18_5.1 s18_5_212 0xba9876543210 8) maps18_5_5 = true := by decide +kernel
  theorem branch18_5_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_5, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_212 m keys :=
    reduce 0xba9876543210 8 maps18_5_5 pass18_5_5 h
  private theorem pass18_5_6 : allSteps graph18_5.1 kids18_5_6 (starPaths graph18_5.1 s18_5_213 0xba9876543210 8) maps18_5_6 = true := by decide +kernel
  theorem branch18_5_6 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_6, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_213 m keys :=
    reduce 0xba9876543210 8 maps18_5_6 pass18_5_6 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_7 : allSteps graph18_5.1 kids18_5_7 (starPaths graph18_5.1 s18_5_214 0xba9876543210 8) maps18_5_7 = true := by decide +kernel
  theorem branch18_5_7 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_7, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_214 m keys :=
    reduce 0xba9876543210 8 maps18_5_7 pass18_5_7 h
  private theorem pass18_5_8LL : allSteps graph18_5.1 kids18_5_8 (List.take 8 (List.take 17 (starPaths graph18_5.1 s18_5_215 0xa9876543210b 8))) (List.take 8 (List.take 17 maps18_5_8)) = true := by decide +kernel
  private theorem pass18_5_8LR : allSteps graph18_5.1 kids18_5_8 (List.drop 8 (List.take 17 (starPaths graph18_5.1 s18_5_215 0xa9876543210b 8))) (List.drop 8 (List.take 17 maps18_5_8)) = true := by decide +kernel
  private theorem pass18_5_8L : allSteps graph18_5.1 kids18_5_8 (List.take 17 (starPaths graph18_5.1 s18_5_215 0xa9876543210b 8)) (List.take 17 maps18_5_8) = true := divide 8 pass18_5_8LL pass18_5_8LR
  private theorem pass18_5_8RL : allSteps graph18_5.1 kids18_5_8 (List.take 8 (List.drop 17 (starPaths graph18_5.1 s18_5_215 0xa9876543210b 8))) (List.take 8 (List.drop 17 maps18_5_8)) = true := by decide +kernel
  private theorem pass18_5_8RR : allSteps graph18_5.1 kids18_5_8 (List.drop 8 (List.drop 17 (starPaths graph18_5.1 s18_5_215 0xa9876543210b 8))) (List.drop 8 (List.drop 17 maps18_5_8)) = true := by decide +kernel
  private theorem pass18_5_8R : allSteps graph18_5.1 kids18_5_8 (List.drop 17 (starPaths graph18_5.1 s18_5_215 0xa9876543210b 8)) (List.drop 17 maps18_5_8) = true := divide 8 pass18_5_8RL pass18_5_8RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_8 : allSteps graph18_5.1 kids18_5_8 (starPaths graph18_5.1 s18_5_215 0xa9876543210b 8) maps18_5_8 = true := divide 17 pass18_5_8L pass18_5_8R
  theorem branch18_5_8 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_8, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_215 m keys :=
    reduce 0xa9876543210b 8 maps18_5_8 pass18_5_8 h
  private theorem pass18_5_9 : allSteps graph18_5.1 kids18_5_9 (starPaths graph18_5.1 s18_5_216 0xba9876543210 8) maps18_5_9 = true := by decide +kernel
  theorem branch18_5_9 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_9, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_216 m keys :=
    reduce 0xba9876543210 8 maps18_5_9 pass18_5_9 h
  private theorem pass18_5_10 : allSteps graph18_5.1 kids18_5_10 (starPaths graph18_5.1 s18_5_217 0xba9876543210 8) maps18_5_10 = true := by decide +kernel
  theorem branch18_5_10 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_10, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_217 m keys :=
    reduce 0xba9876543210 8 maps18_5_10 pass18_5_10 h
  private theorem pass18_5_11LL : allSteps graph18_5.1 kids18_5_11 (List.take 9 (List.take 18 (starPaths graph18_5.1 s18_5_218 0xa9876543210b 8))) (List.take 9 (List.take 18 maps18_5_11)) = true := by decide +kernel
  private theorem pass18_5_11LR : allSteps graph18_5.1 kids18_5_11 (List.drop 9 (List.take 18 (starPaths graph18_5.1 s18_5_218 0xa9876543210b 8))) (List.drop 9 (List.take 18 maps18_5_11)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_11L : allSteps graph18_5.1 kids18_5_11 (List.take 18 (starPaths graph18_5.1 s18_5_218 0xa9876543210b 8)) (List.take 18 maps18_5_11) = true := divide 9 pass18_5_11LL pass18_5_11LR
  private theorem pass18_5_11RL : allSteps graph18_5.1 kids18_5_11 (List.take 9 (List.drop 18 (starPaths graph18_5.1 s18_5_218 0xa9876543210b 8))) (List.take 9 (List.drop 18 maps18_5_11)) = true := by decide +kernel
  private theorem pass18_5_11RR : allSteps graph18_5.1 kids18_5_11 (List.drop 9 (List.drop 18 (starPaths graph18_5.1 s18_5_218 0xa9876543210b 8))) (List.drop 9 (List.drop 18 maps18_5_11)) = true := by decide +kernel
  private theorem pass18_5_11R : allSteps graph18_5.1 kids18_5_11 (List.drop 18 (starPaths graph18_5.1 s18_5_218 0xa9876543210b 8)) (List.drop 18 maps18_5_11) = true := divide 9 pass18_5_11RL pass18_5_11RR
  private theorem pass18_5_11 : allSteps graph18_5.1 kids18_5_11 (starPaths graph18_5.1 s18_5_218 0xa9876543210b 8) maps18_5_11 = true := divide 18 pass18_5_11L pass18_5_11R
  theorem branch18_5_11 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_11, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_218 m keys :=
    reduce 0xa9876543210b 8 maps18_5_11 pass18_5_11 h
  private theorem pass18_5_12 : allSteps graph18_5.1 kids18_5_12 (starPaths graph18_5.1 s18_5_219 0xba9876543210 8) maps18_5_12 = true := by decide +kernel
  theorem branch18_5_12 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_12, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_219 m keys :=
    reduce 0xba9876543210 8 maps18_5_12 pass18_5_12 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_13 : allSteps graph18_5.1 kids18_5_13 (starPaths graph18_5.1 s18_5_220 0xba9876543210 8) maps18_5_13 = true := by decide +kernel
  theorem branch18_5_13 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_13, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_220 m keys :=
    reduce 0xba9876543210 8 maps18_5_13 pass18_5_13 h
  private theorem pass18_5_14LL : allSteps graph18_5.1 kids18_5_14 (List.take 8 (List.take 17 (starPaths graph18_5.1 s18_5_221 0xa9876543210b 8))) (List.take 8 (List.take 17 maps18_5_14)) = true := by decide +kernel
  private theorem pass18_5_14LR : allSteps graph18_5.1 kids18_5_14 (List.drop 8 (List.take 17 (starPaths graph18_5.1 s18_5_221 0xa9876543210b 8))) (List.drop 8 (List.take 17 maps18_5_14)) = true := by decide +kernel
  private theorem pass18_5_14L : allSteps graph18_5.1 kids18_5_14 (List.take 17 (starPaths graph18_5.1 s18_5_221 0xa9876543210b 8)) (List.take 17 maps18_5_14) = true := divide 8 pass18_5_14LL pass18_5_14LR
  private theorem pass18_5_14RL : allSteps graph18_5.1 kids18_5_14 (List.take 9 (List.drop 17 (starPaths graph18_5.1 s18_5_221 0xa9876543210b 8))) (List.take 9 (List.drop 17 maps18_5_14)) = true := by decide +kernel
  private theorem pass18_5_14RR : allSteps graph18_5.1 kids18_5_14 (List.drop 9 (List.drop 17 (starPaths graph18_5.1 s18_5_221 0xa9876543210b 8))) (List.drop 9 (List.drop 17 maps18_5_14)) = true := by decide +kernel
  private theorem pass18_5_14R : allSteps graph18_5.1 kids18_5_14 (List.drop 17 (starPaths graph18_5.1 s18_5_221 0xa9876543210b 8)) (List.drop 17 maps18_5_14) = true := divide 9 pass18_5_14RL pass18_5_14RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_14 : allSteps graph18_5.1 kids18_5_14 (starPaths graph18_5.1 s18_5_221 0xa9876543210b 8) maps18_5_14 = true := divide 17 pass18_5_14L pass18_5_14R
  theorem branch18_5_14 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_14, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_221 m keys :=
    reduce 0xa9876543210b 8 maps18_5_14 pass18_5_14 h
  private theorem pass18_5_15LL : allSteps graph18_5.1 kids18_5_15 (List.take 10 (List.take 21 (starPaths graph18_5.1 s18_5_222 0xa9876543210b 8))) (List.take 10 (List.take 21 maps18_5_15)) = true := by decide +kernel
  private theorem pass18_5_15LR : allSteps graph18_5.1 kids18_5_15 (List.drop 10 (List.take 21 (starPaths graph18_5.1 s18_5_222 0xa9876543210b 8))) (List.drop 10 (List.take 21 maps18_5_15)) = true := by decide +kernel
  private theorem pass18_5_15L : allSteps graph18_5.1 kids18_5_15 (List.take 21 (starPaths graph18_5.1 s18_5_222 0xa9876543210b 8)) (List.take 21 maps18_5_15) = true := divide 10 pass18_5_15LL pass18_5_15LR
  private theorem pass18_5_15RL : allSteps graph18_5.1 kids18_5_15 (List.take 10 (List.drop 21 (starPaths graph18_5.1 s18_5_222 0xa9876543210b 8))) (List.take 10 (List.drop 21 maps18_5_15)) = true := by decide +kernel
  private theorem pass18_5_15RR : allSteps graph18_5.1 kids18_5_15 (List.drop 10 (List.drop 21 (starPaths graph18_5.1 s18_5_222 0xa9876543210b 8))) (List.drop 10 (List.drop 21 maps18_5_15)) = true := by decide +kernel
  private theorem pass18_5_15R : allSteps graph18_5.1 kids18_5_15 (List.drop 21 (starPaths graph18_5.1 s18_5_222 0xa9876543210b 8)) (List.drop 21 maps18_5_15) = true := divide 10 pass18_5_15RL pass18_5_15RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_15 : allSteps graph18_5.1 kids18_5_15 (starPaths graph18_5.1 s18_5_222 0xa9876543210b 8) maps18_5_15 = true := divide 21 pass18_5_15L pass18_5_15R
  theorem branch18_5_15 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_15, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_222 m keys :=
    reduce 0xa9876543210b 8 maps18_5_15 pass18_5_15 h
  private theorem pass18_5_16 : allSteps graph18_5.1 kids18_5_16 (starPaths graph18_5.1 s18_5_223 0xba9876543210 8) maps18_5_16 = true := by decide +kernel
  theorem branch18_5_16 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_16, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_223 m keys :=
    reduce 0xba9876543210 8 maps18_5_16 pass18_5_16 h
  private theorem pass18_5_17LL : allSteps graph18_5.1 kids18_5_17 (List.take 10 (List.take 21 (starPaths graph18_5.1 s18_5_224 0xa9876543210b 8))) (List.take 10 (List.take 21 maps18_5_17)) = true := by decide +kernel
  private theorem pass18_5_17LR : allSteps graph18_5.1 kids18_5_17 (List.drop 10 (List.take 21 (starPaths graph18_5.1 s18_5_224 0xa9876543210b 8))) (List.drop 10 (List.take 21 maps18_5_17)) = true := by decide +kernel
  private theorem pass18_5_17L : allSteps graph18_5.1 kids18_5_17 (List.take 21 (starPaths graph18_5.1 s18_5_224 0xa9876543210b 8)) (List.take 21 maps18_5_17) = true := divide 10 pass18_5_17LL pass18_5_17LR
  private theorem pass18_5_17RL : allSteps graph18_5.1 kids18_5_17 (List.take 10 (List.drop 21 (starPaths graph18_5.1 s18_5_224 0xa9876543210b 8))) (List.take 10 (List.drop 21 maps18_5_17)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_17RR : allSteps graph18_5.1 kids18_5_17 (List.drop 10 (List.drop 21 (starPaths graph18_5.1 s18_5_224 0xa9876543210b 8))) (List.drop 10 (List.drop 21 maps18_5_17)) = true := by decide +kernel
  private theorem pass18_5_17R : allSteps graph18_5.1 kids18_5_17 (List.drop 21 (starPaths graph18_5.1 s18_5_224 0xa9876543210b 8)) (List.drop 21 maps18_5_17) = true := divide 10 pass18_5_17RL pass18_5_17RR
  private theorem pass18_5_17 : allSteps graph18_5.1 kids18_5_17 (starPaths graph18_5.1 s18_5_224 0xa9876543210b 8) maps18_5_17 = true := divide 21 pass18_5_17L pass18_5_17R
  theorem branch18_5_17 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_17, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_224 m keys :=
    reduce 0xa9876543210b 8 maps18_5_17 pass18_5_17 h
  private theorem pass18_5_18 : allSteps graph18_5.1 kids18_5_18 (starPaths graph18_5.1 s18_5_225 0xba9876543210 8) maps18_5_18 = true := by decide +kernel
  theorem branch18_5_18 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_18, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_225 m keys :=
    reduce 0xba9876543210 8 maps18_5_18 pass18_5_18 h
  private theorem pass18_5_19LL : allSteps graph18_5.1 kids18_5_19 (List.take 11 (List.take 23 (starPaths graph18_5.1 s18_5_226 0xa9876543210b 8))) (List.take 11 (List.take 23 maps18_5_19)) = true := by decide +kernel
  private theorem pass18_5_19LR : allSteps graph18_5.1 kids18_5_19 (List.drop 11 (List.take 23 (starPaths graph18_5.1 s18_5_226 0xa9876543210b 8))) (List.drop 11 (List.take 23 maps18_5_19)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_19L : allSteps graph18_5.1 kids18_5_19 (List.take 23 (starPaths graph18_5.1 s18_5_226 0xa9876543210b 8)) (List.take 23 maps18_5_19) = true := divide 11 pass18_5_19LL pass18_5_19LR
  private theorem pass18_5_19RL : allSteps graph18_5.1 kids18_5_19 (List.take 11 (List.drop 23 (starPaths graph18_5.1 s18_5_226 0xa9876543210b 8))) (List.take 11 (List.drop 23 maps18_5_19)) = true := by decide +kernel
  private theorem pass18_5_19RR : allSteps graph18_5.1 kids18_5_19 (List.drop 11 (List.drop 23 (starPaths graph18_5.1 s18_5_226 0xa9876543210b 8))) (List.drop 11 (List.drop 23 maps18_5_19)) = true := by decide +kernel
  private theorem pass18_5_19R : allSteps graph18_5.1 kids18_5_19 (List.drop 23 (starPaths graph18_5.1 s18_5_226 0xa9876543210b 8)) (List.drop 23 maps18_5_19) = true := divide 11 pass18_5_19RL pass18_5_19RR
  private theorem pass18_5_19 : allSteps graph18_5.1 kids18_5_19 (starPaths graph18_5.1 s18_5_226 0xa9876543210b 8) maps18_5_19 = true := divide 23 pass18_5_19L pass18_5_19R
  theorem branch18_5_19 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_19, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_226 m keys :=
    reduce 0xa9876543210b 8 maps18_5_19 pass18_5_19 h
  private theorem pass18_5_20LL : allSteps graph18_5.1 kids18_5_20 (List.take 11 (List.take 23 (starPaths graph18_5.1 s18_5_227 0xa9876543210b 8))) (List.take 11 (List.take 23 maps18_5_20)) = true := by decide +kernel
  private theorem pass18_5_20LR : allSteps graph18_5.1 kids18_5_20 (List.drop 11 (List.take 23 (starPaths graph18_5.1 s18_5_227 0xa9876543210b 8))) (List.drop 11 (List.take 23 maps18_5_20)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_20L : allSteps graph18_5.1 kids18_5_20 (List.take 23 (starPaths graph18_5.1 s18_5_227 0xa9876543210b 8)) (List.take 23 maps18_5_20) = true := divide 11 pass18_5_20LL pass18_5_20LR
  private theorem pass18_5_20RL : allSteps graph18_5.1 kids18_5_20 (List.take 12 (List.drop 23 (starPaths graph18_5.1 s18_5_227 0xa9876543210b 8))) (List.take 12 (List.drop 23 maps18_5_20)) = true := by decide +kernel
  private theorem pass18_5_20RR : allSteps graph18_5.1 kids18_5_20 (List.drop 12 (List.drop 23 (starPaths graph18_5.1 s18_5_227 0xa9876543210b 8))) (List.drop 12 (List.drop 23 maps18_5_20)) = true := by decide +kernel
  private theorem pass18_5_20R : allSteps graph18_5.1 kids18_5_20 (List.drop 23 (starPaths graph18_5.1 s18_5_227 0xa9876543210b 8)) (List.drop 23 maps18_5_20) = true := divide 12 pass18_5_20RL pass18_5_20RR
  private theorem pass18_5_20 : allSteps graph18_5.1 kids18_5_20 (starPaths graph18_5.1 s18_5_227 0xa9876543210b 8) maps18_5_20 = true := divide 23 pass18_5_20L pass18_5_20R
  theorem branch18_5_20 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_20, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_227 m keys :=
    reduce 0xa9876543210b 8 maps18_5_20 pass18_5_20 h
  private theorem pass18_5_21LL : allSteps graph18_5.1 kids18_5_21 (List.take 11 (List.take 23 (starPaths graph18_5.1 s18_5_228 0xa9876543210b 8))) (List.take 11 (List.take 23 maps18_5_21)) = true := by decide +kernel
  private theorem pass18_5_21LR : allSteps graph18_5.1 kids18_5_21 (List.drop 11 (List.take 23 (starPaths graph18_5.1 s18_5_228 0xa9876543210b 8))) (List.drop 11 (List.take 23 maps18_5_21)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_21L : allSteps graph18_5.1 kids18_5_21 (List.take 23 (starPaths graph18_5.1 s18_5_228 0xa9876543210b 8)) (List.take 23 maps18_5_21) = true := divide 11 pass18_5_21LL pass18_5_21LR
  private theorem pass18_5_21RL : allSteps graph18_5.1 kids18_5_21 (List.take 12 (List.drop 23 (starPaths graph18_5.1 s18_5_228 0xa9876543210b 8))) (List.take 12 (List.drop 23 maps18_5_21)) = true := by decide +kernel
  private theorem pass18_5_21RR : allSteps graph18_5.1 kids18_5_21 (List.drop 12 (List.drop 23 (starPaths graph18_5.1 s18_5_228 0xa9876543210b 8))) (List.drop 12 (List.drop 23 maps18_5_21)) = true := by decide +kernel
  private theorem pass18_5_21R : allSteps graph18_5.1 kids18_5_21 (List.drop 23 (starPaths graph18_5.1 s18_5_228 0xa9876543210b 8)) (List.drop 23 maps18_5_21) = true := divide 12 pass18_5_21RL pass18_5_21RR
  private theorem pass18_5_21 : allSteps graph18_5.1 kids18_5_21 (starPaths graph18_5.1 s18_5_228 0xa9876543210b 8) maps18_5_21 = true := divide 23 pass18_5_21L pass18_5_21R
  theorem branch18_5_21 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_21, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_228 m keys :=
    reduce 0xa9876543210b 8 maps18_5_21 pass18_5_21 h
  private theorem pass18_5_22LL : allSteps graph18_5.1 kids18_5_22 (List.take 8 (List.take 16 (starPaths graph18_5.1 s18_5_229 0xba8765432109 8))) (List.take 8 (List.take 16 maps18_5_22)) = true := by decide +kernel
  private theorem pass18_5_22LR : allSteps graph18_5.1 kids18_5_22 (List.drop 8 (List.take 16 (starPaths graph18_5.1 s18_5_229 0xba8765432109 8))) (List.drop 8 (List.take 16 maps18_5_22)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_22L : allSteps graph18_5.1 kids18_5_22 (List.take 16 (starPaths graph18_5.1 s18_5_229 0xba8765432109 8)) (List.take 16 maps18_5_22) = true := divide 8 pass18_5_22LL pass18_5_22LR
  private theorem pass18_5_22RL : allSteps graph18_5.1 kids18_5_22 (List.take 8 (List.drop 16 (starPaths graph18_5.1 s18_5_229 0xba8765432109 8))) (List.take 8 (List.drop 16 maps18_5_22)) = true := by decide +kernel
  private theorem pass18_5_22RR : allSteps graph18_5.1 kids18_5_22 (List.drop 8 (List.drop 16 (starPaths graph18_5.1 s18_5_229 0xba8765432109 8))) (List.drop 8 (List.drop 16 maps18_5_22)) = true := by decide +kernel
  private theorem pass18_5_22R : allSteps graph18_5.1 kids18_5_22 (List.drop 16 (starPaths graph18_5.1 s18_5_229 0xba8765432109 8)) (List.drop 16 maps18_5_22) = true := divide 8 pass18_5_22RL pass18_5_22RR
  private theorem pass18_5_22 : allSteps graph18_5.1 kids18_5_22 (starPaths graph18_5.1 s18_5_229 0xba8765432109 8) maps18_5_22 = true := divide 16 pass18_5_22L pass18_5_22R
  theorem branch18_5_22 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_5_22, Remainder graph18_5.1 B m keys) :
      Remainder graph18_5.1 s18_5_229 m keys :=
    reduce 0xba8765432109 8 maps18_5_22 pass18_5_22 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_5 : List Nat := [0x89a7ab57856946736a35b34827926b24a16814512304b037025019,0x89a57956b47846a3ab36735827a26924b16814512307b034025019,0x89a67a57956b4783ab35834627b26924a16814512304b037025019,0x89a67a57b5694783ab35834627926b24a16814512304b037025019,0x89a7ab67856945736a35b34827926b24a15814612304b037025019,0x89a67a56947845b3ab36835727926b24a15814612307b034025019,0x89a6795784ab45637a36b34827b26a25916813512405b047023019,0x89a6795784ab45637b36a34827a26b25916813512405b047023019,0x89a57856947a46b3ab36734827926a25b16813512407b045023019,0x89a5785694ab46737a36b34827926a25b16813512407b045023019,0x89a67956b47a4583ab37834627b26a25916813512405704b023019,0x89a67b56947a4583ab37834627926a25b16813512405704b023019,0x89a7ab56946745837836b34a27926a25b16813512405704b023019,0x89a67856947a46b3ab35734827926a25b15813612407b045023019,0x89a7ab67856946a45735b34827926b23a15813612404b037025019,0x89a7ab67956b46845737834a26a25923b15813612404b035027019,0x89a7ab67857946a45836b34726925b23a15613812404b035027019,0x89a6795784ab46836a35b34727a26b25915613812407b045023019,0x89a6795784ab46837a36b34527b26a25915613812405b047023019,0x89a6795784ab46837b36a34527a26b25915613812405b047023019,0x89a57956b47846a3ab36735827a26924b16813412507b045023019,0x89a7ab57956b46745837836a26924a23b16813412504b035027019,0x89a67a57946b4583ab37835627b26924a16813412505b047023019,0x89a67b57946a4583ab37835627a26924b16813412505b047023019,0x89a7ab56946745837836a35b27926b24a16813412505704b023019,0x89a67857956b46a37a35834b2ab26924714813612507b045023019,0x89a67857956b46a3ab35834727a26924b14813612507b045023019,0x89a6ab67857945637a35834b27b26924a14813612505b047023019,0x89a6ab67857945637b35834a27a26924b14813612505b047023019,0x89a67a57956846b37835b34a2ab26924714813612507b045023019,0x89a6ab57956846737835b34a27a26924b14813612507b045023019,0x89a67a57956846b3ab37834527b26924a14813612505b047023019,0x89a67b57956846a3ab37834527a26924b14813612505b047023019,0x89a7ab67857956b45836a34726924a23b14613812504b035027019,0x89a7ab67857956b45836a34b26924a23714613812504703502b019,0x89a6ab67857945837a35634b27b26924a14613812505b047023019,0x89a6ab67857945837b35634a27a26924b14613812505b047023019,0x89a6ab57956847836735b34a27a26924b14613812507b045023019,0x89a7ab67856945836a35734b27926b24a14613812505b047023019,0x89a7ab67856945836b35734a27926a24b14613812505b047023019,0x89a7ab67856945836a35b34727926b24a14613812505704b023019,0x89a67956b47846a3ab36835727a25924b15813412607b045023019,0x89a7ab67956b46845737836a25924a23b15813412604b035027019,0x89a67a56947846b3ab36835727925b24a15813412607b045023019,0x89a7ab67956846a45737836b25924b23a14813512605b034027019,0x89a7ab67956846b45737836a25924a23b14813512605b034027019,0x89a7ab67956846a45b37836b25924723a14813512605703402b019,0x89a67957856b46a37a36834b2ab25924714813512607b045023019,0x89a67957856b46a3ab36834727a25924b14813512607b045023019,0x89a6ab67957845637a36834b27b25924a14813512605b047023019,0x89a6ab67957845637b36834a27a25924b14813512605b047023019,0x89a67a57856946b3ab36834727925b24a14813512607b045023019,0x89a6ab57856946737a36834b27925b24a14813512607b045023019,0x89a67a57856946b37b36834a2ab27924514813512605b047023019,0x89a7ab67957856b46836a34725924a23b14513812604b035027019,0x89a7ab67957856b46836a34b25924a23714513812604703502b019,0x89a6ab67957846837a35634b27b25924a14513812605b047023019,0x89a6ab67957846837b35634a27a25924b14513812605b047023019,0x89a57956b47846a37a36834b2ab26723516915812407b045029013,0x89a57956b47a46837836a34b2ab26723516915812407b045029013,0x89a67857947a46b36a35b3482ab25623716915812407b045029013,0x89a67a57947846b36835b34a2ab25623716915812407b045029013,0x89a67857947a46b3ab35634826a25b23716915812407b045029013,0x89a6ab57947a46837835634b26725b23a16915812407b045029013,0x89a67956b47846a37a35834b2ab25723616815912407b045029013,0x89a67956b4ab47837a35834626a25723b16815912407b045029013,0x89a67957847a46b36a35b3482ab25623716815912407b045029013,0x89a67957847a46b3ab35634826a25b23716815912407b045029013,0x79a68a5785694ab36735b34826b24723a18914612507b045029013,0x79a6ab57856948a36835b34726724b23a18914612507b045029013,0x89a67857956b46a37a35834b2ab24723616914812507b045029013,0x89a67857956b46a3ab35834727a24b23616914812507b045029013,0x89a67857956b47a36a35834b2ab24623716914812507b045029013,0x89a67857956b4ab36a35834727a24623b16914812507b045029013,0x89a67857956b47a3ab35834626a24b23716914812507b045029013,0x89a67857956b4ab37a35834626a24723b16914812507b045029013,0x89a57956847a46b37836a35b2ab26723416914812507b045029013,0x89a5795684ab46737836a35b27a26b23416914812507b045029013,0x89a67a57956846b37835b34a2ab24723616914812507b045029013,0x89a6ab57956846737835b34a27a24b23616914812507b045029013,0x89a67a5795684ab37835b34626b24723a16914812507b045029013,0x89a6ab57956847a37835b34626724b23a16914812507b045029013,0x79a67858956b46a38a35734b2ab24723616914812507b045029013,0x79a67858956b4ab38a35734626a24723b16914812507b045029013,0x79a68a58956746b37835b34a2ab24723616914812507b045029013,0x79a68a5895674ab37835b34626b24723a16914812507b045029013,0x79a68957856b46a38a36734b2ab24723515914812607b045029013,0x89a67957856b46a37a36834b2ab24723515914812607b045029013,0x89a67957856b46a3ab36834727a24b23515914812607b045029013,0x89a67956847a46b37836a35b2ab25723415914812607b045029013,0x89a6ab67956847a37835b34625724b23a15914812607b045029013,0x79a6ab68957846738a35634b25b24a23715914812607b045029013,0x89a6785794ab45637a36b34827b26a23516915812405b047029013,0x89a6785794ab45637b36a34827a26b23516915812405b047029013,0x89a67a5794ab46837836b34527b25623a16915812405b047029013,0x89a67b5794ab46837836a34527a25623b16915812405b047029013,0x89a6795784ab45637a36b34827b26a23516815912405b047029013,0x89a6795784ab45637b36a34827a26b23516815912405b047029013,0x89a7ab67946a45837835634b26b25723a16815912405b047029013,0x89a7ab67946b45837835634a26a25723b16815912405b047029013,0x7ab78969a48a45636735834b26b25723a16815912405b047029013,0x79a67b57856948a3ab36834526a24b23718914612505b047029013,0x79a6ab57856948a37b36834526724b23a18914612505b047029013,0x7ab69a57956848a37836b34526724b23a18914612505b047029013,0x7ab69a67857945838a35634b26b24a23718914612505b047029013,0x79a6785694ab45838a36b35727b26a23418914612505b047029013,0x79a6ab67856945838a35734b27b24a23618914612505b047029013,0x79a68a58956746b3ab37834527b24a23616914812505b047029013,0x79a68a5895674ab37836b34527b24623a16914812505b047029013,0x89a67a57956846b3ab37834527b24a23616914812505b047029013,0x89a67b57956846a3ab37834527a24b23616914812505b047029013,0x89a67a5795684ab37836b34527b24623a16914812505b047029013,0x89a7ab57956846a37836b34526724b23a16914812505b047029013,0x89a67b5795684ab37836a34527a24623b16914812505b047029013,0x89a7ab57956846b37836a34526724a23b16914812505b047029013,0x79a6785894ab45638a36b35727b26a23416914812505b047029013,0x79a6ab67858945638a35734b27b24a23616914812505b047029013,0x89a6785794ab45637a36b35827b26a23416914812505b047029013,0x89a6785794ab45637b36a35827a26b23416914812505b047029013,0x89a6ab67857945637a35834b27b24a23616914812505b047029013,0x89a7ab67857945636a35834b26b24a23716914812505b047029013,0x89a6ab67857945637b35834a27a24b23616914812505b047029013,0x89a7ab67857945636b35834a26a24b23716914812505b047029013,0x79a68a57856946b3ab36734827b24a23518914512605b047029013,0x79a6ab57856946838a36734b27b24a23518914512605b047029013,0x79a6ab68957845638a36734b27b24a23515914812605b047029013,0x89a6ab67957845637a36834b27b24a23515914812605b047029013,0x89a6ab67957845637b36834a27a24b23515914812605b047029013,0x89a7ab67956846a37836b34525724b23a15914812605b047029013,0x7ab78969a56846b38a36734525724a23b15914812605b047029013,0x89a7ab67956846b37836a34525724a23b15914812605b047029013,0x7ab78969a48a45636b35834726725b23a16815912405704b029013,0x89a6ab67947845637b35834a27a25b23616815912405704b029013,0x89a7ab67947845636b35834a26a25b23716815912405704b029013,0x89a67956b47a4583ab37834627b26a23516815912405704b029013,0x89a6ab67947a45837835b34627b25623a16815912405704b029013,0x79a68a67b56945837835b34a2ab24723618914612505704b029013,0x79a68a58956b4673ab37834527b24a23616914812505704b029013,0x79a68a67b58945637835b34a2ab24723616914812505704b029013,0x79a68a67b5694783ab35834625b24a23718914512605704b029013,0x89a6ab67956847a37835b34627b24523a15914812605704b029013,0x89a7ab67956846a37836b34525b24723a15914812605704b029013,0x7ab78969a56846738a36b34525b24a23715914812605704b029013,0x89a67857946a45b37a36b3582ab25624716914812307b034029015,0x89a6785794ab45637a36b35826a25b24716914812307b034029015,0x89a67857956b47a3ab35834627b26a24516914812304b037029015,0x89a7ab67857945636b35834a26a25b24716914812304b037029015,0x89a57956847a46b37836a35b2ab26724516914812307b034029015,0x89a5795684ab46737836a35b27a26b24516914812307b034029015,0x79a68a58946745b3ab37835626b25724a16914812307b034029015,0x79a68a58946b4573ab37835626725b24a16914812307b034029015,0x89a67857956b47a4583ab34627b26a23516913812404b037029015,0x89a6ab67857947a45835b34627b25623a16913812404b037029015,0x89a67b57956847846a3ab34527a25b23616913812404b037029015,0x89a7ab57956847846a36b34526725b23a16913812404b037029015,0x79a68a56947845b3ab36735826b25724a18914612307b034029015,0x89a57856b4ab46737a36827926a24523b16914813507b059034012,0x89a6ab57846745b37a36827925624a23b16914813507b059034012,0x89a67a56846b4573ab37827925b24a23616914813507b059034012,0x89a67a5684ab45737836b27925b24623a16914813507b059034012,0x89a67a57b4784563ab36827926b24a23516915813405904b037012,0x89a7ab56747846a36835b27926b24523a16915813405904b037012,0x89a67b57847a4563ab36827926a25b23416914813505904b037012,0x89a7ab57856b46736834a27926a24523b16914813505904b037012,0x89a67b57847a46836a35b2ab27925623416914513805904b037012,0x89a67b57847a4683ab35627926a25b23416914513805904b037012,0x89a67a57b56847836b34a2ab27924623516914513805904b037012,0x89a67a57b5684783ab34627926b24a23516914513805904b037012,0x78967a5684ab45738a36b29a25b24623716914813507b059034012,0x7896ab56847a45b38a36729a25724623b16914813507b059034012,0x78967a56b48a4573ab36829a27b24623516915813405904b037012,0x78967a57b48a4563ab36829a26b24723516915813405904b037012,0x7896ab56747a46838a35b29a27b24523616915813405904b037012,0x7896ab57b47a46838a35629a26724523b16915813405904b037012,0x7ab78956846a45738a36b29a26725b23416914813505904b037012,0x7896ab57b56847a38a34629a26724523b16914813505904b037012,0x7ab78956848a46736a35b29a26b25723416914513805904b037012,0x78967a57b56848a3ab34629a26b24723516914513805904b037012,0x79a68a5674ab45837836b26925b24723a18914613507b059034012,0x79a6ab56847845b38a36726925724a23b18914613507b059034012,0x68a67956b47a4583ab37829a25724b23618914613507b059034012,0x6ab67957848a45b37a36829a25624723b18914613507b059034012,0x79a67857b46a45838a36b2ab26924723518915613405904b037012,0x79a6ab57848a46736835b27b26924523a18915613405904b037012,0x69a67b57847a46838a35b2ab27924523618915613405904b037012,0x7ab69a57848a46736835b27926b24523a18915613405904b037012,0x69a67857b47a45838a36b2ab27924623518915613405904b037012,0x7ab69a67848a45736b35827925b24623a18915613405904b037012,0x78a69a57b4674583ab36827926b24a23518915613405904b037012,0x78a69a67b4684573ab35827925b24a23618915613405904b037012,0x6ab67957847a46838a35b29a27b24523618915613405904b037012,0x69a67857b47a45838a36b2ab27925623418914613505904b037012,0x68a67957856b47a3ab34829a27b24523618914613505904b037012,0x79a67b56847846a38a35b2ab26925723418914513605904b037012,0x79a68a57856b4673ab34827b26924a23518914513605904b037012,0x69a67b57847a46838a35b2ab27925623418914513605904b037012,0x6ab67957847a46838a35b29a27b25623418914513605904b037012,0x7ab67956847846a38a35b29a26b25723418914513605904b037012,0x68a67957856b47a3ab34829a27b24623518914513605904b037012,0x7ab68a67956b47835834a29a25724623b18914513605904b037012,0x79a67856b48a45736a35834b2ab26923718914612507b059024013,0x79a68a56747845b36b35834a2ab26923718914612507b059024013,0x69a67856b47a45838a35734b2ab27923618914612507b059024013,0x69a67856b48a45737a35834b2ab27923618914612507b059024013,0x68a67957847a45b3ab35634829a26b23718914612507b059024013,0x89a67856b46a45737a35834b2ab27923616914812507b059024013,0x89a67a56846b45737835b34a2ab27923616914812507b059024013,0x89a67a5684ab45737835b34627926b23a16914812507b059024013,0x89a67a5784ab45636835b34727926b23a16914812507b059024013,0x89a57856b4ab46737a36834527926a23b16914812507b059024013,0x89a67856b4ab45737a35834627926a23b16914812507b059024013,0x78967a5684ab45738a35b34629a26b23716914812507b059024013,0x78968a56747a45b3ab35834629a26b23716914812507b059024013,0x7896ab56847a45b38a35734629a26723b16914812507b059024013,0x78968a56b4ab45737a35834629a26723b16914812507b059024013,0x69a57856b47a46838a36734b2ab27923518914512607b059024013,0x69a57856b48a46737a36834b2ab27923518914512607b059024013,0x68a67957847a46b3ab35634829a25b23718914512607b059024013,0x6ab67957847a46838a35634b29a25b23718914512607b059024013,0x68a67956b4ab47837a35834629a25723b18914512607b059024013,0x89a67956b47846a37a35834b2ab25723616814512907b059024013,0x89a67956b4ab47837a35834626a25723b16814512907b059024013,0x78969a56748a46b3ab35834727a25b23616814512907b059024013,0x78969a56b48a46737a35834b2ab25723616814512907b059024013,0x89a67957847a46b36a35b3482ab25623716814512907b059024013,0x89a67957847a46b3ab35634826a25b23716814512907b059024013,0x89a67956b4ab47837a36834526a25723b15814612907b059024013,0x79a6895674ab47838a36b34526a25b23715814612907b059024013,0x79a68956b4ab47838a36734526a25723b15814612907b059024013,0x79a68956b48a45737836a34b2ab26723515814612907b059024013,0x79a6ab68948a45737835634b26725b23a15814612907b059024013,0x78969a56748a45b3ab36834727a26b23515814612907b059024013,0x89a6ab67947845b36835734a27a25623b15814612907b059024013,0x79a68957846a45b38a36b3472ab26723515614812907b059024013,0x89a67957846a45b3ab36834727a26b23515614812907b059024013,0x89a67957847a46b3ab36834526a25b23715614812907b059024013,0x79a6895784ab46738a36b34526a25b23715614812907b059024013,0x89a67957b47846a37a36b3582ab25623416814512905904b027013,0x89a6ab67957b47837a35834625624a23b16814512905904b027013,0x7ab78969a56748a36b35834725b24623a16814512905904b027013,0x89a67957856b47a37b36a3482ab24623516814512905904b027013,0x89a6ab67957847a37b35634825b24623a16814512905904b027013,0x79a68967b48a45737836a35b2ab25623415814612905904b027013,0x79a68967b48a4573ab37835626a25b23415814612905904b027013,0x7ab78969a56748a36835b34726b24523a15814612905904b027013,0x89a7ab67956b47836835734a26a24523b15814612905904b027013,0x79a6ab68956747838a37b34525b24a23615814612905904b027013,0x79a6ab68957b47838a36734525624a23b15814612905904b027013,0x89a6ab67957b47837a36834525624a23b15814612905904b027013,0x89a7ab67957846a36835b34726b24523a15614812905904b027013,0x89a6ab67957847a37b36834525b24623a15614812905904b027013,0x79a68967b57846a38a35b3472ab24523615614812905904b027013,0x79a6ab68957846738a37b34525b24a23615614812905904b027013,0x78968a57b47a4563ab36734829a26b23516915812405904b027013,0x78968a67b47a4563ab35734829a25b23616915812405904b027013,0x78968a57b47a4563ab36735829a26b23416914812505904b027013,0x7ab78956846a45738a36735b29a26b23416914812505904b027013,0x7ab78968a56b45736735834a29a24623b16914812505904b027013,0x79a67857b46a45838a36b3472ab26923518915612405904b027013,0x79a68a57b46745837836b34a2ab26923518915612405904b027013,0x79a6ab57848a46737b36834526925b23a18915612405904b027013,0x79a6ab67848a45737b35834626925b23a18915612405904b027013,0x79a67856b48a45737b36a3582ab26923418914612505904b027013,0x79a67b56848a45737836a35b2ab26923418914612505904b027013,0x79a6ab57b56847838a36734526924a23b18914612505904b027013,0x79a6ab67857b45838a35634726924a23b18914612505904b027013,0x68a67957b47a4583ab37834629a26b23518915612405904b027013,0x7ab67956848a45737836a35b29a26b23418914612505904b027013,0x68a67957b47a4583ab37835629a26b23418914612505904b027013,0x7ab67956847846a38a36b35729a25b23418914512605904b027013,0x89a67957856b4ab37b36a34827a24623516814512905904702b013,0x89a7ab67957846b36a35b34825624a23716814512905904702b013,0x7ab78969a56b48a36735834b25724623a16814512905904702b013,0x89a6ab67957845b37b36834a27a24623515614812905904702b013,0x89a7ab67957846b36835b34a26a24523715614812905904702b013,0x89a67857b4ab45637a36b34827926a23516915812405904702b013,0x89a7ab56746845b37836b34a27926a23516915812405904702b013,0x89a67a57b4ab46837836b34527925623a16915812405904702b013,0x89a7ab67846a45b36b35734827925623a16915812405904702b013,0x78968a57b4ab45637a36b34829a26723516915812405904702b013,0x78968a67b4ab45637a35b34829a25723616915812405904702b013,0x89a67857b4ab45637a36b35827926a23416914812505904702b013,0x89a67b5784ab45637a36835b27926a23416914812505904702b013,0x89a67a57b56846b3ab37834527924a23616914812505904702b013,0x89a6ab67857b45637a35834b27924a23616914812505904702b013,0x89a67a57856b4ab37b36834527924623a16914812505904702b013,0x89a67a57b5684ab37836b34527924623a16914812505904702b013,0x78968a57b4ab45637a36b35829a26723416914812505904702b013,0x7ab78968a56745b36b35834a29a24623716914812505904702b013,0x7ab68a67946b45837835b34a29a25723618915612405904702b013,0x79a68a67b4ab45837835b34626925723a18915612405904702b013,0x7ab69a67856b45838a35734b27924a23618914612505904702b013,0x79a68a67b57845b3ab35634826924a23718914612505904702b013,0x7ab69a57856b46838a36734b27924a23518914512605904702b013,0x68967a57856b48a3ab34729a27b24523615914613807904b035012,0x7ab68957856b48a36a34729a26724523b15914613807904b035012,0x78a68956747b46a3ab35829a26b24523715914813607905b034012,0x78a68967b46a4573ab35829a25624b23715914813607905b034012,0x68967a5784ab45638a37b29a26b24723515914813607905b034012,0x6ab68957847a45638a37b29a26724b23515914813607905b034012,0x6ab68957847a45638a37b29a26725b23415914813607904b035012,0x7ab68957856b46a38a34729a26724523b15914813607904b035012,0x68967a5784ab45638a36b34729a27b23515914812607905b024013,0x6ab68957847a45638a36734b29a27b23515914812607905b024013,0x7ab68957856b46a38a36734529a24723b15914812607904b025013,0x7ab68957856b46a38a36734b29a24723515914812607904502b013,0x7ab68a58956747836b34a29a25b24623716914513807904b035012,0x7ab67858956b48a36a34729a25724623b16914513807904b035012,0x7ab68a58956b47836734a29a25724623b16914513807904b035012,0x6ab67858957b48a37a34629a25624723b16914513807904b035012,0x7ab68a58947845636735b34a29a26b25716913812407904b023015,0x7ab68a58947845636b35734a29a26725b16913812407904b023015,0x68a58956747a46b3ab37829a27b24523616914813507905b034012,0x68a67b58947a4563ab37829a25724b23616914813507905b034012,0x6ab67858947a45638a37b29a25724b23616914813507905b034012,0x78a58956747b46a3ab36829a26b24523716914813507905b034012,0x78a67b58946a4573ab36829a25624b23716914813507905b034012,0x7ab67858946a45738a36b29a25624b23716914813507905b034012,0x68a58956747a46b3ab37834529a27b23616914812507905b024013,0x6ab67858947a45638a35734b29a27b23616914812507905b024013,0x7ab67858946a45738a35634b29a26b23716914812507905b024013,0x7ab68a58946b45737835634a29a26723b16914812507905b024013,0x68a58957b47a46b3ab37835629a26723416914812507904502b013,0x7ab68a58956746b37835b34a29a24723616914812507904502b013,0x7ab67858956b46a38a35734b29a24723616914812507904502b013,0x67a57856948a46b3ab36834729a27b23518914512607905b024013,0x67a5785694ab46838a36b34729a27b23518914512607905b024013,0x68a57856947a46b3ab36734829a27b23518914512607905b024013,0x6ab57856947a46838a36734b29a27b23518914512607905b024013,0x68a5785694ab46737a36b34829a27b23518914512607905b024013,0x6ab57856948a46737a36834b29a27b23518914512607905b024013,0x68a67b5694ab47837a35834629a25723b18914512607905b024013,0x7ab67856948a46b36a35834729a25723b18914512607905b024013,0x7ab68a56947846b36735834a29a25723b18914512607905b024013,0x6ab57856947a46838a37b29a26725b23418914513607904b035012,0x68a67b57856947a3ab34829a25b24623718914513607904b035012,0x7ab68a56946745837835b34a29a26b25718913612407904b023015,0x67a57856948a47b3ab36829a26b24523718914613507905b034012,0x6ab57856948a47b37a36829a26724523b18914613507905b034012,0x68a67b56947a4583ab37829a25724b23618914613507905b034012,0x6ab67856947a45838a37b29a25724b23618914613507905b034012,0x6ab67856947a45838a35734b29a27b23618914612507905b024013,0x6ab67856948a45737a35834b29a27b23618914612507905b024013,0x67a57856948a47b3ab36834529a26b23718914612507905b024013,0x7ab67856948a45736a35834b29a26b23718914612507905b024013,0x6ab57856948a47b37a36834529a26723b18914612507905b024013,0x68a57b5694ab47837a36b35829a26723418914612507904502b013,0x68a67b5785694ab37a35b34829a24723618914612507904502b013,0x69a58956748a47b3ab37834627a26b23516814512907905b024013,0x69a5895674ab47838a37b34627a26b23516814512907905b024013,0x69a67b5894ab47838a35734627a25623b16814512907905b024013,0x7ab69a58948a46737835634b26b25723a16814512907905b024013,0x69a58957b48a4673ab37835627a26b23416814512907904b025013,0x7ab69a58956b47838a35734626724a23b16814512907904b025013,0x7ab69a58956747838a35b34626b24a23716814512907904b025013,0x7ab69a58956748a37835b34626b24723a16814512907904b025013,0x69a6785894ab45738a37b34627a26b23515614812907905b024013,0x7ab69a67858945738a35b34626b24a23715614812907904b025013,0x7ab69a67858946b38a35b34725724a23615614812907904502b013,0x7ab69a57856b46838a34726725924a23b18914513607904b035012,0x69a67b5684ab47838a35734627a25923b18914512607905b024013,0x69a67b5784ab46838a35634727a25923b18914512607905b024013,0x69a67857b47a45838a36b2ab25924623718915613407904b035012,0x69a57856b47a46838a37b2ab26725923418914513607904b035012,0x7ab69a56848a45737836b26725924b23a18914613507905b034012,0x7ab69a57848a46b36835b34726725923a18915612407904502b013,0x69a57b56848a4673ab37827a26b25923418914513607904b035012,0x69a67b56848a4573ab37827a25924b23618914613507905b034012,0x78a69a5674ab45837b36826b25924723a18914613507905b034012,0x78a69a56747b4583ab36826b25924a23718914613507905b034012,0x78a69a57b4674583ab36826b25924a23718915613407904b035012,0x78a69a57b5684673ab34826b25924a23718914513607904b035012,0x89a57856947a46b37b36a3482ab26723516814512907905b024013,0x89a57856947b46a37a36b3482ab26723516814512907905b024013,0x89a57856947a46b3ab36734827b26a23516814512907905b024013,0x89a5785694ab46737a36b34827b26a23516814512907905b024013,0x89a57856947b46a3ab36734827a26b23516814512907905b024013,0x89a5785694ab46737b36a34827a26b23516814512907905b024013,0x89a67a56947846b37b35834a2ab25723616814512907905b024013,0x89a67b56947846a37a35834b2ab25723616814512907905b024013,0x89a67a5694ab47837b35834626b25723a16814512907905b024013,0x89a7ab56947846a36735834b26b25723a16814512907905b024013,0x89a67b5694ab47837a35834626a25723b16814512907905b024013,0x89a7ab56947846b36735834a26a25723b16814512907905b024013,0x89a67b57856946a37a35b3482ab24723616814512907904b025013,0x89a6ab57856946737a35b34827b24a23616814512907904b025013,0x89a67b57856947a36a35b3482ab24623716814512907904b025013,0x89a7ab57856946736a35b34826b24a23716814512907904b025013,0x89a6ab57856947a36735b34827b24623a16814512907904b025013,0x89a7ab57856946a36735b34826b24723a16814512907904b025013,0x89a57b56947846a37a36b3582ab26723416814512907904b025013,0x89a57b56947846a3ab36735827a26b23416814512907904b025013,0x89a67a57b56947836b35834a2ab24623716814512907904b025013,0x89a6ab57b56947836735834a27a24623b16814512907904b025013,0x89a67a57b5694783ab35834626b24a23716814512907904b025013,0x89a6ab57b56947837a35834626724a23b16814512907904b025013,0x89a6785694ab45737a36b34827b26a23515814612907905b024013,0x89a6785694ab45737b36a34827a26b23515814612907905b024013,0x89a6ab67856945737a35b34827b24a23615814612907904b025013,0x89a7ab67856945736a35b34826b24a23715814612907904b025013,0x89a67857b5694ab37a36b34826a24723515814612907904502b013,0x89a6ab67856947b37a35b34825724a23615814612907904502b013,0x89a67a5694ab47837b36834526b25723a15814612907905b024013,0x89a67b5694ab47837a36834526a25723b15814612907905b024013,0x89a67a57b5694783ab36834526b24a23715814612907904b025013,0x89a6ab57b56947837a36834526724a23b15814612907904b025013,0x89a67b5694ab47837a36835b26a25723415814612907904502b013,0x89a6ab57b56947837a36834b26724a23515814612907904502b013,0x89a57b56947846a37a36b3582ab26724516813412907904b023015,0x89a57b56947846a3ab36735827a26b24516813412907904b023015,0x89a67b56947a45837836a35b2ab25724616813412907904b023015,0x89a7ab56946745837836a35b26b25724a16813412907904b023015,0x89a67857b56946a3ab35834727a26b24514813612907904b023015,0x89a6ab67856945737b35834a27a25b24614813612907904b023015,0x89a7ab67856945836b35734a26a25b24714613812907904b023015,0x89a7ab67856945836a35b34726b25724a14613812907904b023015,0x89a67857b56947a46b3ab35826a24523714813612907903402b015,0x89a6ab67856947a45b37b35825724623a14813612907903402b015,0x89a6ab67847a45637b35826925724b23a15914813607905b034012,0x89a6ab67847b45637a35826925724a23b15914813607905b034012,0x89a67a56846b4573ab37827b26924a23515914813607905b034012,0x89a67b56846a4573ab37827a26924b23515914813607905b034012,0x89a7ab56746a45837836b26925b24723a16815913407904b035012,0x89a7ab56b46745837836a26925724a23b16815913407904b035012,0x89a67b56846a4573ab37827a26925b23415914813607904b035012,0x89a6ab57b56846737834a27a26924523b15914813607904b035012,0x89a67856b47a45837b36a2ab26925723415914613807904b035012,0x89a7ab67856b45836a34726925724a23b15914613807904b035012,0x89a67a57b56847836b34a2ab26924523715914613807904b035012,0x89a6ab57b56847836734a27a26924523b15914613807904b035012,0x89a67b57847a45636a35b3482ab26923716815912407904b025013,0x89a67a57b47845636b35834a2ab26923716815912407904b025013,0x89a6ab56747a45837835b34627b26923a16815912407904b025013,0x89a6ab57847a45636735b34827b26923a16815912407904b025013,0x89a6ab57b46745837835634a27a26923b16815912407904b025013,0x89a6ab57b47845636735834a27a26923b16815912407904b025013,0x89a57856b47b46a3ab36734827a26923516815912407904502b013,0x89a57856b4ab46737b36a34827a26923516815912407904502b013,0x89a67a56b4ab47837b35834626925723a16815912407904502b013,0x89a7ab56b47846a36735834b26925723a16815912407904502b013,0x89a67a57847b4563ab36826b25924a23716914813507905b034012,0x89a67b57847a4563ab36826a25924b23716914813507905b034012,0x89a67a5784ab45637b36826b25924723a16914813507905b034012,0x89a6ab57847a45637b36826725924b23a16914813507905b034012,0x89a67b5784ab45637a36826a25924723b16914813507905b034012,0x89a6ab57847b45637a36826725924a23b16914813507905b034012,0x89a67a56846b4573ab37827b25924a23616914813507905b034012,0x89a67b56846a4573ab37827a25924b23616914813507905b034012,0x89a67a5684ab45737836b27b25924623a16914813507905b034012,0x89a7ab56846a45737836b26725924b23a16914813507905b034012,0x89a67b5684ab45737836a27a25924623b16914813507905b034012,0x89a7ab56846b45737836a26725924a23b16914813507905b034012,0x89a67a57b4784563ab36826b25924a23716915813407904b035012,0x89a6ab57b47845637a36826725924a23b16915813407904b035012,0x89a67a56b4684573ab37827b25924a23616915813407904b035012,0x89a7ab56b46845737836a26725924a23b16915813407904b035012,0x89a57856b47a46837b36a2ab26725923416914513807904b035012,0x89a57856b47a4683ab36727b26a25923416914513807904b035012,0x89a67a57856b46837b34a2ab25924723616914513807904b035012,0x89a7ab57856b46836734a26a25924723b16914513807904b035012,0x89a67a57856b4683ab34727b25924a23616914513807904b035012,0x89a7ab57856b46836a34726725924a23b16914513807904b035012,0x89a57b56847846a37a36b2ab26725923416914513807904b035012,0x89a57b56847846a3ab36727a26b25923416914513807904b035012,0x89a67a57b56847836b34a2ab25924623716914513807904b035012,0x89a6ab57b56847836734a27a25924623b16914513807904b035012,0x89a67a57b5684783ab34626b25924a23716914513807904b035012,0x89a6ab57b56847837a34626725924a23b16914513807904b035012,0x89a67856b4ab45737b36a35827a25924616914812307903402b015,0x89a67b5684ab45737836a35b27a25924616914812307903402b015,0x89a67857b4ab45637a36b35826a25924716914812307903402b015,0x89a67b5784ab45637a36835b26a25924716914812307903402b015,0x89a6ab57847b45637a36835b26725924a16914812307903402b015,0x89a7ab56846b45737836a35b26725924a16914812307903402b015,0x89a67856b47b46a3ab35734827a25923616915812407904502b013,0x89a6ab56747b46837835b34a27a25923616915812407904502b013,0x89a67857b47a46b3ab35634826a25923716915812407904502b013,0x89a7ab56747846b36835b34a26a25923716915812407904502b013,0x89a6ab57b47a46837835634b26725923a16915812407904502b013,0x89a7ab56b47846a36835734b26725923a16915812407904502b013,0x89a57856b47a46837b36a3452ab26725916913812407904b023015,0x89a57b56847846a37a36b3452ab26725916913812407904b023015,0x89a57856b47a4683ab36734527b26a25916913812407904b023015,0x89a67856b47a4583ab35734627b26a25916913812407904b023015,0x89a57b56847846a3ab36734527a26b25916913812407904b023015,0x89a67857b46a4583ab35634727a26b25916913812407904b023015]
theorem sub18_5 : reps18_5 ⊆ reps18_5 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_0 : Remainder graph18_5.1 s18_5_0 18 reps18_5 :=
    close reps18_5 [x54,x0,x1,x2,x58,x61,x11,x14,x15,x23,x24,x46,x51,x52,x33,x34] [946151871999683390547705184125253, 946151871716341401575525464670534, 946151871999683390547705184125255, 946151871716341401575525464670537] sub18_5 (by decide +kernel)
  theorem end18_5_1 : Remainder graph18_5.1 s18_5_1 18 reps18_5 :=
    close reps18_5 [x2,x0,x1,x58,x61,x36,x11,x14,x15,x23,x24,x46,x47,x31,x51,x52] [946151871999683390547705184125270, 946151871999683390547705184125258, 946151871999683390547705184125269, 946151871999683390547705184125256, 946151871716341401575525464670549, 946151871716341401575525464670536, 946151871716341401575525464670550, 946151871716341401575525464670538] sub18_5 (by decide +kernel)
  theorem end18_5_2 : Remainder graph18_5.1 s18_5_2 18 reps18_5 :=
    close reps18_5 [x58,x0,x1,x2,x54,x61,x11,x14,x15,x23,x25,x21,x46,x31,x52] [946151871999683390547705184125265, 946151871999683390547705184125271] sub18_5 (by decide +kernel)
  theorem end18_5_3 : Remainder graph18_5.1 s18_5_3 18 reps18_5 :=
    close reps18_5 [x2,x0,x1,x54,x61,x36,x11,x15,x25,x46,x47,x31,x51] [946151871999683390547705184125272, 946151871716341401575525464670552] sub18_5 (by decide +kernel)
  theorem end18_5_4 : Remainder graph18_5.1 s18_5_4 18 reps18_5 :=
    close reps18_5 [x1,x0,x2,x54,x58,x11,x14,x15,x23,x24,x47,x52,x32,x56,x33] [946151871999683390547705184125267, 895300936193532062284764642705742, 946151871716341401575525464670539] sub18_5 (by decide +kernel)
  theorem end18_5_5 : Remainder graph18_5.1 s18_5_5 18 reps18_5 :=
    close reps18_5 [x1,x0,x2,x58,x61,x36,x11,x14,x15,x23,x24,x46,x47,x31,x51,x52,x32] [946151871999683390547705184125268, 946151871716341401575525464670546, 946151871716341401575525464670553, 895300936476874051256944362160473, 895300936193532062284764642705748, 895300936476874051256944362160466] sub18_5 (by decide +kernel)
  theorem end18_5_6 : Remainder graph18_5.1 s18_5_6 18 reps18_5 :=
    close reps18_5 [x1,x0,x2,x54,x61,x36,x11,x14,x15,x23,x47,x51,x56,x33] [946151871716341401575525464670540, 946151871716341401575525464670541] sub18_5 (by decide +kernel)
  theorem end18_5_7 : Remainder graph18_5.1 s18_5_7 18 reps18_5 :=
    close reps18_5 [x15,x0,x1,x4,x54,x58,x61,x11,x14,x23] [] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_8 : Remainder graph18_5.1 s18_5_8 18 reps18_5 :=
    close reps18_5 [x4,x0,x1,x54,x61,x36,x11,x14,x15,x23,x47,x51,x56,x33] [895300936476874051256944362160474, 946151871999683390547705184125264] sub18_5 (by decide +kernel)
  theorem end18_5_9 : Remainder graph18_5.1 s18_5_9 18 reps18_5 :=
    close reps18_5 [x1,x0,x4,x54,x58,x11,x14,x15,x12,x24,x25,x46,x47,x52,x34] [946151871999683390547705184125263, 895300936193532062284764642705743] sub18_5 (by decide +kernel)
  theorem end18_5_10 : Remainder graph18_5.1 s18_5_10 18 reps18_5 :=
    close reps18_5 [x1,x0,x4,x54,x61,x36,x11,x14,x15,x12,x25,x46,x47,x31,x51] [895300936476874051256944362160475] sub18_5 (by decide +kernel)
  theorem end18_5_11 : Remainder graph18_5.1 s18_5_11 18 reps18_5 :=
    close reps18_5 [x4,x0,x2,x54,x61,x36,x11,x14,x15,x12] [] sub18_5 (by decide +kernel)
  theorem end18_5_12 : Remainder graph18_5.1 s18_5_12 18 reps18_5 :=
    close reps18_5 [x12,x11,x13,x28,x21,x22,x24,x47,x50,x31,x38,x45,x61,x34,x41,x52,x65,x37,x44] [895300936193532062284764642705607, 895300936476874051256944362160417, 895300936476874051256944362160327, 895300936193532062284764642705697] sub18_5 (by decide +kernel)
  theorem end18_5_13 : Remainder graph18_5.1 s18_5_13 18 reps18_5 :=
    close reps18_5 [x11,x12,x13,x28,x29,x21,x24,x47,x50,x31,x38,x45,x61,x34,x41,x52,x65,x36,x43,x44,x55,x30,x32,x39] [895300936476874051256944362160396, 895300936476874051256944362160394, 895300936476874051256944362160308, 895300936193532062284764642705627, 895300936476874051256944362160326, 895300936476874051256944362160320, 895300936476874051256944362160332, 895300936476874051256944362160345] sub18_5 (by decide +kernel)
  theorem end18_5_14 : Remainder graph18_5.1 s18_5_14 18 reps18_5 :=
    close reps18_5 [x14,x11,x28,x22,x24,x47,x50,x61,x34,x41,x52,x65,x37,x44,x55,x30] [895300936193532062284764642705605, 946151871716341401575525464670573, 895300936476874051256944362160395, 895300936193532062284764642705677] sub18_5 (by decide +kernel)
  theorem end18_5_15 : Remainder graph18_5.1 s18_5_15 18 reps18_5 :=
    close reps18_5 [x11,x14,x28,x29,x22,x47,x38,x45,x61,x34,x41,x52,x65,x36,x37,x44,x55,x30,x32] [895300936193532062284764642705604, 895300936193532062284764642705598, 946151871716341401575525464670568, 946151871716341401575525464670569, 895300936476874051256944362160309, 895300936193532062284764642705626] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_16 : Remainder graph18_5.1 s18_5_16 18 reps18_5 :=
    close reps18_5 [x14,x12,x13,x28,x29,x21,x22,x24,x47,x50,x61,x34,x41,x52,x65,x36,x43,x44,x30,x32] [946151871716341401575525464670567, 946151871716341401575525464670579, 946151871716341401575525464670574, 946151871716341401575525464670571, 946151871716341401575525464670578, 946151871716341401575525464670570] sub18_5 (by decide +kernel)
  theorem end18_5_17 : Remainder graph18_5.1 s18_5_17 18 reps18_5 :=
    close reps18_5 [x12,x14,x13,x28,x29,x21,x22,x24,x47,x31,x38,x45,x61,x34,x41,x52,x65,x37,x44,x55] [946151871999683390547705184125292, 946151871999683390547705184125296, 946151871999683390547705184125297, 946151871999683390547705184125295, 946151871716341401575525464670577, 946151871716341401575525464670572, 946151871716341401575525464670576, 946151871716341401575525464670575] sub18_5 (by decide +kernel)
  theorem end18_5_18 : Remainder graph18_5.1 s18_5_18 18 reps18_5 :=
    close reps18_5 [x54,x0,x1,x2,x58,x61,x11,x14,x17,x23,x24,x21,x45,x31,x56] [946151871999683390547705184125240, 946151871999683390547705184125246] sub18_5 (by decide +kernel)
  theorem end18_5_19 : Remainder graph18_5.1 s18_5_19 18 reps18_5 :=
    close reps18_5 [x2,x0,x1,x58,x61,x36,x11,x17,x24,x45,x46,x31,x51] [946151871999683390547705184125247, 946151871716341401575525464670527] sub18_5 (by decide +kernel)
  theorem end18_5_20 : Remainder graph18_5.1 s18_5_20 18 reps18_5 :=
    close reps18_5 [x58,x0,x1,x2,x54,x61,x11,x14,x17,x23,x25,x21,x45,x46,x31,x52] [946151871999683390547705184125243, 895300936193532062284764642705717] sub18_5 (by decide +kernel)
  theorem end18_5_21 : Remainder graph18_5.1 s18_5_21 18 reps18_5 :=
    close reps18_5 [x2,x0,x1,x54,x61,x36,x11,x17,x25,x45,x46,x31,x51] [946151871999683390547705184125248, 946151871716341401575525464670528] sub18_5 (by decide +kernel)
  theorem end18_5_22 : Remainder graph18_5.1 s18_5_22 18 reps18_5 :=
    close reps18_5 [x1,x0,x2,x54,x58,x11,x14,x17,x23,x24,x25,x45,x46,x52,x56] [946151871999683390547705184125244, 946151871999683390547705184125241] sub18_5 (by decide +kernel)
  theorem end18_5_23 : Remainder graph18_5.1 s18_5_23 18 reps18_5 :=
    close reps18_5 [x1,x0,x2,x58,x61,x36,x11,x14,x17,x23,x24,x25,x45,x46,x51,x52] [946151871999683390547705184125242, 895300936193532062284764642705722] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_24 : Remainder graph18_5.1 s18_5_24 18 reps18_5 :=
    close reps18_5 [x1,x0,x2,x54,x61,x36,x11,x14,x17,x23,x24,x25,x45,x46,x51,x56] [946151871999683390547705184125245, 946151871716341401575525464670529] sub18_5 (by decide +kernel)
  theorem end18_5_25 : Remainder graph18_5.1 s18_5_25 18 reps18_5 :=
    close reps18_5 [x17,x0,x1,x4,x54,x58,x61,x11,x14,x23] [] sub18_5 (by decide +kernel)
  theorem end18_5_26 : Remainder graph18_5.1 s18_5_26 18 reps18_5 :=
    close reps18_5 [x17,x0,x1,x4,x54,x58,x61,x11,x14,x23] [] sub18_5 (by decide +kernel)
  theorem end18_5_27 : Remainder graph18_5.1 s18_5_27 18 reps18_5 :=
    close reps18_5 [x4,x0,x1,x54,x61,x36,x11,x14,x17,x23,x45,x51,x56,x33] [895300936193532062284764642705730, 946151871999683390547705184125238] sub18_5 (by decide +kernel)
  theorem end18_5_28 : Remainder graph18_5.1 s18_5_28 18 reps18_5 :=
    close reps18_5 [x1,x0,x4,x54,x58,x11,x14,x17,x24,x25,x45] [] sub18_5 (by decide +kernel)
  theorem end18_5_29 : Remainder graph18_5.1 s18_5_29 18 reps18_5 :=
    close reps18_5 [x1,x0,x4,x54,x61,x36,x11,x14,x17,x24,x25,x21,x45,x46,x56] [946151871999683390547705184125234, 946151871999683390547705184125239] sub18_5 (by decide +kernel)
  theorem end18_5_30 : Remainder graph18_5.1 s18_5_30 18 reps18_5 :=
    close reps18_5 [x1,x0,x4,x54,x61,x36,x11,x14,x17,x23,x24,x51,x56,x33] [946151871999683390547705184125235, 946151871999683390547705184125236] sub18_5 (by decide +kernel)
  theorem end18_5_31 : Remainder graph18_5.1 s18_5_31 18 reps18_5 :=
    close reps18_5 [x4,x0,x2,x54,x61,x36,x11,x14,x17,x23,x24,x25,x21,x45,x46,x51,x56] [895300936476874051256944362160451, 946151871716341401575525464670531] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_32 : Remainder graph18_5.1 s18_5_32 18 reps18_5 :=
    close reps18_5 [x2,x0,x4,x54,x61,x36,x11,x14,x17,x24,x25,x21,x46,x51] [946151871999683390547705184125252, 946151871716341401575525464670532] sub18_5 (by decide +kernel)
  theorem end18_5_33 : Remainder graph18_5.1 s18_5_33 18 reps18_5 :=
    close reps18_5 [x11,x17,x28,x21,x22,x24,x47,x50,x31,x38,x45,x34,x41,x52,x65,x36,x43,x37,x44,x55] [946151871999683390547705184125401, 946151871999683390547705184125400, 946151871999683390547705184125398, 946151871999683390547705184125399, 946151871999683390547705184125396, 946151871999683390547705184125397, 946151871716341401575525464670681, 946151871716341401575525464670680, 946151871716341401575525464670678, 946151871716341401575525464670679, 946151871716341401575525464670676, 946151871716341401575525464670677] sub18_5 (by decide +kernel)
  theorem end18_5_34 : Remainder graph18_5.1 s18_5_34 18 reps18_5 :=
    close reps18_5 [x11,x17,x28,x29,x24,x47,x50,x31,x38,x45,x34,x52,x65,x36,x43,x44,x30,x39] [946151871716341401575525464670691, 946151871716341401575525464670690, 946151871716341401575525464670693, 946151871716341401575525464670692, 946151871716341401575525464670689, 946151871716341401575525464670688] sub18_5 (by decide +kernel)
  theorem end18_5_35 : Remainder graph18_5.1 s18_5_35 18 reps18_5 :=
    close reps18_5 [x11,x14,x28,x22,x24,x50,x38,x45,x34,x41,x52,x65,x36,x43,x54,x37] [946151871716341401575525464670687, 946151871716341401575525464670686, 946151871716341401575525464670685, 946151871716341401575525464670684, 946151871716341401575525464670683, 946151871716341401575525464670682] sub18_5 (by decide +kernel)
  theorem end18_5_36 : Remainder graph18_5.1 s18_5_36 18 reps18_5 :=
    close reps18_5 [x11] [] sub18_5 (by decide +kernel)
  theorem end18_5_37 : Remainder graph18_5.1 s18_5_37 18 reps18_5 :=
    close reps18_5 [x14,x17,x12,x28,x29,x21,x22,x24,x47,x50,x31,x34,x41,x65,x36,x43,x54,x44,x30,x39] [946151871716341401575525464670675, 946151871716341401575525464670669, 946151871716341401575525464670674, 946151871716341401575525464670668, 946151871716341401575525464670667, 946151871716341401575525464670665, 946151871716341401575525464670673, 946151871716341401575525464670671, 946151871716341401575525464670670, 946151871716341401575525464670664, 946151871716341401575525464670672, 946151871716341401575525464670666, 946151871716341401575525464670663, 946151871716341401575525464670661, 946151871716341401575525464670660, 946151871716341401575525464670662] sub18_5 (by decide +kernel)
end
private def u18_5_38x0 := Classify.Keys.row 8 0x07916925989a01203405b135
private def u18_5_38x1 := Classify.Keys.row 8 0x07916925989a01203405b138
private def u18_5_88x0 := Classify.Keys.row 8 0x05916927989a01203b047138
private def u18_5_88x1 := Classify.Keys.row 8 0x05916927989a01203b047148
private def u18_5_88x2 := Classify.Keys.row 8 0x05916927989a01203b047158
private def u18_5_107x0 := Classify.Keys.row 8 0x05912967989a01402703b138
private def u18_5_107x1 := Classify.Keys.row 8 0x05912967989a01402703b158
private def u18_5_107x2 := Classify.Keys.row 8 0x05912967989a01402703b168
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_5_38x0 : Remainder graph18_5.1 u18_5_38x0 18 reps18_5 :=
    close reps18_5 [x17,x47,x38,x21,x28,x29,x22,x24,x34,x36,x37,x65,x43,x54,x44,x55] [946151871999683390547705184125374, 946151871999683390547705184125375, 946151871999683390547705184125377, 946151871999683390547705184125376, 946151871999683390547705184125379, 946151871999683390547705184125378, 946151871999683390547705184125368, 946151871999683390547705184125369, 946151871999683390547705184125371, 946151871999683390547705184125370, 946151871999683390547705184125373, 946151871999683390547705184125372] sub18_5 (by decide +kernel)
  private theorem end18_5_38x1 : Remainder graph18_5.1 u18_5_38x1 18 reps18_5 :=
    close reps18_5 [x14,x47,x41,x21,x28,x29,x22,x24,x31,x36,x37,x65,x43,x54,x44,x55] [946151871716341401575525464670656, 946151871716341401575525464670658, 946151871716341401575525464670659, 946151871716341401575525464670654, 946151871716341401575525464670657, 946151871716341401575525464670655, 946151871716341401575525464670650, 946151871716341401575525464670652, 946151871716341401575525464670653, 946151871716341401575525464670648, 946151871716341401575525464670651, 946151871716341401575525464670649] sub18_5 (by decide +kernel)
  theorem end18_5_38 : Remainder graph18_5.1 s18_5_38 18 reps18_5 := by
    apply split_at [x12]
    have h : ends graph18_5.1 s18_5_38 [x12] = [u18_5_38x0,u18_5_38x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_5_38x0,List.forall_mem_cons.mpr ⟨end18_5_38x1,(by simp)⟩⟩
  theorem end18_5_39 : Remainder graph18_5.1 s18_5_39 18 reps18_5 :=
    close reps18_5 [x54,x0,x1,x2,x61,x11,x15,x17,x23,x45,x46,x33] [946151871716341401575525464670510] sub18_5 (by decide +kernel)
  theorem end18_5_40 : Remainder graph18_5.1 s18_5_40 18 reps18_5 :=
    close reps18_5 [x2,x0,x1,x58,x61,x36,x11,x17,x23,x45,x46,x47,x51] [946151871999683390547705184125231, 946151871716341401575525464670511] sub18_5 (by decide +kernel)
  theorem end18_5_41 : Remainder graph18_5.1 s18_5_41 18 reps18_5 :=
    close reps18_5 [x54,x0,x1,x2,x58,x61,x11,x15,x17,x23,x25,x21,x45,x46,x47] [946151871999683390547705184125224, 946151871716341401575525464670506] sub18_5 (by decide +kernel)
  theorem end18_5_42 : Remainder graph18_5.1 s18_5_42 18 reps18_5 :=
    close reps18_5 [x2,x0,x1,x54,x61,x11] [] sub18_5 (by decide +kernel)
  theorem end18_5_43 : Remainder graph18_5.1 s18_5_43 18 reps18_5 :=
    close reps18_5 [x54,x0,x1,x2,x58,x11,x15,x17,x23,x24,x25,x45,x46,x47,x33] [946151871999683390547705184125225, 895300936193532062284764642705708] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_44 : Remainder graph18_5.1 s18_5_44 18 reps18_5 :=
    close reps18_5 [x1,x0,x2,x58,x61,x36,x11,x15,x17,x23,x24,x25,x45,x46,x47,x51] [946151871999683390547705184125227, 895300936193532062284764642705707] sub18_5 (by decide +kernel)
  theorem end18_5_45 : Remainder graph18_5.1 s18_5_45 18 reps18_5 :=
    close reps18_5 [x54,x0,x1,x2,x61,x11,x15,x17] [] sub18_5 (by decide +kernel)
  theorem end18_5_46 : Remainder graph18_5.1 s18_5_46 18 reps18_5 :=
    close reps18_5 [x0,x1,x4,x54,x58,x61,x11,x15,x17,x23,x24,x21,x46,x47,x51,x33] [946151871999683390547705184125222, 895300936193532062284764642705702] sub18_5 (by decide +kernel)
  theorem end18_5_47 : Remainder graph18_5.1 s18_5_47 18 reps18_5 :=
    close reps18_5 [x0,x1,x4,x54,x58,x61,x11,x15,x17,x23,x25,x45] [] sub18_5 (by decide +kernel)
  theorem end18_5_48 : Remainder graph18_5.1 s18_5_48 18 reps18_5 :=
    close reps18_5 [x4,x0,x54,x61,x11,x15] [] sub18_5 (by decide +kernel)
  theorem end18_5_49 : Remainder graph18_5.1 s18_5_49 18 reps18_5 :=
    close reps18_5 [x4,x0,x54,x58,x15,x17,x24] [] sub18_5 (by decide +kernel)
  theorem end18_5_50 : Remainder graph18_5.1 s18_5_50 18 reps18_5 :=
    close reps18_5 [x4,x0,x54,x61,x15] [] sub18_5 (by decide +kernel)
  theorem end18_5_51 : Remainder graph18_5.1 s18_5_51 18 reps18_5 :=
    close reps18_5 [x0,x1,x4,x54,x61,x11,x15,x17,x23,x24,x25,x46,x47,x31,x51,x33] [946151871999683390547705184125223, 946151871999683390547705184125229, 946151871999683390547705184125232] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_52 : Remainder graph18_5.1 s18_5_52 18 reps18_5 :=
    close reps18_5 [x4,x0,x54,x61,x11,x15,x17] [] sub18_5 (by decide +kernel)
  theorem end18_5_53 : Remainder graph18_5.1 s18_5_53 18 reps18_5 :=
    close reps18_5 [x0,x4,x54,x61,x11,x15,x17,x23,x25,x21,x46,x51] [946151871999683390547705184125233, 946151871716341401575525464670513] sub18_5 (by decide +kernel)
  theorem end18_5_54 : Remainder graph18_5.1 s18_5_54 18 reps18_5 :=
    close reps18_5 [x11,x17,x23,x28,x47,x50,x34,x65,x36,x43,x54,x37,x44,x30,x32,x39] [946151871716341401575525464670645, 946151871716341401575525464670644, 946151871716341401575525464670646, 946151871716341401575525464670647] sub18_5 (by decide +kernel)
  theorem end18_5_55 : Remainder graph18_5.1 s18_5_55 18 reps18_5 :=
    close reps18_5 [x11,x17,x28,x29,x22,x47,x50,x31,x38,x45,x34,x41,x65,x36,x43,x54,x44,x55,x30,x32,x39] [946151871716341401575525464670640, 946151871716341401575525464670641, 946151871716341401575525464670642, 946151871716341401575525464670643, 946151871716341401575525464670639, 946151871716341401575525464670638] sub18_5 (by decide +kernel)
  theorem end18_5_56 : Remainder graph18_5.1 s18_5_56 18 reps18_5 :=
    close reps18_5 [x11] [] sub18_5 (by decide +kernel)
  theorem end18_5_57 : Remainder graph18_5.1 s18_5_57 18 reps18_5 :=
    close reps18_5 [x17,x12,x13,x23,x28,x29,x21,x22,x47,x50,x31,x45,x34,x41,x52,x65,x36,x43,x54,x44,x55,x30,x32,x39] [946151871716341401575525464670633, 946151871716341401575525464670632, 946151871716341401575525464670637, 946151871716341401575525464670636, 946151871716341401575525464670635, 946151871716341401575525464670634, 946151871716341401575525464670631, 946151871716341401575525464670630] sub18_5 (by decide +kernel)
  theorem end18_5_58 : Remainder graph18_5.1 s18_5_58 18 reps18_5 :=
    close reps18_5 [x12,x17,x13,x23,x28,x29,x21,x22,x47,x31,x38,x45,x34,x41,x52,x65,x36,x43,x54,x37,x44,x55] [946151871999683390547705184125348, 946151871999683390547705184125349, 946151871999683390547705184125346, 946151871999683390547705184125347, 946151871716341401575525464670628, 946151871716341401575525464670629, 946151871716341401575525464670627, 946151871716341401575525464670626] sub18_5 (by decide +kernel)
  theorem end18_5_59 : Remainder graph18_5.1 s18_5_59 18 reps18_5 :=
    close reps18_5 [x12,x17,x13,x23,x28,x21,x22,x24,x50,x31,x38,x45,x61,x34,x41,x52,x65,x37,x44] [895300936476874051256944362160385, 895300936476874051256944362160416, 895300936193532062284764642705665, 895300936193532062284764642705696] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_60 : Remainder graph18_5.1 s18_5_60 18 reps18_5 :=
    close reps18_5 [x17,x12,x13,x23,x28,x29,x21,x24,x50,x31,x38,x45,x61,x34,x41,x52,x65,x36,x43,x44,x55,x30,x32,x39] [895300936193532062284764642705695, 895300936193532062284764642705622, 895300936476874051256944362160383, 895300936476874051256944362160340, 895300936476874051256944362160381, 895300936193532062284764642705687, 895300936193532062284764642705688, 895300936476874051256944362160382] sub18_5 (by decide +kernel)
  theorem end18_5_61 : Remainder graph18_5.1 s18_5_61 18 reps18_5 :=
    close reps18_5 [x14,x17,x23,x28,x21,x22,x24,x50,x61,x41,x52,x65,x37,x44,x55,x30] [895300936476874051256944362160304, 895300936193532062284764642705664, 946151871716341401575525464670566, 895300936193532062284764642705582] sub18_5 (by decide +kernel)
  theorem end18_5_62 : Remainder graph18_5.1 s18_5_62 18 reps18_5 :=
    close reps18_5 [x14,x17,x28,x29,x21,x22,x24,x50,x31,x38,x45,x61,x34,x41,x52,x65,x36,x43,x44,x55,x30,x32] [946151871716341401575525464670561, 946151871716341401575525464670562, 895300936476874051256944362160299, 895300936476874051256944362160298, 946151871716341401575525464670563, 946151871716341401575525464670560, 946151871716341401575525464670565, 895300936476874051256944362160305, 895300936193532062284764642705576, 895300936193532062284764642705619] sub18_5 (by decide +kernel)
  theorem end18_5_63 : Remainder graph18_5.1 s18_5_63 18 reps18_5 :=
    close reps18_5 [x14,x17,x23,x28,x29,x22,x24,x31,x38,x45,x61,x34,x41,x52,x65,x36,x37,x44,x55,x30,x32] [946151871716341401575525464670556, 946151871716341401575525464670557, 895300936193532062284764642705580, 946151871716341401575525464670558, 946151871716341401575525464670559, 895300936193532062284764642705581, 946151871716341401575525464670564, 895300936193532062284764642705577, 895300936193532062284764642705583, 895300936193532062284764642705621] sub18_5 (by decide +kernel)
  theorem end18_5_64 : Remainder graph18_5.1 s18_5_64 18 reps18_5 :=
    close reps18_5 [x12,x17,x13,x23,x28,x21,x22,x24,x47,x50,x34,x41,x52,x65,x36,x43,x37,x44] [946151871999683390547705184125344, 946151871999683390547705184125345, 946151871716341401575525464670624, 946151871716341401575525464670625] sub18_5 (by decide +kernel)
  theorem end18_5_65 : Remainder graph18_5.1 s18_5_65 18 reps18_5 :=
    close reps18_5 [x17,x12,x13,x23,x28,x29,x21,x24,x47,x50,x31,x38,x34,x41,x52,x65,x36,x43,x44,x55,x30,x32,x39] [946151871716341401575525464670620, 946151871716341401575525464670621, 946151871716341401575525464670623, 946151871716341401575525464670622, 946151871716341401575525464670617, 946151871716341401575525464670616, 946151871716341401575525464670619, 946151871716341401575525464670618] sub18_5 (by decide +kernel)
  theorem end18_5_66 : Remainder graph18_5.1 s18_5_66 18 reps18_5 :=
    close reps18_5 [x14,x12,x23,x28,x21,x22,x24,x50,x34,x41,x52,x65,x36,x43,x54,x37,x44,x55] [946151871716341401575525464670615, 946151871716341401575525464670608, 946151871716341401575525464670609, 946151871716341401575525464670614] sub18_5 (by decide +kernel)
  theorem end18_5_67 : Remainder graph18_5.1 s18_5_67 18 reps18_5 :=
    close reps18_5 [x14,x17,x12,x28,x29,x21,x22,x24,x47,x50,x31,x34,x41,x52,x65,x36,x43,x54,x44,x55,x30,x32,x39] [946151871716341401575525464670603, 946151871716341401575525464670602, 946151871716341401575525464670595, 946151871716341401575525464670593, 946151871716341401575525464670597, 946151871716341401575525464670596, 946151871716341401575525464670601, 946151871716341401575525464670599, 946151871716341401575525464670598, 946151871716341401575525464670600, 946151871716341401575525464670594, 946151871716341401575525464670592, 946151871716341401575525464670613, 946151871716341401575525464670607, 946151871716341401575525464670612, 946151871716341401575525464670606] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_68 : Remainder graph18_5.1 s18_5_68 18 reps18_5 :=
    close reps18_5 [x14,x17,x12,x23,x28,x29,x22,x24,x47,x31,x34,x41,x52,x65,x36,x43,x54,x37,x44,x55,x30,x32,x39] [946151871716341401575525464670583, 946151871716341401575525464670582, 946151871716341401575525464670585, 946151871716341401575525464670584, 946151871716341401575525464670581, 946151871716341401575525464670580, 946151871716341401575525464670588, 946151871716341401575525464670589, 946151871716341401575525464670590, 946151871716341401575525464670591, 946151871716341401575525464670586, 946151871716341401575525464670587, 946151871716341401575525464670604, 946151871716341401575525464670605, 946151871716341401575525464670610, 946151871716341401575525464670611] sub18_5 (by decide +kernel)
  theorem end18_5_69 : Remainder graph18_5.1 s18_5_69 18 reps18_5 :=
    close reps18_5 [x0,x1,x2,x58,x61,x36,x11,x14,x15,x12,x23,x24,x21] [] sub18_5 (by decide +kernel)
  theorem end18_5_70 : Remainder graph18_5.1 s18_5_70 18 reps18_5 :=
    close reps18_5 [x2,x0,x1,x58,x61,x36,x11,x14,x15,x23,x24,x46,x47,x31,x51,x52] [946151871999683390547705184125131, 946151871999683390547705184125144, 946151871999683390547705184125130, 946151871999683390547705184125143, 946151871716341401575525464670410, 946151871716341401575525464670423, 946151871716341401575525464670411, 946151871716341401575525464670424] sub18_5 (by decide +kernel)
  theorem end18_5_71 : Remainder graph18_5.1 s18_5_71 18 reps18_5 :=
    close reps18_5 [x28,x0,x1,x2,x58,x11,x14,x15,x12,x23,x45,x46,x47,x51,x52,x33,x34] [895300936193532062284764642705599, 895300936193532062284764642705594] sub18_5 (by decide +kernel)
  theorem end18_5_72 : Remainder graph18_5.1 s18_5_72 18 reps18_5 :=
    close reps18_5 [x28,x0,x1,x2,x58,x11,x14,x15,x12,x24,x45,x46,x47,x51,x52,x33,x34] [895300936193532062284764642705603, 895300936193532062284764642705592] sub18_5 (by decide +kernel)
  theorem end18_5_73 : Remainder graph18_5.1 s18_5_73 18 reps18_5 :=
    close reps18_5 [x28] [] sub18_5 (by decide +kernel)
  theorem end18_5_74 : Remainder graph18_5.1 s18_5_74 18 reps18_5 :=
    close reps18_5 [x6,x0,x28,x58,x14,x15,x12,x23,x45,x47,x51,x52,x34] [895300936193532062284764642705596, 946151871999683390547705184125116] sub18_5 (by decide +kernel)
  theorem end18_5_75 : Remainder graph18_5.1 s18_5_75 18 reps18_5 :=
    close reps18_5 [x6,x0,x28,x61,x14,x15,x12,x23,x46,x51,x52] [946151871999683390547705184125113] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_76 : Remainder graph18_5.1 s18_5_76 18 reps18_5 :=
    close reps18_5 [x6,x0,x28,x58,x14,x15,x12,x24,x45,x46,x47,x52,x34] [895300936193532062284764642705597, 946151871999683390547705184125117] sub18_5 (by decide +kernel)
  theorem end18_5_77 : Remainder graph18_5.1 s18_5_77 18 reps18_5 :=
    close reps18_5 [x6,x0,x28,x61,x14,x15,x12,x24,x46,x47,x31,x51] [946151871999683390547705184125115] sub18_5 (by decide +kernel)
  theorem end18_5_78 : Remainder graph18_5.1 s18_5_78 18 reps18_5 :=
    close reps18_5 [x1,x6,x28,x61,x14,x15,x23] [] sub18_5 (by decide +kernel)
  theorem end18_5_79 : Remainder graph18_5.1 s18_5_79 18 reps18_5 :=
    close reps18_5 [x0,x6,x28,x61,x11,x14,x15,x23,x24] [] sub18_5 (by decide +kernel)
  theorem end18_5_80 : Remainder graph18_5.1 s18_5_80 18 reps18_5 :=
    close reps18_5 [x0,x6,x28,x61,x11,x14,x15,x23,x24,x46,x47,x31,x51,x52] [946151871999683390547705184125219, 946151871999683390547705184125221, 946151871716341401575525464670499, 946151871716341401575525464670501] sub18_5 (by decide +kernel)
  theorem end18_5_81 : Remainder graph18_5.1 s18_5_81 18 reps18_5 :=
    close reps18_5 [x11,x12,x14,x25,x28,x56,x59,x61,x34,x41,x47,x65,x37,x44,x30,x38] [946151871716341401575525464670498, 895300936476874051256944362160231, 946151871716341401575525464670500, 895300936193532062284764642705512] sub18_5 (by decide +kernel)
  theorem end18_5_82 : Remainder graph18_5.1 s18_5_82 18 reps18_5 :=
    close reps18_5 [x11,x12,x14,x28,x29,x21,x22,x56,x59,x33,x40,x46,x61,x34,x41,x47,x65,x36,x43,x44,x50,x30,x38] [946151871716341401575525464670468, 946151871716341401575525464670469, 946151871716341401575525464670467, 946151871716341401575525464670466, 946151871716341401575525464670472, 946151871716341401575525464670473, 946151871716341401575525464670471, 946151871716341401575525464670470] sub18_5 (by decide +kernel)
  theorem end18_5_83 : Remainder graph18_5.1 s18_5_83 18 reps18_5 :=
    close reps18_5 [x11,x12,x25,x28,x56,x33,x46,x61,x34,x41,x47,x36,x43,x37,x44,x50] [946151871716341401575525464670409, 946151871716341401575525464670408] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_84 : Remainder graph18_5.1 s18_5_84 18 reps18_5 :=
    close reps18_5 [x12,x13,x14,x25,x28,x29,x21,x22,x56,x59,x33,x46,x61,x34,x41,x47,x65,x36,x43,x44,x50] [946151871716341401575525464670390, 946151871716341401575525464670391, 946151871716341401575525464670401, 946151871716341401575525464670402] sub18_5 (by decide +kernel)
  theorem end18_5_85 : Remainder graph18_5.1 s18_5_85 18 reps18_5 :=
    close reps18_5 [x12,x13,x25,x28,x29,x21,x22,x56,x33,x40,x46,x61,x34,x41,x47,x65,x37,x44] [946151871999683390547705184125106, 946151871999683390547705184125107, 946151871716341401575525464670386, 946151871716341401575525464670387] sub18_5 (by decide +kernel)
  theorem end18_5_86 : Remainder graph18_5.1 s18_5_86 18 reps18_5 :=
    close reps18_5 [x11,x17,x28,x21,x22,x23,x56,x58,x59,x40,x46,x34,x41,x47,x65,x36,x37,x44,x50,x30,x31] [946151871716341401575525464670485, 946151871716341401575525464670486, 946151871716341401575525464670484, 946151871716341401575525464670483, 946151871716341401575525464670491, 946151871716341401575525464670492, 946151871716341401575525464670494, 946151871716341401575525464670493, 946151871716341401575525464670490, 946151871716341401575525464670489] sub18_5 (by decide +kernel)
  theorem end18_5_87 : Remainder graph18_5.1 s18_5_87 18 reps18_5 :=
    close reps18_5 [x11,x17,x28,x29,x22,x56,x58,x33,x40,x46,x41,x47,x65,x36,x37,x44,x50,x30,x31] [946151871716341401575525464670415, 946151871716341401575525464670416, 946151871716341401575525464670417, 946151871716341401575525464670418, 946151871716341401575525464670414, 946151871716341401575525464670413] sub18_5 (by decide +kernel)
  private theorem end18_5_88x0 : Remainder graph18_5.1 u18_5_88x0 18 reps18_5 :=
    close reps18_5 [x13,x56,x41,x21,x28,x29,x22,x23,x33,x36,x30,x31,x58,x59,x65,x50] [946151871716341401575525464670370, 946151871716341401575525464670371] sub18_5 (by decide +kernel)
  private theorem end18_5_88x1 : Remainder graph18_5.1 u18_5_88x1 18 reps18_5 :=
    close reps18_5 [x12,x56,x34,x47,x22,x28,x29,x21,x23,x43,x44,x30,x38,x58,x59] [946151871716341401575525464670375, 946151871716341401575525464670374, 946151871716341401575525464670373, 946151871716341401575525464670372] sub18_5 (by decide +kernel)
  private theorem end18_5_88x2 : Remainder graph18_5.1 u18_5_88x2 18 reps18_5 :=
    close reps18_5 [x12,x56,x34,x41,x23,x28,x29,x21,x22,x46,x50,x31,x38,x58,x65,x36] [946151871716341401575525464670369, 946151871716341401575525464670368] sub18_5 (by decide +kernel)
  theorem end18_5_88 : Remainder graph18_5.1 s18_5_88 18 reps18_5 := by
    apply split_at [x17]
    have h : ends graph18_5.1 s18_5_88 [x17] = [u18_5_88x0,u18_5_88x1,u18_5_88x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_5_88x0,List.forall_mem_cons.mpr ⟨end18_5_88x1,List.forall_mem_cons.mpr ⟨end18_5_88x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_89 : Remainder graph18_5.1 s18_5_89 18 reps18_5 :=
    close reps18_5 [x12,x17,x13,x28,x29,x21,x22,x23,x56,x58,x33,x40,x46,x34,x41,x47,x65,x37,x44,x50] [946151871999683390547705184125087, 946151871999683390547705184125085, 946151871999683390547705184125086, 946151871999683390547705184125084, 946151871716341401575525464670365, 946151871716341401575525464670366, 946151871716341401575525464670367, 946151871716341401575525464670364] sub18_5 (by decide +kernel)
  theorem end18_5_90 : Remainder graph18_5.1 s18_5_90 18 reps18_5 :=
    close reps18_5 [x0,x1,x58,x61,x14,x15,x17,x23,x24,x25,x45,x46,x47] [] sub18_5 (by decide +kernel)
  theorem end18_5_91 : Remainder graph18_5.1 s18_5_91 18 reps18_5 :=
    close reps18_5 [x0,x1,x58,x61,x14,x15,x23,x24,x46,x47,x31,x51,x52] [946151871999683390547705184125151, 895300936193532062284764642705631, 946151871716341401575525464670431, 895300936476874051256944362160351] sub18_5 (by decide +kernel)
  theorem end18_5_92 : Remainder graph18_5.1 s18_5_92 18 reps18_5 :=
    close reps18_5 [x61,x0,x1,x28,x14,x15,x17,x23,x45,x52,x33] [946151871999683390547705184125159] sub18_5 (by decide +kernel)
  theorem end18_5_93 : Remainder graph18_5.1 s18_5_93 18 reps18_5 :=
    close reps18_5 [x61,x0,x1,x28,x14,x15,x17,x24,x45,x47,x33] [946151871999683390547705184125150] sub18_5 (by decide +kernel)
  theorem end18_5_94 : Remainder graph18_5.1 s18_5_94 18 reps18_5 :=
    close reps18_5 [x1,x0,x28,x61,x14,x15,x23] [] sub18_5 (by decide +kernel)
  theorem end18_5_95 : Remainder graph18_5.1 s18_5_95 18 reps18_5 :=
    close reps18_5 [x0,x1] [] sub18_5 (by decide +kernel)
  theorem end18_5_96 : Remainder graph18_5.1 s18_5_96 18 reps18_5 :=
    close reps18_5 [x0,x1,x28,x58] [] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_97 : Remainder graph18_5.1 s18_5_97 18 reps18_5 :=
    close reps18_5 [x0,x1,x28,x61,x14,x15,x17,x23,x45,x52,x33] [946151871999683390547705184125172] sub18_5 (by decide +kernel)
  theorem end18_5_98 : Remainder graph18_5.1 s18_5_98 18 reps18_5 :=
    close reps18_5 [x0,x1,x28,x58] [] sub18_5 (by decide +kernel)
  theorem end18_5_99 : Remainder graph18_5.1 s18_5_99 18 reps18_5 :=
    close reps18_5 [x0,x1,x28,x61,x14,x15,x17,x24,x45,x47,x33] [946151871999683390547705184125167] sub18_5 (by decide +kernel)
  theorem end18_5_100 : Remainder graph18_5.1 s18_5_100 18 reps18_5 :=
    close reps18_5 [x0,x1,x28,x61,x14,x15,x23] [] sub18_5 (by decide +kernel)
  theorem end18_5_101 : Remainder graph18_5.1 s18_5_101 18 reps18_5 :=
    close reps18_5 [x0,x6,x28,x61,x14,x15,x17,x23,x24,x25,x45,x46,x47] [] sub18_5 (by decide +kernel)
  theorem end18_5_102 : Remainder graph18_5.1 s18_5_102 18 reps18_5 :=
    close reps18_5 [x0,x6,x28,x61,x14,x15,x23,x24,x46,x47,x31,x51,x52] [946151871999683390547705184125200, 895300936193532062284764642705680, 946151871716341401575525464670480, 895300936476874051256944362160400] sub18_5 (by decide +kernel)
  theorem end18_5_103 : Remainder graph18_5.1 s18_5_103 18 reps18_5 :=
    close reps18_5 [x17,x12,x14,x25,x28,x21,x22,x23,x56,x59,x61,x65,x37,x44,x30,x38] [895300936193532062284764642705550, 895300936193532062284764642705537, 895300936476874051256944362160259, 895300936476874051256944362160228] sub18_5 (by decide +kernel)
  theorem end18_5_104 : Remainder graph18_5.1 s18_5_104 18 reps18_5 :=
    close reps18_5 [x17,x12,x14,x28,x29,x21,x22,x23,x56,x59,x33,x40,x46,x61,x65,x36,x43,x44,x30,x38] [946151871716341401575525464670460, 946151871716341401575525464670459, 946151871716341401575525464670455, 946151871716341401575525464670454, 946151871716341401575525464670451, 946151871716341401575525464670450] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_105 : Remainder graph18_5.1 s18_5_105 18 reps18_5 :=
    close reps18_5 [x17,x12,x14,x25,x28,x29,x22,x23,x56,x33,x40,x46,x61,x65,x36,x43,x37,x44,x50,x30,x38] [946151871716341401575525464670444, 946151871716341401575525464670441, 946151871716341401575525464670435, 946151871716341401575525464670436, 946151871716341401575525464670438, 946151871716341401575525464670437] sub18_5 (by decide +kernel)
  theorem end18_5_106 : Remainder graph18_5.1 s18_5_106 18 reps18_5 :=
    close reps18_5 [x56,x17,x12,x14,x25,x28,x21,x22,x23,x58,x59,x34,x41,x47,x65,x36,x43,x37,x44,x50] [946151871716341401575525464670482, 946151871716341401575525464670481, 946151871716341401575525464670479, 946151871716341401575525464670478] sub18_5 (by decide +kernel)
  private theorem end18_5_107x0 : Remainder graph18_5.1 u18_5_107x0 18 reps18_5 :=
    close reps18_5 [x14,x56,x41,x47,x21,x28,x29,x22,x23,x33,x36,x30,x31,x58,x59,x65,x44] [946151871716341401575525464670457, 946151871716341401575525464670458] sub18_5 (by decide +kernel)
  private theorem end18_5_107x1 : Remainder graph18_5.1 u18_5_107x1 18 reps18_5 :=
    close reps18_5 [x12,x56,x34,x41,x23,x28,x29,x21,x22,x46,x50,x31,x38,x58,x65,x36] [946151871716341401575525464670453, 946151871716341401575525464670456] sub18_5 (by decide +kernel)
  private theorem end18_5_107x2 : Remainder graph18_5.1 u18_5_107x2 18 reps18_5 :=
    close reps18_5 [x12,x56,x34,x41,x24,x28,x29,x21,x22,x54,x55,x32,x39,x58,x59] [946151871716341401575525464670446, 946151871716341401575525464670445, 946151871716341401575525464670449, 946151871716341401575525464670448] sub18_5 (by decide +kernel)
  theorem end18_5_107 : Remainder graph18_5.1 s18_5_107 18 reps18_5 := by
    apply split_at [x17]
    have h : ends graph18_5.1 s18_5_107 [x17] = [u18_5_107x0,u18_5_107x1,u18_5_107x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_5_107x0,List.forall_mem_cons.mpr ⟨end18_5_107x1,List.forall_mem_cons.mpr ⟨end18_5_107x2,(by simp)⟩⟩⟩
  theorem end18_5_108 : Remainder graph18_5.1 s18_5_108 18 reps18_5 :=
    close reps18_5 [x17,x12,x14,x25,x28,x29,x22,x23,x56,x58,x33,x40,x34,x41,x47,x65,x36,x43,x37,x44,x50,x30,x38] [946151871716341401575525464670443, 946151871716341401575525464670442, 946151871716341401575525464670434, 946151871716341401575525464670440, 946151871716341401575525464670433, 946151871716341401575525464670432, 946151871716341401575525464670429, 946151871716341401575525464670428] sub18_5 (by decide +kernel)
  theorem end18_5_109 : Remainder graph18_5.1 s18_5_109 18 reps18_5 :=
    close reps18_5 [x4,x0,x2,x54,x61,x36,x11,x14,x15,x12] [] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_110 : Remainder graph18_5.1 s18_5_110 18 reps18_5 :=
    close reps18_5 [x28,x0,x4,x2,x54,x11,x14,x15,x23,x25,x46,x47,x51,x56,x34] [946151871716341401575525464670276, 946151871999683390547705184125083] sub18_5 (by decide +kernel)
  theorem end18_5_111 : Remainder graph18_5.1 s18_5_111 18 reps18_5 :=
    close reps18_5 [x28,x0,x4,x2,x54,x61,x11,x14,x15,x12,x25,x46,x47,x31,x51] [895300936193532062284764642705544] sub18_5 (by decide +kernel)
  theorem end18_5_112 : Remainder graph18_5.1 s18_5_112 18 reps18_5 :=
    close reps18_5 [x2,x0,x4,x28,x61,x11,x14] [] sub18_5 (by decide +kernel)
  theorem end18_5_113 : Remainder graph18_5.1 s18_5_113 18 reps18_5 :=
    close reps18_5 [x28,x0,x4,x2,x61,x11,x14,x15,x12,x24,x46,x52,x33] [946151871999683390547705184124997] sub18_5 (by decide +kernel)
  theorem end18_5_114 : Remainder graph18_5.1 s18_5_114 18 reps18_5 :=
    close reps18_5 [x0,x6,x28,x54,x61,x11,x14,x15,x23,x24,x21,x46,x47,x31,x51,x34] [946151871999683390547705184125051, 946151871716341401575525464670313] sub18_5 (by decide +kernel)
  theorem end18_5_115 : Remainder graph18_5.1 s18_5_115 18 reps18_5 :=
    close reps18_5 [x0,x6,x28,x61,x11,x14,x15,x23,x24,x46,x47,x31,x51,x52] [946151871999683390547705184125034, 946151871999683390547705184125052, 946151871716341401575525464670314, 946151871716341401575525464670332] sub18_5 (by decide +kernel)
  theorem end18_5_116 : Remainder graph18_5.1 s18_5_116 18 reps18_5 :=
    close reps18_5 [x6,x0,x28,x54,x11,x14,x15,x25] [] sub18_5 (by decide +kernel)
  theorem end18_5_117 : Remainder graph18_5.1 s18_5_117 18 reps18_5 :=
    close reps18_5 [x28,x0,x6,x61,x11,x14,x15,x25,x46,x31,x52] [946151871999683390547705184125029] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_118 : Remainder graph18_5.1 s18_5_118 18 reps18_5 :=
    close reps18_5 [x6,x0,x28,x61,x11,x14,x15,x23,x24,x46,x47,x31,x51,x52,x32] [946151871999683390547705184125030, 895300936193532062284764642705510] sub18_5 (by decide +kernel)
  theorem end18_5_119 : Remainder graph18_5.1 s18_5_119 18 reps18_5 :=
    close reps18_5 [x6,x0,x28,x54,x11,x15,x23] [] sub18_5 (by decide +kernel)
  theorem end18_5_120 : Remainder graph18_5.1 s18_5_120 18 reps18_5 :=
    close reps18_5 [x0,x4,x6,x28,x54,x61,x11,x14,x15,x12,x24,x25,x46,x47,x31,x52,x32,x56] [946151871999683390547705184125067, 895300936193532062284764642705547] sub18_5 (by decide +kernel)
  theorem end18_5_121 : Remainder graph18_5.1 s18_5_121 18 reps18_5 :=
    close reps18_5 [x4,x0,x2,x54,x61,x36,x11,x14,x17,x23,x24,x25,x21,x45,x46,x51,x56] [895300936476874051256944362160212, 946151871716341401575525464670292] sub18_5 (by decide +kernel)
  theorem end18_5_122 : Remainder graph18_5.1 s18_5_122 18 reps18_5 :=
    close reps18_5 [x2,x0,x4,x54,x61,x36,x11,x14,x17,x24,x25,x21,x46,x51] [946151871999683390547705184125010, 946151871716341401575525464670290] sub18_5 (by decide +kernel)
  theorem end18_5_123 : Remainder graph18_5.1 s18_5_123 18 reps18_5 :=
    close reps18_5 [x28,x0,x4,x2,x54,x11,x14,x17,x23,x25,x45,x51,x32,x56] [946151871716341401575525464670293, 946151871999683390547705184125077] sub18_5 (by decide +kernel)
  theorem end18_5_124 : Remainder graph18_5.1 s18_5_124 18 reps18_5 :=
    close reps18_5 [x28,x0,x4,x2,x54,x61,x11,x14,x17,x24,x25,x45,x46,x31,x51,x56] [946151871999683390547705184125078, 895300936193532062284764642705546] sub18_5 (by decide +kernel)
  theorem end18_5_125 : Remainder graph18_5.1 s18_5_125 18 reps18_5 :=
    close reps18_5 [x2,x0,x4,x28,x61,x11,x14] [] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_126 : Remainder graph18_5.1 s18_5_126 18 reps18_5 :=
    close reps18_5 [x28,x0,x4,x2,x61,x11,x14,x17,x25,x46,x51,x32] [946151871716341401575525464670291] sub18_5 (by decide +kernel)
  theorem end18_5_127 : Remainder graph18_5.1 s18_5_127 18 reps18_5 :=
    close reps18_5 [x28,x0,x4,x2,x61,x11,x17] [] sub18_5 (by decide +kernel)
  theorem end18_5_128 : Remainder graph18_5.1 s18_5_128 18 reps18_5 :=
    close reps18_5 [x0,x6,x28,x54,x61,x11,x14,x17,x24,x21,x45,x46,x31,x51,x56] [946151871999683390547705184125035, 946151871716341401575525464670316, 946151871716341401575525464670323] sub18_5 (by decide +kernel)
  theorem end18_5_129 : Remainder graph18_5.1 s18_5_129 18 reps18_5 :=
    close reps18_5 [x0,x6,x28,x61,x11,x14,x17,x24,x45,x46,x31,x51] [946151871999683390547705184125044, 946151871716341401575525464670324] sub18_5 (by decide +kernel)
  theorem end18_5_130 : Remainder graph18_5.1 s18_5_130 18 reps18_5 :=
    close reps18_5 [x6,x0,x28,x54,x11,x14,x17,x25] [] sub18_5 (by decide +kernel)
  theorem end18_5_131 : Remainder graph18_5.1 s18_5_131 18 reps18_5 :=
    close reps18_5 [x28,x0,x6,x61,x11,x14,x17,x25] [] sub18_5 (by decide +kernel)
  theorem end18_5_132 : Remainder graph18_5.1 s18_5_132 18 reps18_5 :=
    close reps18_5 [x6,x0,x28,x61,x11,x17] [] sub18_5 (by decide +kernel)
  theorem end18_5_133 : Remainder graph18_5.1 s18_5_133 18 reps18_5 :=
    close reps18_5 [x0,x4,x6,x28,x54,x61,x11,x14,x17,x23,x24,x46,x31,x51,x32,x56] [946151871999683390547705184125065, 895300936193532062284764642705545] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_134 : Remainder graph18_5.1 s18_5_134 18 reps18_5 :=
    close reps18_5 [x6,x0,x28,x54,x11,x17,x23] [] sub18_5 (by decide +kernel)
  theorem end18_5_135 : Remainder graph18_5.1 s18_5_135 18 reps18_5 :=
    close reps18_5 [x0,x4,x6,x28,x54,x61,x11,x14,x17,x24,x25] [] sub18_5 (by decide +kernel)
  theorem end18_5_136 : Remainder graph18_5.1 s18_5_136 18 reps18_5 :=
    close reps18_5 [x17,x11,x47,x50,x23,x31,x38,x56,x58,x59,x25,x65,x28,x36,x44,x22,x30] [946151871716341401575525464670354, 946151871716341401575525464670353, 946151871716341401575525464670360, 946151871716341401575525464670359, 946151871716341401575525464670361, 946151871716341401575525464670362] sub18_5 (by decide +kernel)
  theorem end18_5_137 : Remainder graph18_5.1 s18_5_137 18 reps18_5 :=
    close reps18_5 [x17,x11,x47,x50,x23,x31,x38,x56,x58,x25,x33,x40,x65,x28,x36,x43,x29,x37,x44] [946151871716341401575525464670352, 946151871716341401575525464670351, 946151871716341401575525464670356, 946151871716341401575525464670355, 946151871999683390547705184125072, 946151871999683390547705184125071, 946151871999683390547705184125076, 946151871999683390547705184125075] sub18_5 (by decide +kernel)
  theorem end18_5_138 : Remainder graph18_5.1 s18_5_138 18 reps18_5 :=
    close reps18_5 [x17,x14,x11,x47,x23,x31,x56,x58,x59,x25,x34,x65,x28,x36,x43,x29,x37,x44,x21,x22] [946151871716341401575525464670326, 946151871716341401575525464670329, 946151871716341401575525464670325, 946151871716341401575525464670327, 946151871716341401575525464670328, 946151871716341401575525464670330, 946151871716341401575525464670321, 946151871716341401575525464670318, 946151871716341401575525464670319, 946151871716341401575525464670317, 946151871716341401575525464670322, 946151871716341401575525464670320, 946151871716341401575525464670301, 946151871716341401575525464670300, 946151871716341401575525464670303, 946151871716341401575525464670302] sub18_5 (by decide +kernel)
  theorem end18_5_139 : Remainder graph18_5.1 s18_5_139 18 reps18_5 :=
    close reps18_5 [x14,x17,x11,x47,x50,x23,x38,x56,x58,x25,x33,x40,x34,x41,x65,x28,x36,x43,x29,x37,x21,x22,x30] [946151871716341401575525464670281, 946151871716341401575525464670279, 946151871716341401575525464670280, 946151871716341401575525464670282, 946151871716341401575525464670278, 946151871716341401575525464670283, 946151871716341401575525464670285, 946151871716341401575525464670287, 946151871716341401575525464670284, 946151871716341401575525464670289, 946151871716341401575525464670286, 946151871716341401575525464670288, 946151871716341401575525464670271, 946151871716341401575525464670270, 946151871716341401575525464670269, 946151871716341401575525464670268, 946151871716341401575525464670266, 946151871716341401575525464670267] sub18_5 (by decide +kernel)
  theorem end18_5_140 : Remainder graph18_5.1 s18_5_140 18 reps18_5 :=
    close reps18_5 [x4,x0,x54,x61,x11,x15,x17] [] sub18_5 (by decide +kernel)
  theorem end18_5_141 : Remainder graph18_5.1 s18_5_141 18 reps18_5 :=
    close reps18_5 [x0,x4,x54,x61,x11,x15,x17,x23,x25,x21,x46,x51] [946151871999683390547705184125014, 946151871716341401575525464670294] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_142 : Remainder graph18_5.1 s18_5_142 18 reps18_5 :=
    close reps18_5 [x4,x0,x28,x54] [] sub18_5 (by decide +kernel)
  theorem end18_5_143 : Remainder graph18_5.1 s18_5_143 18 reps18_5 :=
    close reps18_5 [x54,x0,x4,x61,x11,x15] [] sub18_5 (by decide +kernel)
  theorem end18_5_144 : Remainder graph18_5.1 s18_5_144 18 reps18_5 :=
    close reps18_5 [x0,x4,x28,x61,x11,x15,x17,x25,x45,x46,x47,x51] [946151871999683390547705184125019, 946151871716341401575525464670299] sub18_5 (by decide +kernel)
  theorem end18_5_145 : Remainder graph18_5.1 s18_5_145 18 reps18_5 :=
    close reps18_5 [x28,x0,x4,x61,x11,x15] [] sub18_5 (by decide +kernel)
  theorem end18_5_146 : Remainder graph18_5.1 s18_5_146 18 reps18_5 :=
    close reps18_5 [x4,x0,x28,x61,x11,x17] [] sub18_5 (by decide +kernel)
  theorem end18_5_147 : Remainder graph18_5.1 s18_5_147 18 reps18_5 :=
    close reps18_5 [x54,x0,x6,x61,x11,x15] [] sub18_5 (by decide +kernel)
  theorem end18_5_148 : Remainder graph18_5.1 s18_5_148 18 reps18_5 :=
    close reps18_5 [x0,x6,x28,x61,x11,x15,x17,x23,x45,x46,x47,x51] [946151871999683390547705184125053, 946151871716341401575525464670333] sub18_5 (by decide +kernel)
  theorem end18_5_149 : Remainder graph18_5.1 s18_5_149 18 reps18_5 :=
    close reps18_5 [x6,x0,x28,x54] [] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_150 : Remainder graph18_5.1 s18_5_150 18 reps18_5 :=
    close reps18_5 [x28,x0,x6,x61,x11,x15] [] sub18_5 (by decide +kernel)
  theorem end18_5_151 : Remainder graph18_5.1 s18_5_151 18 reps18_5 :=
    close reps18_5 [x6,x0,x28,x61,x11,x17] [] sub18_5 (by decide +kernel)
  theorem end18_5_152 : Remainder graph18_5.1 s18_5_152 18 reps18_5 :=
    close reps18_5 [x0,x4,x28,x54,x61,x11,x15] [] sub18_5 (by decide +kernel)
  theorem end18_5_153 : Remainder graph18_5.1 s18_5_153 18 reps18_5 :=
    close reps18_5 [x0,x4] [] sub18_5 (by decide +kernel)
  theorem end18_5_154 : Remainder graph18_5.1 s18_5_154 18 reps18_5 :=
    close reps18_5 [x0,x4,x28,x54,x61,x11,x15] [] sub18_5 (by decide +kernel)
  theorem end18_5_155 : Remainder graph18_5.1 s18_5_155 18 reps18_5 :=
    close reps18_5 [x17,x11,x47,x50,x23,x31,x38,x56,x58,x59,x25,x65,x28,x36,x44,x22,x30] [946151871716341401575525464670349, 946151871716341401575525464670348, 946151871716341401575525464670343, 946151871716341401575525464670342, 946151871716341401575525464670340, 946151871716341401575525464670341] sub18_5 (by decide +kernel)
  theorem end18_5_156 : Remainder graph18_5.1 s18_5_156 18 reps18_5 :=
    close reps18_5 [x17,x11,x46,x47,x23,x31,x38,x56,x58,x59,x25,x34,x41,x65,x28,x36,x43,x29,x37,x44] [946151871716341401575525464670338, 946151871716341401575525464670336, 946151871716341401575525464670335, 946151871716341401575525464670334, 946151871716341401575525464670306, 946151871716341401575525464670307, 946151871716341401575525464670305, 946151871716341401575525464670304] sub18_5 (by decide +kernel)
  theorem end18_5_157 : Remainder graph18_5.1 s18_5_157 18 reps18_5 :=
    close reps18_5 [x17,x11,x46,x47,x50,x23,x38,x56,x58,x25,x33,x34,x41,x65,x28,x36,x43,x29,x37,x21,x22,x30] [946151871716341401575525464670297, 946151871716341401575525464670298, 946151871716341401575525464670296, 946151871716341401575525464670295, 946151871716341401575525464670272, 946151871716341401575525464670273, 946151871716341401575525464670275, 946151871716341401575525464670274] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_158 : Remainder graph18_5.1 s18_5_158 18 reps18_5 :=
    close reps18_5 [x4,x1,x2,x54,x58,x36,x11,x14,x15,x17,x12,x23,x24,x21] [] sub18_5 (by decide +kernel)
  theorem end18_5_159 : Remainder graph18_5.1 s18_5_159 18 reps18_5 :=
    close reps18_5 [x28,x1,x4,x2,x54,x11,x14,x15,x46,x52,x56] [946151871999683390547705184124933] sub18_5 (by decide +kernel)
  theorem end18_5_160 : Remainder graph18_5.1 s18_5_160 18 reps18_5 :=
    close reps18_5 [x1,x4,x28,x54,x58,x11,x14,x15,x17,x12,x46,x51,x52,x56,x33,x34] [946151871999683390547705184124979, 946151871999683390547705184124971, 946151871999683390547705184124936, 946151871999683390547705184124941, 946151871716341401575525464670217] sub18_5 (by decide +kernel)
  theorem end18_5_161 : Remainder graph18_5.1 s18_5_161 18 reps18_5 :=
    close reps18_5 [x1,x4,x28,x58,x11,x14,x17,x12,x46,x51,x52] [946151871999683390547705184124980, 946151871716341401575525464670260] sub18_5 (by decide +kernel)
  theorem end18_5_162 : Remainder graph18_5.1 s18_5_162 18 reps18_5 :=
    close reps18_5 [x28,x1,x2,x58,x11,x14,x17,x12,x46,x51,x52] [895300936193532062284764642705461] sub18_5 (by decide +kernel)
  theorem end18_5_163 : Remainder graph18_5.1 s18_5_163 18 reps18_5 :=
    close reps18_5 [x6,x1,x28] [] sub18_5 (by decide +kernel)
  theorem end18_5_164 : Remainder graph18_5.1 s18_5_164 18 reps18_5 :=
    close reps18_5 [x1,x6,x28,x54,x11,x15,x17,x12,x46,x47,x31,x51] [946151871999683390547705184124966, 946151871716341401575525464670246] sub18_5 (by decide +kernel)
  theorem end18_5_165 : Remainder graph18_5.1 s18_5_165 18 reps18_5 :=
    close reps18_5 [x1,x6,x28,x58] [] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_166 : Remainder graph18_5.1 s18_5_166 18 reps18_5 :=
    close reps18_5 [x1,x6,x28] [] sub18_5 (by decide +kernel)
  theorem end18_5_167 : Remainder graph18_5.1 s18_5_167 18 reps18_5 :=
    close reps18_5 [x1,x6,x28,x36,x11,x15,x17,x12,x46,x47,x31,x51] [946151871999683390547705184124967] sub18_5 (by decide +kernel)
  theorem end18_5_168 : Remainder graph18_5.1 s18_5_168 18 reps18_5 :=
    close reps18_5 [x6,x1,x28,x54,x11,x14,x15,x47,x31,x52,x32,x56] [946151871999683390547705184124931, 895300936193532062284764642705411] sub18_5 (by decide +kernel)
  theorem end18_5_169 : Remainder graph18_5.1 s18_5_169 18 reps18_5 :=
    close reps18_5 [x1,x4,x6,x28,x54,x11,x14,x15,x17,x12,x46,x47,x51,x56,x33,x34] [946151871999683390547705184124968, 946151871999683390547705184124952, 946151871999683390547705184124942, 946151871999683390547705184124928, 946151871999683390547705184124932] sub18_5 (by decide +kernel)
  theorem end18_5_170 : Remainder graph18_5.1 s18_5_170 18 reps18_5 :=
    close reps18_5 [x1,x4,x28,x54,x58,x11,x14,x15,x47,x31,x52,x32,x56] [946151871999683390547705184124939, 895300936193532062284764642705419] sub18_5 (by decide +kernel)
  theorem end18_5_171 : Remainder graph18_5.1 s18_5_171 18 reps18_5 :=
    close reps18_5 [x1,x4,x28,x54,x36,x11,x14,x15,x47,x51,x56] [946151871999683390547705184124940] sub18_5 (by decide +kernel)
  theorem end18_5_172 : Remainder graph18_5.1 s18_5_172 18 reps18_5 :=
    close reps18_5 [x4,x6,x2,x28,x54,x36,x11,x14,x15,x17,x12,x23,x24,x21] [] sub18_5 (by decide +kernel)
  theorem end18_5_173 : Remainder graph18_5.1 s18_5_173 18 reps18_5 :=
    close reps18_5 [x4,x1,x2,x54,x58,x36,x11,x14,x15,x17,x12,x23,x25,x45,x47,x51,x56] [895300936476874051256944362160157, 946151871716341401575525464670237] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_174 : Remainder graph18_5.1 s18_5_174 18 reps18_5 :=
    close reps18_5 [x2,x1,x4,x54,x58,x36,x11,x14,x15,x17,x12,x23,x25,x47,x51] [946151871999683390547705184124953, 946151871716341401575525464670233] sub18_5 (by decide +kernel)
  theorem end18_5_175 : Remainder graph18_5.1 s18_5_175 18 reps18_5 :=
    close reps18_5 [x54,x1,x4,x28,x11] [] sub18_5 (by decide +kernel)
  theorem end18_5_176 : Remainder graph18_5.1 s18_5_176 18 reps18_5 :=
    close reps18_5 [x1,x4,x28,x58,x36,x11] [] sub18_5 (by decide +kernel)
  theorem end18_5_177 : Remainder graph18_5.1 s18_5_177 18 reps18_5 :=
    close reps18_5 [x28,x1,x4,x2,x54,x11,x14,x15,x17,x12,x47,x51,x56,x33] [946151871999683390547705184124954, 946151871999683390547705184124948, 946151871999683390547705184124929] sub18_5 (by decide +kernel)
  theorem end18_5_178 : Remainder graph18_5.1 s18_5_178 18 reps18_5 :=
    close reps18_5 [x1,x4,x2,x28,x58,x36,x11,x15,x17,x12,x45,x51,x56] [946151871999683390547705184124958, 946151871999683390547705184124965] sub18_5 (by decide +kernel)
  theorem end18_5_179 : Remainder graph18_5.1 s18_5_179 18 reps18_5 :=
    close reps18_5 [x28,x1,x6,x54,x11,x15,x17,x12,x45,x47,x31,x56] [946151871999683390547705184124959, 946151871999683390547705184124950] sub18_5 (by decide +kernel)
  theorem end18_5_180 : Remainder graph18_5.1 s18_5_180 18 reps18_5 :=
    close reps18_5 [x1,x6,x28,x58,x11,x15,x17,x12,x45,x47,x31,x51] [946151871999683390547705184124955, 946151871999683390547705184124963, 946151871716341401575525464670243, 946151871716341401575525464670235] sub18_5 (by decide +kernel)
  theorem end18_5_181 : Remainder graph18_5.1 s18_5_181 18 reps18_5 :=
    close reps18_5 [x28,x1,x6,x54,x11,x15,x17,x12,x45,x47,x31,x56] [946151871999683390547705184124960, 946151871999683390547705184124951] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_182 : Remainder graph18_5.1 s18_5_182 18 reps18_5 :=
    close reps18_5 [x1,x6,x2,x28,x58,x36,x11,x15,x17,x12,x45,x47,x31,x51] [946151871999683390547705184124956, 946151871999683390547705184124964, 895300936193532062284764642705444, 895300936193532062284764642705436] sub18_5 (by decide +kernel)
  theorem end18_5_183 : Remainder graph18_5.1 s18_5_183 18 reps18_5 :=
    close reps18_5 [x28,x1,x2,x54,x11,x15,x12] [] sub18_5 (by decide +kernel)
  theorem end18_5_184 : Remainder graph18_5.1 s18_5_184 18 reps18_5 :=
    close reps18_5 [x6,x1,x28,x54,x11,x14,x15,x47,x31,x52,x32,x56] [946151871999683390547705184124930, 895300936193532062284764642705410] sub18_5 (by decide +kernel)
  theorem end18_5_185 : Remainder graph18_5.1 s18_5_185 18 reps18_5 :=
    close reps18_5 [x4,x1,x28,x54] [] sub18_5 (by decide +kernel)
  theorem end18_5_186 : Remainder graph18_5.1 s18_5_186 18 reps18_5 :=
    close reps18_5 [x4,x1,x28,x54,x11,x14,x15,x17,x47,x51,x33] [946151871999683390547705184124944] sub18_5 (by decide +kernel)
  theorem end18_5_187 : Remainder graph18_5.1 s18_5_187 18 reps18_5 :=
    close reps18_5 [x28,x1,x4,x6,x54,x11,x15,x17,x12,x47,x51,x56,x33] [946151871999683390547705184124961, 946151871999683390547705184124949] sub18_5 (by decide +kernel)
  theorem end18_5_188 : Remainder graph18_5.1 s18_5_188 18 reps18_5 :=
    close reps18_5 [x4,x6,x28,x54,x11,x14,x15,x17,x12,x23,x25] [] sub18_5 (by decide +kernel)
  theorem end18_5_189 : Remainder graph18_5.1 s18_5_189 18 reps18_5 :=
    close reps18_5 [x4,x6,x28,x54,x11,x14,x15,x17,x12,x23,x25,x47,x51] [946151871999683390547705184124962, 946151871716341401575525464670242] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_190 : Remainder graph18_5.1 s18_5_190 18 reps18_5 :=
    close reps18_5 [x4,x1,x54,x58,x11,x14,x15,x17,x12,x24,x25] [] sub18_5 (by decide +kernel)
  theorem end18_5_191 : Remainder graph18_5.1 s18_5_191 18 reps18_5 :=
    close reps18_5 [x1,x4,x54,x58,x11,x14,x15,x17,x12,x24,x25,x46,x52] [946151871999683390547705184124975, 946151871716341401575525464670255] sub18_5 (by decide +kernel)
  theorem end18_5_192 : Remainder graph18_5.1 s18_5_192 18 reps18_5 :=
    close reps18_5 [x4,x1,x28,x54,x11,x14,x15,x17,x46,x52,x33] [946151871716341401575525464670225] sub18_5 (by decide +kernel)
  theorem end18_5_193 : Remainder graph18_5.1 s18_5_193 18 reps18_5 :=
    close reps18_5 [x1,x4,x28,x54,x58,x11,x14,x17,x12,x46,x52,x56,x33] [946151871999683390547705184124976, 946151871999683390547705184124969] sub18_5 (by decide +kernel)
  theorem end18_5_194 : Remainder graph18_5.1 s18_5_194 18 reps18_5 :=
    close reps18_5 [x1,x4,x28,x36,x11,x14,x12] [] sub18_5 (by decide +kernel)
  theorem end18_5_195 : Remainder graph18_5.1 s18_5_195 18 reps18_5 :=
    close reps18_5 [x54,x1,x6,x58,x11,x14,x15,x17,x45,x46,x31,x52,x34] [946151871716341401575525464670214, 946151871716341401575525464670226] sub18_5 (by decide +kernel)
  theorem end18_5_196 : Remainder graph18_5.1 s18_5_196 18 reps18_5 :=
    close reps18_5 [x1,x6,x28,x58,x11,x14,x17,x12,x45,x46,x52] [946151871999683390547705184124977, 946151871999683390547705184124984, 946151871716341401575525464670264, 946151871716341401575525464670257] sub18_5 (by decide +kernel)
  theorem end18_5_197 : Remainder graph18_5.1 s18_5_197 18 reps18_5 :=
    close reps18_5 [x54,x1,x6,x2,x28,x11,x14,x15,x17,x45,x46,x31,x52,x34] [946151871716341401575525464670215, 946151871716341401575525464670227] sub18_5 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_5_198 : Remainder graph18_5.1 s18_5_198 18 reps18_5 :=
    close reps18_5 [x2,x1,x6,x28,x54,x11] [] sub18_5 (by decide +kernel)
  theorem end18_5_199 : Remainder graph18_5.1 s18_5_199 18 reps18_5 :=
    close reps18_5 [x1,x6,x2,x28,x58,x36,x11,x14,x17,x12,x45,x46,x52] [946151871999683390547705184124978, 946151871999683390547705184124985, 895300936193532062284764642705465, 895300936193532062284764642705458] sub18_5 (by decide +kernel)
  theorem end18_5_200 : Remainder graph18_5.1 s18_5_200 18 reps18_5 :=
    close reps18_5 [x1,x6,x2,x28,x54,x36,x11,x14,x17,x12,x45,x46,x56] [946151871999683390547705184124972, 946151871716341401575525464670253] sub18_5 (by decide +kernel)
  theorem end18_5_201 : Remainder graph18_5.1 s18_5_201 18 reps18_5 :=
    close reps18_5 [x1,x4,x28,x54,x58,x11,x14,x15,x47,x31,x52,x32,x56] [946151871999683390547705184124938, 895300936193532062284764642705418] sub18_5 (by decide +kernel)
  theorem end18_5_202 : Remainder graph18_5.1 s18_5_202 18 reps18_5 :=
    close reps18_5 [x4,x1,x28,x54] [] sub18_5 (by decide +kernel)
  theorem end18_5_203 : Remainder graph18_5.1 s18_5_203 18 reps18_5 :=
    close reps18_5 [x4,x1,x28,x54,x11] [] sub18_5 (by decide +kernel)
  theorem end18_5_204 : Remainder graph18_5.1 s18_5_204 18 reps18_5 :=
    close reps18_5 [x1,x4,x28,x54,x36,x11,x14,x15,x17,x12,x46,x52,x56,x33] [946151871999683390547705184124982, 946151871999683390547705184124970, 946151871999683390547705184124943] sub18_5 (by decide +kernel)
  theorem end18_5_205 : Remainder graph18_5.1 s18_5_205 18 reps18_5 :=
    close reps18_5 [x4,x6,x2,x28,x54,x36,x11,x14,x15,x17,x12,x24,x25,x45,x46,x52,x56] [895300936193532062284764642705454, 946151871999683390547705184124974] sub18_5 (by decide +kernel)
  theorem end18_5_206 : Remainder graph18_5.1 s18_5_206 18 reps18_5 :=
    close reps18_5 [x2,x4,x6,x28,x54,x36,x11,x14,x15,x17,x12,x24,x25,x46,x52] [946151871999683390547705184124983, 946151871716341401575525464670263] sub18_5 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_5_0 : Remainder graph18_5.1 s18_5_207 18 reps18_5 := by
    apply branch18_5_0
    unfold kids18_5_0
    exact List.forall_mem_cons.mpr ⟨end18_5_0,List.forall_mem_cons.mpr ⟨end18_5_1,List.forall_mem_cons.mpr ⟨end18_5_2,List.forall_mem_cons.mpr ⟨end18_5_3,List.forall_mem_cons.mpr ⟨end18_5_4,List.forall_mem_cons.mpr ⟨end18_5_5,List.forall_mem_cons.mpr ⟨end18_5_6,List.forall_mem_cons.mpr ⟨end18_5_7,List.forall_mem_cons.mpr ⟨end18_5_8,List.forall_mem_cons.mpr ⟨end18_5_9,List.forall_mem_cons.mpr ⟨end18_5_10,List.forall_mem_cons.mpr ⟨end18_5_11,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_5_1 : Remainder graph18_5.1 s18_5_208 18 reps18_5 := by
    apply branch18_5_1
    unfold kids18_5_1
    exact List.forall_mem_cons.mpr ⟨end18_5_12,List.forall_mem_cons.mpr ⟨end18_5_13,List.forall_mem_cons.mpr ⟨end18_5_14,List.forall_mem_cons.mpr ⟨end18_5_15,List.forall_mem_cons.mpr ⟨end18_5_16,List.forall_mem_cons.mpr ⟨end18_5_17,(by simp)⟩⟩⟩⟩⟩⟩
  private theorem joined18_5_2 : Remainder graph18_5.1 s18_5_209 18 reps18_5 := by
    apply branch18_5_2
    unfold kids18_5_2
    exact List.forall_mem_cons.mpr ⟨end18_5_18,List.forall_mem_cons.mpr ⟨end18_5_19,List.forall_mem_cons.mpr ⟨end18_5_20,List.forall_mem_cons.mpr ⟨end18_5_21,List.forall_mem_cons.mpr ⟨end18_5_22,List.forall_mem_cons.mpr ⟨end18_5_23,List.forall_mem_cons.mpr ⟨end18_5_24,List.forall_mem_cons.mpr ⟨end18_5_25,List.forall_mem_cons.mpr ⟨end18_5_26,List.forall_mem_cons.mpr ⟨end18_5_27,List.forall_mem_cons.mpr ⟨end18_5_28,List.forall_mem_cons.mpr ⟨end18_5_29,List.forall_mem_cons.mpr ⟨end18_5_30,List.forall_mem_cons.mpr ⟨end18_5_31,List.forall_mem_cons.mpr ⟨end18_5_32,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_5_3 : Remainder graph18_5.1 s18_5_210 18 reps18_5 := by
    apply branch18_5_3
    unfold kids18_5_3
    exact List.forall_mem_cons.mpr ⟨end18_5_33,List.forall_mem_cons.mpr ⟨end18_5_34,List.forall_mem_cons.mpr ⟨end18_5_35,List.forall_mem_cons.mpr ⟨end18_5_36,List.forall_mem_cons.mpr ⟨end18_5_37,List.forall_mem_cons.mpr ⟨end18_5_38,(by simp)⟩⟩⟩⟩⟩⟩
  private theorem joined18_5_4 : Remainder graph18_5.1 s18_5_211 18 reps18_5 := by
    apply branch18_5_4
    unfold kids18_5_4
    exact List.forall_mem_cons.mpr ⟨end18_5_39,List.forall_mem_cons.mpr ⟨end18_5_40,List.forall_mem_cons.mpr ⟨end18_5_41,List.forall_mem_cons.mpr ⟨end18_5_42,List.forall_mem_cons.mpr ⟨end18_5_43,List.forall_mem_cons.mpr ⟨end18_5_44,List.forall_mem_cons.mpr ⟨end18_5_45,List.forall_mem_cons.mpr ⟨end18_5_46,List.forall_mem_cons.mpr ⟨end18_5_47,List.forall_mem_cons.mpr ⟨end18_5_48,List.forall_mem_cons.mpr ⟨end18_5_49,List.forall_mem_cons.mpr ⟨end18_5_50,List.forall_mem_cons.mpr ⟨end18_5_51,List.forall_mem_cons.mpr ⟨end18_5_52,List.forall_mem_cons.mpr ⟨end18_5_53,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_5_5 : Remainder graph18_5.1 s18_5_212 18 reps18_5 := by
    apply branch18_5_5
    unfold kids18_5_5
    exact List.forall_mem_cons.mpr ⟨end18_5_54,List.forall_mem_cons.mpr ⟨end18_5_55,List.forall_mem_cons.mpr ⟨end18_5_56,List.forall_mem_cons.mpr ⟨end18_5_57,List.forall_mem_cons.mpr ⟨end18_5_58,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_5_6 : Remainder graph18_5.1 s18_5_213 18 reps18_5 := by
    apply branch18_5_6
    unfold kids18_5_6
    exact List.forall_mem_cons.mpr ⟨end18_5_59,List.forall_mem_cons.mpr ⟨end18_5_60,List.forall_mem_cons.mpr ⟨end18_5_61,List.forall_mem_cons.mpr ⟨end18_5_62,List.forall_mem_cons.mpr ⟨end18_5_63,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_5_7 : Remainder graph18_5.1 s18_5_214 18 reps18_5 := by
    apply branch18_5_7
    unfold kids18_5_7
    exact List.forall_mem_cons.mpr ⟨end18_5_64,List.forall_mem_cons.mpr ⟨end18_5_65,List.forall_mem_cons.mpr ⟨end18_5_66,List.forall_mem_cons.mpr ⟨end18_5_67,List.forall_mem_cons.mpr ⟨end18_5_68,(by simp)⟩⟩⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_5_8 : Remainder graph18_5.1 s18_5_215 18 reps18_5 := by
    apply branch18_5_8
    unfold kids18_5_8
    exact List.forall_mem_cons.mpr ⟨end18_5_69,List.forall_mem_cons.mpr ⟨end18_5_70,List.forall_mem_cons.mpr ⟨end18_5_71,List.forall_mem_cons.mpr ⟨end18_5_72,List.forall_mem_cons.mpr ⟨end18_5_73,List.forall_mem_cons.mpr ⟨end18_5_74,List.forall_mem_cons.mpr ⟨end18_5_75,List.forall_mem_cons.mpr ⟨end18_5_76,List.forall_mem_cons.mpr ⟨end18_5_77,List.forall_mem_cons.mpr ⟨end18_5_78,List.forall_mem_cons.mpr ⟨end18_5_79,List.forall_mem_cons.mpr ⟨end18_5_80,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_5_9 : Remainder graph18_5.1 s18_5_216 18 reps18_5 := by
    apply branch18_5_9
    unfold kids18_5_9
    exact List.forall_mem_cons.mpr ⟨end18_5_81,List.forall_mem_cons.mpr ⟨end18_5_82,List.forall_mem_cons.mpr ⟨end18_5_83,List.forall_mem_cons.mpr ⟨end18_5_84,List.forall_mem_cons.mpr ⟨end18_5_85,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_5_10 : Remainder graph18_5.1 s18_5_217 18 reps18_5 := by
    apply branch18_5_10
    unfold kids18_5_10
    exact List.forall_mem_cons.mpr ⟨end18_5_86,List.forall_mem_cons.mpr ⟨end18_5_87,List.forall_mem_cons.mpr ⟨end18_5_88,List.forall_mem_cons.mpr ⟨end18_5_89,(by simp)⟩⟩⟩⟩
  private theorem joined18_5_11 : Remainder graph18_5.1 s18_5_218 18 reps18_5 := by
    apply branch18_5_11
    unfold kids18_5_11
    exact List.forall_mem_cons.mpr ⟨end18_5_90,List.forall_mem_cons.mpr ⟨end18_5_91,List.forall_mem_cons.mpr ⟨end18_5_92,List.forall_mem_cons.mpr ⟨end18_5_93,List.forall_mem_cons.mpr ⟨end18_5_94,List.forall_mem_cons.mpr ⟨end18_5_95,List.forall_mem_cons.mpr ⟨end18_5_96,List.forall_mem_cons.mpr ⟨end18_5_97,List.forall_mem_cons.mpr ⟨end18_5_98,List.forall_mem_cons.mpr ⟨end18_5_99,List.forall_mem_cons.mpr ⟨end18_5_100,List.forall_mem_cons.mpr ⟨end18_5_101,List.forall_mem_cons.mpr ⟨end18_5_102,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_5_12 : Remainder graph18_5.1 s18_5_219 18 reps18_5 := by
    apply branch18_5_12
    unfold kids18_5_12
    exact List.forall_mem_cons.mpr ⟨end18_5_103,List.forall_mem_cons.mpr ⟨end18_5_104,List.forall_mem_cons.mpr ⟨end18_5_105,(by simp)⟩⟩⟩
  private theorem joined18_5_13 : Remainder graph18_5.1 s18_5_220 18 reps18_5 := by
    apply branch18_5_13
    unfold kids18_5_13
    exact List.forall_mem_cons.mpr ⟨end18_5_106,List.forall_mem_cons.mpr ⟨end18_5_107,List.forall_mem_cons.mpr ⟨end18_5_108,(by simp)⟩⟩⟩
  private theorem joined18_5_14 : Remainder graph18_5.1 s18_5_221 18 reps18_5 := by
    apply branch18_5_14
    unfold kids18_5_14
    exact List.forall_mem_cons.mpr ⟨end18_5_109,List.forall_mem_cons.mpr ⟨end18_5_110,List.forall_mem_cons.mpr ⟨end18_5_111,List.forall_mem_cons.mpr ⟨end18_5_112,List.forall_mem_cons.mpr ⟨end18_5_113,List.forall_mem_cons.mpr ⟨end18_5_114,List.forall_mem_cons.mpr ⟨end18_5_115,List.forall_mem_cons.mpr ⟨end18_5_116,List.forall_mem_cons.mpr ⟨end18_5_117,List.forall_mem_cons.mpr ⟨end18_5_118,List.forall_mem_cons.mpr ⟨end18_5_119,List.forall_mem_cons.mpr ⟨end18_5_120,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_5_15 : Remainder graph18_5.1 s18_5_222 18 reps18_5 := by
    apply branch18_5_15
    unfold kids18_5_15
    exact List.forall_mem_cons.mpr ⟨end18_5_121,List.forall_mem_cons.mpr ⟨end18_5_122,List.forall_mem_cons.mpr ⟨end18_5_123,List.forall_mem_cons.mpr ⟨end18_5_124,List.forall_mem_cons.mpr ⟨end18_5_125,List.forall_mem_cons.mpr ⟨end18_5_126,List.forall_mem_cons.mpr ⟨end18_5_127,List.forall_mem_cons.mpr ⟨end18_5_128,List.forall_mem_cons.mpr ⟨end18_5_129,List.forall_mem_cons.mpr ⟨end18_5_130,List.forall_mem_cons.mpr ⟨end18_5_131,List.forall_mem_cons.mpr ⟨end18_5_132,List.forall_mem_cons.mpr ⟨end18_5_133,List.forall_mem_cons.mpr ⟨end18_5_134,List.forall_mem_cons.mpr ⟨end18_5_135,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_5_16 : Remainder graph18_5.1 s18_5_223 18 reps18_5 := by
    apply branch18_5_16
    unfold kids18_5_16
    exact List.forall_mem_cons.mpr ⟨end18_5_136,List.forall_mem_cons.mpr ⟨end18_5_137,List.forall_mem_cons.mpr ⟨end18_5_138,List.forall_mem_cons.mpr ⟨end18_5_139,(by simp)⟩⟩⟩⟩
  private theorem joined18_5_17 : Remainder graph18_5.1 s18_5_224 18 reps18_5 := by
    apply branch18_5_17
    unfold kids18_5_17
    exact List.forall_mem_cons.mpr ⟨end18_5_140,List.forall_mem_cons.mpr ⟨end18_5_141,List.forall_mem_cons.mpr ⟨end18_5_142,List.forall_mem_cons.mpr ⟨end18_5_143,List.forall_mem_cons.mpr ⟨end18_5_144,List.forall_mem_cons.mpr ⟨end18_5_145,List.forall_mem_cons.mpr ⟨end18_5_146,List.forall_mem_cons.mpr ⟨end18_5_147,List.forall_mem_cons.mpr ⟨end18_5_148,List.forall_mem_cons.mpr ⟨end18_5_149,List.forall_mem_cons.mpr ⟨end18_5_150,List.forall_mem_cons.mpr ⟨end18_5_151,List.forall_mem_cons.mpr ⟨end18_5_152,List.forall_mem_cons.mpr ⟨end18_5_153,List.forall_mem_cons.mpr ⟨end18_5_154,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_5_18 : Remainder graph18_5.1 s18_5_225 18 reps18_5 := by
    apply branch18_5_18
    unfold kids18_5_18
    exact List.forall_mem_cons.mpr ⟨end18_5_155,List.forall_mem_cons.mpr ⟨end18_5_156,List.forall_mem_cons.mpr ⟨end18_5_157,(by simp)⟩⟩⟩
  private theorem joined18_5_19 : Remainder graph18_5.1 s18_5_226 18 reps18_5 := by
    apply branch18_5_19
    unfold kids18_5_19
    exact List.forall_mem_cons.mpr ⟨end18_5_158,List.forall_mem_cons.mpr ⟨end18_5_159,List.forall_mem_cons.mpr ⟨end18_5_160,List.forall_mem_cons.mpr ⟨end18_5_161,List.forall_mem_cons.mpr ⟨end18_5_162,List.forall_mem_cons.mpr ⟨end18_5_163,List.forall_mem_cons.mpr ⟨end18_5_164,List.forall_mem_cons.mpr ⟨end18_5_165,List.forall_mem_cons.mpr ⟨end18_5_166,List.forall_mem_cons.mpr ⟨end18_5_167,List.forall_mem_cons.mpr ⟨end18_5_168,List.forall_mem_cons.mpr ⟨end18_5_169,List.forall_mem_cons.mpr ⟨end18_5_170,List.forall_mem_cons.mpr ⟨end18_5_171,List.forall_mem_cons.mpr ⟨end18_5_172,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_5_20 : Remainder graph18_5.1 s18_5_227 18 reps18_5 := by
    apply branch18_5_20
    unfold kids18_5_20
    exact List.forall_mem_cons.mpr ⟨end18_5_173,List.forall_mem_cons.mpr ⟨end18_5_174,List.forall_mem_cons.mpr ⟨end18_5_175,List.forall_mem_cons.mpr ⟨end18_5_176,List.forall_mem_cons.mpr ⟨end18_5_177,List.forall_mem_cons.mpr ⟨end18_5_178,List.forall_mem_cons.mpr ⟨end18_5_179,List.forall_mem_cons.mpr ⟨end18_5_180,List.forall_mem_cons.mpr ⟨end18_5_181,List.forall_mem_cons.mpr ⟨end18_5_182,List.forall_mem_cons.mpr ⟨end18_5_183,List.forall_mem_cons.mpr ⟨end18_5_184,List.forall_mem_cons.mpr ⟨end18_5_185,List.forall_mem_cons.mpr ⟨end18_5_186,List.forall_mem_cons.mpr ⟨end18_5_187,List.forall_mem_cons.mpr ⟨end18_5_188,List.forall_mem_cons.mpr ⟨end18_5_189,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_5_21 : Remainder graph18_5.1 s18_5_228 18 reps18_5 := by
    apply branch18_5_21
    unfold kids18_5_21
    exact List.forall_mem_cons.mpr ⟨end18_5_190,List.forall_mem_cons.mpr ⟨end18_5_191,List.forall_mem_cons.mpr ⟨end18_5_192,List.forall_mem_cons.mpr ⟨end18_5_193,List.forall_mem_cons.mpr ⟨end18_5_194,List.forall_mem_cons.mpr ⟨end18_5_195,List.forall_mem_cons.mpr ⟨end18_5_196,List.forall_mem_cons.mpr ⟨end18_5_197,List.forall_mem_cons.mpr ⟨end18_5_198,List.forall_mem_cons.mpr ⟨end18_5_199,List.forall_mem_cons.mpr ⟨end18_5_200,List.forall_mem_cons.mpr ⟨end18_5_201,List.forall_mem_cons.mpr ⟨end18_5_202,List.forall_mem_cons.mpr ⟨end18_5_203,List.forall_mem_cons.mpr ⟨end18_5_204,List.forall_mem_cons.mpr ⟨end18_5_205,List.forall_mem_cons.mpr ⟨end18_5_206,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_5_22 : Remainder graph18_5.1 s18_5_229 18 reps18_5 := by
    apply branch18_5_22
    unfold kids18_5_22
    exact List.forall_mem_cons.mpr ⟨joined18_5_0,List.forall_mem_cons.mpr ⟨joined18_5_1,List.forall_mem_cons.mpr ⟨joined18_5_2,List.forall_mem_cons.mpr ⟨joined18_5_3,List.forall_mem_cons.mpr ⟨joined18_5_4,List.forall_mem_cons.mpr ⟨joined18_5_5,List.forall_mem_cons.mpr ⟨joined18_5_6,List.forall_mem_cons.mpr ⟨joined18_5_7,List.forall_mem_cons.mpr ⟨joined18_5_8,List.forall_mem_cons.mpr ⟨joined18_5_9,List.forall_mem_cons.mpr ⟨joined18_5_10,List.forall_mem_cons.mpr ⟨joined18_5_11,List.forall_mem_cons.mpr ⟨joined18_5_12,List.forall_mem_cons.mpr ⟨joined18_5_13,List.forall_mem_cons.mpr ⟨joined18_5_14,List.forall_mem_cons.mpr ⟨joined18_5_15,List.forall_mem_cons.mpr ⟨joined18_5_16,List.forall_mem_cons.mpr ⟨joined18_5_17,List.forall_mem_cons.mpr ⟨joined18_5_18,List.forall_mem_cons.mpr ⟨joined18_5_19,List.forall_mem_cons.mpr ⟨joined18_5_20,List.forall_mem_cons.mpr ⟨joined18_5_21,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_5 : Pack.Checked graph18_5.1 18 reps18_5 :=
  Orchard.Stage.finish joined18_5_22
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_5LLLLL : passes 18 (((((reps18_5.take 243).take 121).take 60).take 30).take 15) = true := by decide +kernel
  private theorem good18_5LLLLR : passes 18 (((((reps18_5.take 243).take 121).take 60).take 30).drop 15) = true := by decide +kernel
  private theorem good18_5LLLL : passes 18 ((((reps18_5.take 243).take 121).take 60).take 30) = true := divide 15 good18_5LLLLL good18_5LLLLR
  private theorem good18_5LLLRL : passes 18 (((((reps18_5.take 243).take 121).take 60).drop 30).take 15) = true := by decide +kernel
  private theorem good18_5LLLRR : passes 18 (((((reps18_5.take 243).take 121).take 60).drop 30).drop 15) = true := by decide +kernel
  private theorem good18_5LLLR : passes 18 ((((reps18_5.take 243).take 121).take 60).drop 30) = true := divide 15 good18_5LLLRL good18_5LLLRR
  private theorem good18_5LLL : passes 18 (((reps18_5.take 243).take 121).take 60) = true := divide 30 good18_5LLLL good18_5LLLR
  private theorem good18_5LLRLL : passes 18 (((((reps18_5.take 243).take 121).drop 60).take 30).take 15) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_5LLRLR : passes 18 (((((reps18_5.take 243).take 121).drop 60).take 30).drop 15) = true := by decide +kernel
  private theorem good18_5LLRL : passes 18 ((((reps18_5.take 243).take 121).drop 60).take 30) = true := divide 15 good18_5LLRLL good18_5LLRLR
  private theorem good18_5LLRRL : passes 18 (((((reps18_5.take 243).take 121).drop 60).drop 30).take 15) = true := by decide +kernel
  private theorem good18_5LLRRR : passes 18 (((((reps18_5.take 243).take 121).drop 60).drop 30).drop 15) = true := by decide +kernel
  private theorem good18_5LLRR : passes 18 ((((reps18_5.take 243).take 121).drop 60).drop 30) = true := divide 15 good18_5LLRRL good18_5LLRRR
  private theorem good18_5LLR : passes 18 (((reps18_5.take 243).take 121).drop 60) = true := divide 30 good18_5LLRL good18_5LLRR
  private theorem good18_5LL : passes 18 ((reps18_5.take 243).take 121) = true := divide 60 good18_5LLL good18_5LLR
  private theorem good18_5LRLLL : passes 18 (((((reps18_5.take 243).drop 121).take 61).take 30).take 15) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_5LRLLR : passes 18 (((((reps18_5.take 243).drop 121).take 61).take 30).drop 15) = true := by decide +kernel
  private theorem good18_5LRLL : passes 18 ((((reps18_5.take 243).drop 121).take 61).take 30) = true := divide 15 good18_5LRLLL good18_5LRLLR
  private theorem good18_5LRLRL : passes 18 (((((reps18_5.take 243).drop 121).take 61).drop 30).take 15) = true := by decide +kernel
  private theorem good18_5LRLRR : passes 18 (((((reps18_5.take 243).drop 121).take 61).drop 30).drop 15) = true := by decide +kernel
  private theorem good18_5LRLR : passes 18 ((((reps18_5.take 243).drop 121).take 61).drop 30) = true := divide 15 good18_5LRLRL good18_5LRLRR
  private theorem good18_5LRL : passes 18 (((reps18_5.take 243).drop 121).take 61) = true := divide 30 good18_5LRLL good18_5LRLR
  private theorem good18_5LRRLL : passes 18 (((((reps18_5.take 243).drop 121).drop 61).take 30).take 15) = true := by decide +kernel
  private theorem good18_5LRRLR : passes 18 (((((reps18_5.take 243).drop 121).drop 61).take 30).drop 15) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_5LRRL : passes 18 ((((reps18_5.take 243).drop 121).drop 61).take 30) = true := divide 15 good18_5LRRLL good18_5LRRLR
  private theorem good18_5LRRRL : passes 18 (((((reps18_5.take 243).drop 121).drop 61).drop 30).take 15) = true := by decide +kernel
  private theorem good18_5LRRRR : passes 18 (((((reps18_5.take 243).drop 121).drop 61).drop 30).drop 15) = true := by decide +kernel
  private theorem good18_5LRRR : passes 18 ((((reps18_5.take 243).drop 121).drop 61).drop 30) = true := divide 15 good18_5LRRRL good18_5LRRRR
  private theorem good18_5LRR : passes 18 (((reps18_5.take 243).drop 121).drop 61) = true := divide 30 good18_5LRRL good18_5LRRR
  private theorem good18_5LR : passes 18 ((reps18_5.take 243).drop 121) = true := divide 61 good18_5LRL good18_5LRR
  private theorem good18_5L : passes 18 (reps18_5.take 243) = true := divide 121 good18_5LL good18_5LR
  private theorem good18_5RLLLL : passes 18 (((((reps18_5.drop 243).take 121).take 60).take 30).take 15) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_5RLLLR : passes 18 (((((reps18_5.drop 243).take 121).take 60).take 30).drop 15) = true := by decide +kernel
  private theorem good18_5RLLL : passes 18 ((((reps18_5.drop 243).take 121).take 60).take 30) = true := divide 15 good18_5RLLLL good18_5RLLLR
  private theorem good18_5RLLRL : passes 18 (((((reps18_5.drop 243).take 121).take 60).drop 30).take 15) = true := by decide +kernel
  private theorem good18_5RLLRR : passes 18 (((((reps18_5.drop 243).take 121).take 60).drop 30).drop 15) = true := by decide +kernel
  private theorem good18_5RLLR : passes 18 ((((reps18_5.drop 243).take 121).take 60).drop 30) = true := divide 15 good18_5RLLRL good18_5RLLRR
  private theorem good18_5RLL : passes 18 (((reps18_5.drop 243).take 121).take 60) = true := divide 30 good18_5RLLL good18_5RLLR
  private theorem good18_5RLRLL : passes 18 (((((reps18_5.drop 243).take 121).drop 60).take 30).take 15) = true := by decide +kernel
  private theorem good18_5RLRLR : passes 18 (((((reps18_5.drop 243).take 121).drop 60).take 30).drop 15) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_5RLRL : passes 18 ((((reps18_5.drop 243).take 121).drop 60).take 30) = true := divide 15 good18_5RLRLL good18_5RLRLR
  private theorem good18_5RLRRL : passes 18 (((((reps18_5.drop 243).take 121).drop 60).drop 30).take 15) = true := by decide +kernel
  private theorem good18_5RLRRR : passes 18 (((((reps18_5.drop 243).take 121).drop 60).drop 30).drop 15) = true := by decide +kernel
  private theorem good18_5RLRR : passes 18 ((((reps18_5.drop 243).take 121).drop 60).drop 30) = true := divide 15 good18_5RLRRL good18_5RLRRR
  private theorem good18_5RLR : passes 18 (((reps18_5.drop 243).take 121).drop 60) = true := divide 30 good18_5RLRL good18_5RLRR
  private theorem good18_5RL : passes 18 ((reps18_5.drop 243).take 121) = true := divide 60 good18_5RLL good18_5RLR
  private theorem good18_5RRLLL : passes 18 (((((reps18_5.drop 243).drop 121).take 61).take 30).take 15) = true := by decide +kernel
  private theorem good18_5RRLLR : passes 18 (((((reps18_5.drop 243).drop 121).take 61).take 30).drop 15) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_5RRLL : passes 18 ((((reps18_5.drop 243).drop 121).take 61).take 30) = true := divide 15 good18_5RRLLL good18_5RRLLR
  private theorem good18_5RRLRL : passes 18 (((((reps18_5.drop 243).drop 121).take 61).drop 30).take 15) = true := by decide +kernel
  private theorem good18_5RRLRR : passes 18 (((((reps18_5.drop 243).drop 121).take 61).drop 30).drop 15) = true := by decide +kernel
  private theorem good18_5RRLR : passes 18 ((((reps18_5.drop 243).drop 121).take 61).drop 30) = true := divide 15 good18_5RRLRL good18_5RRLRR
  private theorem good18_5RRL : passes 18 (((reps18_5.drop 243).drop 121).take 61) = true := divide 30 good18_5RRLL good18_5RRLR
  private theorem good18_5RRRLL : passes 18 (((((reps18_5.drop 243).drop 121).drop 61).take 30).take 15) = true := by decide +kernel
  private theorem good18_5RRRLR : passes 18 (((((reps18_5.drop 243).drop 121).drop 61).take 30).drop 15) = true := by decide +kernel
  private theorem good18_5RRRL : passes 18 ((((reps18_5.drop 243).drop 121).drop 61).take 30) = true := divide 15 good18_5RRRLL good18_5RRRLR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_5RRRRL : passes 18 (((((reps18_5.drop 243).drop 121).drop 61).drop 30).take 15) = true := by decide +kernel
  private theorem good18_5RRRRR : passes 18 (((((reps18_5.drop 243).drop 121).drop 61).drop 30).drop 15) = true := by decide +kernel
  private theorem good18_5RRRR : passes 18 ((((reps18_5.drop 243).drop 121).drop 61).drop 30) = true := divide 15 good18_5RRRRL good18_5RRRRR
  private theorem good18_5RRR : passes 18 (((reps18_5.drop 243).drop 121).drop 61) = true := divide 30 good18_5RRRL good18_5RRRR
  private theorem good18_5RR : passes 18 ((reps18_5.drop 243).drop 121) = true := divide 61 good18_5RRL good18_5RRR
  private theorem good18_5R : passes 18 (reps18_5.drop 243) = true := divide 121 good18_5RL good18_5RR
  private theorem good18_5 : passes 18 reps18_5 = true := divide 243 good18_5L good18_5R
end
theorem valid18_5 : ∀ k ∈ reps18_5, Packing (Keys.row 18 k) := sound good18_5
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_5 : List Nat := [0x89a67857956b46a37a35834b2ab26924714813612507b045023019]
def set18_5_0 : List Pair := (Classify.Pack.Term.reps18_5.drop 0).zip [.s 0x20011001102070001000100090801001100110a05001800db000002cb08010410,.s 0x10001000100000000000000010000000101000005008d001200030099008d0404,.s 0x60200000100000005000003400001001000090000008501c902000801088c0010,.s 0x60201000000050005000501c10000021500090005028804d7010a0a8108820000,.s 0x800050000000700040004000900000000120000050018011112000ac002030000,.a 0x9012781536123466b27aa24b3b0745f73500253425340 0x40040192 1 [0x4180820002478,0x30c0a100800003569],.s 0x30002000a000102800210041005090209033100290343020002d9050904c904c22008,.s 0x300020203000000010001030001000030000800290043009800170100001d04892008]
def set18_5_8 : List Pair := (Classify.Pack.Term.reps18_5.drop 8).zip [.s 0x10000001400140014008501000000060000000003001804110600001804050000,.s 0x3031102000014094106140614000000310330001809520015000a0300040408082008,.s 0x504100089000100050821006505080201090108010043408c00df080104950847201c,.s 0x10000000040005020400050101000000080881000302080097080c028d40870000,.s 0x9000c02080301003905140215301800110300010806510088041e0400120c0081200c,.s 0x90002001400800600008508050008000802900200021800000300009542070004,.s 0x22002202182209300008240007000204311113003000000184098002030319050b0410,.s 0xa0024000811000321080800042111112100201100010300d5045000000010090f0008]
def set18_5_16 : List Pair := (Classify.Pack.Term.reps18_5.drop 16).zip [.s 0x4000c00000005000c0004088a00000000120104030a0000470003020400c30000,.s 0x4001100040600000c01840011061100000200060004c80300001c00090000,.s 0xa000b000300010360021000140085020906310029030a000c00cd030008c904410808,.s 0x1100000042000500000014001500040a01020120010203004000c8000902000c462004,.s 0x3001000000301031200100fc00109063408210010035104140410030000180ccb200c,.a 0x9012681637125345036b6a374f3b20a24b70274b274b0 0xe0000193 34 [0x104200e010002458,0xc0600d8501f4400083032020005579,0xc0201ac1000289a],.s 0x500030604000a0001002001600521020502110008005202190887040501950cc9200c,.a 0x9012681637125345b0636a47bb243afa2700234723470 0x60000195 1 [0x8201010002458,0xc4024302c200c101000005579]]
def set18_5_24 : List Pair := (Classify.Pack.Term.reps18_5.drop 24).zip [.s 0x500000201030900180521032000000210000000080652080c0404000100000c45241c,.k,.s 0x90010001100000000000508810000080002010a00021a04870a050201010c000c,.s 0x9000900000007000500050801000000000a000a0000d8020300050a0001810000,.a 0x901268143512536645abf5b01b2437a27340234723470 0xc0020000 6 [0x1e8605c080340810400004579,0xf0080b400002678,0x3c080380000289a],.s 0x9000100010002000500000a01000400010a0102030248001c0005001c00450404,.a 0x901268143712536674aba2734f7b01b24350234523450 0xa0060000 48 [0x3100283019080e010004568,0x6410001579,0xc0000189a],.s 0x1400120610006000060020006000890205001000080000020008810205038408c40004]
def set18_5_32 : List Pair := (Classify.Pack.Term.reps18_5.drop 32).zip [.s 0x110003020100650903000100050490000408100209004306c80c9d0205030101c2241c,.s 0x1200001000120049001128000000040000250040000105000000008f0000020108c60404,.s 0x200014000110080800110004000001010000010041080000090042021b001e0404,.a 0x901268134512546635abf5b01b2734a24370234723470 0x40040000 2 [0x820001579,0x1000001678,0xc0000189a],.s 0x210000004200040000000c00210011120022010201000300400081020500050d022004,.a 0x901268134712546673aba2734f7b01b24350234523450 0x100020000 8 [0x360c00302004c20003568,0x488c0540503b22018e0c04984006010006579,0x90080188200880000389a],.s 0x3000602140005090700090868001402200011003004000a4302960200031c080b2410,.s 0xa00000206000d002001040128210802210320030004c00a00000f0009001c0dc30414]
def set18_5_40 : List Pair := (Classify.Pack.Term.reps18_5.drop 40).zip [.s 0x90000000500090027000501040108000000052200050a0a4a02850005030501892400,.s 0xa0a000086033009210801000903c1022100300114031200c90c41038105840a820000,.s 0x240001110000090801000111120001000310010400011801cf00030010010f0808,.s 0xa000900070320001000000009012106290010282102120008064d0505001c08020404,.s 0x40010050900020802001000130800000610020403049307100103005403cf000c,.s 0x5000804110000000a0880003000220800110200020040000107080000000102ce2814,.s 0x60001050100020100011100130001010110120011049303180018014e11050808,.s 0x10010019309060000090500810a0d000100810203048206db0911041440020808]
def set18_5_48 : List Pair := (Classify.Pack.Term.reps18_5.drop 48).zip [.s 0x50004001101930c030805096000490204000102150043449806920995050d09492008,.s 0x5000c000c0409002300000071080800000401090004400819000300050c1400822004,.s 0x50000000c0400002000010030013002000401000402400881000001000a55088a2004,.s 0x300050301000005000014000001880021001103210152001100ca0300001801092000,.s 0x5000c00100402090400000965081900090110090002430082061a030004980088200c,.s 0x500090400040205020011003009200001000500a002400c8106cb010509140041200c,.s 0x20001000011100000511000108080000010001000a020604c70000001000cf000c,.s 0x2000010111140109011106010800010203090104800017005f005a040e00170808]
def set18_5_56 : List Pair := (Classify.Pack.Term.reps18_5.drop 56).zip [.s 0xc000000050005000c00450808000000000a00020a060602030005020001870000,.a 0x901258134612645635abf5b01b2437a27340234723470 0x40060000 2 [0x820001578,0xc30001679,0x100000189a],.a 0x9021681536130240457b4b36ab2a56fa3702356735672 0xa00a0000 1 [0xc1408040180c03820004478,0x2030001579,0x240000189a],.a 0x9021681537130240457b4b37ab2a56fa3602356735672 0x40000132 1 [0x18a021004181420004468,0x830001579],.s 0x30500030011001106000202000a00090042089d0009001801cc0504008104000088,.a 0x9021681536130240457b4a36bb2a35fa6702375637562 0x400a0000 1 [0x18e03140e200c30004478,0x830001579,0x100000189a],.s 0x305000300140014000c0042000a060002020a9c0009001804000505008104000000,.s 0xc000604000011006500260008001e060b021a280904000001055a0305028800180017]
def set18_5_64 : List Pair := (Classify.Pack.Term.reps18_5.drop 64).zip [.a 0x9021581635130240457b4b36ab2a56fa3702365736572 0x1400c0000 6 [0x664006447023a8c05551404b62000fc30006478,0xb62000b430002679,0xc80000189a],.s 0x908000204000500610600010009440309004306090041002001de0014029100100303,.s 0x110000004408110015050a008600040201020304810040202000ce058508040004049b,.a 0x9021581634130240457b46b7aa26b3f63502375b375b2 0x400c0132 4 [0xa201020002578,0x8381450002679,0x610080000289a],.s 0x1020303030400010201000e010802060303021000ba006002c108ae0080029c1044038c,.s 0x5000501010005000c000a0086000703120a00000503e1013a03000200000c0100,.a 0x9021681435130255046bf07b1b2a34a37462364736472 0x40000000 6 [0x5080c081400003678,0x80000189a],.s 0x901110011000000000004088000000201020108110a0800a20a05020000180117]
def set18_5_72 : List Pair := (Classify.Pack.Term.reps18_5.drop 72).zip [.a 0x9021681435130255046bf07b1b2a34a36472374637462 0x60000132 2 [0x1410001579,0x20201010002678],.a 0x9021681435130255046bf07b17a234a36b423b463b462 0x40040132 2 [0x100000189a],.s 0x50305000400040003000a00660216000600020c1a0004007800000005008d00040004,.s 0x240017011400010000000c0860025e22000009000128100200008a0005029c00100107,.s 0x400120092000a000a009206000000009d000001000100060400150000008a,.a 0x902168143713025504b3f07b17a246a36b42346b346b2 0x20000132 1 [0x3040800002568,0x2040c00002579],.s 0xa000100010002000400020a0000060a03024800010201013c0004001c0004019e,.s 0xa001000000a02000000060a0000060a0002cb08000000010400000608000c0005]
def set18_5_80 : List Pair := (Classify.Pack.Term.reps18_5.drop 80).zip [.s 0x140014040100750000092e0112020c0007018328000801021101ba03050294001c0b0a,.s 0x6000000040006000c001602840000001a0a0a000002000100030100150000018b,.a 0xab2389021681467623b5b073472435f25100134513450 0xa0060136 1 [0x641000146a,0x5430250803c10003589,0x100000179a],.s 0x2200110011000500060000080603421200024a06031800000900b20000020810000103,.s 0x1000009000101040204000000160a00000400800482005108090036031502190054008f,.s 0x6000005000005000600280006030600060001121200050021011c0000000110000100,.s 0x50100920c000014091400920a0001030cc10000021405080a04049500000589,.s 0x50005051100920c050000097000920a0003030cc200050075053a0a04058d0000049d]
def set18_5_88 : List Pair := (Classify.Pack.Term.reps18_5.drop 88).zip [.s 0x50004001201900c0308040962004a0206021144190004006102960994040d0008049d,.s 0x1005010412011200120518009202010a020cda0800010507d606910114000c048a,.s 0x50005040100070003032e0002018e0215020328030005027404ee0004031c00180882,.s 0x900000301000700060100080402010a0302160000021400c60001029c0000038b,.s 0x901030004008502060604090000120012028800190009011605040a450410018f,.a 0x9021681534130240475b7a2b3a36b4f45602356b356b2 0xe0060000 3 [0x50601b4502c0402743004820005579,0x502008010002678,0xa4102200000289a],.s 0xc000604020011056000320402000a0003010b28090401000801c800080201041c0099,.s 0xc0003001105010110060000000009004108010009001900d80001081004000890]
def set18_5_96 : List Pair := (Classify.Pack.Term.reps18_5.drop 96).zip [.s 0x1000100000500040006000601000003000302000011001001d80000021d00100102,.s 0x1000100000500040006000601000003000302000011001001d80000021d00100102,.s 0x400070004000d010c053e0016000a000a1200061102090016030400d8080c0c8d,.s 0x20001000c000c061000000000020900010600000100880005020c08080407,.s 0x5000f030c0061012005160100000103000a28005804191194000500080804071b,.s 0x100000025500110a0200000a02101400240000041000010301093c000000540010011d,.s 0x100000025500110a0200000a02101e00140000002200010301093c0000035500100114,.s 0x400000101000500040100001000940202020112000021020100b4020100d80014098d]
def set18_5_104 : List Pair := (Classify.Pack.Term.reps18_5.drop 104).zip [.s 0x270265000c0526120c00620002000203280c181405016802120001041808000087,.s 0x200060001000b00420612010a00080000033010d1000000c00224060c00401014040d,.s 0x60003001100050c05000c086001020000031200c3000005d800240004010510000182,.s 0x4000a0500000102040022002201920201080002d100040a21019e020900c500100004,.s 0x600110011000608100012018a020700130a0a0801010101ba0205039000080111,.s 0x103000301000005000000060000019200030320044800510341009e0200000520700004,.s 0x1a0010000000060006000000820006080002890800000001040a0c090c000c0006,.s 0x1400140401057400000832000600920003030128000801020801a802000011001c0111]
def set18_5_112 : List Pair := (Classify.Pack.Term.reps18_5.drop 112).zip [.s 0x2001000000002000000020000080600120012080000000404000400cc000c0084,.s 0x14000604100071000608340a2400060000004b0a0a0000020101140000031100140111,.s 0x5000004010300000402340024010802130300020000050268042e0004001800140092,.s 0xc0000000a00430012000a000a0000060000d90000090003020600090000000002,.s 0xa000a0000000700060006080200000a0000d800000a00030200040a0000000181,.s 0xc00000002008302000618000a0212001204dd000009000302060009c10000000b,.a 0x9021681435130255b064f04717a2b3a36b42346b346b2 0x40040000 14 [0x810001579,0x50808081c00003678],.s 0xa00090101000400060004080000020a0000c300110a08002000050a0000140112]
def set18_5_120 : List Pair := (Classify.Pack.Term.reps18_5.drop 120).zip [.s 0x50000000c000c0025000c006c0002000203000c0004040a60010200010c0000080181,.s 0x21000a0048000000070000000409121200080200c820040a68020200050a0000080013,.s 0xc00010107020c000c000000000209080300010a0002ac020c09040004010e,.s 0x102030001000002010600060106020000070232000200600109179a0009025c14440404,.s 0x600050011040109000000096600180201001100000005043901dc00050181100c0400,.s 0x90000000a000700060100081002010a03021a0000060000ca0001068800000587,.a 0x902158143613026645aba24373524bf27b00475b475b0 0x2a0000000 97763 [0x3e5444202ce1610409c371400003578,0x23f00600464b01403f0320401428500c0329774203549910408d8c0c00007679,0x11f842000caf904002bbf40000389a],.s 0x50005000d0000002200100024013a0203000100030405006002e800010a49000c0188]
def set18_5_128 : List Pair := (Classify.Pack.Term.reps18_5.drop 128).zip [.s 0x60000050500060014001601100000021212120000000503100004030000000187,.s 0x40003000005060006001400440012011202001202001100110614000502c510000001,.s 0x50002040000000002003000220108020201120012000400600300000003cc00100103,.s 0x20003030000000008010a0102001302000028034800081118001500041810078e,.s 0x220002000c01001008050400121200020208c0000800010102060c001508080294,.s 0x20009010500060500000000000003000d00090001009c0509020008080201,.a 0x90215816371302404b577b2a4f4630b3a562356a356a2 0x80000132 5 [0x920048e0306020280e10048604c20007458,0x48402000002679,0x8840400000289a],.s 0xc00000402000c017404260010000e0200030a220000080401000003140010081c0095]
def set18_5_136 : List Pair := (Classify.Pack.Term.reps18_5.drop 136).zip [.s 0x300100000000500060806018202020203045300000151000a080c008d00000107,.a 0xa24b390216814371302536245f27b0674b504b574b570 0x60000132 2 [0x8200c10002589,0x1030342038101c0000468a],.s 0x12200030080000001010002000000821204004200101051000800040008030910580019,.s 0x600001500030003000a004401900a070022080300050328118e0808030904000008,.s 0x110030000100431203010408020906100203130012200503700d2e001c0015000c0890,.s 0x500220400000111050122110600020003098022110004007403c40018030000100c0a,.s 0xa00030000000500030006000601160000120000d40011001403060105120010000103,.a 0x902168143515023562b46b3a4ab237f24700347b347b0 0x180060000 9 [0x1651c02e90c035d450255c2010530c045b040087c10007678,0xb20800ef82008c00000389a]]
def set18_5_144 : List Pair := (Classify.Pack.Term.reps18_5.drop 144).zip [.a 0x9021681435150235b2646a2b3f2470a37b40347b347b0 0x40000158 1 [0x21004181420003579,0x81000189a],.s 0x5011401060092000708010864035508050a0500810015007005cc00800e9a0410089d,.s 0xc00020207020c000c00000000020c080500010a00060903080802040002ac,.s 0x600100092000800080091060500000015000001004080060000d500000101,.a 0x902168143715023524b326b7aa36b4f67400347b347b0 0x120060152 6 [0x212403e0802851c0bc06019514014040006568,0x101140b00402e10c0680200a104008000006579,0x8060079140290400610c00502000589a],.s 0x80000000200290012020003000601000800941081040100104a0d0581024504180130,.s 0x6000c0504000a0008002900290278060d061508110205082104dc0303005910081037,.a 0x9021681345150245236b6a234f27b0ab3470374b374b0 0x20000158 1 [0x810001678]]
def set18_5_152 : List Pair := (Classify.Pack.Term.reps18_5.drop 152).zip [.s 0x2200050102100500050206090210030088020900110a0900dc020209c204100aa1,.a 0x9021681347150245b2342367aab346f67b00374b374b0 0x60060152 2 [0x20101000002579],.s 0x1800020812007008350a2400020402040100120218000102010019000003da0410001f,.s 0x603000000030403000801080048010402040128000000d80205001302410000028b,.a 0x9051681436120355246b6a274f23b0a37b40347b347b0 0x40020125 1 [0x1c10001279,0xa180c20002578,0x100000189a],.s 0x3000c03030509011a001203010120001409220912001401780092050a001004980828,.s 0x500000300000001000020006302080010010000140006006a012e03020110004201a9,.a 0x9051681437120355b27423a46ab467f6b300347b347b0 0x20020125 1 [0x2040800002279]]
def set18_5_160 : List Pair := (Classify.Pack.Term.reps18_5.drop 160).zip [.a 0x9051681536120340374b7b5a6b263af64502354a354a2 0x80060000 2 [0x708028203000003279,0x18201d0c0c0403410004478,0x60402c1000289a],.s 0xa0002001100120500000100140010002c00120108000a05980108100201060485,.a 0x9051681436120355b2646a27bf2340ab3470374b374b0 0x20000598 1 [0x2080800002578],.s 0x200110203090209000002011400120522011c0112000a04be010a000801e20d8a,.s 0x9000000000000006006030202000a0000006204020506012000600100000600000505,.a 0x9051681346120455b2636a27bf2340ab3470374b374b0 0x20000598 1 [],.a 0x9051681347120455237b246aba3467f6b300374b374b0 0x40040123 2 [0x1400001279,0x1410001568],.a 0x9051681347120455237b24a6bab367f63400374b374b0 0x40020123 1 [0x1000001279,0xc10001568]]
def set18_5_168 : List Pair := (Classify.Pack.Term.reps18_5.drop 168).zip [.s 0x20200120540060208820a120081004e0586056200aa0102000a15a40502013840ca078d,.s 0x300120042000308120900030200000430044e001a00120050102005080100000e0089,.s 0x800060402000300300011030200000006015804940008050a00d60402010c09300307,.s 0x31000a0000000900530003140200120006080a00321110111204d61102010009360600,.s 0x10041a08450810000000080880000000060d0040c20008120001021002098e05780104,.s 0x20202080006000100420603000000500024001804860000010011480022098a04220281,.s 0x2024a0049090302212b0200002150004200100146014214421134042a000211e42483,.s 0x300120010034100030900030300140934012000080012005a1032010000040004058c]
def set18_5_176 : List Pair := (Classify.Pack.Term.reps18_5.drop 176).zip [.s 0x2000800000012023205400002030a000a00ca04580644002001000102000000fa2003,.a 0xa29b390516813566b234b045751423f47200123712370 0x20020379 2 [0xc0000167a,0x2040c00002789],.s 0xa03010800090040000201020000040205020028000014d80106001a000001120189,.s 0x110041000208030a0200010000010401220002000004c0101c00080000005e0389,.a 0xa29b390518837457b025b2456f5130614230123412340 0xc0000597 2 [0x2b08004080b00000347a,0x23080090c0721005810004679,0x620c0381011c1000368a],.s 0x24300490c40000218100041140001000520000204040028081c0002003811d2038b,.s 0x320205008112030222001303820a12100608720074040801980154152a0000097e0207,.a 0xa2348905188365761574524b3b0427f41300123712370 0x26004012a 2521 [0x20884500deba0401ed9a4302078282011e774100465c800006269,0x20884800443407002372460052af4500d2a00400b13f430031140200076ab,0x104447003a8006006979450074de040045fd4300105c02000679a]]
def set18_5_184 : List Pair := (Classify.Pack.Term.reps18_5.drop 184).zip [.s 0x32200030005121300410509018302041040010200c0004800aa11de00020186042201a3,.s 0xa0003001203200500000804100200001c000a0000031a05040002000a00220227,.a 0xab2389051884567703b556123624b3f34100124b124b0 0x600c0125 6 [0x148028702460245028401030006279,0x24301420141000347a,0x14200810100000369a],.s 0x203000024030300010008002b100e02100028017212480030014a0302000408e200a2,.s 0x800060002020a00300013002000120204110a01ac0600050001d20500010e005c0383,.s 0x80028008a002800381003002014000000190040820600000001d006000888005a0101,.s 0x42a00090043180100630c09008300001000091a41ca0408002810ce002008880186010b,.s 0x3000300030003022100000003000a0000007a004a0404007a008a0520000001000005]
def set18_5_192 : List Pair := (Classify.Pack.Term.reps18_5.drop 192).zip [.s 0x30003000002020003000000030006000601a000fa0006017800220100000c00000003,.s 0x1b004100110a200c0a088302100000090a10840000041a058e0000098601000281,.s 0x900030110080300050903080400000a0000100000041a02d40000030e00880083,.s 0x3000000000000000300030202000a0000006201160006012000620100000600000105,.s 0x490045180000210900000011000000012200020446093a012e01280000040c2301,.s 0x2010b004501120a600c4000000618000801ca113e022605380526012a000200f60385,.s 0x30003000001010000000303000006000601780022000601a000fa0100010c01000002,.s 0x1100070005000500000000090000020406000602aa052c0800010602000204]
def set18_5_200 : List Pair := (Classify.Pack.Term.reps18_5.drop 200).zip [.s 0x2000000000000010000060000008202020002006100000200000a0081001101060100,.a 0x90518130250247b237abb364578456f68a034a584a583 0x200080000 40 [0x1f2c5003b8224079840e0494e86012e40400ef0814041ed080095b030008146,0x1f2e180074a080067802003b8000004269,0x23a028035b210016d1060058f02000479a],.s 0x110500008504050005000c00520004080101010c000024006940a6008908110008008b,.a 0xab23790518835677b045b3456f5120614230132413240 0xc0060597 33 [0x1f10018180a820003279,0xa0c05c100901000348a,0x470802e080c00000369a],.s 0x2201208000400140006080205020002000006b91000001008000500003900400115,.s 0x12000000080860040609020080020004000419000100010030008004100844029f,.s 0x40a000c020000a8000c04160890020004000ec9000106000022069804100d44018d,.a 0x9051681437130255b3743a246ab467f6b200247b247b0 0x40000135 1 [0x20808080800003279]]
def set18_5_208 : List Pair := (Classify.Pack.Term.reps18_5.drop 208).zip [.a 0x9051681436130255b3646b27aa23b4f34700247b247b0 0x800a0000 5 [0x148020380b18078a01840005279,0x40402010002578,0x50802020180000389a],.a 0x9051681436130255346b6a274a37b4f3b200247b247b0 0x40080132 2 [0x1420001279,0xc00001578],.s 0x60312000900000ca1000a096000060521002200110011001100960500060009000202,.a 0xa293890516814566b234b073572345f51200132413240 0x20040000 1 [0x800001789],.s 0x11300000101000401000006100201800002020306310015002000aa00181031014e0114,.s 0x50014004100050804090001300448000003010a0000110051003c0009020001841201,.s 0x900140080080c01a402000900005e00100341021001111211003a058904090042038d,.s 0x1105110190040409050014015400120803010208610021041000fe0a90091101420402]
def set18_5_216 : List Pair := (Classify.Pack.Term.reps18_5.drop 216).zip [.s 0x50001010100140445041205240180020100020021020500b900f20098012100881588,.s 0x204000000140091060001220000000a01820aa100000080080605090318018c0200,.s 0x204000d000002100565054801740008030b0080084106410201413c0091030908420389,.s 0x14011000810825030504000a000056000008130210002442a1050c0580081808880188,.s 0x5001400140400000601860202000006110500008400000080000000800188,.s 0x50003000000200300060c0360014203080358001000550018082c0500020109cc0303,.a 0xa27b39051281635130455b267623b4f34700247b247b0 0x100040000 22 [0x31080598201300000348a,0x184602d82812b100650600582000569a,0x600c05684018810003789],.a 0xab2379051281635130455726b62374f34b00247b247b0 0x160040000 213 [0x464201d68100a380000348a,0x1184603964502ae44019643007d82000569a,0x8c4300f9420090c10003789]]
def set18_5_224 : List Pair := (Classify.Pack.Term.reps18_5.drop 224).zip [.s 0x3030500140011060603000006000a0042069c00140290080805000001000a0300,.s 0x3030500140015000c0044000606000302069c00140091080805000001048c0000,.s 0x30000002000050600000401000008004800100004020808080500000100ce0015,.s 0xa08010004002000240000000600940002020006c10200101110080509002901cc0203,.s 0x4000500060204000500140360000e0002020806840000021900080081001040840503,.s 0x20003000000000104030000060090021000d3020000140211180803810010010c090a,.a 0xa234890512815371304667235f34b05b2740247b247b0 0x20040136 1 [0x2040c00002689,0x2080c100026ab],.a 0xa27b39051281536130466b275523b4f34700247b247b0 0x80080000 5 [0x30c02040241000348a,0x828091006060202000469a,0x508050204400003789]]
def set18_5_232 : List Pair := (Classify.Pack.Term.reps18_5.drop 232).zip [.a 0x905128153613046625aba2734573b4f3b200247b247b0 0x20060000 1 [0x800001478,0xc20001679],.a 0xab238905128145713056672b3523b4f34700247b247b0 0x20080000 1 [0x308081000246a,0x800001689],.s 0x1100020040000101000006000000c20a020112000c0184004108240318200901460001,.a 0x9051281436130566a2b4ab3475b234f37200247b247b0 0xc0020138 7 [0x318024280e4403106067080800805400007578,0x32801c480b4802a8c0501c05c2802c400b0603308060080540000b679,0x6300205008880120c01a100101000689a],.s 0x1001020040020400800a0605060110002a018000800185000908240588103940860502,.s 0x12001204000002000a000203000855060000050000000000010340048d,.a 0x9051281635130455627b634aba2437f3b200274b274b0 0x800c0000 3 [0x4820001478,0x20a05440002679,0xc0000189a],.a 0xa23489051281635130455b267624b3f34700274b274b0 0x1e0060000 3377 [0x2cb8420261f8102cb840000369a,0x296844023ba83027d8c20003789,0x3504600fa505000748402184c3026cb8200b784100067ab]]
def set18_5_240 : List Pair := (Classify.Pack.Term.reps18_5.drop 240).zip [.a 0x9051281634130455236b624a3f37b0ab2470274b274b0 0x40000138 1 [0x4180c10002578,0x288050c08101010004679],.s 0x505050000000c002e001402040303000000140111000c0200030500000003,.s 0x40401000300030113053203120002000801c108d2041000dc0008002901010a660c9b,.a 0xa26b39051281537130466357bf34205b2740274b274b0 0x40040000 2 [0x141000148a,0x4080800002689,0x82000179a],.s 0x30102000300080008010202000015000a0304014c080800010008050e039e,.s 0x2c00131200000500040006111211020307100a00040349080c0809110100ca0094,.s 0x51404100413014000050044008600820a02020350160800011808581829008901080088,.s 0x500000304070006000500440120000c02130309040e010003d908580029010104080588]
def set18_5_248 : List Pair := (Classify.Pack.Term.reps18_5.drop 248).zip [.s 0xa000008020004002100060000010c02012222040000050a0028000009000409240081,.s 0x91100100008004000410004100408040004010400010104224000462008030400ce019d,.s 0x30006000105000005001000120008000400860a28010900502028000900010008008b,.a 0xab2389051281457130566237b524b3f34700274b274b0 0x600a0000 7 [0x1c6024500840103000446a,0x24102c00002689,0xc400c3000279a],.a 0xa2438905128145713056623745b234f37b00274b274b0 0x2004013a 1 [0x82020408000036ab],.s 0xc000a000902610012000009080003020100a50401000102da0508040904000111,.s 0xa0008000d026c02040006090200090080005404010001035c05080a89010a0190,.s 0x5050c00050009006b0018052200520000020104150611095803aa0400000901000013]
def set18_5_256 : List Pair := (Classify.Pack.Term.reps18_5.drop 256).zip [.s 0x8000c00000548006b0012043200000502000200b10640110002220401110003c80408,.s 0xc0000000d0025002c001400000000060004030201120003a6040805040002058c,.a 0xab2389051884567615b3b0457f5230412730132713270 0x4000013a 1 [0x810001269,0xa18082000246a,0x180000179a],.a 0x90518130240274b235ab5847b837a6f746034a6b4a6b3 0xc0040132 7 [0x211c0204013850108c03d0c0402007c20007156,0x12300705007880310c0401007810006269,0x110c040080400000379a],.s 0x50000010100060004001e00080003000000080308018801010200010a0215,.s 0x6000300050101000000240084002000090a090308031801d80201020008061203,.s 0x12020c00030c020008030008020012012102d5010501610600002805080a020499,.s 0x17004d0c000c01001a0a2208080012000112810001008801160001010409020098]
def set18_5_264 : List Pair := (Classify.Pack.Term.reps18_5.drop 264).zip [.s 0xc00140014004500270a0609600008020112220c000401000801140029000000000403,.s 0x101023004710850403120a480601080020012a040b010101d802aa1020018c08e60188,.s 0x30089080002210a0000020082001003804011040000a90302042106050946001b,.s 0x801010049094b00500502090000080502020208f00465046100160028110800e20c9b,.s 0x220080080004110a0a1408008a001002820a041000011000020021000c0946001e,.a 0xa29389051884756612b3b042551473f42300132713270 0x20060138 1 [0xc20001679,0xc000017ab],.s 0x300030303000000060006030600020022034800110054001128280000030003000410,.s 0x200101000310001206000000080116020a08050304011d0018000c086100180419]
def set18_5_272 : List Pair := (Classify.Pack.Term.reps18_5.drop 272).zip [.s 0x46210000032200202c031a0102001102140021030401951048000512380502079b,.s 0x50022000500090004100600200122100600490200000806450028000006400912001e,.s 0x10000050002000800020000000001050401030800040010000400290302029e,.s 0x80080d00a00a06040600000013001308200501000000cc05010205018e0007,.s 0xa0009000100020002000000010000001c00010501009c000104010102009c,.s 0x6040200050005000400140008000000090a090000000101d4000000010414001b,.s 0x2000061201000914020004000c0008043900090100030006c600090a400110028f,.s 0xc000a0009026100120000090800030201002d0401000102da0508040904000111]
def set18_5_280 : List Pair := (Classify.Pack.Term.reps18_5.drop 280).zip [.s 0xa0008000d02e40206000609020009004000540401000103d405080a49010a0118,.s 0x6060300080008006002180000007001310630000c0511000800000605056400060018,.s 0x60000060500020422021203780002003000300244070100090a38040800400302008b,.s 0x40a041000110802002208040502000008000a4900000201011600000a59031e0012,.s 0x30022020910010824100000040000012001220a4904150b6800a8040d0c790814011a,.a 0x9051681436130255346b6247aa23b4f37b002b472b470 0x120020000 1 [0xf460149140b9c40247080ddc300bf04004c00007279,0x1f0c012c200690400540000489a],.s 0x60000050500060014000600100000030a0a0a0000000900100000030003000002,.s 0x130006000c000200a30212040a110a00000370045405100111031214040475030a020d]
def set18_5_288 : List Pair := (Classify.Pack.Term.reps18_5.drop 288).zip [.s 0x1000000009000400041104000000000600040300010201033c100405340002039e,.s 0x10004022502040004000000000113020504000129030a0428021d00020097,.s 0xa000002000902400206040010040021001900210101030102c800200219080c020f,.s 0x2100720005080612060802000600000322101b100405700386002000040100000c,.s 0x50002000c0406000c0042050c00000300040a000002500200000005080a0c0008,.s 0x5001204020c0000120920000a02010003001900000400046a00050020050c040c,.s 0x23100300113028212000a020001006000840098019008041024011e1132000a4034000b,.s 0x2000500010202000000420108021203620100001c00140228080c0140001a019a05a5]
def set18_5_296 : List Pair := (Classify.Pack.Term.reps18_5.drop 296).zip [.s 0x1200110040000209000003180300000106040004520802000005f60008000a018a040d,.s 0x500000300000001020100080342000000320004100401020056013200080302004c028d,.s 0x9000000030002002200020000000600040022013a0512080600320100000200d0028c,.s 0x20102410842000b0a000202044404120012110a0012000601320470001200060024,.s 0xa00030340084b00400900000204120018000800e800120050003004400902101a00a3,.a 0xa2938907158145772634613b5b0423f45200123512350 0xc0040000 88 [0x30c00a100441000346a,0x186009080960005010004689,0xb4100017ab],.s 0x220002d0100000800c41212050009080043000102200111001110c81039000001c6050b,.s 0x5000900090440002900000542001804010201000004100c0501f804490011204e0400]
def set18_5_304 : List Pair := (Classify.Pack.Term.reps18_5.drop 304).zip [.s 0x600000505000000060014005601100000034210100000001403000000000100020182,.s 0x600000501000000060014005600120000014008020000021403000000011911000102,.s 0x200030111023308060002000001060000007002ee0146082e022809700012011e242d,.a 0xa29369071681367624b5b042372534f45100123512350 0x40060000 2 [0xc0000148a,0x1010001589,0x18a05100a1808200047ab],.s 0x203050200000102030222000901480174031800120240018c084203700112009e222b,.s 0x6014401010001110010471142020a00620302080a011600aa0a720272010001a8052e,.s 0x200090100010902150229020c09000109020106e80242003900d50371021900011295,.s 0xa000803000231020400010900001100100009050100100ac90000020904890335]
def set18_5_312 : List Pair := (Classify.Pack.Term.reps18_5.drop 312).zip [.s 0xa01100233000002820602080200220084000801f801040822081c0938000a4014040f,.s 0x900880000100a00401200000101000504088040020040080a000800400002019e22ae,.s 0xa00090342004a004b0a0200000c440004080200c00014082810120400000201d0008a,.s 0x302230002000200020001000600060032012e0802010000380910000000dc010b,.a 0xa29b390716814366257bb052472345f51300123412340 0x40000129 2 [0x808100000246a,0x41004181020003589,0xc2000178a],.s 0x2050101054201000012000105060004000409380456002800aa0138010204022085,.a 0xa29b390716814377b256b0546f6230512340132413240 0x40040000 2 [0x3080a08180000347a,0x820001589,0x101000168a],.s 0xa000a0000000c004d0006000608020000000000d800000a0001020000000101800180]
def set18_5_320 : List Pair := (Classify.Pack.Term.reps18_5.drop 320).zip [.s 0xa0000000c054c0064000c0464100c0502020300e00641060000820500020920c60507,.s 0xa000a01010004018002040000180000000051021100050a2000aa00280401018e0190,.s 0x100840842000008080002000a0402022000790101010101320554083100800098,.s 0x402000a010002000004010200020a900002034000780104083105100031001411920892,.s 0x60009000500050006000c0060001400000a40060000110a0901b60200020110000109,.a 0xa29b390718836577b234b0546f6120514230132413240 0xa0020000 22 [0xc200b040100000348a,0xc40090c0282013040a000005569],.s 0x50003002100140c4105560504010a0303000100180a44042900cc00000001010a0585,.s 0x500000010001401910612098600080021068104810001008100d8090801090880041f]
def set18_5_328 : List Pair := (Classify.Pack.Term.reps18_5.drop 328).zip [.s 0x50400002104100c440500055000180101020108000844043100ce0060001100421402,.s 0x5041200310014004404560414001a0203020008180805003100540a69001801000017,.s 0x5040000220514054404060c50001a010302030c210840001005ca0061001001000089,.s 0x14008400411204022410060a004054080000320a800404022101040561000049c6010c,.s 0x90043051401050c0c00400804090002010205004502a1049c00080108010e019a,.s 0x100050104000400040000000001000201000402280086000800080182019e,.s 0x5100310842000309420002070000000002007c0a44082a01060c420002113620a3,.s 0x8102100033104212030002040c00820906011408040132418e0c600000001a0020]
def set18_5_336 : List Pair := (Classify.Pack.Term.reps18_5.drop 336).zip [.s 0x10001000214060500050000000001010410000200a90084001002090801051e,.s 0x8110313056002820610094005120286082201a20446013005380928001a500e2181,.s 0x3004101310c4300030810094104140b241006000a0c0600fa0d28095800001052042d,.a 0xa29b39071883745725b6b0524f5130614230123412340 0x1200205b7 21 [0xd00c05d0201070406ac0000447a,0x1a07011b18035c50308100ab0301230805cc10007569,0x6810012c301060806e01000468a],.s 0x110042034a10010020114000030b0001000102103a06440de2008e0048080200d622a2,.s 0x210012000910010921004208020102020210020410060108c100340040001001c4118c,.s 0x300050048004504000522000204000002041806010019003600400001210a128d,.s 0x8110310056002800614094408840512028302a104450031049c092902182982040b]
def set18_5_344 : List Pair := (Classify.Pack.Term.reps18_5.drop 344).zip [.s 0x802000141054d0140090c0542100c0d00020102190445006121ba007002182188060b,.s 0x5004101200c41020508000940100c040001030a100c0402f9000c00580011290e051d,.s 0x900115080004010842080001300202010008000205002900320a74403800881207,.s 0x81021403311405104800840304020001130821080540a80c300a65002400000115,.a 0xa27b390712816377b456b0526f6340514230132413240 0x400205b6 3 [0xa101810002589,0x5080608140000369a],.s 0x1101100051000008440500000600800c00020200090045081d002800280009080a1005,.s 0x210004010400000200030a026400081222010a080000450215002812280008080a1185,.s 0xc000600140031060c01240008020003130a000000020d04100401000801060383]
def set18_5_352 : List Pair := (Classify.Pack.Term.reps18_5.drop 352).zip [.s 0xc0024000100120031000a0c0a01e20000020008d10000008d00000c00010901840203,.s 0xa00030104000504060306003200040005123a04100045029408380220100100221187,.s 0x201000110012001050000000200100000000302c10a1100110078087100100120048f,.a 0xa23489071281637724566b234b0435f45100132513250 0x4006013a 1 [0x6201430002589,0x80000169a],.s 0x2651008000c016012060006000a142200000085110c060c00001428050009080100,.s 0x201000021110001040000000200040000000302c1120d00090078105000100108028f,.s 0x2200691100000211060002080201020300124210090a4908200001000c0302118a,.s 0x401000000000000060306024101060000002210000042000003280050001200000404]
def set18_5_360 : List Pair := (Classify.Pack.Term.reps18_5.drop 360).zip [.s 0x11100940042120402440f0a0842400e162108210a840141020108400078090940ce1106,.s 0xc000c0244001405210a0a0076084c0a2202010a00040100010010002900000108000e,.s 0x2202030001120300220003010000000506087401720408019a01581120000a018c0009,.s 0x100000000000212004205000202001204c0000010500042000000200050001200000004,.s 0x4010000090302013204230012020405000002102202460522003c0670001008500389,.s 0x20106020003050101032601000108021b00090a39024900b111c800700009101e171e,.a 0xa27b39071883756746b5b0426f6130451230123512350 0x60040000 2 [0x800001259,0x142020101c0000348a],.s 0x12008200410a0a01621200022114220d02008240e602020102003e0628000000040324]
def set18_5_368 : List Pair := (Classify.Pack.Term.reps18_5.drop 368).zip [.s 0x1200170043000111220001002101080d0804160818060600e000be0008010801c806aa,.s 0x1800120041020011100002000100000808100a018000000100001e00080012015e0129,.s 0x308010a0002022a003a00000503000804081828001c0468003204100472000201a800ac,.s 0x20209001300030823000500030908012e0a420076010605ba00e40572020200a81786,.a 0x9071281634130455b02336a7bb2a46fa4702406740672 0x60060135 4 [0x240000189a],.a 0x9071281634130455b02336b7ab2a47fa4602406740672 0x40080000 4 [0xc00001569,0x1400001578],.s 0x100011100030200001100000f0200080402001104840a1500900464006101110008001f,.s 0x1100420021001000000a000602000a0012051008190a41000000240000000105c00486]
def set18_5_376 : List Pair := (Classify.Pack.Term.reps18_5.drop 376).zip [.s 0x1203410123020000100000070000080c20001000040a150014240c00180011004c0015,.s 0x1203410120001001000212061200080a32061200010a15001120080019001104c40419,.a 0x9071281635130455b0727b3a6b2a46fa3402403640362 0x60020135 4 [0x2000001478],.s 0xc000a000600210034060c0062080600080341049d0504020904100401030001ce0115,.s 0x600020004000500000004018a020001080a080004020804000009000900c60016,.s 0x6000001070011000404000028000400080100222006050209240c0018030101460587,.a 0x9071281635130455b0727a3b6a26b4f63402403b403b2 0xc0080000 672 [0x12410001478,0x320c03a1008410003569,0xcc0000189a],.s 0x5000600060005000500080020003a030a03401214004500880420000101000000001e]
def set18_5_384 : List Pair := (Classify.Pack.Term.reps18_5.drop 384).zip [.a 0x907128163413045502b3f04b1b2a67a37462364736472 0x60020000 8 [0x243024203400003578,0xc0000189a],.s 0x12000a0041002000070a060014030202020a3002d00901021c200000000a1100260014,.s 0x405000202140411020403480080004e020402c1065b0a41020100340870008909060182,.s 0x10000020111011001040000000200080000000302c10a1500110078087100100120049b,.s 0x1401010000080a0002000c0002030300000a000204000c0011000101220586,.s 0x120014005501200006080e101600060006030012220005001d20080010030101a00089,.s 0xc020000040521002000180282007802020383080106140001001004010099082c0405,.s 0x10001000300000000000200020000000200980004008c00040001010001ac001e]
def set18_5_392 : List Pair := (Classify.Pack.Term.reps18_5.drop 392).zip [.a 0x9071281635130455027bf04b1b2a36a34672374637462 0x40000132 4 [0x1410001478],.s 0x600000100000002020000000a0006034908080000000400080010000100040088,.s 0x60010001100000006000001420806000a08090000000400140800030904800108,.s 0x60006000100040506000c0074004e03040028080a0011008820000000010100ac0080,.a 0x9071281534130466a2b3a37b4f35207b2450245b245b0 0x60000136 9 [0x103008202810003569,0x820001678],.s 0x5000000010085061203000008001003100280000402d900000000050001cc0513,.a 0x907128153413046623aba2437f35b07b2450254b254b0 0xe0020000 30 [0xb8301d0202d81023800004569,0x37410001678,0x2281000189a],.s 0xa000500000007000600060008000012000ac00004001800000000120003020010]
def set18_5_400 : List Pair := (Classify.Pack.Term.reps18_5.drop 400).zip [.s 0x22000500002101000000120000000a2222010200110905021d200c0005002400000100,.s 0x10000210111010010071006000600040904030308050a1508d00068007001050312021d,.s 0x6000305000005050000100030018e030803082228001102cc2008000103010006008b,.s 0x10c00070403000504650406007400060303000b0a08000500cc04740471000900000008,.s 0x6000000040501000600120064008602060022060200010101200c0000030900ac0016,.a 0x907128153613046672aba2437f7b503b2450254b254b0 0x60040000 6 [0x1c00001478,0xc201c102400003569],.s 0xc0003050104010061060a006800820308024b4807020401c8001c0404013d09820214,.s 0x10000011041000420201020603000110091203120800200000d90404006100110016058a]
def set18_5_408 : List Pair := (Classify.Pack.Term.reps18_5.drop 408).zip [.s 0x200020003000300010000020000040000009d0002005d040000010001024800bd,.s 0x200020003000000000001020000000004009d00020019040000010001020c00bd,.s 0x16010206000211060000100a0900080c500189000200940408001101090a440732,.s 0x300000000030000120500030002000008040800280050080420200001000106010089,.s 0x9000200020000000000050a0100000004028c0a00021a040000010001000d01ae,.s 0x5000000120006080000000821032000040000051d034300030420000100000141011b,.s 0xa0000000600080021000c0208210803200204000c05430a03200000010301044800ac,.s 0x210000001421020000210500000008000008000300004100410428000100000109042c]
def set18_5_416 : List Pair := (Classify.Pack.Term.reps18_5.drop 416).zip [.s 0x210303001221100003088204000803240404010017005104110038080041050688043f,.s 0x10500000111010602010010040008220c06000020110052001104480071084100120417,.s 0x30009030a000b0069000b030205200216080601220406087400e80008030000d8042f,.a 0x907158143512036645aba2437725b4f23b00345b345b0 0xa0040000 5 [0x190c08c20002269,0x4040050c01020003678,0x21040a40000289a],.s 0x500030009030800a20023006106120002010a01220504046601ce0600000000d60325,.s 0x3001a030300010a290002030300220132080801ba0506007401320510090801c606a8,.s 0x9000601030309006a03110013010c000200b61118065a053801c60110010201040686,.a 0x9071581637120340354b5726b746abf6a3023b4a3b4a2 0x140020000 11 [0x3e86000e0800ae0800fc00004269,0x2e82814a84039806051c0803c00800a000006458]]
def set18_5_424 : List Pair := (Classify.Pack.Term.reps18_5.drop 424).zip [.s 0x500080000000900680000006006000100000201880406006000220612090801220487,.a 0x907158143712036674aba2734f7b5023b450354b354b0 0xc0000000 16 [0x10280904009060270809e080ac00006269,0x70801a0809800003568,0x808028080940000389a],.s 0x21001200800002080002002803080821000888004c00060520086000000092049e0583,.a 0x9071581345120466a3b5a24b772534f23b00354b354b0 0x40080000 12 [0x4101c10002269,0xc20001678,0x140000189a],.s 0x1800110200005209220002210000000006083401a421000048021405000012011e0202,.s 0x120011001203430306090503000024002400380006210003ca02180000010005140302,.s 0x60009000904650600000c05000011050208290009041804dc0100020000260109,.s 0x900030208032800010202050620820210000300b800500021090e0500069809800280]
def set18_5_432 : List Pair := (Classify.Pack.Term.reps18_5.drop 432).zip [.a 0x9071581637130240254b5b367634abf47a023a7b3a7b2 0x180020000 55 [0xbe01801120800d18200bb800004269,0x17c080200238155c1805628a021fc401e781804b5080003020036000009458,0x5f22005080c021584006b01000489a],.s 0x212000001410800040c050a0010000202000002006000102000010000600010002e0493,.s 0xa00080029000000000424090000110610000800000200044c05000c0000ae0302,.a 0x9071581635130240254b5647bf4a30673ab23b7a3b7a2 0xc0000132 3 [0x421008010002269,0x404004860350808c0806c00005478],.s 0x100120810008404020c220100000203000405000900180012020008190592018b,.s 0x10010001408800c04060601000012011008010009001800120111041c0004018b,.s 0x900110480082103600406030000840008083200010050002008c805014209019c0209,.s 0x30000000600150300042c010600060229022100280541002105180311001805000202]
def set18_5_440 : List Pair := (Classify.Pack.Term.reps18_5.drop 440).zip [.s 0x6000000030002008000120061060e00280022010603000100011800000502009c0586,.a 0x9071681436120355b064f03416a27bab3472374b374b2 0x40020000 8 [0x810001259,0xa101010002578,0xc0000189a],.s 0x60000050a0002008000120031060e00280506202203000412080a0000050200d40586,.a 0x9071681436120355b064f0341672ab7b3a423a4b3a4b2 0x40000126 2 [0x1000001578],.a 0x9071681436120355b064f03416a27ba37b423b473b472 0x20020000 8 [0x800001259,0x2040800002578],.a 0x9071681436120355b064f0341672ab7a3b423b4a3b4a2 0x80020000 112 [0x4c00001259,0x60206800002578],.a 0x9071681437120355b074f03417b2a6b3a462364a364a2 0x80000125 4 [0x6010001259,0x2410001568],.s 0x1a00000002080a0002000000060102080401a80102000001200018090800c606a6]
def set18_5_448 : List Pair := (Classify.Pack.Term.reps18_5.drop 448).zip [.s 0x140014054b000008200032000200022500010428000002040a0432060800020014038e,.s 0x600000002002000000013020c0518001610120102000000a0051001020046068f,.a 0x9071681437120355b074f03417a2b6a36b423b463b462 0x20020000 4 [0x800001259,0x3040c00002568],.s 0x5000603000002010103300032001e01100112101200060078002c0308000000cc0329,.s 0x6000a000a0003001900110560020801280928010e0308050a05dc000204080120058a,.s 0xc00060202002b003a00030560040c0518210a081c0708000a055c051000100180078c,.s 0x6000000020003000100220061020a00300022010600000100001e0300001201960200,.s 0xa00000009002b00010003040e04181112001201000400005c0512110000300503]
def set18_5_456 : List Pair := (Classify.Pack.Term.reps18_5.drop 456).zip [.s 0x1000210000002020a030012038202020a5a000000520042050201220060008001100181,.a 0x9071681346120455036bf04b1b273a736a42346a346a2 0x40060000 2 [0x1c20001259,0x1c20001578,0x80000189a],.a 0x9071681346120455036bf04b1b2a37a34672364736472 0x60000123 4 [0x2410001259,0x24201010002578],.s 0x10000020110000309050a23000a0306000c016800160342058c023a0360011005100081,.s 0xa00000013001109240006010208020022222203200500048c020c00000210011a0484,.s 0x1100120043001100050003030a0a082000001200120002008e0266000201000038000f,.s 0x1000100030000000000020000000201000098000400ae01060002010000bc020e,.a 0x9071681347120455037bf04b17a236ab3462346b346b2 0x40040000 14 [0x810001259,0x1c10001568,0x80000189a]]
def set18_5_464 : List Pair := (Classify.Pack.Term.reps18_5.drop 464).zip [.a 0x9071681347120455037bf04b1b2a36a34672374637462 0x60000123 4 [0x2010001259,0x1010001568],.s 0x60000000000000202000a000601040368080801040120000000120002002206a5,.s 0x120012001200400006000000800a0c20200028020e0000000202000002030001340029,.s 0x600020000000000060348020a0108000a080c0104002200000012000001a80624,.s 0x60311008608080c8104090a090a6000250221054d0001001804cc00000a01049202a5,.s 0x6050c040004020019000900890001000105080001040900dc0001425908810708,.s 0x5000a000804430010000100090600000404240010000904950101024c04030305,.s 0x6050004020400000800110088000400010108000100110014000142080a820807]
def set18_5_472 : List Pair := (Classify.Pack.Term.reps18_5.drop 472).zip [.s 0x6000c040000080011000800190601000000090000040004c90000081c08110303,.s 0x6000c040000080008001100190604000000110000040004c50000041c10090303,.a 0x907161302402b455736bb3a4783467f46a02367a367a2 0x1a0020132 268 [0x1d428017709010282007610702bf4180ae40501f901002b303000e408009341000a158,0x1d5200102470087918021ac50079d100095c300091080035810008259,0x1d41c0022c60028714021844005d70c0104420000b04000dc0000889a],.s 0x60000020700040300032e000400220022003204390100031805060311020900020a8f,.s 0x500800a0500800c0001460008060300020a60001000080d4801010a0c00060214,.s 0x40001000100080002000000000001040100010201009c0001001d0102029e,.a 0x907161302402b455637bb346a83746f47a023a673a672 0x1e0040000 2783 [0x23e0600b7b8401ccc83020f58200384850138f010006158,0x23e04003848300045820003259,0x10d14202163c100b2340000389a],.s 0xa000000060031002100020008000606090031002100010101055e050102100500001f]
def set18_5_480 : List Pair := (Classify.Pack.Term.reps18_5.drop 480).zip [.s 0x400040000000500040000008c000000000001000106010015000100010089019d,.s 0x400040005000000000004008c000000010001000106010019000100010085019d,.a 0x9071681346150245346b6a273ab347f7b200234b234b0 0xa0060152 22 [0x1c400b0c04820003259,0xd0c09c20002578,0x7040740000289a],.a 0x9071681345150245736b7b2a4a26b3f63400234b234b0 0x80060000 2 [0x6200c0c0d8406810004259,0x3c00001678,0xc1000189a],.s 0x400040005000500040000008c00010000000100010601005d0001000100c1019d,.s 0xa0305000c000d026502040480050d00310280042100010a19005d00000688448c0234]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_0 : good 18 openCases18_5 set18_5_0 = true := by decide +kernel
  private theorem pass18_5_8 : good 18 openCases18_5 set18_5_8 = true := by decide +kernel
  private theorem pass18_5_16 : good 18 openCases18_5 set18_5_16 = true := by decide +kernel
  private theorem pass18_5_24 : good 18 openCases18_5 set18_5_24 = true := by decide +kernel
  private theorem pass18_5_32 : good 18 openCases18_5 set18_5_32 = true := by decide +kernel
  private theorem pass18_5_40 : good 18 openCases18_5 set18_5_40 = true := by decide +kernel
  private theorem pass18_5_48 : good 18 openCases18_5 set18_5_48 = true := by decide +kernel
  private theorem pass18_5_56 : good 18 openCases18_5 set18_5_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_64 : good 18 openCases18_5 set18_5_64 = true := by decide +kernel
  private theorem pass18_5_72 : good 18 openCases18_5 set18_5_72 = true := by decide +kernel
  private theorem pass18_5_80 : good 18 openCases18_5 set18_5_80 = true := by decide +kernel
  private theorem pass18_5_88 : good 18 openCases18_5 set18_5_88 = true := by decide +kernel
  private theorem pass18_5_96 : good 18 openCases18_5 set18_5_96 = true := by decide +kernel
  private theorem pass18_5_104 : good 18 openCases18_5 set18_5_104 = true := by decide +kernel
  private theorem pass18_5_112 : good 18 openCases18_5 set18_5_112 = true := by decide +kernel
  private theorem pass18_5_120 : good 18 openCases18_5 set18_5_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_128 : good 18 openCases18_5 set18_5_128 = true := by decide +kernel
  private theorem pass18_5_136 : good 18 openCases18_5 set18_5_136 = true := by decide +kernel
  private theorem pass18_5_144 : good 18 openCases18_5 set18_5_144 = true := by decide +kernel
  private theorem pass18_5_152 : good 18 openCases18_5 set18_5_152 = true := by decide +kernel
  private theorem pass18_5_160 : good 18 openCases18_5 set18_5_160 = true := by decide +kernel
  private theorem pass18_5_168 : good 18 openCases18_5 set18_5_168 = true := by decide +kernel
  private theorem pass18_5_176 : good 18 openCases18_5 set18_5_176 = true := by decide +kernel
  private theorem pass18_5_184 : good 18 openCases18_5 set18_5_184 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_192 : good 18 openCases18_5 set18_5_192 = true := by decide +kernel
  private theorem pass18_5_200 : good 18 openCases18_5 set18_5_200 = true := by decide +kernel
  private theorem pass18_5_208 : good 18 openCases18_5 set18_5_208 = true := by decide +kernel
  private theorem pass18_5_216 : good 18 openCases18_5 set18_5_216 = true := by decide +kernel
  private theorem pass18_5_224 : good 18 openCases18_5 set18_5_224 = true := by decide +kernel
  private theorem pass18_5_232 : good 18 openCases18_5 set18_5_232 = true := by decide +kernel
  private theorem pass18_5_240 : good 18 openCases18_5 set18_5_240 = true := by decide +kernel
  private theorem pass18_5_248 : good 18 openCases18_5 set18_5_248 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_256 : good 18 openCases18_5 set18_5_256 = true := by decide +kernel
  private theorem pass18_5_264 : good 18 openCases18_5 set18_5_264 = true := by decide +kernel
  private theorem pass18_5_272 : good 18 openCases18_5 set18_5_272 = true := by decide +kernel
  private theorem pass18_5_280 : good 18 openCases18_5 set18_5_280 = true := by decide +kernel
  private theorem pass18_5_288 : good 18 openCases18_5 set18_5_288 = true := by decide +kernel
  private theorem pass18_5_296 : good 18 openCases18_5 set18_5_296 = true := by decide +kernel
  private theorem pass18_5_304 : good 18 openCases18_5 set18_5_304 = true := by decide +kernel
  private theorem pass18_5_312 : good 18 openCases18_5 set18_5_312 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_320 : good 18 openCases18_5 set18_5_320 = true := by decide +kernel
  private theorem pass18_5_328 : good 18 openCases18_5 set18_5_328 = true := by decide +kernel
  private theorem pass18_5_336 : good 18 openCases18_5 set18_5_336 = true := by decide +kernel
  private theorem pass18_5_344 : good 18 openCases18_5 set18_5_344 = true := by decide +kernel
  private theorem pass18_5_352 : good 18 openCases18_5 set18_5_352 = true := by decide +kernel
  private theorem pass18_5_360 : good 18 openCases18_5 set18_5_360 = true := by decide +kernel
  private theorem pass18_5_368 : good 18 openCases18_5 set18_5_368 = true := by decide +kernel
  private theorem pass18_5_376 : good 18 openCases18_5 set18_5_376 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_384 : good 18 openCases18_5 set18_5_384 = true := by decide +kernel
  private theorem pass18_5_392 : good 18 openCases18_5 set18_5_392 = true := by decide +kernel
  private theorem pass18_5_400 : good 18 openCases18_5 set18_5_400 = true := by decide +kernel
  private theorem pass18_5_408 : good 18 openCases18_5 set18_5_408 = true := by decide +kernel
  private theorem pass18_5_416 : good 18 openCases18_5 set18_5_416 = true := by decide +kernel
  private theorem pass18_5_424 : good 18 openCases18_5 set18_5_424 = true := by decide +kernel
  private theorem pass18_5_432 : good 18 openCases18_5 set18_5_432 = true := by decide +kernel
  private theorem pass18_5_440 : good 18 openCases18_5 set18_5_440 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_5_448 : good 18 openCases18_5 set18_5_448 = true := by decide +kernel
  private theorem pass18_5_456 : good 18 openCases18_5 set18_5_456 = true := by decide +kernel
  private theorem pass18_5_464 : good 18 openCases18_5 set18_5_464 = true := by decide +kernel
  private theorem pass18_5_472 : good 18 openCases18_5 set18_5_472 = true := by decide +kernel
  private theorem pass18_5_480 : good 18 openCases18_5 set18_5_480 = true := by decide +kernel
end
def table18_5 := set18_5_0 ++ set18_5_8 ++ set18_5_16 ++ set18_5_24 ++ set18_5_32 ++ set18_5_40 ++ set18_5_48 ++ set18_5_56 ++ set18_5_64 ++ set18_5_72 ++ set18_5_80 ++ set18_5_88 ++ set18_5_96 ++ set18_5_104 ++ set18_5_112 ++ set18_5_120 ++ set18_5_128 ++ set18_5_136 ++ set18_5_144 ++ set18_5_152 ++ set18_5_160 ++ set18_5_168 ++ set18_5_176 ++ set18_5_184 ++ set18_5_192 ++ set18_5_200 ++ set18_5_208 ++ set18_5_216 ++ set18_5_224 ++ set18_5_232 ++ set18_5_240 ++ set18_5_248 ++ set18_5_256 ++ set18_5_264 ++ set18_5_272 ++ set18_5_280 ++ set18_5_288 ++ set18_5_296 ++ set18_5_304 ++ set18_5_312 ++ set18_5_320 ++ set18_5_328 ++ set18_5_336 ++ set18_5_344 ++ set18_5_352 ++ set18_5_360 ++ set18_5_368 ++ set18_5_376 ++ set18_5_384 ++ set18_5_392 ++ set18_5_400 ++ set18_5_408 ++ set18_5_416 ++ set18_5_424 ++ set18_5_432 ++ set18_5_440 ++ set18_5_448 ++ set18_5_456 ++ set18_5_464 ++ set18_5_472 ++ set18_5_480
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_5 : Eliminate 18 Classify.Pack.Term.reps18_5 openCases18_5 := by
  exact Audit.Short.finish table18_5 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_5_0 pass18_5_8) pass18_5_16) pass18_5_24) pass18_5_32) pass18_5_40) pass18_5_48) pass18_5_56) pass18_5_64) pass18_5_72) pass18_5_80) pass18_5_88) pass18_5_96) pass18_5_104) pass18_5_112) pass18_5_120) pass18_5_128) pass18_5_136) pass18_5_144) pass18_5_152) pass18_5_160) pass18_5_168) pass18_5_176) pass18_5_184) pass18_5_192) pass18_5_200) pass18_5_208) pass18_5_216) pass18_5_224) pass18_5_232) pass18_5_240) pass18_5_248) pass18_5_256) pass18_5_264) pass18_5_272) pass18_5_280) pass18_5_288) pass18_5_296) pass18_5_304) pass18_5_312) pass18_5_320) pass18_5_328) pass18_5_336) pass18_5_344) pass18_5_352) pass18_5_360) pass18_5_368) pass18_5_376) pass18_5_384) pass18_5_392) pass18_5_400) pass18_5_408) pass18_5_416) pass18_5_424) pass18_5_432) pass18_5_440) pass18_5_448) pass18_5_456) pass18_5_464) pass18_5_472) pass18_5_480) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_5 : List Nat := []
theorem final18_5 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_5 retained18_5 :=
  finish18 _ _ _ screened18_5 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_77 : Certificate := ([(0,8),(0,10),(0,11),(1,9),(1,10),(1,11),(2,10),(3,11),(4,11),(5,11),(6,11),(7,11)],[2,10,11,0,1,8,9,3,4,5,6,7],2545084,240)
end Orchard.Orbit
namespace Orchard.Stage
def s18_77_0 : List Triple := Classify.Keys.row 5 0x29b8ab39a47a56a
def s18_77_1 : List Triple := Classify.Keys.row 2 0x29b8ab
def s18_77_2 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_77_0 : List (List Triple) := [s18_77_0]
private def maps18_77_0 : List Nat := [946146921165110079655861104672768,946150402871470569788159069257728,946150547942568923543677146759168,946146930232053726769960781611008,946150411938414216902258746195968,946150566076456217767512746754048,946147002767602903651834432585728,946150702080610924417658655080448,946150711147554571527394578137088,946151645042750223832263283703808,946151862649397754465789541613568,946151871716341401575525464670208,946150566359798206739692466208768,946150711430896560499574297591808,946148086550710722226653269065728]
def kids18_77_1 : List (List Triple) := [s18_77_1]
private def maps18_77_1 : List Nat := [945854766390185722935921820581888,946146766177042111869160610070528]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_77_0 : allSteps graph18_77.1 kids18_77_0 (starPaths graph18_77.1 s18_77_1 0xb9876543210a 8) maps18_77_0 = true := by decide +kernel
  theorem branch18_77_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_77_0, Remainder graph18_77.1 B m keys) :
      Remainder graph18_77.1 s18_77_1 m keys :=
    reduce 0xb9876543210a 8 maps18_77_0 pass18_77_0 h
  private theorem pass18_77_1 : allSteps graph18_77.1 kids18_77_1 (starPaths graph18_77.1 s18_77_2 0xa9876543210b 4) maps18_77_1 = true := by decide +kernel
  theorem branch18_77_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_77_1, Remainder graph18_77.1 B m keys) :
      Remainder graph18_77.1 s18_77_2 m keys :=
    reduce 0xa9876543210b 4 maps18_77_1 pass18_77_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_77 : List Nat := [0x9ab78a58946a45736835a34928b269237167148125079056024013,0x9ab68a57847a45938935a34628b269237167148125079056024013,0x8ab69a57848945a37a35934629b267238168147125079056024013,0x8ab68959a46a45737a35834929b278236167148125079056024013,0x8ab68959a47846a37a35834929b257236167145128079056024013,0x8ab59a57848946a37a36929b267245238168147135079056034012,0x8ab59a57848946a37a36934529b267238168147125079056024013,0x8ab69a58947a46837835a34929b257236167145128079056024013,0x8ab69a57847a45938935a34629b268237167148125079056024013,0x8ab68959a47a45836a35734929b267238178146125079056024013,0x8ab59a57847a46938936a34529b268237167148125079056024013,0x8ab68957a49a45836a35934729b267238178146125079056024013,0x8ab68957a46a45939a35834729b278236167148125079056024013,0x8ab67a59a48945736935834a29b268237178146125079056024013,0x8ab67a59a46945838935734a29b278236168147125079056024013,0x8ab67a58949a45736935a34829b268237178146125079056024013,0x8ab67a58946945a39a35734829b278236168147125079056024013,0x8ab67a58946945a39a37829b257248236168147135079056034012]
theorem sub18_77 : reps18_77 ⊆ reps18_77 := fun _ h => h
private def u18_77_0x0 := Classify.Keys.row 6 0x29b8ab39a47a56a049
private def u18_77_0x0x0 := Classify.Keys.row 7 0x29b8ab39a47a56a049579
private def u18_77_0x0x0x0 := Classify.Keys.row 8 0x29b8ab39a47a56a049579689
private def u18_77_0x0x0x0x0 := Classify.Keys.row 9 0x29b8ab39a47a56a049579689015
private def u18_77_0x0x0x0x1 := Classify.Keys.row 9 0x29b8ab39a47a56a049579689025
private def u18_77_0x0x0x0x2 := Classify.Keys.row 9 0x29b8ab39a47a56a049579689035
private def u18_77_0x0x1 := Classify.Keys.row 7 0x29b8ab39a47a56a049589
private def u18_77_0x0x1x0 := Classify.Keys.row 8 0x29b8ab39a47a56a049589679
private def u18_77_0x0x1x0x0 := Classify.Keys.row 9 0x29b8ab39a47a56a049589679016
private def u18_77_0x0x1x0x1 := Classify.Keys.row 9 0x29b8ab39a47a56a049589679026
private def u18_77_0x0x1x0x2 := Classify.Keys.row 9 0x29b8ab39a47a56a049589679036
private def u18_77_0x1 := Classify.Keys.row 6 0x29b8ab39a47a56a059
private def u18_77_0x1x0 := Classify.Keys.row 7 0x29b8ab39a47a56a059469
private def u18_77_0x1x0x0 := Classify.Keys.row 8 0x29b8ab39a47a56a059469789
private def u18_77_0x1x1 := Classify.Keys.row 7 0x29b8ab39a47a56a059489
private def u18_77_0x2 := Classify.Keys.row 6 0x29b8ab39a47a56a069
private def u18_77_0x2x0 := Classify.Keys.row 7 0x29b8ab39a47a56a069459
private def u18_77_0x2x0x0 := Classify.Keys.row 8 0x29b8ab39a47a56a069459789
private def u18_77_0x2x1 := Classify.Keys.row 7 0x29b8ab39a47a56a069489
private def u18_77_0x3 := Classify.Keys.row 6 0x29b8ab39a47a56a079
private def u18_77_0x3x0 := Classify.Keys.row 7 0x29b8ab39a47a56a079459
private def u18_77_0x3x1 := Classify.Keys.row 7 0x29b8ab39a47a56a079589
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_77_0x0x0x0x0 : Remainder graph18_77.1 u18_77_0x0x0x0x0 18 reps18_77 :=
    close reps18_77 [x5,x6,x1,x38,x47,x23,x13,x15,x16,x17,x11,x39,x41,x22,x56] [946150470590205934138840228036621, 945853441483045289010960671981568, 946148149452632274050550988013577, 946148072100269284644989293559815, 946150547942568923543677146759183, 946149387373782093499411730792459] sub18_77 (by decide +kernel)
  private theorem end18_77_0x0x0x0x1 : Remainder graph18_77.1 u18_77_0x0x0x0x1 18 reps18_77 :=
    close reps18_77 [x5,x6,x0,x38,x47,x14,x22,x24,x25,x26,x11,x39,x41,x13,x56] [946150398054656757261088739033102, 945854534333096754720731587166209, 946146916348296267128790774448131, 946146916348296267128790774448132, 946150552759382736070717277995024, 946149392190595906026451862028300] sub18_77 (by decide +kernel)
  private theorem end18_77_0x0x0x0x2 : Remainder graph18_77.1 u18_77_0x0x0x0x2 18 reps18_77 :=
    close reps18_77 [x5,x6,x0,x38,x47,x14,x30,x32,x33,x34,x12,x39,x41,x13,x56] [946147931845984743417024730103818, 946147927029170930889471216058376, 946146771277197913373016005541894, 946146766460384100845462491496450, 946150552759382736070717277995025, 946146771277197913373016005541893] sub18_77 (by decide +kernel)
  private theorem end18_77_0x0x0x0 : Remainder graph18_77.1 u18_77_0x0x0x0 18 reps18_77 := by
    apply split_at [x4]
    have h : ends graph18_77.1 u18_77_0x0x0x0 [x4] = [u18_77_0x0x0x0x0,u18_77_0x0x0x0x1,u18_77_0x0x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_77_0x0x0x0x0,List.forall_mem_cons.mpr ⟨end18_77_0x0x0x0x1,List.forall_mem_cons.mpr ⟨end18_77_0x0x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_77_0x0x0 : Remainder graph18_77.1 u18_77_0x0x0 18 reps18_77 := by
    apply split_at [x53]
    have h : ends graph18_77.1 u18_77_0x0x0 [x53] = [u18_77_0x0x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_77_0x0x0x0,(by simp)⟩
  private theorem end18_77_0x0x1x0x0 : Remainder graph18_77.1 u18_77_0x0x1x0x0 18 reps18_77 :=
    close reps18_77 [x4,x6,x1,x39,x52,x24,x13,x14,x16,x17,x11,x38,x41,x22,x56] [946150398054656757261088739033101, 945853296411946935255442594480128, 946147931845984743417024730103817, 946147927029170930889471216058375, 946150402871470569788159069257743, 946149169767134562865885472882699] sub18_77 (by decide +kernel)
  private theorem end18_77_0x0x1x0x1 : Remainder graph18_77.1 u18_77_0x0x1x0x1 18 reps18_77 :=
    close reps18_77 [x4,x6,x0,x39,x52,x15,x22,x23,x25,x26,x11,x38,x41,x13,x56] [946150470590205934138840228036622, 945854679404195108476249664667649, 946146771277197913373016005541891, 946146771277197913373016005541892, 946150480223833559192950689497104, 946149247119497552270677093122060] sub18_77 (by decide +kernel)
  private theorem end18_77_0x0x1x0x2 : Remainder graph18_77.1 u18_77_0x0x1x0x2 18 reps18_77 :=
    close reps18_77 [x4,x6,x0,x39,x52,x15,x30,x31,x33,x34,x12,x38,x41,x13,x56] [946148149452632274050550988013578, 946148072100269284644989293559816, 946146916348296267128790774448134, 946146838995933277723229079994370, 946150480223833559192950689497105, 946146916348296267128790774448133] sub18_77 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_77_0x0x1x0 : Remainder graph18_77.1 u18_77_0x0x1x0 18 reps18_77 := by
    apply split_at [x5]
    have h : ends graph18_77.1 u18_77_0x0x1x0 [x5] = [u18_77_0x0x1x0x0,u18_77_0x0x1x0x1,u18_77_0x0x1x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_77_0x0x1x0x0,List.forall_mem_cons.mpr ⟨end18_77_0x0x1x0x1,List.forall_mem_cons.mpr ⟨end18_77_0x0x1x0x2,(by simp)⟩⟩⟩
  private theorem end18_77_0x0x1 : Remainder graph18_77.1 u18_77_0x0x1 18 reps18_77 := by
    apply split_at [x53]
    have h : ends graph18_77.1 u18_77_0x0x1 [x53] = [u18_77_0x0x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_77_0x0x1x0,(by simp)⟩
  private theorem end18_77_0x0 : Remainder graph18_77.1 u18_77_0x0 18 reps18_77 := by
    apply split_at [x48]
    have h : ends graph18_77.1 u18_77_0x0 [x48] = [u18_77_0x0x0,u18_77_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_77_0x0x0,List.forall_mem_cons.mpr ⟨end18_77_0x0x1,(by simp)⟩⟩
  private theorem end18_77_0x1x0x0 : Remainder graph18_77.1 u18_77_0x1x0x0 18 reps18_77 :=
    close reps18_77 [x3,x5,x6,x0,x1,x38,x41,x13,x22,x46,x47,x14,x23,x51,x52,x15,x24,x16,x25,x17,x26,x11] [946150488724093228362675828031497, 946149250802943408912848717611015, 946148167586519568274386588008461, 945852285447730282521555667795968, 946149405507669387723247330787343, 946150566076456217767512746754059, 946150411655072227930063927246851, 946150411655072227930063927246852, 946146929948711737797765962661902, 945849887524477610985427224772609, 946149405791011376695427050242064, 946150566359798206739692466208780, 946147936379456566976007303856134, 946147936096114578003570892996610, 946146775810669736931998579294218, 946146775527327747959562168434696, 946149405791011376695427050242065, 946147936379456566976007303856133] sub18_77 (by decide +kernel)
  private theorem end18_77_0x1x0 : Remainder graph18_77.1 u18_77_0x1x0 18 reps18_77 := by
    apply split_at [x57]
    have h : ends graph18_77.1 u18_77_0x1x0 [x57] = [u18_77_0x1x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_77_0x1x0x0,(by simp)⟩
  private theorem end18_77_0x1x1 : Remainder graph18_77.1 u18_77_0x1x1 18 reps18_77 :=
    close reps18_77 [x53,x3,x0,x1,x2,x5,x38,x13,x22,x30,x47,x14,x23,x31,x17,x26,x34,x52,x11,x12,x21] [946150488724093228362675828031498, 946149250802943408912848717611016, 946148167586519568274386588008462, 945852362800093271938713773948929, 946150411655072227930063927246854, 946149173733922408480236816826370, 946146929948711737797765962661901, 945849810172114621568269118619648, 946147936379456566976007303856131, 946147936379456566976007303856132, 946146775810669736931998579294217, 946146775527327747959562168434695, 946150411655072227930063927246853, 946148168153203546218761126412305, 946148091084182545785635842818060, 946148168153203546218761126412304, 946146853163032726336835498016779, 946146930232053726769960781611023] sub18_77 (by decide +kernel)
  private theorem end18_77_0x1 : Remainder graph18_77.1 u18_77_0x1 18 reps18_77 := by
    apply split_at [x42]
    have h : ends graph18_77.1 u18_77_0x1 [x42] = [u18_77_0x1x0,u18_77_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_77_0x1x0,List.forall_mem_cons.mpr ⟨end18_77_0x1x1,(by simp)⟩⟩
  private theorem end18_77_0x2x0x0 : Remainder graph18_77.1 u18_77_0x2x0x0 18 reps18_77 :=
    close reps18_77 [x3,x4,x6,x0,x1,x39,x41,x13,x22,x46,x47,x14,x23,x51,x52,x15,x24,x16,x25,x17,x26,x11] [946150706330740759000324247912457, 946149468409590939550497137491975, 946148240122068745156260238983181, 945852140376631928765780898889728, 946149478043218564605120981762063, 946150711147554571527394578137099, 946150701797268935445463836131331, 946150701797268935445463836131332, 946147002484260914679639613636622, 945849669917830080347778804891649, 946149478326560553577300701216784, 946150711430896560499574297591820, 946148226521653274491407212740614, 946148226238311285518970801881090, 946146993417317267569646999175178, 946146993133975278597210588315656, 946149478326560553577300701216785, 946148226521653274491407212740613] sub18_77 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_77_0x2x0 : Remainder graph18_77.1 u18_77_0x2x0 18 reps18_77 := by
    apply split_at [x57]
    have h : ends graph18_77.1 u18_77_0x2x0 [x57] = [u18_77_0x2x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_77_0x2x0x0,(by simp)⟩
  private theorem end18_77_0x2x1 : Remainder graph18_77.1 u18_77_0x2x1 18 reps18_77 :=
    close reps18_77 [x48,x3,x0,x1,x2,x4,x39,x13,x22,x30,x52,x15,x24,x32,x17,x26,x34,x47,x11,x12,x21] [946150706330740759000324247912458, 946149468409590939550497137491976, 946148240122068745156260238983182, 945852145193445741301065354067969, 946150701797268935445463836131334, 946149463876119115995636725710850, 946147002484260914679639613636621, 945849665101016267812494349713408, 946148226521653274491407212740611, 946148226521653274491407212740612, 946146993417317267569646999175177, 946146993133975278597210588315655, 946150701797268935445463836131333, 946148240688752723100634777387025, 946148236155280899545517674201100, 946148240688752723100634777387024, 946146998234131080096717329399819, 946147002767602903651834432585743] sub18_77 (by decide +kernel)
  private theorem end18_77_0x2 : Remainder graph18_77.1 u18_77_0x2 18 reps18_77 := by
    apply split_at [x42]
    have h : ends graph18_77.1 u18_77_0x2 [x42] = [u18_77_0x2x0,u18_77_0x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_77_0x2x0,List.forall_mem_cons.mpr ⟨end18_77_0x2x1,(by simp)⟩⟩
  private theorem end18_77_0x3x0 : Remainder graph18_77.1 u18_77_0x3x0 18 reps18_77 :=
    close reps18_77 [x53,x3,x4,x0,x1,x2,x13,x22,x30,x39,x46,x14,x23,x31,x16,x25,x33,x51,x11,x12,x21] [946151866899527589048455134445571, 946151866899527589048455134445572, 946151721828429235292680365539334, 946151717011615422765126851493890, 946151862366055765493594722664457, 946151785013692776088033028210695, 946151644759408234860068464754698, 946151639942594422332514950709256, 946151708228013764627827339296781, 945850966207429628056904048590848, 946151635692464587750075850293262, 945850821419673263277687852515329, 946151862649397754465789541613579, 946151785580376754032664258019343, 946151867466211566992829672849420, 946151790397190566559704389255184, 946151721828429235292680365539333, 946151790397190566559704389255185] sub18_77 (by decide +kernel)
  private theorem end18_77_0x3x1 : Remainder graph18_77.1 u18_77_0x3x1 18 reps18_77 :=
    close reps18_77 [x42,x4,x0,x1,x2,x3,x46,x14,x23,x31,x56,x16,x25,x33,x17,x26,x34,x41,x11,x12,x21] [946151862366055765493594722664458, 946151785013692776088033028210696, 946151708228013764627827339296782, 945850966490771617033205930016769, 946151866899527589048455134445574, 946151789547164599642893439991810, 946151635692464587750075850293261, 945850821136331274301385971089408, 946151721828429235292680365539331, 946151721828429235292680365539332, 946151644759408234860068464754697, 946151639942594422332514950709255, 946151866899527589048455134445573, 946151717861641389681937800757265, 946151722395113213237054903943180, 946151717861641389681937800757264, 946151645042750223832263283703819, 946151640509278400277146180517903] sub18_77 (by decide +kernel)
  private theorem end18_77_0x3 : Remainder graph18_77.1 u18_77_0x3 18 reps18_77 := by
    apply split_at [x48]
    have h : ends graph18_77.1 u18_77_0x3 [x48] = [u18_77_0x3x0,u18_77_0x3x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_77_0x3x0,List.forall_mem_cons.mpr ⟨end18_77_0x3x1,(by simp)⟩⟩
  theorem end18_77_0 : Remainder graph18_77.1 s18_77_0 18 reps18_77 := by
    apply split_at [x8]
    have h : ends graph18_77.1 s18_77_0 [x8] = [u18_77_0x0,u18_77_0x1,u18_77_0x2,u18_77_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_77_0x0,List.forall_mem_cons.mpr ⟨end18_77_0x1,List.forall_mem_cons.mpr ⟨end18_77_0x2,List.forall_mem_cons.mpr ⟨end18_77_0x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_77_0 : Remainder graph18_77.1 s18_77_1 18 reps18_77 := by
    apply branch18_77_0
    unfold kids18_77_0
    exact List.forall_mem_cons.mpr ⟨end18_77_0,(by simp)⟩
  private theorem joined18_77_1 : Remainder graph18_77.1 s18_77_2 18 reps18_77 := by
    apply branch18_77_1
    unfold kids18_77_1
    exact List.forall_mem_cons.mpr ⟨joined18_77_0,(by simp)⟩
end
theorem checked18_77 : Pack.Checked graph18_77.1 18 reps18_77 :=
  Orchard.Stage.finish joined18_77_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_77 : passes 18 reps18_77 = true := by decide +kernel
theorem valid18_77 : ∀ k ∈ reps18_77, Packing (Keys.row 18 k) := sound good18_77
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_77 : List Nat := []
def set18_77_0 : List Pair := (Classify.Pack.Term.reps18_77.drop 0).zip [.s 0x90000000000020000000200080504000000060001040101020021,.s 0x40000000000240000020000080100000000040009022900220002,.s 0x1000000000000000000080000020100090100020000180000001800080105,.s 0x90000000200000000000300090505000101060000040000020012,.s 0x100000000000200000000000100050005000501020000010000180012,.s 0x3000000000000000000000004000e000400020002001c000001000100001d,.s 0x5000000000000000000080000000104000001020001180000000100080113,.s 0x10002000000000000000300050001000501020000010100140018]
def set18_77_8 : List Pair := (Classify.Pack.Term.reps18_77.drop 8).zip [.s 0x1000000000000000000100000020100090100020000180000001800100105,.s 0x10000000a00000000030300010005000901060000020000120002,.s 0x500000000000000000010000000010400000102000118000000010010010b,.s 0x100000000000a0000030300010005020800020000000101160100,.s 0x20002000000030001000100010100000000010100001b,.s 0x10000000a000000000303000100050011010600000200000a0002,.s 0x9000000020000000000030011050500010106000004000002000a,.s 0x100000000000a00000303000100050210000200000001010e0100]
def set18_77_16 : List Pair := (Classify.Pack.Term.reps18_77.drop 16).zip [.s 0x20002000000030001000100010100000000010100001b,.s 0x30000000200020004000200020004000001000100001d]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_77_0 : good 18 openCases18_77 set18_77_0 = true := by decide +kernel
  private theorem pass18_77_8 : good 18 openCases18_77 set18_77_8 = true := by decide +kernel
  private theorem pass18_77_16 : good 18 openCases18_77 set18_77_16 = true := by decide +kernel
end
def table18_77 := set18_77_0 ++ set18_77_8 ++ set18_77_16
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_77 : Eliminate 18 Classify.Pack.Term.reps18_77 openCases18_77 := by
  exact Audit.Short.finish table18_77 (Audit.Short.merge (Audit.Short.merge pass18_77_0 pass18_77_8) pass18_77_16) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_77 : List Nat := []
theorem final18_77 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_77 retained18_77 :=
  finish18 _ _ _ screened18_77 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_78 : Certificate := ([(0,8),(0,10),(0,11),(1,9),(2,10),(3,10),(4,10),(5,11),(6,11),(7,11),(8,10),(8,11)],[0,8,1,9,10,11,2,3,4,5,6,7],3196668,288)
end Orchard.Orbit
namespace Orchard.Stage
def s18_78_0 : List Triple := Classify.Keys.row 5 0x1ab59a67a29b34b
def s18_78_1 : List Triple := Classify.Keys.row 3 0x1ab59a67a
def s18_78_2 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_78_0 : List (List Triple) := [s18_78_0]
private def maps18_78_0 : List Nat := [946151871415290538292585456467968,946151871981974516236943951659008,945992254822562935777404956049408]
def kids18_78_1 : List (List Triple) := [s18_78_1]
private def maps18_78_1 : List Nat := [943616570799817218547871230722048,943616498264268041669863050313728,943614177126694381577466747813888,946149478326560553577300701216768,946151799464134213669697003716608,945992254503803198183702771662848]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_78_0 : allSteps graph18_78.1 kids18_78_0 (starPaths graph18_78.1 s18_78_1 0xa9876543210b 6) maps18_78_0 = true := by decide +kernel
  theorem branch18_78_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_78_0, Remainder graph18_78.1 B m keys) :
      Remainder graph18_78.1 s18_78_1 m keys :=
    reduce 0xa9876543210b 6 maps18_78_0 pass18_78_0 h
  private theorem pass18_78_1 : allSteps graph18_78.1 kids18_78_1 (starPaths graph18_78.1 s18_78_2 0xb9876543210a 6) maps18_78_1 = true := by decide +kernel
  theorem branch18_78_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_78_1, Remainder graph18_78.1 B m keys) :
      Remainder graph18_78.1 s18_78_2 m keys :=
    reduce 0xb9876543210a 6 maps18_78_1 pass18_78_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_78 : List Nat := [0x69a57a49b45838936727825924623b1ab168147135079056034012,0x67a59a56849b38934727826924523b1ab157148136079046035012,0x67a59a49b45837836928925724623b1ab168147135079056034012,0x78969a57a45639b34826825924b2371ab158147136067049035012,0x69a58957a46839b34727925624b2381ab178145136067049035012,0x67a59a48945739b36826925824b2371ab178146135079056034012,0x67a59a48945739b36826925824b2371ab178156134079046035012,0x67a59a46945839b37828925724b2361ab168147135079056034012,0x69a58957a46837934b29b2562472381ab178145136067049035012,0x9ab68956a45737834926725924823b17a15814b136079046035012]
theorem sub18_78 : reps18_78 ⊆ reps18_78 := fun _ h => h
private def u18_78_0x0 := Classify.Keys.row 6 0x1ab59a67a29b34b039
private def u18_78_0x0x0 := Classify.Keys.row 7 0x1ab59a67a29b34b039469
private def u18_78_0x0x0x0 := Classify.Keys.row 8 0x1ab59a67a29b34b039469789
private def u18_78_0x0x0x0x0 := Classify.Keys.row 9 0x1ab59a67a29b34b039469789016
private def u18_78_0x0x0x0x1 := Classify.Keys.row 9 0x1ab59a67a29b34b039469789026
private def u18_78_0x0x0x0x2 := Classify.Keys.row 9 0x1ab59a67a29b34b039469789056
private def u18_78_0x0x1 := Classify.Keys.row 7 0x1ab59a67a29b34b039689
private def u18_78_0x0x1x0 := Classify.Keys.row 8 0x1ab59a67a29b34b039689479
private def u18_78_0x0x1x0x0 := Classify.Keys.row 9 0x1ab59a67a29b34b039689479017
private def u18_78_0x0x1x0x1 := Classify.Keys.row 9 0x1ab59a67a29b34b039689479027
private def u18_78_0x0x1x0x2 := Classify.Keys.row 9 0x1ab59a67a29b34b039689479057
private def u18_78_0x1 := Classify.Keys.row 6 0x1ab59a67a29b34b049
private def u18_78_0x1x0 := Classify.Keys.row 7 0x1ab59a67a29b34b049369
private def u18_78_0x1x0x0 := Classify.Keys.row 8 0x1ab59a67a29b34b049369789
private def u18_78_0x1x0x0x0 := Classify.Keys.row 9 0x1ab59a67a29b34b049369789016
private def u18_78_0x1x0x0x1 := Classify.Keys.row 9 0x1ab59a67a29b34b049369789026
private def u18_78_0x1x0x0x2 := Classify.Keys.row 9 0x1ab59a67a29b34b049369789056
private def u18_78_0x1x1 := Classify.Keys.row 7 0x1ab59a67a29b34b049689
private def u18_78_0x1x1x0 := Classify.Keys.row 8 0x1ab59a67a29b34b049689379
private def u18_78_0x2 := Classify.Keys.row 6 0x1ab59a67a29b34b069
private def u18_78_0x2x0 := Classify.Keys.row 7 0x1ab59a67a29b34b069379
private def u18_78_0x2x0x0 := Classify.Keys.row 8 0x1ab59a67a29b34b069379489
private def u18_78_0x2x1 := Classify.Keys.row 7 0x1ab59a67a29b34b069389
private def u18_78_0x3 := Classify.Keys.row 6 0x1ab59a67a29b34b079
private def u18_78_0x3x0 := Classify.Keys.row 7 0x1ab59a67a29b34b079369
private def u18_78_0x3x0x0 := Classify.Keys.row 8 0x1ab59a67a29b34b079369489
private def u18_78_0x3x1 := Classify.Keys.row 7 0x1ab59a67a29b34b079389
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_78_0x0x0x0x0 : Remainder graph18_78.1 u18_78_0x0x0x0x0 18 reps18_78 :=
    close reps18_78 [x3,x6,x1,x32,x52,x24,x12,x13,x16,x17,x11,x33,x34,x21,x41] [870088803693017670216189565206533, 870087570287630800010974073192448, 945993415656982880486954329571335, 870087570588681663294429351641089, 945993415355932017204012433932290, 870088803693017670216189565206534] sub18_78 (by decide +kernel)
  private theorem end18_78_0x0x0x0x1 : Remainder graph18_78.1 u18_78_0x0x0x0x1 18 reps18_78 :=
    close reps18_78 [x3,x6,x0,x32,x52,x15,x21,x22,x25,x26,x11,x33,x34,x12,x41] [946151798879741361414577276059651, 867392652459619276874694789562377, 945993415090298902542595834380293, 945993415090298902542595834380294, 945993342537040851353825477787648, 943614104272385467101889968734217] sub18_78 (by decide +kernel)
  private theorem end18_78_0x0x0x0x2 : Remainder graph18_78.1 u18_78_0x0x0x0x2 18 reps18_78 :=
    close reps18_78 [x3,x6,x0,x32,x52,x15,x31,x33,x34,x12,x38,x40,x41,x46,x47,x14] [946149477742167701322180973559812, 869930420169208326009233502240776, 870086482555444010128173059801095, 870086410019894833250421570797570, 945993415072590028231833658195969, 946149478043218564605120981762056] sub18_78 (by decide +kernel)
  private theorem end18_78_0x0x0x0 : Remainder graph18_78.1 u18_78_0x0x0x0 18 reps18_78 := by
    apply split_at [x5]
    have h : ends graph18_78.1 u18_78_0x0x0x0 [x5] = [u18_78_0x0x0x0x0,u18_78_0x0x0x0x1,u18_78_0x0x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_78_0x0x0x0x0,List.forall_mem_cons.mpr ⟨end18_78_0x0x0x0x1,List.forall_mem_cons.mpr ⟨end18_78_0x0x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_78_0x0x0 : Remainder graph18_78.1 u18_78_0x0x0 18 reps18_78 := by
    apply split_at [x57]
    have h : ends graph18_78.1 u18_78_0x0x0 [x57] = [u18_78_0x0x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_78_0x0x0x0,(by simp)⟩
  private theorem end18_78_0x0x1x0x0 : Remainder graph18_78.1 u18_78_0x0x1x0x0 18 reps18_78 :=
    close reps18_78 [x3,x5,x1,x33,x56,x25,x12,x13,x15,x17,x11,x32,x34,x21,x41] [870086482555444010128173059801093, 870086409718843969966966292348928, 945992255088196050438823443038215, 870086410019894833250421570797569, 945992254787145187155881547399170, 870086482555444010128173059801094] sub18_78 (by decide +kernel)
  private theorem end18_78_0x0x1x0x1 : Remainder graph18_78.1 u18_78_0x0x1x0x1 18 reps18_78 :=
    close reps18_78 [x3,x5,x0,x33,x56,x16,x21,x22,x24,x26,x11,x32,x34,x12,x41] [946149477742167701322180973559811, 867393813028406106918702570405897, 945992254521512072494464947847173, 945992254521512072494464947847174, 945991021399467191261429175287808, 943615264841172297146155384700937] sub18_78 (by decide +kernel)
  private theorem end18_78_0x0x1x0x2 : Remainder graph18_78.1 u18_78_0x0x1x0x2 18 reps18_78 :=
    close reps18_78 [x3,x5,x0,x33,x56,x16,x31,x32,x34,x12,x38,x39,x41,x45,x47,x14] [946151798879741361414577276059652, 869929259600421495965224777678856, 870088803693017670216189565206535, 870087570588681663294429351641090, 945992254503803198183702771662849, 946151799180792224697517284261896] sub18_78 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_78_0x0x1x0 : Remainder graph18_78.1 u18_78_0x0x1x0 18 reps18_78 := by
    apply split_at [x6]
    have h : ends graph18_78.1 u18_78_0x0x1x0 [x6] = [u18_78_0x0x1x0x0,u18_78_0x0x1x0x1,u18_78_0x0x1x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_78_0x0x1x0x0,List.forall_mem_cons.mpr ⟨end18_78_0x0x1x0x1,List.forall_mem_cons.mpr ⟨end18_78_0x0x1x0x2,(by simp)⟩⟩⟩
  private theorem end18_78_0x0x1 : Remainder graph18_78.1 u18_78_0x0x1 18 reps18_78 := by
    apply split_at [x42]
    have h : ends graph18_78.1 u18_78_0x0x1 [x42] = [u18_78_0x0x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_78_0x0x1x0,(by simp)⟩
  private theorem end18_78_0x0 : Remainder graph18_78.1 u18_78_0x0 18 reps18_78 := by
    apply split_at [x53]
    have h : ends graph18_78.1 u18_78_0x0 [x53] = [u18_78_0x0x0,u18_78_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_78_0x0x0,List.forall_mem_cons.mpr ⟨end18_78_0x0x1,(by simp)⟩⟩
  private theorem end18_78_0x1x0x0x0 : Remainder graph18_78.1 u18_78_0x1x0x0x0 18 reps18_78 :=
    close reps18_78 [x2,x6,x1,x39,x52,x24,x12,x13,x16,x17,x11,x33,x34,x21,x40] [870088803976359659192491446632453, 870087570854314777959712365477888, 945993415090298902542595834380295, 870087570872023652270731233067009, 945993415072590028231833658195970, 870088803976359659192491446632454] sub18_78 (by decide +kernel)
  private theorem end18_78_0x1x0x0x1 : Remainder graph18_78.1 u18_78_0x1x0x0x1 18 reps18_78 :=
    close reps18_78 [x2,x6,x0,x39,x52,x15,x21,x22,x25,x26,x11,x33,x34,x12,x40] [946151799446425339358935771250691, 867392652176277287902258378702857, 945993415656982880486954329571333, 945993415656982880486954329571334, 945993342820382840326004253523968, 943614103989043478129711192997897] sub18_78 (by decide +kernel)
  private theorem end18_78_0x1x0x0x2 : Remainder graph18_78.1 u18_78_0x1x0x0x2 18 reps18_78 :=
    close reps18_78 [x2,x6,x0,x39,x52,x15,x31,x33,x34,x12,x38,x40,x41,x46,x47,x14] [946149478308851679266539468750852, 869930419602524348060495209955336, 870086482838785999104474941227015, 870086410303236822226723452223490, 945993415355932017204012433932289, 946149478326560553577300701216776] sub18_78 (by decide +kernel)
  private theorem end18_78_0x1x0x0 : Remainder graph18_78.1 u18_78_0x1x0x0 18 reps18_78 := by
    apply split_at [x5]
    have h : ends graph18_78.1 u18_78_0x1x0x0 [x5] = [u18_78_0x1x0x0x0,u18_78_0x1x0x0x1,u18_78_0x1x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_78_0x1x0x0x0,List.forall_mem_cons.mpr ⟨end18_78_0x1x0x0x1,List.forall_mem_cons.mpr ⟨end18_78_0x1x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_78_0x1x0 : Remainder graph18_78.1 u18_78_0x1x0 18 reps18_78 := by
    apply split_at [x57]
    have h : ends graph18_78.1 u18_78_0x1x0 [x57] = [u18_78_0x1x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_78_0x1x0x0,(by simp)⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_78_0x1x1x0 : Remainder graph18_78.1 u18_78_0x1x1x0 18 reps18_78 :=
    close reps18_78 [x6,x2,x5,x0,x1,x32,x34,x12,x21,x39,x40,x41,x13,x22,x15,x24,x56,x16,x25,x17,x26,x11] [870086482838785999104474941227013, 870086410285527947915704584634368, 945992254521512072494464947847175, 870086410303236822226723452223489, 945992254503803198183702771662850, 870086482838785999104474941227014, 946149478308851679266539468750851, 867393812745064117946266159546377, 945992255088196050438823443038213, 945992255088196050438823443038214, 945991021682809180233607951024128, 943615264557830308173976608964617, 946151799446425339358935771250692, 869929259033737518016486485393416, 870088803976359659192491446632455, 870087570872023652270731233067010, 945992254787145187155881547399169, 946151799464134213669697003716616] sub18_78 (by decide +kernel)
  private theorem end18_78_0x1x1 : Remainder graph18_78.1 u18_78_0x1x1 18 reps18_78 := by
    apply split_at [x35]
    have h : ends graph18_78.1 u18_78_0x1x1 [x35] = [u18_78_0x1x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_78_0x1x1x0,(by simp)⟩
  private theorem end18_78_0x1 : Remainder graph18_78.1 u18_78_0x1 18 reps18_78 := by
    apply split_at [x53]
    have h : ends graph18_78.1 u18_78_0x1 [x53] = [u18_78_0x1x0,u18_78_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_78_0x1x0,List.forall_mem_cons.mpr ⟨end18_78_0x1x1,(by simp)⟩⟩
  private theorem end18_78_0x2x0x0 : Remainder graph18_78.1 u18_78_0x2x0x0 18 reps18_78 :=
    close reps18_78 [x2,x3,x6,x0,x1,x32,x34,x12,x21,x39,x40,x13,x22,x52,x15,x24,x56,x16,x25,x17,x26,x11] [946150711413187686188813065125893, 946149478007800815983597573111808, 869930347651368023442501824544775, 946150711112136822905871169486849, 946150711413187686188813065125894, 869929114547032016520741610979330, 946150710846503708244454569934855, 946150710828794833933692393750530, 945993343121433703608946149163012, 945993343139142577919707381628936, 869927953978245186476733830135809, 870087715358729153766476107481096, 869928026513794363354485319139333, 869928026513794363354485319139334, 945991021983860043516549846663171, 943456808232838672423986986876937, 869927953960536312165714962546688, 867552269070055753696255781634057] sub18_78 (by decide +kernel)
  private theorem end18_78_0x2x0 : Remainder graph18_78.1 u18_78_0x2x0 18 reps18_78 := by
    apply split_at [x42]
    have h : ends graph18_78.1 u18_78_0x2x0 [x42] = [u18_78_0x2x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_78_0x2x0x0,(by simp)⟩
  private theorem end18_78_0x2x1 : Remainder graph18_78.1 u18_78_0x2x1 18 reps18_78 :=
    close reps18_78 [x42,x2,x0,x1,x3,x4,x32,x12,x21,x31,x52,x15,x24,x39,x17,x26,x41,x47,x11,x13,x14,x22,x23] [946150711413187686188813065125895, 946150711112136822905871169486850, 869928026230452374378183437713414, 869928026230452374378183437713413, 946150710846503708244454569934853, 946149477724458827011418797375488, 943456808516180661396165762613257, 945991021417176065572191351472131, 869930347368026034466199943118855, 946150710828794833933692393750529, 945993342554749725664587653971972, 945993342855800588947527662174216, 867552269353397742668692192493577, 869927953393852334216976670261248, 869929114263690027544439729553410, 946150710846503708244454569934854, 870087715925413131715214399766536, 869927953694903197500431948709889] sub18_78 (by decide +kernel)
  private theorem end18_78_0x2 : Remainder graph18_78.1 u18_78_0x2 18 reps18_78 := by
    apply split_at [x35]
    have h : ends graph18_78.1 u18_78_0x2 [x35] = [u18_78_0x2x0,u18_78_0x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_78_0x2x0,List.forall_mem_cons.mpr ⟨end18_78_0x2x1,(by simp)⟩⟩
  private theorem end18_78_0x3x0x0 : Remainder graph18_78.1 u18_78_0x3x0x0 18 reps18_78 :=
    close reps18_78 [x2,x3,x5,x0,x1,x33,x34,x12,x21,x39,x40,x13,x22,x52,x15,x24,x56,x16,x25,x17,x26,x11] [946151871981974516236943951659013, 946151799145374476075993875611648, 869928026513794363354485319139335, 946151871680923652954002056019969, 946151871981974516236943951659014, 869927953978245186476733830135810, 946151871415290538292585456467975, 946151871397581663981823280283650, 945991021983860043516549846663172, 945991022001568917827311079129096, 869929114547032016520741610979329, 870088875927515983810484832043016, 869930347651368023442501824544773, 869930347651368023442501824544774, 945993343121433703608946149163011, 943455647664051842379721570910217, 869929114529323142209722743390208, 867551108501268923652248000790537] sub18_78 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_78_0x3x0 : Remainder graph18_78.1 u18_78_0x3x0 18 reps18_78 := by
    apply split_at [x42]
    have h : ends graph18_78.1 u18_78_0x3x0 [x42] = [u18_78_0x3x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_78_0x3x0x0,(by simp)⟩
  private theorem end18_78_0x3x1 : Remainder graph18_78.1 u18_78_0x3x1 18 reps18_78 :=
    close reps18_78 [x42,x2,x0,x1,x3,x4,x33,x12,x21,x31,x56,x16,x25,x40,x17,x26,x41,x47,x11,x13,x14,x22,x23] [946151871981974516236943951659015, 946151871680923652954002056019970, 869930347368026034466199943118854, 869930347368026034466199943118853, 946151871415290538292585456467973, 946151798862032487103815099875328, 943455647947393831351900346646537, 945993342554749725664587653971971, 869928026230452374378183437713415, 946151871397581663981823280283649, 945991021417176065572191351472132, 945991021718226928855131359674376, 867551108784610912624684411650057, 869929113962639164260984451104768, 869927953694903197500431948709890, 946151871415290538292585456467974, 870088876494199961759223124328456, 869929114263690027544439729553409] sub18_78 (by decide +kernel)
  private theorem end18_78_0x3 : Remainder graph18_78.1 u18_78_0x3 18 reps18_78 := by
    apply split_at [x35]
    have h : ends graph18_78.1 u18_78_0x3 [x35] = [u18_78_0x3x0,u18_78_0x3x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_78_0x3x0,List.forall_mem_cons.mpr ⟨end18_78_0x3x1,(by simp)⟩⟩
  theorem end18_78_0 : Remainder graph18_78.1 s18_78_0 18 reps18_78 := by
    apply split_at [x8]
    have h : ends graph18_78.1 s18_78_0 [x8] = [u18_78_0x0,u18_78_0x1,u18_78_0x2,u18_78_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_78_0x0,List.forall_mem_cons.mpr ⟨end18_78_0x1,List.forall_mem_cons.mpr ⟨end18_78_0x2,List.forall_mem_cons.mpr ⟨end18_78_0x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_78_0 : Remainder graph18_78.1 s18_78_1 18 reps18_78 := by
    apply branch18_78_0
    unfold kids18_78_0
    exact List.forall_mem_cons.mpr ⟨end18_78_0,(by simp)⟩
  private theorem joined18_78_1 : Remainder graph18_78.1 s18_78_2 18 reps18_78 := by
    apply branch18_78_1
    unfold kids18_78_1
    exact List.forall_mem_cons.mpr ⟨joined18_78_0,(by simp)⟩
end
theorem checked18_78 : Pack.Checked graph18_78.1 18 reps18_78 :=
  Orchard.Stage.finish joined18_78_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_78 : passes 18 reps18_78 = true := by decide +kernel
theorem valid18_78 : ∀ k ∈ reps18_78, Packing (Keys.row 18 k) := sound good18_78
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_78 : List Nat := []
def set18_78_0 : List Pair := (Classify.Pack.Term.reps18_78.drop 0).zip [.s 0x2000200030006000200060000000000000102010400020100011a0120,.s 0x200000002000300060002001e0000000001020000010200020100011c0225,.s 0x30002000200060006000000000002010201040002010201080132,.s 0x40000000300020000000000020000000201000300000400000202011c,.s 0x600000001000000040000030200000002010002000002000000020116,.s 0x1000001000000010000000100000000060012001200000012000a0202,.s 0x1200000001000004020000001200000502000201080000000201100810,.s 0x90000000300000002000000100000050600020106000004000002040e]
def set18_78_8 : List Pair := (Classify.Pack.Term.reps18_78.drop 8).zip [.s 0x60000000000000002000803020000000200020308010000000100001b,.s 0x30000000400020211000a001c000e00000000010200000132030401020212023a]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_78_0 : good 18 openCases18_78 set18_78_0 = true := by decide +kernel
  private theorem pass18_78_8 : good 18 openCases18_78 set18_78_8 = true := by decide +kernel
end
def table18_78 := set18_78_0 ++ set18_78_8
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_78 : Eliminate 18 Classify.Pack.Term.reps18_78 openCases18_78 := by
  exact Audit.Short.finish table18_78 (Audit.Short.merge pass18_78_0 pass18_78_8) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_78 : List Nat := []
theorem final18_78 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_78 retained18_78 :=
  finish18 _ _ _ screened18_78 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_79 : Certificate := ([(0,8),(0,10),(0,11),(1,9),(2,10),(3,11),(4,11),(5,11),(6,11),(7,11),(8,10),(8,11)],[2,10,11,0,8,1,9,3,4,5,6,7],3752268,480)
end Orchard.Orbit
namespace Orchard.Stage
def s18_79_0 : List Triple := Classify.Keys.row 5 0x1ab29b39a47a56a
def s18_79_1 : List Triple := Classify.Keys.row 2 0x1ab29b
def s18_79_2 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_79_0 : List (List Triple) := [s18_79_0]
private def maps18_79_0 : List Nat := [946146921165110079655861104672768,946150402871470569788159069257728,946150547942568923543677146759168,946146930232053726769960781611008,946150411938414216902258746195968,946150566076456217767512746754048,946147002767602903651834432585728,946150702080610924417658655080448,946150711147554571527394578137088,946151645042750223832263283703808,946151862649397754465789541613568,946151871716341401575525464670208,946150566359798206739692466208768,946150711430896560499574297591808,945989630225719086476663646978048]
def kids18_79_1 : List (List Triple) := [s18_79_1]
private def maps18_79_1 : List Nat := [943616570799817218547871230722048,945988309852050476119170987982848]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_79_0 : allSteps graph18_79.1 kids18_79_0 (starPaths graph18_79.1 s18_79_1 0xb9876543210a 8) maps18_79_0 = true := by decide +kernel
  theorem branch18_79_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_79_0, Remainder graph18_79.1 B m keys) :
      Remainder graph18_79.1 s18_79_1 m keys :=
    reduce 0xb9876543210a 8 maps18_79_0 pass18_79_0 h
  private theorem pass18_79_1 : allSteps graph18_79.1 kids18_79_1 (starPaths graph18_79.1 s18_79_2 0xa9876543210b 4) maps18_79_1 = true := by decide +kernel
  theorem branch18_79_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_79_1, Remainder graph18_79.1 B m keys) :
      Remainder graph18_79.1 s18_79_2 m keys :=
    reduce 0xa9876543210b 4 maps18_79_1 pass18_79_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_79 : List Nat := [0x69a57848945a37a35934629b2672381ab168147125079056024013,0x59a57848946a37a36929b2672452381ab168147135079056034012,0x59a57848946a37a36934529b2672381ab168147125079056024013,0x68959a47a45836a35734929b2672381ab178146125079056024013,0x68957a49a45836a35934729b2672381ab178146125079056024013,0x67a59a48945736935834a29b2682371ab178146125079056024013,0x67a58949a45736935a34829b2682371ab178146125079056024013,0x67a58946945a39a35734829b2782361ab168147125079056024013,0x67a58946945a39a37829b2572482361ab168147135079056034012]
theorem sub18_79 : reps18_79 ⊆ reps18_79 := fun _ h => h
private def u18_79_0x0 := Classify.Keys.row 6 0x1ab29b39a47a56a049
private def u18_79_0x0x0 := Classify.Keys.row 7 0x1ab29b39a47a56a049579
private def u18_79_0x0x0x0 := Classify.Keys.row 8 0x1ab29b39a47a56a049579689
private def u18_79_0x0x0x0x0 := Classify.Keys.row 9 0x1ab29b39a47a56a049579689015
private def u18_79_0x0x0x0x1 := Classify.Keys.row 9 0x1ab29b39a47a56a049579689025
private def u18_79_0x0x0x0x2 := Classify.Keys.row 9 0x1ab29b39a47a56a049579689035
private def u18_79_0x0x1 := Classify.Keys.row 7 0x1ab29b39a47a56a049589
private def u18_79_0x0x1x0 := Classify.Keys.row 8 0x1ab29b39a47a56a049589679
private def u18_79_0x0x1x0x0 := Classify.Keys.row 9 0x1ab29b39a47a56a049589679016
private def u18_79_0x0x1x0x1 := Classify.Keys.row 9 0x1ab29b39a47a56a049589679026
private def u18_79_0x0x1x0x2 := Classify.Keys.row 9 0x1ab29b39a47a56a049589679036
private def u18_79_0x1 := Classify.Keys.row 6 0x1ab29b39a47a56a059
private def u18_79_0x1x0 := Classify.Keys.row 7 0x1ab29b39a47a56a059469
private def u18_79_0x1x0x0 := Classify.Keys.row 8 0x1ab29b39a47a56a059469789
private def u18_79_0x1x1 := Classify.Keys.row 7 0x1ab29b39a47a56a059489
private def u18_79_0x2 := Classify.Keys.row 6 0x1ab29b39a47a56a069
private def u18_79_0x2x0 := Classify.Keys.row 7 0x1ab29b39a47a56a069459
private def u18_79_0x2x0x0 := Classify.Keys.row 8 0x1ab29b39a47a56a069459789
private def u18_79_0x2x1 := Classify.Keys.row 7 0x1ab29b39a47a56a069489
private def u18_79_0x3 := Classify.Keys.row 6 0x1ab29b39a47a56a079
private def u18_79_0x3x0 := Classify.Keys.row 7 0x1ab29b39a47a56a079459
private def u18_79_0x3x1 := Classify.Keys.row 7 0x1ab29b39a47a56a079589
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_79_0x0x0x0x0 : Remainder graph18_79.1 u18_79_0x0x0x0x0 18 reps18_79 :=
    close reps18_79 [x5,x6,x1,x38,x47,x23,x13,x15,x16,x17,x11,x39,x41,x22,x56] [946150470590205934138840228036613, 945989784363761087350645155299335, 946148149452632274050550988013571, 945989784363761087350645155299336, 946150547942568923543677146759174, 946149387373782093499411730792452] sub18_79 (by decide +kernel)
  private theorem end18_79_0x0x0x0x1 : Remainder graph18_79.1 u18_79_0x0x0x0x1 18 reps18_79 :=
    close reps18_79 [x5,x6,x0,x38,x47,x14,x22,x24,x25,x26,x11,x39,x41,x13,x56] [945988546159269278929649991548933, 945988546442611267901844810498054, 945992245472277299695474214043650, 945992245472277299695474214043649, 946150552759382736070717277995015, 945991007551127480245647103623168] sub18_79 (by decide +kernel)
  private theorem end18_79_0x0x0x0x2 : Remainder graph18_79.1 u18_79_0x0x0x0x2 18 reps18_79 :=
    close reps18_79 [x5,x6,x0,x38,x47,x14,x30,x32,x33,x34,x12,x39,x41,x13,x56] [945988537092325631819657377087491, 945988541909139444346727707312132, 946146771277197913373016005541890, 946146766460384100845462491496448, 946150552759382736070717277995016, 946146771277197913373016005541889] sub18_79 (by decide +kernel)
  private theorem end18_79_0x0x0x0 : Remainder graph18_79.1 u18_79_0x0x0x0 18 reps18_79 := by
    apply split_at [x4]
    have h : ends graph18_79.1 u18_79_0x0x0x0 [x4] = [u18_79_0x0x0x0x0,u18_79_0x0x0x0x1,u18_79_0x0x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_79_0x0x0x0x0,List.forall_mem_cons.mpr ⟨end18_79_0x0x0x0x1,List.forall_mem_cons.mpr ⟨end18_79_0x0x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_79_0x0x0 : Remainder graph18_79.1 u18_79_0x0x0 18 reps18_79 := by
    apply split_at [x53]
    have h : ends graph18_79.1 u18_79_0x0x0 [x53] = [u18_79_0x0x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_79_0x0x0x0,(by simp)⟩
  private theorem end18_79_0x0x1x0x0 : Remainder graph18_79.1 u18_79_0x0x1x0x0 18 reps18_79 :=
    close reps18_79 [x4,x6,x1,x39,x52,x24,x13,x14,x16,x17,x11,x38,x41,x22,x56] [946150398054656757261088739033093, 945989711828211910468771504324615, 946147931845984743417024730103811, 945989711828211910468771504324616, 946150402871470569788159069257734, 946149169767134562865885472882692] sub18_79 (by decide +kernel)
  private theorem end18_79_0x0x1x0x1 : Remainder graph18_79.1 u18_79_0x0x1x0x1 18 reps18_79 :=
    close reps18_79 [x4,x6,x0,x39,x52,x15,x22,x23,x25,x26,x11,x38,x41,x13,x56] [945988473623720102047776340574213, 945988473907062091019971159523334, 945991955330080592180074305159170, 945991955330080592180074305159169, 946150480223833559192950689497095, 945990717408930772730247194738688] sub18_79 (by decide +kernel)
  private theorem end18_79_0x0x1x0x2 : Remainder graph18_79.1 u18_79_0x0x1x0x2 18 reps18_79 :=
    close reps18_79 [x4,x6,x0,x39,x52,x15,x30,x31,x33,x34,x12,x38,x41,x13,x56] [945988319485678101182008957206531, 945988396838041090586845875929092, 946146916348296267128790774448130, 946146838995933277723229079994368, 946150480223833559192950689497096, 946146916348296267128790774448129] sub18_79 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_79_0x0x1x0 : Remainder graph18_79.1 u18_79_0x0x1x0 18 reps18_79 := by
    apply split_at [x5]
    have h : ends graph18_79.1 u18_79_0x0x1x0 [x5] = [u18_79_0x0x1x0x0,u18_79_0x0x1x0x1,u18_79_0x0x1x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_79_0x0x1x0x0,List.forall_mem_cons.mpr ⟨end18_79_0x0x1x0x1,List.forall_mem_cons.mpr ⟨end18_79_0x0x1x0x2,(by simp)⟩⟩⟩
  private theorem end18_79_0x0x1 : Remainder graph18_79.1 u18_79_0x0x1 18 reps18_79 := by
    apply split_at [x53]
    have h : ends graph18_79.1 u18_79_0x0x1 [x53] = [u18_79_0x0x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_79_0x0x1x0,(by simp)⟩
  private theorem end18_79_0x0 : Remainder graph18_79.1 u18_79_0x0 18 reps18_79 := by
    apply split_at [x48]
    have h : ends graph18_79.1 u18_79_0x0 [x48] = [u18_79_0x0x0,u18_79_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_79_0x0x0,List.forall_mem_cons.mpr ⟨end18_79_0x0x1,(by simp)⟩⟩
  private theorem end18_79_0x1x0x0 : Remainder graph18_79.1 u18_79_0x1x0x0 18 reps18_79 :=
    close reps18_79 [x3,x5,x6,x0,x1,x38,x41,x13,x22,x46,x47,x14,x23,x51,x52,x15,x24,x16,x25,x17,x26,x11] [946150488724093228362675828031491, 945993261536649753931948178669576, 946148167586519568274386588008453, 945993261536649753931948178669575, 946149405507669387723247330787334, 946150566076456217767512746754052, 945993410574535953298465512357890, 945993410574535953298465512357889, 945993179367472952000086228205573, 945993184184286764527156558430214, 946149405791011376695427050242055, 945993333222172963892903817904128, 946147936379456566976007303856130, 946147936096114578003570892996608, 945993188434416599110078842667011, 945993188717758588082273661616132, 946149405791011376695427050242056, 946147936379456566976007303856129] sub18_79 (by decide +kernel)
  private theorem end18_79_0x1x0 : Remainder graph18_79.1 u18_79_0x1x0 18 reps18_79 := by
    apply split_at [x57]
    have h : ends graph18_79.1 u18_79_0x1x0 [x57] = [u18_79_0x1x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_79_0x1x0x0,(by simp)⟩
  private theorem end18_79_0x1x1 : Remainder graph18_79.1 u18_79_0x1x1 18 reps18_79 :=
    close reps18_79 [x53,x3,x0,x1,x2,x5,x38,x13,x22,x30,x47,x14,x23,x31,x17,x26,x34,x52,x11,x12,x21] [945989475520993107667035108016131, 945990713442142927115895850795012, 945991941729665121511099116945413, 945991946546478934038169447170054, 946150411655072227930063927246850, 946149173733922408480236816826368, 946146929948711737797765962661893, 945992023898841923442961067409415, 945988460023304631378801152360450, 945988460023304631378801152360449, 946146775810669736931998579294211, 945992023898841923442961067409416, 946150411655072227930063927246849, 946148168153203546218761126412296, 945988382670941641973239457906688, 946148168153203546218761126412295, 946146853163032726336835498016772, 946146930232053726769960781611014] sub18_79 (by decide +kernel)
  private theorem end18_79_0x1 : Remainder graph18_79.1 u18_79_0x1 18 reps18_79 := by
    apply split_at [x42]
    have h : ends graph18_79.1 u18_79_0x1 [x42] = [u18_79_0x1x0,u18_79_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_79_0x1x0,List.forall_mem_cons.mpr ⟨end18_79_0x1x1,(by simp)⟩⟩
  private theorem end18_79_0x2x0x0 : Remainder graph18_79.1 u18_79_0x2x0x0 18 reps18_79 :=
    close reps18_79 [x3,x4,x6,x0,x1,x39,x41,x13,x22,x46,x47,x14,x23,x51,x52,x15,x24,x16,x25,x17,x26,x11] [946150706330740759000324247912451, 945993334072198930809714767167496, 946148240122068745156260238983173, 945993334072198930809714767167495, 946149478043218564605120981762054, 946150711147554571527394578137092, 945993265503437599542690743451650, 945993265503437599542690743451649, 945993251903022128877837717209093, 945993329255385118282674635931654, 946149478326560553577300701216775, 945993260686623787015137229406208, 946148226521653274491407212740610, 946148226238311285518970801881088, 945993406041064129743605100576771, 945993406324406118715799919525892, 946149478326560553577300701216776, 946148226521653274491407212740609] sub18_79 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_79_0x2x0 : Remainder graph18_79.1 u18_79_0x2x0 18 reps18_79 := by
    apply split_at [x57]
    have h : ends graph18_79.1 u18_79_0x2x0 [x57] = [u18_79_0x2x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_79_0x2x0x0,(by simp)⟩
  private theorem end18_79_0x2x1 : Remainder graph18_79.1 u18_79_0x2x1 18 reps18_79 :=
    close reps18_79 [x48,x3,x0,x1,x2,x4,x39,x13,x22,x30,x52,x15,x24,x32,x17,x26,x34,x47,x11,x12,x21] [945989693127640638300561365925891, 945990931048790457749422108704772, 945992014265214298388850605948933, 945992091617577287793687524671494, 946150701797268935445463836131330, 946149463876119115995636725710848, 946147002484260914679639613636613, 945992096434391100320727655907335, 945988314952206277623026383454210, 945988314952206277623026383454209, 946146993417317267569646999175171, 945992096434391100320727655907336, 946150701797268935445463836131329, 946148240688752723100634777387016, 945988310135392465095472869408768, 946148240688752723100634777387015, 946146998234131080096717329399812, 946147002767602903651834432585734] sub18_79 (by decide +kernel)
  private theorem end18_79_0x2 : Remainder graph18_79.1 u18_79_0x2 18 reps18_79 := by
    apply split_at [x42]
    have h : ends graph18_79.1 u18_79_0x2 [x42] = [u18_79_0x2x0,u18_79_0x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_79_0x2x0,List.forall_mem_cons.mpr ⟨end18_79_0x2x1,(by simp)⟩⟩
  private theorem end18_79_0x3x0 : Remainder graph18_79.1 u18_79_0x3x0 18 reps18_79 :=
    close reps18_79 [x53,x3,x4,x0,x1,x2,x13,x22,x30,x39,x46,x14,x23,x31,x16,x25,x33,x51,x11,x12,x21] [945989770196661638741417590652930, 945989770196661638741417590652929, 946151721828429235292680365539330, 946151717011615422765126851493888, 946151862366055765493594722664451, 945991022001568917827311079129096, 945992250005749123250334625824771, 945992254822562935777404956049412, 946151708228013764627827339296773, 945991022001568917827311079129095, 945989783797077109406270616895493, 945991021718226928855131359674374, 946151862649397754465789541613572, 946151785580376754032664258019334, 945989769913319649768981179793408, 946151790397190566559704389255175, 946151721828429235292680365539329, 946151790397190566559704389255176] sub18_79 (by decide +kernel)
  private theorem end18_79_0x3x1 : Remainder graph18_79.1 u18_79_0x3x1 18 reps18_79 :=
    close reps18_79 [x42,x4,x0,x1,x2,x3,x46,x14,x23,x31,x56,x16,x25,x33,x17,x26,x34,x41,x11,x12,x21] [945992032399101592612686205943811, 945992109751464582017523124666372, 945989711261527932524396965920773, 945990949182677751973257708699654, 946151866899527589048455134445570, 946151789547164599642893439991808, 946151635692464587750075850293253, 945990949466019740945437428154375, 945989480054464931226017681768450, 945989480054464931226017681768449, 946151644759408234860068464754691, 945990949466019740945437428154376, 946151866899527589048455134445569, 946151717861641389681937800757256, 945989479771122942253581270908928, 946151717861641389681937800757255, 946151645042750223832263283703812, 946151640509278400277146180517894] sub18_79 (by decide +kernel)
  private theorem end18_79_0x3 : Remainder graph18_79.1 u18_79_0x3 18 reps18_79 := by
    apply split_at [x48]
    have h : ends graph18_79.1 u18_79_0x3 [x48] = [u18_79_0x3x0,u18_79_0x3x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_79_0x3x0,List.forall_mem_cons.mpr ⟨end18_79_0x3x1,(by simp)⟩⟩
  theorem end18_79_0 : Remainder graph18_79.1 s18_79_0 18 reps18_79 := by
    apply split_at [x8]
    have h : ends graph18_79.1 s18_79_0 [x8] = [u18_79_0x0,u18_79_0x1,u18_79_0x2,u18_79_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_79_0x0,List.forall_mem_cons.mpr ⟨end18_79_0x1,List.forall_mem_cons.mpr ⟨end18_79_0x2,List.forall_mem_cons.mpr ⟨end18_79_0x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_79_0 : Remainder graph18_79.1 s18_79_1 18 reps18_79 := by
    apply branch18_79_0
    unfold kids18_79_0
    exact List.forall_mem_cons.mpr ⟨end18_79_0,(by simp)⟩
  private theorem joined18_79_1 : Remainder graph18_79.1 s18_79_2 18 reps18_79 := by
    apply branch18_79_1
    unfold kids18_79_1
    exact List.forall_mem_cons.mpr ⟨joined18_79_0,(by simp)⟩
end
theorem checked18_79 : Pack.Checked graph18_79.1 18 reps18_79 :=
  Orchard.Stage.finish joined18_79_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_79 : passes 18 reps18_79 = true := by decide +kernel
theorem valid18_79 : ∀ k ∈ reps18_79, Packing (Keys.row 18 k) := sound good18_79
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_79 : List Nat := []
def set18_79_0 : List Pair := (Classify.Pack.Term.reps18_79.drop 0).zip [.s 0x10000000000000000000800000201000900000100020000180000001800080105,.s 0x3000000000000000000000004000e0004000000020002001c000001000100001d,.s 0x50000000000000000000800000001040000000001020001180000000100080113,.s 0x10000000a000000000303000100000005000901060000020000120002,.s 0x100000000000a00000303000100000005020800020000000101160100,.s 0x10000000a0000000003030001000000050011010600000200000a0002,.s 0x100000000000a000003030001000000050210000200000001010e0100,.s 0x200020000000300010000000100010100000000010100001b]
def set18_79_8 : List Pair := (Classify.Pack.Term.reps18_79.drop 8).zip [.s 0x300000002000200040000000200020004000001000100001d]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_79_0 : good 18 openCases18_79 set18_79_0 = true := by decide +kernel
  private theorem pass18_79_8 : good 18 openCases18_79 set18_79_8 = true := by decide +kernel
end
def table18_79 := set18_79_0 ++ set18_79_8
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_79 : Eliminate 18 Classify.Pack.Term.reps18_79 openCases18_79 := by
  exact Audit.Short.finish table18_79 (Audit.Short.merge pass18_79_0 pass18_79_8) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_79 : List Nat := []
theorem final18_79 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_79 retained18_79 :=
  finish18 _ _ _ screened18_79 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_80 : Certificate := ([(0,9),(0,10),(0,11),(1,9),(2,9),(3,10),(4,10),(5,10),(6,11),(7,11),(8,11),(10,11)],[0,9,1,2,10,11,3,4,5,6,7,8],2572692,144)
end Orchard.Orbit
namespace Orchard.Stage
def s18_80_0 : List Triple := Classify.Keys.row 7 0x1802703604517a28a69a
def s18_80_1 : List Triple := Classify.Keys.row 7 0x1802703604517a26a89a
def s18_80_2 : List Triple := Classify.Keys.row 7 0x1802703604512a69a78a
def s18_80_3 : List Triple := Classify.Keys.row 7 0x1802703604512a68a79a
def s18_80_4 : List Triple := Classify.Keys.row 8 0x1802503704639b48957969a
def s18_80_5 : List Triple := Classify.Keys.row 8 0x1802503704639b48956979a
def s18_80_6 : List Triple := Classify.Keys.row 8 0x1802503704639b47958969a
def s18_80_7 : List Triple := Classify.Keys.row 8 0x1802503704639b47956989a
def s18_80_8 : List Triple := Classify.Keys.row 8 0x1802503704639b45969a789
def s18_80_9 : List Triple := Classify.Keys.row 8 0x1802503704639b45968979a
def s18_80_10 : List Triple := Classify.Keys.row 8 0x1802503704639b45967989a
def s18_80_11 : List Triple := Classify.Keys.row 8 0x1802503704636947959b89a
def s18_80_12 : List Triple := Classify.Keys.row 8 0x1802503704634959b67989a
def s18_80_13 : List Triple := Classify.Keys.row 8 0x1802503406739b48957969a
def s18_80_14 : List Triple := Classify.Keys.row 8 0x1802503406739b47958969a
def s18_80_15 : List Triple := Classify.Keys.row 8 0x1802503406739b47956989a
def s18_80_16 : List Triple := Classify.Keys.row 8 0x1802503406739b45969a789
def s18_80_17 : List Triple := Classify.Keys.row 8 0x1802503406737946959b89a
def s18_80_18 : List Triple := Classify.Keys.row 8 0x1203804705639b48957969a
def s18_80_19 : List Triple := Classify.Keys.row 8 0x1203804705639b46957989a
def s18_80_20 : List Triple := Classify.Keys.row 8 0x1203804705639b45969a789
def s18_80_21 : List Triple := Classify.Keys.row 8 0x1203804705639b45967989a
def s18_80_22 : List Triple := Classify.Keys.row 8 0x1203804506739b48957969a
def s18_80_23 : List Triple := Classify.Keys.row 8 0x1203804506739b47956989a
def s18_80_24 : List Triple := Classify.Keys.row 8 0x1203804506737949b58969a
def s18_80_25 : List Triple := Classify.Keys.row 8 0x1203804506735949b69a789
def s18_80_26 : List Triple := Classify.Keys.row 4 0x18027036045
def s18_80_27 : List Triple := Classify.Keys.row 4 0x18025037046
def s18_80_28 : List Triple := Classify.Keys.row 4 0x18025034067
def s18_80_29 : List Triple := Classify.Keys.row 4 0x12038047056
def s18_80_30 : List Triple := Classify.Keys.row 4 0x12038045067
def s18_80_31 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_80_0 : List (List Triple) := [s18_80_0,s18_80_1,s18_80_2,s18_80_3]
private def maps18_80_0 : List Nat := [946133302897987305133188422565891,946151867466211566992829672849411,946133298364515481578312911290370,946133302897987305133188422565889,946151867466211566992829672849409,946133298364515481578312911290368]
def kids18_80_1 : List (List Triple) := [s18_80_4,s18_80_5,s18_80_6,s18_80_7,s18_80_8,s18_80_9,s18_80_10,s18_80_11,s18_80_12]
private def maps18_80_1 : List Nat := [870028323547465409830258444075016,870028323547465409830258444075014,870029484399594228850569050062854,946150711147554571527394578137094,946150711147554571527394578137092,946150711147554571527394578137093,870028323547465409830258444075015,870028323547465409830258444075011,946150711147554571527394578137091,946150711147554571527394578137090,870029484399594228850569050062851,946150711147554571527394578137088,946150711147554571527394578137089,946151871999683390547705184124934,870028323547465409830258444075013,870029484399594228850569050062852,946151871999683390547705184124931,870029484399594228850569050062850,870028323547465409830258444075009,870029484399594228850569050062848]
def kids18_80_2 : List (List Triple) := [s18_80_13,s18_80_14,s18_80_15,s18_80_16,s18_80_17]
private def maps18_80_2 : List Nat := [946150711147554571527394578137091,946151871716341401575525464670211,946150711430896560499574297591812,870028323547465409830258444075010,946150711147554571527394578137090,946150711147554571527394578137089,870028323547465409830258444075012,870029484116252239874267168636930,946151871716341401575525464670210,946151871716341401575525464670209,870028323830807398806560325500930,870029484399594228850569050062850,946150711147554571527394578137088,946151871716341401575525464670208,946150711430896560499574297591811,870029484399594228850569050062851,946150711430896560499574297591810,946150711430896560499574297591809,946151871999683390547705184124930,870029484399594228850569050062849,946150711430896560499574297591808,870029484399594228850569050062848]
def kids18_80_3 : List (List Triple) := [s18_80_18,s18_80_19,s18_80_20,s18_80_21]
private def maps18_80_3 : List Nat := [946112403027303543857144580538370,946130972411234813537586054955010,946130972411234813537586054955011,946113568129562197521983407915010,946133302615752120805431280140291,946133302615752120805431280140290,946130972411234813537586054955008,946113568129562197521983407915008,946133302615752120805431280140289,946112403027303543857144580538368,946130972411234813537586054955009,946133302615752120805431280140288,869990015427214382160008446476291,946150706897424736944698786316290,870029484399594228850569050062850,869990015427214382160008446476289,946150706897424736944698786316288,870029484399594228850569050062848]
def kids18_80_4 : List (List Triple) := [s18_80_22,s18_80_23,s18_80_24,s18_80_25]
private def maps18_80_4 : List Nat := [946150706897424736944698786316291,946151867466211566992829672849411,946150711430896560499574297591811,869991180529473035763014844284931,869991175997108016848454847561728,946150706897424736944698786316290,869991180530579840407437421314048,946150711430896560499574297591810,869990015428321186804431023505408,946151867466211566992829672849410,869990019961793010363413597257728,869991180529473035763014844284930,946150711430896560499574297591809,946150706897424736944698786316288,869990015427214382160008446476289,946151867466211566992829672849408,946150711430896560499574297591808,946151871998576585903282607095808]
def kids18_80_5 : List (List Triple) := [s18_80_26,s18_80_27,s18_80_28,s18_80_29,s18_80_30]
private def maps18_80_5 : List Nat := [946130972411234813537586054955012,946133293548808473695695357083652,946151862649397754465789541613572,946130981478178460647321978011652,946133302615752120805431280140292,946151871716341401575525464670212,946130981761520449619501697466372,946112412660931168911255041998851,946130981761520449619501697466371,946133302899094109777610999595012,946113573229717999021233457594371,946133302899094109777610999595011,869990015427214382160008446476292,946150711430896560499574297591811,869990015427214382160008446476291,870029474767073408300727658610688,870028314198286578256718934048768,869991175997108016848454847561728,870029479300545231859710232363008,870028318731758401815701507801088,869991180530579840407437421314048,946130976660257843475829070757890,946112407559668562767582415290369,946130976660257843475829070757889,946133297797831503633938372886530,946113568128455392877560830885889,946133297797831503633938372886529,946151866898420784404032557416450,946150706329633954355901670883329,946151866898420784404032557416449,870029475050415397338877069099008,870028314481628567294868344537088,869991176280450005886604258050048,870029479867229209874161524277248,870028319298442379830152799715328,869991181097263818421888713228288,946130977226941821420203609161730,946112408126352540711956953694209,946130977226941821420203609161729,946133298364515481578312911290370,946113568695139370821935369289729,946133298364515481578312911290369,946151867465104762348407095820290,946150706896317932300276209287169,946151867465104762348407095820289,870029484117359044518689745666048,870028323548572214474681021104128,869991185347393653066416934617088,870029484400701033494991627091968,870028323831914203450982902530048,869991185630735642042718816043008,946130981760413644975079120437250,946112412659824364266832464969729,946130981760413644975079120437249,946133302897987305133188422565890,946113573228611194376810880565249,946133302897987305133188422565889,946151871998576585903282607095810,946150711429789755855151720562689,946151871998576585903282607095809,946130976661364648120251647787010,946112407560775367412004992319489,946130976661364648120251647787009,946130977228048626064626186190850,946112408127459345356379530723329,946130977228048626064626186190849,946130981761520449619501697466370,946112412660931168911255041998849,946130981761520449619501697466369,946112403310645532829339399487488,946112412377589179939075322544128,946112412660931168911255041998848,946130972411234813537586054955008,946130981478178460647321978011648,946130981761520449619501697466368,946133297798938308278360949915650,946113568129562197521983407915009,946133297798938308278360949915649,946133298365622286222735488319490,946113568696246175466357946318849,946133298365622286222735488319489,946133302899094109777610999595010,946113573229717999021233457594369,946133302899094109777610999595009,946113563879432362939317815083008,946113572946376010049053738139648,946113573229717999021233457594368,946133293548808473695695357083648,946133302615752120805431280140288,946133302899094109777610999595008,946151866899527589048455134445570,946150706330740759000324247912449,946151866899527589048455134445569,946151867466211566992829672849410,946150706897424736944698786316289,946151867466211566992829672849409,870028323547465409830258444075010,946150711430896560499574297591809,870028323547465409830258444075009,946150702080610924417658655080448,946150711147554571527394578137088,946150711430896560499574297591808,946151862649397754465789541613568,946151871716341401575525464670208,946133298364515481578312911290368]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_80_0 : allSteps graph18_80.1 kids18_80_0 (starPaths graph18_80.1 s18_80_26 0xb9876543210a 6) maps18_80_0 = true := by decide +kernel
  theorem branch18_80_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_80_0, Remainder graph18_80.1 B m keys) :
      Remainder graph18_80.1 s18_80_26 m keys :=
    reduce 0xb9876543210a 6 maps18_80_0 pass18_80_0 h
  private theorem pass18_80_1L : allSteps graph18_80.1 kids18_80_1 (List.take 10 (starPaths graph18_80.1 s18_80_27 0xba8765432109 8)) (List.take 10 maps18_80_1) = true := by decide +kernel
  private theorem pass18_80_1R : allSteps graph18_80.1 kids18_80_1 (List.drop 10 (starPaths graph18_80.1 s18_80_27 0xba8765432109 8)) (List.drop 10 maps18_80_1) = true := by decide +kernel
  private theorem pass18_80_1 : allSteps graph18_80.1 kids18_80_1 (starPaths graph18_80.1 s18_80_27 0xba8765432109 8) maps18_80_1 = true := divide 10 pass18_80_1L pass18_80_1R
  theorem branch18_80_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_80_1, Remainder graph18_80.1 B m keys) :
      Remainder graph18_80.1 s18_80_27 m keys :=
    reduce 0xba8765432109 8 maps18_80_1 pass18_80_1 h
  private theorem pass18_80_2L : allSteps graph18_80.1 kids18_80_2 (List.take 11 (starPaths graph18_80.1 s18_80_28 0xba8765432109 8)) (List.take 11 maps18_80_2) = true := by decide +kernel
  private theorem pass18_80_2R : allSteps graph18_80.1 kids18_80_2 (List.drop 11 (starPaths graph18_80.1 s18_80_28 0xba8765432109 8)) (List.drop 11 maps18_80_2) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_80_2 : allSteps graph18_80.1 kids18_80_2 (starPaths graph18_80.1 s18_80_28 0xba8765432109 8) maps18_80_2 = true := divide 11 pass18_80_2L pass18_80_2R
  theorem branch18_80_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_80_2, Remainder graph18_80.1 B m keys) :
      Remainder graph18_80.1 s18_80_28 m keys :=
    reduce 0xba8765432109 8 maps18_80_2 pass18_80_2 h
  private theorem pass18_80_3L : allSteps graph18_80.1 kids18_80_3 (List.take 9 (starPaths graph18_80.1 s18_80_29 0xba8765432109 8)) (List.take 9 maps18_80_3) = true := by decide +kernel
  private theorem pass18_80_3R : allSteps graph18_80.1 kids18_80_3 (List.drop 9 (starPaths graph18_80.1 s18_80_29 0xba8765432109 8)) (List.drop 9 maps18_80_3) = true := by decide +kernel
  private theorem pass18_80_3 : allSteps graph18_80.1 kids18_80_3 (starPaths graph18_80.1 s18_80_29 0xba8765432109 8) maps18_80_3 = true := divide 9 pass18_80_3L pass18_80_3R
  theorem branch18_80_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_80_3, Remainder graph18_80.1 B m keys) :
      Remainder graph18_80.1 s18_80_29 m keys :=
    reduce 0xba8765432109 8 maps18_80_3 pass18_80_3 h
  private theorem pass18_80_4L : allSteps graph18_80.1 kids18_80_4 (List.take 9 (starPaths graph18_80.1 s18_80_30 0xba8765432109 8)) (List.take 9 maps18_80_4) = true := by decide +kernel
  private theorem pass18_80_4R : allSteps graph18_80.1 kids18_80_4 (List.drop 9 (starPaths graph18_80.1 s18_80_30 0xba8765432109 8)) (List.drop 9 maps18_80_4) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_80_4 : allSteps graph18_80.1 kids18_80_4 (starPaths graph18_80.1 s18_80_30 0xba8765432109 8) maps18_80_4 = true := divide 9 pass18_80_4L pass18_80_4R
  theorem branch18_80_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_80_4, Remainder graph18_80.1 B m keys) :
      Remainder graph18_80.1 s18_80_30 m keys :=
    reduce 0xba8765432109 8 maps18_80_4 pass18_80_4 h
  private theorem pass18_80_5LLL : allSteps graph18_80.1 kids18_80_5 (List.take 13 (List.take 26 (List.take 52 (starPaths graph18_80.1 s18_80_31 0xba9876543210 8)))) (List.take 13 (List.take 26 (List.take 52 maps18_80_5))) = true := by decide +kernel
  private theorem pass18_80_5LLR : allSteps graph18_80.1 kids18_80_5 (List.drop 13 (List.take 26 (List.take 52 (starPaths graph18_80.1 s18_80_31 0xba9876543210 8)))) (List.drop 13 (List.take 26 (List.take 52 maps18_80_5))) = true := by decide +kernel
  private theorem pass18_80_5LL : allSteps graph18_80.1 kids18_80_5 (List.take 26 (List.take 52 (starPaths graph18_80.1 s18_80_31 0xba9876543210 8))) (List.take 26 (List.take 52 maps18_80_5)) = true := divide 13 pass18_80_5LLL pass18_80_5LLR
  private theorem pass18_80_5LRL : allSteps graph18_80.1 kids18_80_5 (List.take 13 (List.drop 26 (List.take 52 (starPaths graph18_80.1 s18_80_31 0xba9876543210 8)))) (List.take 13 (List.drop 26 (List.take 52 maps18_80_5))) = true := by decide +kernel
  private theorem pass18_80_5LRR : allSteps graph18_80.1 kids18_80_5 (List.drop 13 (List.drop 26 (List.take 52 (starPaths graph18_80.1 s18_80_31 0xba9876543210 8)))) (List.drop 13 (List.drop 26 (List.take 52 maps18_80_5))) = true := by decide +kernel
  private theorem pass18_80_5LR : allSteps graph18_80.1 kids18_80_5 (List.drop 26 (List.take 52 (starPaths graph18_80.1 s18_80_31 0xba9876543210 8))) (List.drop 26 (List.take 52 maps18_80_5)) = true := divide 13 pass18_80_5LRL pass18_80_5LRR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_80_5L : allSteps graph18_80.1 kids18_80_5 (List.take 52 (starPaths graph18_80.1 s18_80_31 0xba9876543210 8)) (List.take 52 maps18_80_5) = true := divide 26 pass18_80_5LL pass18_80_5LR
  private theorem pass18_80_5RLL : allSteps graph18_80.1 kids18_80_5 (List.take 13 (List.take 26 (List.drop 52 (starPaths graph18_80.1 s18_80_31 0xba9876543210 8)))) (List.take 13 (List.take 26 (List.drop 52 maps18_80_5))) = true := by decide +kernel
  private theorem pass18_80_5RLR : allSteps graph18_80.1 kids18_80_5 (List.drop 13 (List.take 26 (List.drop 52 (starPaths graph18_80.1 s18_80_31 0xba9876543210 8)))) (List.drop 13 (List.take 26 (List.drop 52 maps18_80_5))) = true := by decide +kernel
  private theorem pass18_80_5RL : allSteps graph18_80.1 kids18_80_5 (List.take 26 (List.drop 52 (starPaths graph18_80.1 s18_80_31 0xba9876543210 8))) (List.take 26 (List.drop 52 maps18_80_5)) = true := divide 13 pass18_80_5RLL pass18_80_5RLR
  private theorem pass18_80_5RRL : allSteps graph18_80.1 kids18_80_5 (List.take 13 (List.drop 26 (List.drop 52 (starPaths graph18_80.1 s18_80_31 0xba9876543210 8)))) (List.take 13 (List.drop 26 (List.drop 52 maps18_80_5))) = true := by decide +kernel
  private theorem pass18_80_5RRR : allSteps graph18_80.1 kids18_80_5 (List.drop 13 (List.drop 26 (List.drop 52 (starPaths graph18_80.1 s18_80_31 0xba9876543210 8)))) (List.drop 13 (List.drop 26 (List.drop 52 maps18_80_5))) = true := by decide +kernel
  private theorem pass18_80_5RR : allSteps graph18_80.1 kids18_80_5 (List.drop 26 (List.drop 52 (starPaths graph18_80.1 s18_80_31 0xba9876543210 8))) (List.drop 26 (List.drop 52 maps18_80_5)) = true := divide 13 pass18_80_5RRL pass18_80_5RRR
  private theorem pass18_80_5R : allSteps graph18_80.1 kids18_80_5 (List.drop 52 (starPaths graph18_80.1 s18_80_31 0xba9876543210 8)) (List.drop 52 maps18_80_5) = true := divide 26 pass18_80_5RL pass18_80_5RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_80_5 : allSteps graph18_80.1 kids18_80_5 (starPaths graph18_80.1 s18_80_31 0xba9876543210 8) maps18_80_5 = true := divide 52 pass18_80_5L pass18_80_5R
  theorem branch18_80_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_80_5, Remainder graph18_80.1 B m keys) :
      Remainder graph18_80.1 s18_80_31 m keys :=
    reduce 0xba9876543210 8 maps18_80_5 pass18_80_5 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_80 : List Nat := [0x69a57948945639b37828a26724b23517a16815b134058047036012,0x78969a49b45636735934828a25723b17a16815b124058047026013,0x69a57948945639b37827a26824b23518a16715b134058047036012,0x78969a46845939b35727a25624b23818a16715b134058047036012,0x69a67857948939b34527a25624b23818a15b146137058047036012,0x69a57949b46838935b34727a25823618a16714512b078056024013,0x69a57949b46838935634727a25823b18a16715b124078045026013,0x69a57949b46838936734527a25823b18a15b147126078056024013,0x69a59b47946838935734b27a25823618a16714512b078056024013,0x69a59b48945737936827a25824623b18a16714b135078056034012,0x69a59b47945838935734627a26823b18a16714b125078056024013,0x69a59b48945737935834627a26823b18a16714b125078056024013,0x69a59b47946838936734527a25823b18a15714b126078056024013,0x69a59b48946737936834527a25823b18a15714b126078056024013,0x79a68a56949b38935734627824523b16715b14812a058047026013,0x79a68a56949b38936734525724823b17815b14612a058047026013,0x79a68a56948939b36734525724b23817815b14612a058047026013,0x79a67856949b38934528a25724623b16a15b148137058047036012,0x79a56949b46838936734528a25723b17816a15b124058047026013,0x79a68949b45636735934828a25723b17816a15b124058047026013,0x79a58946945739b36826a25b24823718a16714b135078056034012,0x79a68946745939b35826a25b24823718a15714b136078056034012,0x79a67856948939b34526a25724b23818a15b146137058047036012,0x79a58949b46836935b34726a25723818a16714512b078056024013,0x79a68949b45736735934826a25823b18a15b146127078056024013,0x89a67a56949b37935834625724823b16815b14712a078045026013,0x89a67a56949b37936834525724823b17815b14612a058047026013,0x89a67a57946939b35634825824b23716815b14712a078045026013,0x89a67949b45637835926a25724823b17a16815b134058047036012]
theorem sub18_80 : reps18_80 ⊆ reps18_80 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_80_0 : Remainder graph18_80.1 s18_80_0 18 reps18_80 :=
    close reps18_80 [x15,x11,x20,x12,x13,x24,x29,x21,x22,x51,x52,x39,x56,x57,x33,x40,x60,x34,x41,x64] [869990020528476988377864889171978, 869990020528476988377864889171979, 869990025061948811998694991986699, 869990025061948811998694991986698, 869990025061948811998694991986700, 869990025061948811998694991986701, 869990020528476988377864889171981, 869990020528476988377864889171980] sub18_80 (by decide +kernel)
  theorem end18_80_1 : Remainder graph18_80.1 s18_80_1 18 reps18_80 :=
    close reps18_80 [x15,x11,x20,x12,x26,x29,x21,x22,x51,x52,x53,x56,x57,x33,x40,x34,x41,x64,x35] [870008589627959464437566805639175, 870008589627959464437566805639192, 870008594161431288058396908453895, 870008594161431288058396908453912] sub18_80 (by decide +kernel)
  theorem end18_80_2 : Remainder graph18_80.1 s18_80_2 18 reps18_80 :=
    close reps18_80 [x15,x16,x20,x12,x13,x24,x26,x29,x21,x22,x51,x52,x39,x57,x33,x40,x60,x34,x41,x64] [870008589627959464437566805639176, 870008594161431288058396908453896, 869990020528476988377864889171976, 869990025061948811998694991986696] sub18_80 (by decide +kernel)
  theorem end18_80_3 : Remainder graph18_80.1 s18_80_3 18 reps18_80 :=
    close reps18_80 [x24,x15,x16,x20,x12,x13,x26,x29,x51,x53,x56,x33,x40,x60,x64] [869990020528476988377864889171973, 869990025061948811998694991986711, 869990020528476988377864889171991, 869990025061948811998694991986693] sub18_80 (by decide +kernel)
  theorem end18_80_4 : Remainder graph18_80.1 s18_80_4 18 reps18_80 :=
    close reps18_80 [x61,x58,x19,x44,x50,x20,x30,x31,x32,x34,x12,x38,x40,x45,x51] [869991175997108016848454847561754, 946112403309538728184916822458394] sub18_80 (by decide +kernel)
  theorem end18_80_5 : Remainder graph18_80.1 s18_80_5 18 reps18_80 :=
    close reps18_80 [x61,x54,x19,x44,x50,x20,x30,x31,x32,x34,x12,x38,x40,x46,x51,x56,x16] [869990015711663175842580433993746, 946112403309538728184916822458386, 869990015711663175842580433993743, 869990015711663175842580433993742, 946112403309538728184916822458382, 946112403309538728184916822458383] sub18_80 (by decide +kernel)
  theorem end18_80_6 : Remainder graph18_80.1 s18_80_6 18 reps18_80 :=
    close reps18_80 [x61,x58,x19,x44,x50,x20,x30,x31,x32,x34,x12,x38,x41,x13] [] sub18_80 (by decide +kernel)
  theorem end18_80_7 : Remainder graph18_80.1 s18_80_7 18 reps18_80 :=
    close reps18_80 [x50,x54,x58,x19,x44,x20,x30,x31,x32,x34,x12,x38,x41,x13,x46,x51] [869990015711663175842580433993744] sub18_80 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_80_8 : Remainder graph18_80.1 s18_80_8 18 reps18_80 :=
    close reps18_80 [x61,x58,x44,x50,x30,x31,x32,x34,x12,x40] [] sub18_80 (by decide +kernel)
  theorem end18_80_9 : Remainder graph18_80.1 s18_80_9 18 reps18_80 :=
    close reps18_80 [x61,x54,x44,x50,x30,x31,x32,x34,x12,x40,x45,x46,x51,x16] [869990015711663175842580433993747, 946112403309538728184916822458387] sub18_80 (by decide +kernel)
  theorem end18_80_10 : Remainder graph18_80.1 s18_80_10 18 reps18_80 :=
    close reps18_80 [x50,x54,x58,x44,x30,x31,x32,x34,x12,x40,x45,x46,x52] [946112403309538728184916822458369] sub18_80 (by decide +kernel)
  theorem end18_80_11 : Remainder graph18_80.1 s18_80_11 18 reps18_80 :=
    close reps18_80 [x54,x58,x19,x37,x44,x20,x30,x31,x34,x12,x38,x41,x13] [] sub18_80 (by decide +kernel)
  theorem end18_80_12 : Remainder graph18_80.1 s18_80_12 18 reps18_80 :=
    close reps18_80 [x54,x58,x37,x44,x31,x32,x34,x38,x40,x41,x45,x46] [] sub18_80 (by decide +kernel)
  theorem end18_80_13 : Remainder graph18_80.1 s18_80_13 18 reps18_80 :=
    close reps18_80 [x61,x58,x19,x44,x50,x20,x31,x32,x33,x34,x12,x38,x39,x40,x45,x52] [869991175997108016848454847561753, 946112403309538728184916822458393] sub18_80 (by decide +kernel)
  theorem end18_80_14 : Remainder graph18_80.1 s18_80_14 18 reps18_80 :=
    close reps18_80 [x61,x58,x19,x44,x50,x20,x31,x32,x33,x34,x12,x38,x39,x41,x13] [] sub18_80 (by decide +kernel)
  theorem end18_80_15 : Remainder graph18_80.1 s18_80_15 18 reps18_80 :=
    close reps18_80 [x54,x58,x44,x50,x20,x31,x32,x33,x34,x12,x38,x39,x41,x13,x46,x56] [946112403309538728184916822458374, 869991175997108016848454847561755] sub18_80 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_80_16 : Remainder graph18_80.1 s18_80_16 18 reps18_80 :=
    close reps18_80 [x61,x58,x44,x50,x31,x32,x33,x34,x12,x39,x40] [] sub18_80 (by decide +kernel)
  theorem end18_80_17 : Remainder graph18_80.1 s18_80_17 18 reps18_80 :=
    close reps18_80 [x54,x58,x37,x44,x31,x32,x34,x38,x40,x41,x45,x46] [] sub18_80 (by decide +kernel)
  theorem end18_80_18 : Remainder graph18_80.1 s18_80_18 18 reps18_80 :=
    close reps18_80 [x19,x58,x61,x44,x50,x20,x30,x31,x32,x33,x12,x38,x39,x47,x51] [946113568696246175466357946318870, 946113568695139370821935369289750] sub18_80 (by decide +kernel)
  theorem end18_80_19 : Remainder graph18_80.1 s18_80_19 18 reps18_80 :=
    close reps18_80 [x19,x54,x58,x44,x50,x20,x30,x31,x32,x33,x12,x38,x41,x47,x51,x52,x56] [946113568696246175466357946318848, 946133293548808473695695357083665, 946112412660931168911255041998850, 946112412660931168911255041998852, 946113568696246175466357946318850, 946113568696246175466357946318852, 946112412660931168911255041998848, 946130981478178460647321978011665] sub18_80 (by decide +kernel)
  theorem end18_80_20 : Remainder graph18_80.1 s18_80_20 18 reps18_80 :=
    close reps18_80 [x58,x61,x44,x50,x30,x31,x32,x33,x12,x39,x41,x46,x47,x51] [946130981477071656002899400982556, 946130981478178460647321978011676] sub18_80 (by decide +kernel)
  theorem end18_80_21 : Remainder graph18_80.1 s18_80_21 18 reps18_80 :=
    close reps18_80 [x54,x58,x44,x50,x30,x31,x32,x33,x12,x39,x41,x46,x47,x52,x56] [946112412660931168911255041998851, 946113568695139370821935369289731, 946112412659824364266832464969731, 946113568696246175466357946318851] sub18_80 (by decide +kernel)
  theorem end18_80_22 : Remainder graph18_80.1 s18_80_22 18 reps18_80 :=
    close reps18_80 [x19,x58,x61,x44,x50,x30,x31,x32,x33,x12,x39,x40] [] sub18_80 (by decide +kernel)
  theorem end18_80_23 : Remainder graph18_80.1 s18_80_23 18 reps18_80 :=
    close reps18_80 [x54,x58,x44,x50,x30,x31,x32,x33,x12,x39,x41,x46,x47,x52,x56] [946112407560775367412004992319497, 946113563594983569322700419104777, 946112407559668562767582415290377, 946113563596090373967122996133897] sub18_80 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_80_24 : Remainder graph18_80.1 s18_80_24 18 reps18_80 :=
    close reps18_80 [x19,x58,x61,x37,x50,x20,x30,x31,x39,x40,x46,x52] [946113568129562197521983407915028, 946113568128455392877560830885908] sub18_80 (by decide +kernel)
  theorem end18_80_25 : Remainder graph18_80.1 s18_80_25 18 reps18_80 :=
    close reps18_80 [x58,x61,x37,x50,x30,x32,x33,x39,x40,x41,x13,x45,x46] [946113568129562197521983407915029, 946113568128455392877560830885909] sub18_80 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_80_0 : Remainder graph18_80.1 s18_80_26 18 reps18_80 := by
    apply branch18_80_0
    unfold kids18_80_0
    exact List.forall_mem_cons.mpr ⟨end18_80_0,List.forall_mem_cons.mpr ⟨end18_80_1,List.forall_mem_cons.mpr ⟨end18_80_2,List.forall_mem_cons.mpr ⟨end18_80_3,(by simp)⟩⟩⟩⟩
  private theorem joined18_80_1 : Remainder graph18_80.1 s18_80_27 18 reps18_80 := by
    apply branch18_80_1
    unfold kids18_80_1
    exact List.forall_mem_cons.mpr ⟨end18_80_4,List.forall_mem_cons.mpr ⟨end18_80_5,List.forall_mem_cons.mpr ⟨end18_80_6,List.forall_mem_cons.mpr ⟨end18_80_7,List.forall_mem_cons.mpr ⟨end18_80_8,List.forall_mem_cons.mpr ⟨end18_80_9,List.forall_mem_cons.mpr ⟨end18_80_10,List.forall_mem_cons.mpr ⟨end18_80_11,List.forall_mem_cons.mpr ⟨end18_80_12,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_80_2 : Remainder graph18_80.1 s18_80_28 18 reps18_80 := by
    apply branch18_80_2
    unfold kids18_80_2
    exact List.forall_mem_cons.mpr ⟨end18_80_13,List.forall_mem_cons.mpr ⟨end18_80_14,List.forall_mem_cons.mpr ⟨end18_80_15,List.forall_mem_cons.mpr ⟨end18_80_16,List.forall_mem_cons.mpr ⟨end18_80_17,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_80_3 : Remainder graph18_80.1 s18_80_29 18 reps18_80 := by
    apply branch18_80_3
    unfold kids18_80_3
    exact List.forall_mem_cons.mpr ⟨end18_80_18,List.forall_mem_cons.mpr ⟨end18_80_19,List.forall_mem_cons.mpr ⟨end18_80_20,List.forall_mem_cons.mpr ⟨end18_80_21,(by simp)⟩⟩⟩⟩
  private theorem joined18_80_4 : Remainder graph18_80.1 s18_80_30 18 reps18_80 := by
    apply branch18_80_4
    unfold kids18_80_4
    exact List.forall_mem_cons.mpr ⟨end18_80_22,List.forall_mem_cons.mpr ⟨end18_80_23,List.forall_mem_cons.mpr ⟨end18_80_24,List.forall_mem_cons.mpr ⟨end18_80_25,(by simp)⟩⟩⟩⟩
  private theorem joined18_80_5 : Remainder graph18_80.1 s18_80_31 18 reps18_80 := by
    apply branch18_80_5
    unfold kids18_80_5
    exact List.forall_mem_cons.mpr ⟨joined18_80_0,List.forall_mem_cons.mpr ⟨joined18_80_1,List.forall_mem_cons.mpr ⟨joined18_80_2,List.forall_mem_cons.mpr ⟨joined18_80_3,List.forall_mem_cons.mpr ⟨joined18_80_4,(by simp)⟩⟩⟩⟩⟩
end
theorem checked18_80 : Pack.Checked graph18_80.1 18 reps18_80 :=
  Orchard.Stage.finish joined18_80_5
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_80L : passes 18 (reps18_80.take 14) = true := by decide +kernel
  private theorem good18_80R : passes 18 (reps18_80.drop 14) = true := by decide +kernel
  private theorem good18_80 : passes 18 reps18_80 = true := divide 14 good18_80L good18_80R
end
theorem valid18_80 : ∀ k ∈ reps18_80, Packing (Keys.row 18 k) := sound good18_80
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_80 : List Nat := [0x79a67856949b38934528a25724623b16a15b148137058047036012]
def set18_80_0 : List Pair := (Classify.Pack.Term.reps18_80.drop 0).zip [.a 0xb1524a172894857805167042652364f41300123612360 0x200039ba 1 [],.s 0x1000400000108000000010000000002010000001e000502010012051d,.s 0x100000100000001000000010000000012000000060006001200120404,.s 0x100000000010100000100000001000000000a000000140006000600060202,.s 0x10000000000000001000000010000000100000000000006001800060012000c0202,.s 0x1000000000102000001000009000001040011000000090009011c0108,.s 0x1000000040108000000010000000002010000001e00050201000a050f,.s 0x4000001040012000002000000000000000201000800090009011c0508]
def set18_80_8 : List Pair := (Classify.Pack.Term.reps18_80.drop 8).zip [.s 0x10000000100000000002000004000004000004000006090108001c0002,.a 0xa182793748807257164560524f5130b14230123412340 0x200018a9 1 [0x308081000259b],.s 0x10000004000004000000100000000001000000000405000209001a0005,.a 0xa182793748807267164560534f5120b14230132413240 0x400059ba 1 [0x20c0a10081000359b],.s 0x10000004000004000000100000000001000000000405000209001c0005,.a 0xa182793748807257154660512f5340b14230132413240 0x200059ba 1 [0x80000169a],.s 0x400020005020000000001000001010000000403000100000e,.s 0x200080202001100000101000000010000000403150100000e]
def set18_80_16 : List Pair := (Classify.Pack.Term.reps18_80.drop 16).zip [.s 0x400080202000000110101000002000000000400150002010f,.k,.a 0xb1523a162893856805175723470436f41200132613260 0x200015b9 2 [0x80000149b],.s 0x40004000000040000001000000100000000000008030402110002001e,.s 0x900000002000000000002010800000506000000060002040201020419,.s 0x9000000000002000000000002010400000506000000060002040001020219,.s 0x1200000000000000010000090a0000000c00000000000201040900000201040202,.s 0x400000000000e00000202020000000200020000000001000900160519]
def set18_80_24 : List Pair := (Classify.Pack.Term.reps18_80.drop 24).zip [.s 0x4010400000006000002020000000000000201000800090009010e0508,.s 0x4000200040201000000010000010000000005030101000016,.s 0x2000a02000013000001010000000100000005031401000015,.s 0x4000e02020000000302000000010100000004001000100417,.s 0x20001000000000004010800000000010000000018000401020012051b]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_80_0 : good 18 openCases18_80 set18_80_0 = true := by decide +kernel
  private theorem pass18_80_8 : good 18 openCases18_80 set18_80_8 = true := by decide +kernel
  private theorem pass18_80_16 : good 18 openCases18_80 set18_80_16 = true := by decide +kernel
  private theorem pass18_80_24 : good 18 openCases18_80 set18_80_24 = true := by decide +kernel
end
def table18_80 := set18_80_0 ++ set18_80_8 ++ set18_80_16 ++ set18_80_24
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_80 : Eliminate 18 Classify.Pack.Term.reps18_80 openCases18_80 := by
  exact Audit.Short.finish table18_80 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_80_0 pass18_80_8) pass18_80_16) pass18_80_24) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_80 : List Nat := []
theorem final18_80 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_80 retained18_80 :=
  finish18 _ _ _ screened18_80 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_81 : Certificate := ([(0,9),(1,9),(2,9),(3,10),(4,10),(5,10),(6,11),(7,11),(8,11),(9,10),(9,11),(10,11)],[9,10,11,0,1,2,3,4,5,6,7,8],3352788,1296)
end Orchard.Orbit
namespace Orchard.Stage
def s18_81_0 : List Triple := Classify.Keys.row 6 0x38947956908a17a26a
def s18_81_1 : List Triple := Classify.Keys.row 6 0x38947956908a12a67a
def s18_81_2 : List Triple := Classify.Keys.row 6 0x38945967908a17a26a
def s18_81_3 : List Triple := Classify.Keys.row 6 0x38945967907a12a68a
def s18_81_4 : List Triple := Classify.Keys.row 3 0x389479569
def s18_81_5 : List Triple := Classify.Keys.row 3 0x389459679
def s18_81_6 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_81_0 : List (List Triple) := [s18_81_0,s18_81_1]
private def maps18_81_0 : List Nat := [946130972408952028958464493518849,946133302613469336226309718704129,946151871997400605968583622688769,946130972411165638247309643890689,946133302615682945515154869075969,946151871999614215257428773060609,946130972411234813537586054955009,946112403027303543857144580538368,946130972411234813537586054955008,946133302615752120805431280140289,946113568129562197521983407915008,946133302615752120805431280140288,946150706896317932300276209287169,946150706897424736944698786316288,946112403024951583987746604351488]
def kids18_81_1 : List (List Triple) := [s18_81_2,s18_81_3]
private def maps18_81_1 : List Nat := [946150711428613775920452736155649,946151871997400605968583622688769,946150711430827385209297886527489,946151871999614215257428773060609,946150711430896560499574297591809,946150711428613775920452736155648,946150711430827385209297886527488,946151867465104762348407095820289,946151871997400605968583622688768,946151871999614215257428773060608,946150711430896560499574297591808,946150706896317932300276209287168]
def kids18_81_2 : List (List Triple) := [s18_81_4,s18_81_5]
private def maps18_81_2 : List Nat := [946130972411234813537586054955009,946133293548808473695695357083649,946151862649397754465789541613569,946130981478178460647321978011649,946133302615752120805431280140289,946151871716341401575525464670209,946130981761520449619501697466369,946112412660931168911255041998848,946130981761520449619501697466368,946133302899094109777610999595009,946113573229717999021233457594368,946133302899094109777610999595008,869990015425969226935033047318529,946150711430896560499574297591808,869990015425969226935033047318528]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_81_0 : allSteps graph18_81.1 kids18_81_0 (starPaths graph18_81.1 s18_81_4 0xb9876543210a 6) maps18_81_0 = true := by decide +kernel
  theorem branch18_81_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_81_0, Remainder graph18_81.1 B m keys) :
      Remainder graph18_81.1 s18_81_4 m keys :=
    reduce 0xb9876543210a 6 maps18_81_0 pass18_81_0 h
  private theorem pass18_81_1 : allSteps graph18_81.1 kids18_81_1 (starPaths graph18_81.1 s18_81_5 0xb9876543210a 6) maps18_81_1 = true := by decide +kernel
  theorem branch18_81_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_81_1, Remainder graph18_81.1 B m keys) :
      Remainder graph18_81.1 s18_81_5 m keys :=
    reduce 0xb9876543210a 6 maps18_81_1 pass18_81_1 h
  private theorem pass18_81_2 : allSteps graph18_81.1 kids18_81_2 (starPaths graph18_81.1 s18_81_6 0xba8765432109 6) maps18_81_2 = true := by decide +kernel
  theorem branch18_81_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_81_2, Remainder graph18_81.1 B m keys) :
      Remainder graph18_81.1 s18_81_6 m keys :=
    reduce 0xba8765432109 6 maps18_81_2 pass18_81_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_81 : List Nat := [0x68967a45937935834b25724823618a15614712b07805b04602a013,0x67857946938934527a25624823b16a15814b13708a05b047036012,0x67858946937934527a25624823b16a15714b13808a05b047036012,0x68947945637835926a25724823b17a15814b13608a06705b034012,0x68947845937935634b26a25723817a15814612b08a06705b024013,0x68947845937935834626a25723b17a15614b12808a06705b024013,0x68947945837835934626a25723b17a15614b12808a06705b024013,0x56948945737935834627826a23b17a16814b12508a06705b024013,0x56947945838935734627826a23b17a16814b12508a06705b024013,0x58947945637836926a25724823b17a16814b13508a06705b034012,0x58947945636935734827826a23b17a16814b12508a06705b024013,0x57948945637836926a25824723b17a16814b13508a06705b034012]
theorem sub18_81 : reps18_81 ⊆ reps18_81 := fun _ h => h
private def u18_81_0x0 := Classify.Keys.row 7 0x38947956908a17a26a067
private def u18_81_0x0x0 := Classify.Keys.row 8 0x38947956908a17a26a067168
private def u18_81_0x0x1 := Classify.Keys.row 8 0x38947956908a17a26a067468
private def u18_81_0x1 := Classify.Keys.row 7 0x38947956908a17a26a367
private def u18_81_0x1x0 := Classify.Keys.row 8 0x38947956908a17a26a367168
private def u18_81_0x1x1 := Classify.Keys.row 8 0x38947956908a17a26a367468
private def u18_81_0x2 := Classify.Keys.row 7 0x38947956908a17a26a678
private def u18_81_0x2x0 := Classify.Keys.row 8 0x38947956908a17a26a678016
private def u18_81_0x2x1 := Classify.Keys.row 8 0x38947956908a17a26a678036
private def u18_81_0x2x2 := Classify.Keys.row 8 0x38947956908a17a26a678046
private def u18_81_1x0 := Classify.Keys.row 7 0x38947956908a12a67a168
private def u18_81_1x1 := Classify.Keys.row 7 0x38947956908a12a67a268
private def u18_81_1x2 := Classify.Keys.row 7 0x38947956908a12a67a468
private def u18_81_2x0 := Classify.Keys.row 7 0x38945967908a17a26a168
private def u18_81_2x1 := Classify.Keys.row 7 0x38945967908a17a26a468
private def u18_81_2x2 := Classify.Keys.row 7 0x38945967908a17a26a568
private def u18_81_3x0 := Classify.Keys.row 7 0x38945967907a12a68a016
private def u18_81_3x1 := Classify.Keys.row 7 0x38945967907a12a68a136
private def u18_81_3x2 := Classify.Keys.row 7 0x38945967907a12a68a146
private def u18_81_3x3 := Classify.Keys.row 7 0x38945967907a12a68a156
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_81_0x0x0 : Remainder graph18_81.1 u18_81_0x0x0 18 reps18_81 :=
    close reps18_81 [x32,x56,x25,x33,x26,x41,x0,x10,x1,x2,x3,x20,x11,x12,x13,x29,x37,x44] [946150702079504119773236078051335, 946151871999683390547705184124936, 946133302615682945515154869075976, 946151871716341401575525464670215, 946151862366055765493594722664458, 946150706896317932300276209287176, 946151862366055765493594722664457, 946151862649397754465789541613579, 789153391584167425818740326760454, 789153391584167425818740326760453, 789134822200166980848037537087493, 789134822200166980848037537087494] sub18_81 (by decide +kernel)
  private theorem end18_81_0x0x1 : Remainder graph18_81.1 u18_81_0x0x1 18 reps18_81 :=
    close reps18_81 [x15,x56,x25,x33,x17,x3,x10,x0,x1,x2,x44,x13,x22,x30,x20,x29,x37] [789132491993436064291347161530374, 789152226480801967509463826546693, 789132491993436064291347161530373, 946150711146447766882972001107979, 789152226480801967509463826546694, 946150706329633954355901670883337, 784360217391883861530255734734853, 941359862912010693345984740917259, 784361382495249319777669610078214, 941359862910903888701546061692937, 784361382495249319777669610078213, 784360217391883861530255734734854] sub18_81 (by decide +kernel)
  private theorem end18_81_0x0 : Remainder graph18_81.1 u18_81_0x0 18 reps18_81 := by
    apply split_at [x52]
    have h : ends graph18_81.1 u18_81_0x0 [x52] = [u18_81_0x0x0,u18_81_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_81_0x0x0,List.forall_mem_cons.mpr ⟨end18_81_0x0x1,(by simp)⟩⟩
  private theorem end18_81_0x1x0 : Remainder graph18_81.1 u18_81_0x1x0 18 reps18_81 :=
    close reps18_81 [x5,x56,x6,x26,x41,x12,x20,x0,x11,x13,x37,x2,x21,x30,x10,x29,x44] [789113922609435619258781746987014, 789115087712801077506195622330373, 789113922609435619258781746987013, 946113573228472843796258054750219, 789115087712801077506195622330374, 946113568695001020241382543474697, 784378786775884306562821149278213, 941397001679804057478405593284619, 784398521263250209780937814294534, 941397001678628077543674397114377, 784398521263250209780937814294533, 784378786775884306562821149278214] sub18_81 (by decide +kernel)
  private theorem end18_81_0x1x1 : Remainder graph18_81.1 u18_81_0x1x1 18 reps18_81 :=
    close reps18_81 [x5,x56,x6,x17,x30,x37,x2,x12,x21,x44,x3,x13,x22,x10,x20,x29] [784399686366615668090214314508293, 784399686366615668090214314508294, 784381116982615223119511524835334, 784381116982615223119511524835333, 941398166779779926502241112997897, 941398166779849101792533629943819, 870028323830807398806560325500935, 870029484400701033494991627091976, 870010915016700588524273741611016, 870029479867229209874161524277255, 870029474767073408300727658610698, 870028319297335575185730222686216] sub18_81 (by decide +kernel)
  private theorem end18_81_0x1 : Remainder graph18_81.1 u18_81_0x1 18 reps18_81 := by
    apply split_at [x52]
    have h : ends graph18_81.1 u18_81_0x1 [x52] = [u18_81_0x1x0,u18_81_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_81_0x1x0,List.forall_mem_cons.mpr ⟨end18_81_0x1x1,(by simp)⟩⟩
  private theorem end18_81_0x2x0 : Remainder graph18_81.1 u18_81_0x2x0 18 reps18_81 :=
    close reps18_81 [x32,x6,x25,x33,x17,x26,x41,x10,x1,x2,x3,x20,x11,x12,x13,x29,x37,x44] [789153391584167425818740326760459, 789153391584167425818740326760457, 789134822200166980848037537087499, 789153391584167425818740326760451, 789134822200166980848037537087497, 789134822200166980848037537087491] sub18_81 (by decide +kernel)
  private theorem end18_81_0x2x1 : Remainder graph18_81.1 u18_81_0x2x1 18 reps18_81 :=
    close reps18_81 [x15,x6,x33,x17,x26,x41,x10,x0,x1,x3,x37,x12,x21,x30,x29] [789132491993436064291347161530379, 789152226480801967509463826546691, 789115087712801077506195622330371, 946151867465104762348407095820289] sub18_81 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_81_0x2x2 : Remainder graph18_81.1 u18_81_0x2x2 18 reps18_81 :=
    close reps18_81 [x15,x6,x25,x33,x41,x17,x26,x10,x0,x1,x2,x44,x13,x22,x30,x20,x29,x37] [789132491993436064291347161530371, 789132491993436064291347161530377, 946150711430896560499574297591809, 789113922609435619258781746987011, 946113572946306834758777327075329, 946150701797268935445463836131330] sub18_81 (by decide +kernel)
  private theorem end18_81_0x2 : Remainder graph18_81.1 u18_81_0x2 18 reps18_81 := by
    apply split_at [x5]
    have h : ends graph18_81.1 u18_81_0x2 [x5] = [u18_81_0x2x0,u18_81_0x2x1,u18_81_0x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_81_0x2x0,List.forall_mem_cons.mpr ⟨end18_81_0x2x1,List.forall_mem_cons.mpr ⟨end18_81_0x2x2,(by simp)⟩⟩⟩
  theorem end18_81_0 : Remainder graph18_81.1 s18_81_0 18 reps18_81 := by
    apply split_at [x51]
    have h : ends graph18_81.1 s18_81_0 [x51] = [u18_81_0x0,u18_81_0x1,u18_81_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_81_0x0,List.forall_mem_cons.mpr ⟨end18_81_0x1,List.forall_mem_cons.mpr ⟨end18_81_0x2,(by simp)⟩⟩⟩
  private theorem end18_81_1x0 : Remainder graph18_81.1 u18_81_1x0 18 reps18_81 :=
    close reps18_81 [x56,x5,x24,x32,x26,x41,x16,x20,x0,x12,x13,x6,x25,x33,x10,x29,x37,x1,x2,x3,x21,x30] [860503504581597326619715851583494, 860483770095407403344544507691013, 860482604990935140386722265776133, 789115087712801077506195622330372, 860501174374866410063025476026374, 789113922609435619258781746987012, 941377267193683309361572292149253, 941377267193614134071294874697734, 941377267193683309361572292149252, 941377267193614134071294874697731] sub18_81 (by decide +kernel)
  private theorem end18_81_1x1 : Remainder graph18_81.1 u18_81_1x1 18 reps18_81 :=
    close reps18_81 [x56,x5,x15,x32,x17,x41,x25,x29,x1,x21,x22,x6,x16,x33,x10,x20,x37,x0,x2,x3,x12,x30] [860503504579383717260776839118854, 860483770093193793985605495226373, 860482604993148749745661278240773, 789115087711694272861772042600452, 860501174377080019421964488491014, 789113922610542423903205326716932, 941377267192576504717133612924933, 941377267191400524782432615743494, 941377267192576504717133612924932, 941377267191400524782432615743491] sub18_81 (by decide +kernel)
  private theorem end18_81_1x2 : Remainder graph18_81.1 u18_81_1x2 18 reps18_81 :=
    close reps18_81 [x15,x5,x24,x56,x17,x26,x44,x3,x13,x22,x30,x6,x16,x25,x33,x10,x20,x29,x37] [941379597398200616629400408752133, 941379597398131441339122991300614, 941379597395917832050260732346371, 941379597397093811984961729527812, 941379597398131441339122991300611, 941379597398200616629400408752132, 941379597397093811984961729527813, 941379597395917832050260732346374] sub18_81 (by decide +kernel)
  theorem end18_81_1 : Remainder graph18_81.1 s18_81_1 18 reps18_81 := by
    apply split_at [x52]
    have h : ends graph18_81.1 s18_81_1 [x52] = [u18_81_1x0,u18_81_1x1,u18_81_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_81_1x0,List.forall_mem_cons.mpr ⟨end18_81_1x1,List.forall_mem_cons.mpr ⟨end18_81_1x2,(by simp)⟩⟩⟩
  private theorem end18_81_2x0 : Remainder graph18_81.1 u18_81_2x0 18 reps18_81 :=
    close reps18_81 [x39,x5,x32,x56,x26,x41,x20,x0,x11,x12,x13,x6,x25,x33,x10,x29,x37] [946133302615682945515154869075971, 946133302899024934487334588530692, 946133298365553110932459077255173, 946133293548739298405418946019334, 946133302899024934487334588530693, 946133302615682945515154869075974, 946133293548739298405418946019331, 946133298365553110932459077255172] sub18_81 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_81_2x1 : Remainder graph18_81.1 u18_81_2x1 18 reps18_81 :=
    close reps18_81 [x56,x5,x15,x32,x17,x40,x44,x3,x13,x22,x6,x25,x33,x10,x20,x29,x37,x0,x1,x11,x21] [946130981759237665040380136030213, 946130981475895676068200416575494, 946130981475895676068200416575491, 946130981759237665040380136030212, 870010915016700588524273741611014, 869991185346148497841441531772933, 784361382495249319777669610078212, 869990015709311215973182457806853, 784360217391883861530255734734852, 870008584809969671967583366053894] sub18_81 (by decide +kernel)
  private theorem end18_81_2x2 : Remainder graph18_81.1 u18_81_2x2 18 reps18_81 :=
    close reps18_81 [x56,x5,x15,x32,x17,x46,x50,x4,x14,x23,x6,x25,x33,x10,x20,x29,x37,x0,x1,x11,x21] [946130977225765841485504624754693, 946130972408952028958464493518854, 946130972408952028958464493518851, 946130977225765841485504624754692, 870010905949756941344461065043974, 869991176279204850661628855205893, 784361377961777496222809198297092, 869990024776254863152995134373893, 784360221925355685085116146515972, 870008593876913319147396042620934] sub18_81 (by decide +kernel)
  theorem end18_81_2 : Remainder graph18_81.1 s18_81_2 18 reps18_81 := by
    apply split_at [x52]
    have h : ends graph18_81.1 s18_81_2 [x52] = [u18_81_2x0,u18_81_2x1,u18_81_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_81_2x0,List.forall_mem_cons.mpr ⟨end18_81_2x1,List.forall_mem_cons.mpr ⟨end18_81_2x2,(by simp)⟩⟩⟩
  private theorem end18_81_3x0 : Remainder graph18_81.1 u18_81_3x0 18 reps18_81 :=
    close reps18_81 [x39,x24,x32,x7,x10,x1,x2,x3,x16,x17,x20,x12,x13,x56,x25,x33,x40,x29] [869991185346286848421994357587972, 860520913394528156893086420615172, 869991176279343201242181681020932, 860520908861056333338227011534852] sub18_81 (by decide +kernel)
  private theorem end18_81_3x1 : Remainder graph18_81.1 u18_81_3x1 18 reps18_81 :=
    close reps18_81 [x39,x5,x24,x16,x17,x20,x0,x13,x33,x37,x2,x21,x30,x56,x25,x7,x26,x41,x10,x29] [869991185347393653066416934617088, 946133298363339501643613926883328, 946133302896811325198489438158848, 869991176280450005886604258050048] sub18_81 (by decide +kernel)
  private theorem end18_81_3x2 : Remainder graph18_81.1 u18_81_3x2 18 reps18_81 :=
    close reps18_81 [x5,x24,x32,x16,x17,x20,x0,x12,x40,x41,x44,x3,x22,x56,x25,x33,x7,x26,x10,x29,x37] [869991185347393653066416934617092, 860520913396741766252025433079812, 869991176279343201242181681020928, 946133302899024934487334588530688] sub18_81 (by decide +kernel)
  private theorem end18_81_3x3 : Remainder graph18_81.1 u18_81_3x3 18 reps18_81 :=
    close reps18_81 [x5,x24,x32,x16,x17,x20,x0,x12,x46,x47,x50,x4,x23,x56,x25,x33,x7,x26,x10,x29,x37] [869991176280450005886604258050052, 860520908863269942697166023999492, 869991185346286848421994357587968, 946133298365553110932459077255168] sub18_81 (by decide +kernel)
  theorem end18_81_3 : Remainder graph18_81.1 s18_81_3 18 reps18_81 := by
    apply split_at [x15]
    have h : ends graph18_81.1 s18_81_3 [x15] = [u18_81_3x0,u18_81_3x1,u18_81_3x2,u18_81_3x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_81_3x0,List.forall_mem_cons.mpr ⟨end18_81_3x1,List.forall_mem_cons.mpr ⟨end18_81_3x2,List.forall_mem_cons.mpr ⟨end18_81_3x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_81_0 : Remainder graph18_81.1 s18_81_4 18 reps18_81 := by
    apply branch18_81_0
    unfold kids18_81_0
    exact List.forall_mem_cons.mpr ⟨end18_81_0,List.forall_mem_cons.mpr ⟨end18_81_1,(by simp)⟩⟩
  private theorem joined18_81_1 : Remainder graph18_81.1 s18_81_5 18 reps18_81 := by
    apply branch18_81_1
    unfold kids18_81_1
    exact List.forall_mem_cons.mpr ⟨end18_81_2,List.forall_mem_cons.mpr ⟨end18_81_3,(by simp)⟩⟩
  private theorem joined18_81_2 : Remainder graph18_81.1 s18_81_6 18 reps18_81 := by
    apply branch18_81_2
    unfold kids18_81_2
    exact List.forall_mem_cons.mpr ⟨joined18_81_0,List.forall_mem_cons.mpr ⟨joined18_81_1,(by simp)⟩⟩
end
theorem checked18_81 : Pack.Checked graph18_81.1 18 reps18_81 :=
  Orchard.Stage.finish joined18_81_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_81 : passes 18 reps18_81 = true := by decide +kernel
theorem valid18_81 : ∀ k ∈ reps18_81, Packing (Keys.row 18 k) := sound good18_81
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_81 : List Nat := [0x67858946937934527a25624823b16a15714b13808a05b047036012,0x58947945636935734827826a23b17a16814b12508a06705b024013]
def set18_81_0 : List Pair := (Classify.Pack.Term.reps18_81.drop 0).zip [.s 0x20102000100020004000001000001010200010005000500000192,.s 0x10000000000000000010000000201000104000000060006001800000102001201080185,.k,.s 0x10300480000000c024801440006030003040104000e03000108010201920a15,.s 0x2000100010001000100010001010000010001000101000081,.s 0x400410014040000060138000004090004040101040004014204100368010102140108,.s 0x200000100000100030004000100050004010000010000010100040119,.s 0xc000c0014000c00160404061200110001010101000001010000100041000108040016]
def set18_81_8 : List Pair := (Classify.Pack.Term.reps18_81.drop 8).zip [.a 0xa0817938478162770635f63405b012b14230132413240 0x20000000 2 [0xc00001458],.a 0xa0817936478162470625f64505b013b14230123412340 0x200223b6 2 [0xc00001589],.k,.s 0x20200000000040004005200020100000001000000001000520002008609df]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_81_0 : good 18 openCases18_81 set18_81_0 = true := by decide +kernel
  private theorem pass18_81_8 : good 18 openCases18_81 set18_81_8 = true := by decide +kernel
end
def table18_81 := set18_81_0 ++ set18_81_8
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_81 : Eliminate 18 Classify.Pack.Term.reps18_81 openCases18_81 := by
  exact Audit.Short.finish table18_81 (Audit.Short.merge pass18_81_0 pass18_81_8) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_81 : List Nat := [0x58947945636935734827826a23b17a16814b12508a06705b024013]
theorem final18_81 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_81 retained18_81 :=
  finish18 _ _ _ screened18_81 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_82 : Certificate := ([(0,9),(0,10),(0,11),(1,9),(2,10),(3,10),(4,10),(5,11),(6,11),(7,11),(8,11),(9,10)],[0,1,9,10,11,2,3,4,5,6,7,8],2213380,144)
end Orchard.Orbit
namespace Orchard.Stage
def s18_82_0 : List Triple := Classify.Keys.row 5 0x1ab58a67a29b34b
def s18_82_1 : List Triple := Classify.Keys.row 3 0x1ab58a67a
def s18_82_2 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_82_0 : List (List Triple) := [s18_82_0]
private def maps18_82_0 : List Nat := [946151871415290538292585456467968,946151871981974516236943951659008,946091304532778708438694823723008]
def kids18_82_1 : List (List Triple) := [s18_82_1]
private def maps18_82_1 : List Nat := [946130981761520449619501697466368,946133302899094109777610999595008,946091304214018970844992639336448]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_82_0 : allSteps graph18_82.1 kids18_82_0 (starPaths graph18_82.1 s18_82_1 0xa9876543210b 6) maps18_82_0 = true := by decide +kernel
  theorem branch18_82_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_82_0, Remainder graph18_82.1 B m keys) :
      Remainder graph18_82.1 s18_82_1 m keys :=
    reduce 0xa9876543210b 6 maps18_82_0 pass18_82_0 h
  private theorem pass18_82_1 : allSteps graph18_82.1 kids18_82_1 (starPaths graph18_82.1 s18_82_2 0xb9876543210a 6) maps18_82_1 = true := by decide +kernel
  theorem branch18_82_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_82_1, Remainder graph18_82.1 B m keys) :
      Remainder graph18_82.1 s18_82_2 m keys :=
    reduce 0xb9876543210a 6 maps18_82_1 pass18_82_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_82 : List Nat := [0x68a57a56949b37934828926724523b1ab158147136078046035012,0x68a67957a45939b34828925624b2371ab158147136078046035012,0x67a58a56947939b36834528925724b1ab178146123048037026015,0x67a58a56947939b36834528925724b1ab148137126078046023015,0x68a57a56948937934b29b2672452381ab158147136078046035012,0x68a67957a45938935634b29b2582471ab178146123048037026015,0x68a67957a45938935634b29b2582471ab148137126078046023015,0x68a67957a45938934b29b2582472361ab156148137078046035012,0x68a67957a45938934b29b2562482371ab158147136078046035012]
theorem sub18_82 : reps18_82 ⊆ reps18_82 := fun _ h => h
private def u18_82_0x0 := Classify.Keys.row 6 0x1ab58a67a29b34b359
private def u18_82_0x0x0 := Classify.Keys.row 7 0x1ab58a67a29b34b359469
private def u18_82_0x0x0x0 := Classify.Keys.row 8 0x1ab58a67a29b34b359469789
private def u18_82_0x0x0x0x0 := Classify.Keys.row 9 0x1ab58a67a29b34b359469789037
private def u18_82_0x0x0x0x1 := Classify.Keys.row 9 0x1ab58a67a29b34b359469789137
private def u18_82_0x0x0x0x2 := Classify.Keys.row 9 0x1ab58a67a29b34b359469789237
private def u18_82_0x0x1 := Classify.Keys.row 7 0x1ab58a67a29b34b359689
private def u18_82_0x0x1x0 := Classify.Keys.row 8 0x1ab58a67a29b34b359689479
private def u18_82_0x0x1x0x0 := Classify.Keys.row 9 0x1ab58a67a29b34b359689479036
private def u18_82_0x0x1x0x1 := Classify.Keys.row 9 0x1ab58a67a29b34b359689479136
private def u18_82_0x0x1x0x2 := Classify.Keys.row 9 0x1ab58a67a29b34b359689479236
private def u18_82_0x1 := Classify.Keys.row 6 0x1ab58a67a29b34b369
private def u18_82_0x1x0 := Classify.Keys.row 7 0x1ab58a67a29b34b369459
private def u18_82_0x1x0x0 := Classify.Keys.row 8 0x1ab58a67a29b34b369459789
private def u18_82_0x1x0x0x0 := Classify.Keys.row 9 0x1ab58a67a29b34b369459789038
private def u18_82_0x1x0x0x1 := Classify.Keys.row 9 0x1ab58a67a29b34b369459789138
private def u18_82_0x1x0x0x2 := Classify.Keys.row 9 0x1ab58a67a29b34b369459789238
private def u18_82_0x1x1 := Classify.Keys.row 7 0x1ab58a67a29b34b369579
private def u18_82_0x1x1x0 := Classify.Keys.row 8 0x1ab58a67a29b34b369579489
private def u18_82_0x1x1x0x0 := Classify.Keys.row 9 0x1ab58a67a29b34b369579489035
private def u18_82_0x1x1x0x1 := Classify.Keys.row 9 0x1ab58a67a29b34b369579489135
private def u18_82_0x1x1x0x2 := Classify.Keys.row 9 0x1ab58a67a29b34b369579489235
private def u18_82_0x2 := Classify.Keys.row 6 0x1ab58a67a29b34b379
private def u18_82_0x2x0 := Classify.Keys.row 7 0x1ab58a67a29b34b379459
private def u18_82_0x2x0x0 := Classify.Keys.row 8 0x1ab58a67a29b34b379459689
private def u18_82_0x2x0x0x0 := Classify.Keys.row 9 0x1ab58a67a29b34b379459689038
private def u18_82_0x2x0x0x1 := Classify.Keys.row 9 0x1ab58a67a29b34b379459689138
private def u18_82_0x2x0x0x2 := Classify.Keys.row 9 0x1ab58a67a29b34b379459689238
private def u18_82_0x2x1 := Classify.Keys.row 7 0x1ab58a67a29b34b379569
private def u18_82_0x2x1x0 := Classify.Keys.row 8 0x1ab58a67a29b34b379569489
private def u18_82_0x2x1x0x0 := Classify.Keys.row 9 0x1ab58a67a29b34b379569489035
private def u18_82_0x2x1x0x1 := Classify.Keys.row 9 0x1ab58a67a29b34b379569489135
private def u18_82_0x2x1x0x2 := Classify.Keys.row 9 0x1ab58a67a29b34b379569489235
private def u18_82_0x3 := Classify.Keys.row 6 0x1ab58a67a29b34b389
private def u18_82_0x3x0 := Classify.Keys.row 7 0x1ab58a67a29b34b389469
private def u18_82_0x3x0x0 := Classify.Keys.row 8 0x1ab58a67a29b34b389469579
private def u18_82_0x3x0x0x0 := Classify.Keys.row 9 0x1ab58a67a29b34b389469579037
private def u18_82_0x3x0x0x1 := Classify.Keys.row 9 0x1ab58a67a29b34b389469579137
private def u18_82_0x3x0x0x2 := Classify.Keys.row 9 0x1ab58a67a29b34b389469579237
private def u18_82_0x3x1 := Classify.Keys.row 7 0x1ab58a67a29b34b389569
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_82_0x0x0x0x0 : Remainder graph18_82.1 u18_82_0x0x0x0x0 18 reps18_82 :=
    close reps18_82 [x32,x34,x12,x40,x46,x16,x3,x4,x5,x7,x0,x38,x41,x13,x45] [946130981478178460647321978011655, 946130981478178460647321978011654, 946130981478178460647321978011656, 946130981177127597364381969809409, 946091304798411823100113310711810, 946112195054283638207652030578693] sub18_82 (by decide +kernel)
  private theorem end18_82_0x0x0x0x1 : Remainder graph18_82.1 u18_82_0x0x0x0x1 18 reps18_82 :=
    close reps18_82 [x32,x34,x2,x40,x46,x6,x13,x14,x15,x17,x0,x38,x41,x3,x45] [946112195054283638207652030578695, 946130981478178460647321978011653, 946091377351669874354595723214852, 946091376749568147788713819373568, 946091304798411823100113310711811, 946112195054283638207652030578694] sub18_82 (by decide +kernel)
  private theorem end18_82_0x0x0x0x2 : Remainder graph18_82.1 u18_82_0x0x0x0x2 18 reps18_82 :=
    close reps18_82 [x32,x34,x2,x40,x46,x6,x22,x23,x24,x26,x1,x38,x41,x3,x45] [946112195054283638207652030578696, 946109945867866302803857180459010, 946109873633367989143076008624132, 946109945867866302803857180459011, 946109873597950240521552599973888, 946112195036574763896890798112769] sub18_82 (by decide +kernel)
  private theorem end18_82_0x0x0x0 : Remainder graph18_82.1 u18_82_0x0x0x0 18 reps18_82 := by
    apply split_at [x33]
    have h : ends graph18_82.1 u18_82_0x0x0x0 [x33] = [u18_82_0x0x0x0x0,u18_82_0x0x0x0x1,u18_82_0x0x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x0x0x0x0,List.forall_mem_cons.mpr ⟨end18_82_0x0x0x0x1,List.forall_mem_cons.mpr ⟨end18_82_0x0x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_82_0x0x0 : Remainder graph18_82.1 u18_82_0x0x0 18 reps18_82 := by
    apply split_at [x57]
    have h : ends graph18_82.1 u18_82_0x0x0 [x57] = [u18_82_0x0x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x0x0x0,(by simp)⟩
  private theorem end18_82_0x0x1x0x0 : Remainder graph18_82.1 u18_82_0x0x1x0x0 18 reps18_82 :=
    close reps18_82 [x33,x34,x12,x39,x45,x15,x3,x4,x6,x7,x0,x38,x41,x13,x46] [946133302615752120805431280140295, 946133302615752120805431280140294, 946133302615752120805431280140296, 946133302314701257522491271938049, 946092465367198653148244197244930, 946109873916709978115255728078853] sub18_82 (by decide +kernel)
  private theorem end18_82_0x0x1x0x1 : Remainder graph18_82.1 u18_82_0x0x1x0x1 18 reps18_82 :=
    close reps18_82 [x33,x34,x2,x39,x45,x5,x13,x14,x16,x17,x0,x38,x41,x3,x46] [946109873916709978115255728078855, 946133302615752120805431280140293, 946093698489243534512705025343492, 946093697887141807946823121502208, 946092465367198653148244197244931, 946109873916709978115255728078854] sub18_82 (by decide +kernel)
  private theorem end18_82_0x0x1x0x2 : Remainder graph18_82.1 u18_82_0x0x1x0x2 18 reps18_82 :=
    close reps18_82 [x33,x34,x2,x39,x45,x5,x22,x23,x25,x26,x1,x38,x41,x3,x46] [946109873916709978115255728078856, 946113427574226793006231898554370, 946112194770941649235472311123972, 946113427574226793006231898554371, 946112194735523900613948902473728, 946109873899001103804494495612929] sub18_82 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_82_0x0x1x0 : Remainder graph18_82.1 u18_82_0x0x1x0 18 reps18_82 := by
    apply split_at [x32]
    have h : ends graph18_82.1 u18_82_0x0x1x0 [x32] = [u18_82_0x0x1x0x0,u18_82_0x0x1x0x1,u18_82_0x0x1x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x0x1x0x0,List.forall_mem_cons.mpr ⟨end18_82_0x0x1x0x1,List.forall_mem_cons.mpr ⟨end18_82_0x0x1x0x2,(by simp)⟩⟩⟩
  private theorem end18_82_0x0x1 : Remainder graph18_82.1 u18_82_0x0x1 18 reps18_82 := by
    apply split_at [x42]
    have h : ends graph18_82.1 u18_82_0x0x1 [x42] = [u18_82_0x0x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x0x1x0,(by simp)⟩
  private theorem end18_82_0x0 : Remainder graph18_82.1 u18_82_0x0 18 reps18_82 := by
    apply split_at [x53]
    have h : ends graph18_82.1 u18_82_0x0 [x53] = [u18_82_0x0x0,u18_82_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x0x0,List.forall_mem_cons.mpr ⟨end18_82_0x0x1,(by simp)⟩⟩
  private theorem end18_82_0x1x0x0x0 : Remainder graph18_82.1 u18_82_0x1x0x0x0 18 reps18_82 :=
    close reps18_82 [x31,x33,x12,x41,x52,x17,x3,x4,x5,x6,x0,x39,x40,x13,x45] [946112194770941649235472311123975, 946112194770941649235472311123974, 946112194770941649235472311123976, 946112194469890785952532302921729, 946109946434550280748215675650050, 946130981761520449619501697466373] sub18_82 (by decide +kernel)
  private theorem end18_82_0x1x0x0x1 : Remainder graph18_82.1 u18_82_0x1x0x0x1 18 reps18_82 :=
    close reps18_82 [x31,x33,x2,x41,x52,x7,x13,x14,x15,x16,x0,x39,x40,x3,x45] [946130981761520449619501697466375, 946112194770941649235472311123973, 946109873916709978115255728078852, 946109873314608251549373824237568, 946109946434550280748215675650051, 946130981761520449619501697466374] sub18_82 (by decide +kernel)
  private theorem end18_82_0x1x0x0x2 : Remainder graph18_82.1 u18_82_0x1x0x0x2 18 reps18_82 :=
    close reps18_82 [x31,x33,x2,x41,x52,x7,x22,x23,x24,x25,x1,x39,x40,x3,x45] [946130981761520449619501697466376, 946091304231727845155754815520770, 946091377068327885382416003760132, 946091304231727845155754815520771, 946091377032910136760892595109888, 946130981743811575308740465000449] sub18_82 (by decide +kernel)
  private theorem end18_82_0x1x0x0 : Remainder graph18_82.1 u18_82_0x1x0x0 18 reps18_82 := by
    apply split_at [x34]
    have h : ends graph18_82.1 u18_82_0x1x0x0 [x34] = [u18_82_0x1x0x0x0,u18_82_0x1x0x0x1,u18_82_0x1x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x1x0x0x0,List.forall_mem_cons.mpr ⟨end18_82_0x1x0x0x1,List.forall_mem_cons.mpr ⟨end18_82_0x1x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_82_0x1x0 : Remainder graph18_82.1 u18_82_0x1x0 18 reps18_82 := by
    apply split_at [x57]
    have h : ends graph18_82.1 u18_82_0x1x0 [x57] = [u18_82_0x1x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x1x0x0,(by simp)⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_82_0x1x1x0x0 : Remainder graph18_82.1 u18_82_0x1x1x0x0 18 reps18_82 :=
    close reps18_82 [x33,x34,x12,x38,x45,x14,x3,x5,x6,x7,x0,x39,x40,x13,x52] [946151799180792224697517284261896, 946151798879741361414577276059649, 946151799180792224697517284261895, 946151799180792224697517284261894, 946129748639475568386466868625410, 946091377351669874354595723214853] sub18_82 (by decide +kernel)
  private theorem end18_82_0x1x1x0x1 : Remainder graph18_82.1 u18_82_0x1x1x0x1 18 reps18_82 :=
    close reps18_82 [x33,x34,x2,x38,x45,x4,x13,x15,x16,x17,x0,x39,x40,x3,x52] [946149478326560553577300701216772, 946149477724458827011418797375488, 946091377351669874354595723214855, 946151799180792224697517284261893, 946129748639475568386466868625411, 946091377351669874354595723214854] sub18_82 (by decide +kernel)
  private theorem end18_82_0x1x1x0x2 : Remainder graph18_82.1 u18_82_0x1x1x0x2 18 reps18_82 :=
    close reps18_82 [x33,x34,x2,x38,x45,x4,x22,x24,x25,x26,x1,x39,x40,x3,x52] [946130981478178460647321978011652, 946150710846503708244454569934851, 946091377351669874354595723214856, 946150710846503708244454569934850, 946130981442760712025798569361408, 946091377333961000043834490748929] sub18_82 (by decide +kernel)
  private theorem end18_82_0x1x1x0 : Remainder graph18_82.1 u18_82_0x1x1x0 18 reps18_82 := by
    apply split_at [x31]
    have h : ends graph18_82.1 u18_82_0x1x1x0 [x31] = [u18_82_0x1x1x0x0,u18_82_0x1x1x0x1,u18_82_0x1x1x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x1x1x0x0,List.forall_mem_cons.mpr ⟨end18_82_0x1x1x0x1,List.forall_mem_cons.mpr ⟨end18_82_0x1x1x0x2,(by simp)⟩⟩⟩
  private theorem end18_82_0x1x1 : Remainder graph18_82.1 u18_82_0x1x1 18 reps18_82 := by
    apply split_at [x42]
    have h : ends graph18_82.1 u18_82_0x1x1 [x42] = [u18_82_0x1x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x1x1x0,(by simp)⟩
  private theorem end18_82_0x1 : Remainder graph18_82.1 u18_82_0x1 18 reps18_82 := by
    apply split_at [x48]
    have h : ends graph18_82.1 u18_82_0x1 [x48] = [u18_82_0x1x0,u18_82_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x1x0,List.forall_mem_cons.mpr ⟨end18_82_0x1x1,(by simp)⟩⟩
  private theorem end18_82_0x2x0x0x0 : Remainder graph18_82.1 u18_82_0x2x0x0x0 18 reps18_82 :=
    close reps18_82 [x31,x32,x12,x41,x56,x17,x3,x4,x5,x6,x0,x39,x40,x13,x46] [946109873633367989143076008624135, 946109873633367989143076008624134, 946109873633367989143076008624136, 946109873332317125860136000421889, 946113428140910770950590393745410, 946133302899094109777610999595013] sub18_82 (by decide +kernel)
  private theorem end18_82_0x2x0x0x1 : Remainder graph18_82.1 u18_82_0x2x0x0x1 18 reps18_82 :=
    close reps18_82 [x31,x32,x2,x41,x56,x7,x13,x14,x15,x16,x0,x39,x40,x3,x46] [946133302899094109777610999595015, 946109873633367989143076008624133, 946112195054283638207652030578692, 946112194452181911641770126737408, 946113428140910770950590393745411, 946133302899094109777610999595014] sub18_82 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_82_0x2x0x0x2 : Remainder graph18_82.1 u18_82_0x2x0x0x2 18 reps18_82 :=
    close reps18_82 [x31,x32,x2,x41,x56,x7,x22,x23,x24,x25,x1,x39,x40,x3,x46] [946133302899094109777610999595016, 946092464800514675203885702053890, 946093698205901545540525305888772, 946092464800514675203885702053891, 946093698170483796919001897238528, 946133302881385235466849767129089] sub18_82 (by decide +kernel)
  private theorem end18_82_0x2x0x0 : Remainder graph18_82.1 u18_82_0x2x0x0 18 reps18_82 := by
    apply split_at [x34]
    have h : ends graph18_82.1 u18_82_0x2x0x0 [x34] = [u18_82_0x2x0x0x0,u18_82_0x2x0x0x1,u18_82_0x2x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x2x0x0x0,List.forall_mem_cons.mpr ⟨end18_82_0x2x0x0x1,List.forall_mem_cons.mpr ⟨end18_82_0x2x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_82_0x2x0 : Remainder graph18_82.1 u18_82_0x2x0 18 reps18_82 := by
    apply split_at [x53]
    have h : ends graph18_82.1 u18_82_0x2x0 [x53] = [u18_82_0x2x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x2x0x0,(by simp)⟩
  private theorem end18_82_0x2x1x0x0 : Remainder graph18_82.1 u18_82_0x2x1x0x0 18 reps18_82 :=
    close reps18_82 [x32,x34,x12,x38,x46,x14,x3,x5,x6,x7,x0,x39,x40,x13,x56] [946149478043218564605120981762056, 946149477742167701322180973559809, 946149478043218564605120981762055, 946149478043218564605120981762054, 946133230345836058588841586720770, 946093698489243534512705025343493] sub18_82 (by decide +kernel)
  private theorem end18_82_0x2x1x0x1 : Remainder graph18_82.1 u18_82_0x2x1x0x1 18 reps18_82 :=
    close reps18_82 [x32,x34,x2,x38,x46,x4,x13,x15,x16,x17,x0,x39,x40,x3,x56] [946151799464134213669697003716612, 946151798862032487103815099875328, 946093698489243534512705025343495, 946149478043218564605120981762053, 946133230345836058588841586720771, 946093698489243534512705025343494] sub18_82 (by decide +kernel)
  private theorem end18_82_0x2x1x0x2 : Remainder graph18_82.1 u18_82_0x2x1x0x2 18 reps18_82 :=
    close reps18_82 [x32,x34,x2,x38,x46,x4,x22,x24,x25,x26,x1,x39,x40,x3,x56] [946133302615752120805431280140292, 946151871415290538292585456467971, 946093698489243534512705025343496, 946151871415290538292585456467970, 946133302580334372183907871490048, 946093698471534660201943792877569] sub18_82 (by decide +kernel)
  private theorem end18_82_0x2x1x0 : Remainder graph18_82.1 u18_82_0x2x1x0 18 reps18_82 := by
    apply split_at [x31]
    have h : ends graph18_82.1 u18_82_0x2x1x0 [x31] = [u18_82_0x2x1x0x0,u18_82_0x2x1x0x1,u18_82_0x2x1x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x2x1x0x0,List.forall_mem_cons.mpr ⟨end18_82_0x2x1x0x1,List.forall_mem_cons.mpr ⟨end18_82_0x2x1x0x2,(by simp)⟩⟩⟩
  private theorem end18_82_0x2x1 : Remainder graph18_82.1 u18_82_0x2x1 18 reps18_82 := by
    apply split_at [x42]
    have h : ends graph18_82.1 u18_82_0x2x1 [x42] = [u18_82_0x2x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x2x1x0,(by simp)⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_82_0x2 : Remainder graph18_82.1 u18_82_0x2 18 reps18_82 := by
    apply split_at [x48]
    have h : ends graph18_82.1 u18_82_0x2 [x48] = [u18_82_0x2x0,u18_82_0x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x2x0,List.forall_mem_cons.mpr ⟨end18_82_0x2x1,(by simp)⟩⟩
  private theorem end18_82_0x3x0x0x0 : Remainder graph18_82.1 u18_82_0x3x0x0x0 18 reps18_82 :=
    close reps18_82 [x31,x32,x12,x40,x56,x16,x3,x4,x5,x7,x0,x38,x41,x13,x52] [946091377068327885382416003760136, 946091376767277022099475995557889, 946091377068327885382416003760135, 946091377068327885382416003760134, 946150711413187686188813065125890, 946151799464134213669697003716613] sub18_82 (by decide +kernel)
  private theorem end18_82_0x3x0x0x1 : Remainder graph18_82.1 u18_82_0x3x0x0x1 18 reps18_82 :=
    close reps18_82 [x31,x32,x2,x40,x56,x6,x13,x14,x15,x17,x0,x38,x41,x3,x52] [946130981761520449619501697466372, 946130981159418723053619793625088, 946151799464134213669697003716615, 946091377068327885382416003760133, 946150711413187686188813065125891, 946151799464134213669697003716614] sub18_82 (by decide +kernel)
  private theorem end18_82_0x3x0x0x2 : Remainder graph18_82.1 u18_82_0x3x0x0x2 18 reps18_82 :=
    close reps18_82 [x31,x32,x2,x40,x56,x6,x22,x23,x24,x26,x1,x38,x41,x3,x52] [946149478043218564605120981762052, 946129748072791590442108373434371, 946151799464134213669697003716616, 946129748072791590442108373434370, 946149478007800815983597573111808, 946151799446425339358935771250689] sub18_82 (by decide +kernel)
  private theorem end18_82_0x3x0x0 : Remainder graph18_82.1 u18_82_0x3x0x0 18 reps18_82 := by
    apply split_at [x33]
    have h : ends graph18_82.1 u18_82_0x3x0x0 [x33] = [u18_82_0x3x0x0x0,u18_82_0x3x0x0x1,u18_82_0x3x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x3x0x0x0,List.forall_mem_cons.mpr ⟨end18_82_0x3x0x0x1,List.forall_mem_cons.mpr ⟨end18_82_0x3x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_82_0x3x0 : Remainder graph18_82.1 u18_82_0x3x0 18 reps18_82 := by
    apply split_at [x48]
    have h : ends graph18_82.1 u18_82_0x3x0 [x48] = [u18_82_0x3x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x3x0x0,(by simp)⟩
  private theorem end18_82_0x3x1 : Remainder graph18_82.1 u18_82_0x3x1 18 reps18_82 :=
    close reps18_82 [x42,x31,x32,x2,x12,x21,x4,x14,x23,x38,x52,x5,x15,x24,x7,x17,x26,x41,x0,x1,x11] [946133302899094109777610999595012, 946133302296992383211729095753728, 946151799180792224697517284261892, 946133229779152080644483091529731, 946093698205901545540525305888776, 946093697904850682257585297686529, 946149478326560553577300701216776, 946133229779152080644483091529730, 946093698205901545540525305888775, 946093698205901545540525305888774, 946149478326560553577300701216775, 946093698205901545540525305888773, 946151871981974516236943951659010, 946149478326560553577300701216773, 946151871981974516236943951659011, 946149478326560553577300701216774, 946151799145374476075993875611648, 946149478308851679266539468750849] sub18_82 (by decide +kernel)
  private theorem end18_82_0x3 : Remainder graph18_82.1 u18_82_0x3 18 reps18_82 := by
    apply split_at [x53]
    have h : ends graph18_82.1 u18_82_0x3 [x53] = [u18_82_0x3x0,u18_82_0x3x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x3x0,List.forall_mem_cons.mpr ⟨end18_82_0x3x1,(by simp)⟩⟩
  theorem end18_82_0 : Remainder graph18_82.1 s18_82_0 18 reps18_82 := by
    apply split_at [x35]
    have h : ends graph18_82.1 s18_82_0 [x35] = [u18_82_0x0,u18_82_0x1,u18_82_0x2,u18_82_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_82_0x0,List.forall_mem_cons.mpr ⟨end18_82_0x1,List.forall_mem_cons.mpr ⟨end18_82_0x2,List.forall_mem_cons.mpr ⟨end18_82_0x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_82_0 : Remainder graph18_82.1 s18_82_1 18 reps18_82 := by
    apply branch18_82_0
    unfold kids18_82_0
    exact List.forall_mem_cons.mpr ⟨end18_82_0,(by simp)⟩
  private theorem joined18_82_1 : Remainder graph18_82.1 s18_82_2 18 reps18_82 := by
    apply branch18_82_1
    unfold kids18_82_1
    exact List.forall_mem_cons.mpr ⟨joined18_82_0,(by simp)⟩
end
theorem checked18_82 : Pack.Checked graph18_82.1 18 reps18_82 :=
  Orchard.Stage.finish joined18_82_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_82 : passes 18 reps18_82 = true := by decide +kernel
theorem valid18_82 : ∀ k ∈ reps18_82, Packing (Keys.row 18 k) := sound good18_82
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_82 : List Nat := []
def set18_82_0 : List Pair := (Classify.Pack.Term.reps18_82.drop 0).zip [.s 0x1000000004010000000000000403100002020201000002000c,.s 0x1000000020000010000000002000201000002000201000006,.s 0x1000100000001000000000001000100150002000100010101,.s 0x1000100000001000000000002000100010001000100150101,.s 0x20100001000000004001001000100000200020115,.s 0x1000000000001000100000001000100040001000100010101,.s 0x1000000000001000100000001000100010001000100040101,.s 0x100000200020000000400040100000201000010020e]
def set18_82_8 : List Pair := (Classify.Pack.Term.reps18_82.drop 8).zip [.s 0x40004010000000100000200020002010000100216]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_82_0 : good 18 openCases18_82 set18_82_0 = true := by decide +kernel
  private theorem pass18_82_8 : good 18 openCases18_82 set18_82_8 = true := by decide +kernel
end
def table18_82 := set18_82_0 ++ set18_82_8
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_82 : Eliminate 18 Classify.Pack.Term.reps18_82 openCases18_82 := by
  exact Audit.Short.finish table18_82 (Audit.Short.merge pass18_82_0 pass18_82_8) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_82 : List Nat := []
theorem final18_82 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_82 retained18_82 :=
  finish18 _ _ _ screened18_82 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_83 : Certificate := ([(0,9),(0,10),(0,11),(1,9),(2,10),(3,10),(4,11),(5,11),(6,11),(7,11),(8,11),(9,11)],[0,1,9,10,11,2,3,4,5,6,7,8],3026228,240)
end Orchard.Orbit
namespace Orchard.Stage
def s18_83_0 : List Triple := Classify.Keys.row 5 0x1ab23b49a58a67a
def s18_83_1 : List Triple := Classify.Keys.row 2 0x1ab23b
def s18_83_2 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_83_0 : List (List Triple) := [s18_83_0]
private def maps18_83_0 : List Nat := [946072658646510416278199912890368,946128365948278258394967346249728,946130687085851918483256586272768,946072803717608770103794743902208,946128511019376612220562177261568,946130977228048626064626186190848,946073964286395600213773159497728,946133153294523932466960719413248,946133298365622286222735488319488,946148240688752723100634777387008,946151722395113213237054903943168,946151867466211566992829672849408,946130981761520449619501697466368,946133302899094109777610999595008,946091304798411823100113310711808]
def kids18_83_1 : List (List Triple) := [s18_83_1]
private def maps18_83_1 : List Nat := [946070178819714057380230766788608]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_83_0 : allSteps graph18_83.1 kids18_83_0 (starPaths graph18_83.1 s18_83_1 0xb9876543210a 8) maps18_83_0 = true := by decide +kernel
  theorem branch18_83_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_83_0, Remainder graph18_83.1 B m keys) :
      Remainder graph18_83.1 s18_83_1 m keys :=
    reduce 0xb9876543210a 8 maps18_83_0 pass18_83_0 h
  private theorem pass18_83_1 : allSteps graph18_83.1 kids18_83_1 (starPaths graph18_83.1 s18_83_2 0xa9876543210b 4) maps18_83_1 = true := by decide +kernel
  theorem branch18_83_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_83_1, Remainder graph18_83.1 B m keys) :
      Remainder graph18_83.1 s18_83_2 m keys :=
    reduce 0xa9876543210b 4 maps18_83_1 pass18_83_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_83 : List Nat := [0x79a68a58946745a35734926924823b1ab156138127078036025014,0x79a58a46a45938936726925724823b1ab168147135078056034012,0x69a57a48a45938936727925824623b1ab168147135078056034012,0x68a59a56747a46938934527924823b1ab158137126078036025014,0x68a57a56949a46738934527924823b1ab158137126078036025014,0x68a67959a47a45835734928924623b1ab156138127078036025014,0x79a68a56746945a35934828924723b1ab158137126078036025014,0x68a67957a49a45835934728924623b1ab156138127078036025014,0x68a67957a49a45635934828924723b1ab158137126078036025014]
theorem sub18_83 : reps18_83 ⊆ reps18_83 := fun _ h => h
private def u18_83_0x0 := Classify.Keys.row 6 0x1ab23b49a58a67a259
private def u18_83_0x0x0 := Classify.Keys.row 7 0x1ab23b49a58a67a259369
private def u18_83_0x0x0x0 := Classify.Keys.row 8 0x1ab23b49a58a67a259369789
private def u18_83_0x0x0x0x0 := Classify.Keys.row 9 0x1ab23b49a58a67a259369789027
private def u18_83_0x0x0x0x1 := Classify.Keys.row 9 0x1ab23b49a58a67a259369789127
private def u18_83_0x0x0x0x2 := Classify.Keys.row 9 0x1ab23b49a58a67a259369789247
private def u18_83_0x0x1 := Classify.Keys.row 7 0x1ab23b49a58a67a259689
private def u18_83_0x0x1x0 := Classify.Keys.row 8 0x1ab23b49a58a67a259689379
private def u18_83_0x0x1x0x0 := Classify.Keys.row 9 0x1ab23b49a58a67a259689379026
private def u18_83_0x0x1x0x1 := Classify.Keys.row 9 0x1ab23b49a58a67a259689379126
private def u18_83_0x0x1x0x2 := Classify.Keys.row 9 0x1ab23b49a58a67a259689379246
private def u18_83_0x1 := Classify.Keys.row 6 0x1ab23b49a58a67a269
private def u18_83_0x1x0 := Classify.Keys.row 7 0x1ab23b49a58a67a269359
private def u18_83_0x1x0x0 := Classify.Keys.row 8 0x1ab23b49a58a67a269359789
private def u18_83_0x1x0x0x0 := Classify.Keys.row 9 0x1ab23b49a58a67a269359789028
private def u18_83_0x1x0x0x1 := Classify.Keys.row 9 0x1ab23b49a58a67a269359789128
private def u18_83_0x1x0x0x2 := Classify.Keys.row 9 0x1ab23b49a58a67a269359789248
private def u18_83_0x1x1 := Classify.Keys.row 7 0x1ab23b49a58a67a269579
private def u18_83_0x1x1x0 := Classify.Keys.row 8 0x1ab23b49a58a67a269579389
private def u18_83_0x1x1x0x0 := Classify.Keys.row 9 0x1ab23b49a58a67a269579389025
private def u18_83_0x1x1x0x1 := Classify.Keys.row 9 0x1ab23b49a58a67a269579389125
private def u18_83_0x1x1x0x2 := Classify.Keys.row 9 0x1ab23b49a58a67a269579389245
private def u18_83_0x2 := Classify.Keys.row 6 0x1ab23b49a58a67a279
private def u18_83_0x2x0 := Classify.Keys.row 7 0x1ab23b49a58a67a279359
private def u18_83_0x2x0x0 := Classify.Keys.row 8 0x1ab23b49a58a67a279359689
private def u18_83_0x2x0x0x0 := Classify.Keys.row 9 0x1ab23b49a58a67a279359689028
private def u18_83_0x2x0x0x1 := Classify.Keys.row 9 0x1ab23b49a58a67a279359689128
private def u18_83_0x2x0x0x2 := Classify.Keys.row 9 0x1ab23b49a58a67a279359689248
private def u18_83_0x2x1 := Classify.Keys.row 7 0x1ab23b49a58a67a279569
private def u18_83_0x2x1x0 := Classify.Keys.row 8 0x1ab23b49a58a67a279569389
private def u18_83_0x2x1x0x0 := Classify.Keys.row 9 0x1ab23b49a58a67a279569389025
private def u18_83_0x2x1x0x1 := Classify.Keys.row 9 0x1ab23b49a58a67a279569389125
private def u18_83_0x2x1x0x2 := Classify.Keys.row 9 0x1ab23b49a58a67a279569389245
private def u18_83_0x3 := Classify.Keys.row 6 0x1ab23b49a58a67a289
private def u18_83_0x3x0 := Classify.Keys.row 7 0x1ab23b49a58a67a289369
private def u18_83_0x3x0x0 := Classify.Keys.row 8 0x1ab23b49a58a67a289369579
private def u18_83_0x3x0x0x0 := Classify.Keys.row 9 0x1ab23b49a58a67a289369579027
private def u18_83_0x3x0x0x1 := Classify.Keys.row 9 0x1ab23b49a58a67a289369579127
private def u18_83_0x3x0x0x2 := Classify.Keys.row 9 0x1ab23b49a58a67a289369579247
private def u18_83_0x3x1 := Classify.Keys.row 7 0x1ab23b49a58a67a289569
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_83_0x0x0x0x0 : Remainder graph18_83.1 u18_83_0x0x0x0x0 18 reps18_83 :=
    close reps18_83 [x24,x26,x11,x33,x46,x16,x2,x4,x5,x7,x0,x31,x34,x12,x45] [946130981743811575308740465000455, 946130977210339751753864953724933, 946130981743811575308740465000456, 946088752453775161705200462594049, 946071561528620241748929296990214, 946149247119497552270677093122048] sub18_83 (by decide +kernel)
  private theorem end18_83_0x0x0x0x1 : Remainder graph18_83.1 u18_83_0x0x0x0x1 18 reps18_83 :=
    close reps18_83 [x24,x26,x1,x33,x46,x6,x12,x14,x15,x17,x0,x31,x34,x2,x45] [946112195054283638207652030578695, 946093684871119189532968604663808, 946091377351669874354595723214852, 946070260422206881441917094330370, 946071570613272763173790206394371, 946112117985262637775009930805253] sub18_83 (by decide +kernel)
  private theorem end18_83_0x0x0x0x2 : Remainder graph18_83.1 u18_83_0x0x0x0x2 18 reps18_83 :=
    close reps18_83 [x24,x26,x1,x33,x46,x6,x30,x31,x34,x2,x38,x39,x41,x3,x45] [946112195054283638207652030578696, 946108482140860146764608295927814, 946109873899001103804494495612932, 946108636261193273327828571783171, 946088902076054213400539099824130, 946070328441993109137416933081089] sub18_83 (by decide +kernel)
  private theorem end18_83_0x0x0x0 : Remainder graph18_83.1 u18_83_0x0x0x0 18 reps18_83 := by
    apply split_at [x25]
    have h : ends graph18_83.1 u18_83_0x0x0x0 [x25] = [u18_83_0x0x0x0x0,u18_83_0x0x0x0x1,u18_83_0x0x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x0x0x0x0,List.forall_mem_cons.mpr ⟨end18_83_0x0x0x0x1,List.forall_mem_cons.mpr ⟨end18_83_0x0x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_83_0x0x0 : Remainder graph18_83.1 u18_83_0x0x0 18 reps18_83 := by
    apply split_at [x57]
    have h : ends graph18_83.1 u18_83_0x0x0 [x57] = [u18_83_0x0x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x0x0x0,(by simp)⟩
  private theorem end18_83_0x0x1x0x0 : Remainder graph18_83.1 u18_83_0x0x1x0x0 18 reps18_83 :=
    close reps18_83 [x25,x26,x11,x32,x45,x15,x2,x4,x6,x7,x0,x31,x34,x12,x46] [946133302881385235466849767129095, 946133298347913411911974255853573, 946133302881385235466849767129096, 946091073591348821793489702617089, 946073882666193901907038599118854, 946148086550710722226653269065728] sub18_83 (by decide +kernel)
  private theorem end18_83_0x0x1x0x1 : Remainder graph18_83.1 u18_83_0x0x1x0x1 18 reps18_83 :=
    close reps18_83 [x25,x26,x1,x32,x45,x5,x12,x14,x16,x17,x0,x31,x34,x2,x46] [946109873916709978115255728078855, 946091363733545529374859302535168, 946093698489243534512705025343492, 946072581559780541534313396830210, 946073891750846423331899508523011, 946108636278902147638589804249093] sub18_83 (by decide +kernel)
  private theorem end18_83_0x0x1x0x2 : Remainder graph18_83.1 u18_83_0x0x1x0x2 18 reps18_83 :=
    close reps18_83 [x25,x26,x1,x32,x45,x5,x30,x31,x34,x2,x38,x40,x41,x3,x46] [946109873916709978115255728078856, 946109642709646976808632119984134, 946112195036574763896890798112772, 946112117967553763464248698339331, 946093544351201533646937641975810, 946073810148353599339791651176449] sub18_83 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_83_0x0x1x0 : Remainder graph18_83.1 u18_83_0x0x1x0 18 reps18_83 := by
    apply split_at [x24]
    have h : ends graph18_83.1 u18_83_0x0x1x0 [x24] = [u18_83_0x0x1x0x0,u18_83_0x0x1x0x1,u18_83_0x0x1x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x0x1x0x0,List.forall_mem_cons.mpr ⟨end18_83_0x0x1x0x1,List.forall_mem_cons.mpr ⟨end18_83_0x0x1x0x2,(by simp)⟩⟩⟩
  private theorem end18_83_0x0x1 : Remainder graph18_83.1 u18_83_0x0x1 18 reps18_83 := by
    apply split_at [x35]
    have h : ends graph18_83.1 u18_83_0x0x1 [x35] = [u18_83_0x0x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x0x1x0,(by simp)⟩
  private theorem end18_83_0x0 : Remainder graph18_83.1 u18_83_0x0 18 reps18_83 := by
    apply split_at [x53]
    have h : ends graph18_83.1 u18_83_0x0 [x53] = [u18_83_0x0x0,u18_83_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x0x0,List.forall_mem_cons.mpr ⟨end18_83_0x0x1,(by simp)⟩⟩
  private theorem end18_83_0x1x0x0x0 : Remainder graph18_83.1 u18_83_0x1x0x0x0 18 reps18_83 :=
    close reps18_83 [x23,x25,x11,x34,x52,x17,x2,x4,x5,x6,x0,x32,x33,x12,x45] [946112195036574763896890798112775, 946112117967553763464248698339333, 946112195036574763896890798112776, 946070328424284234826655700615169, 946108482123151272453847063461894, 946093684888828063843729837129728] sub18_83 (by decide +kernel)
  private theorem end18_83_0x1x0x0x1 : Remainder graph18_83.1 u18_83_0x1x0x0x1 18 reps18_83 :=
    close reps18_83 [x23,x25,x1,x34,x52,x7,x12,x14,x15,x16,x0,x32,x33,x2,x45] [946130981761520449619501697466375, 946149247101788677959915860656128, 946109873916709978115255728078852, 946088902058345339089777867358210, 946108636278902147638589804249091, 946130977228048626064626186190853] sub18_83 (by decide +kernel)
  private theorem end18_83_0x1x0x0x2 : Remainder graph18_83.1 u18_83_0x1x0x0x2 18 reps18_83 :=
    close reps18_83 [x23,x25,x1,x34,x52,x7,x30,x32,x33,x2,x38,x39,x40,x3,x45] [946130981761520449619501697466376, 946071561546329116059690529456134, 946091377333961000043834490748932, 946071570595563888863028973928451, 946070260439915755752678326796290, 946088752471484036015961695059969] sub18_83 (by decide +kernel)
  private theorem end18_83_0x1x0x0 : Remainder graph18_83.1 u18_83_0x1x0x0 18 reps18_83 := by
    apply split_at [x26]
    have h : ends graph18_83.1 u18_83_0x1x0x0 [x26] = [u18_83_0x1x0x0x0,u18_83_0x1x0x0x1,u18_83_0x1x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x1x0x0x0,List.forall_mem_cons.mpr ⟨end18_83_0x1x0x0x1,List.forall_mem_cons.mpr ⟨end18_83_0x1x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_83_0x1x0 : Remainder graph18_83.1 u18_83_0x1x0 18 reps18_83 := by
    apply split_at [x57]
    have h : ends graph18_83.1 u18_83_0x1x0 [x57] = [u18_83_0x1x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x1x0x0,(by simp)⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_83_0x1x1x0x0 : Remainder graph18_83.1 u18_83_0x1x1x0x0 18 reps18_83 :=
    close reps18_83 [x25,x26,x11,x31,x45,x14,x2,x5,x6,x7,x0,x32,x33,x12,x52] [946151799446425339358935771250696, 946109932834134810079240487436289, 946151799446425339358935771250695, 946151722377404338926293671477253, 946148086533001847915892036599814, 946073882683902776217799831584768] sub18_83 (by decide +kernel)
  private theorem end18_83_0x1x1x0x1 : Remainder graph18_83.1 u18_83_0x1x1x0x1 18 reps18_83 :=
    close reps18_83 [x25,x26,x1,x31,x45,x4,x12,x15,x16,x17,x0,x32,x33,x2,x52] [946149478326560553577300701216772, 946128506468195914354683841609730, 946091377351669874354595723214855, 946109642691938102497870887518208, 946148240688752723100634777387011, 946071570613272763173790206394373] sub18_83 (by decide +kernel)
  private theorem end18_83_0x1x1x0x2 : Remainder graph18_83.1 u18_83_0x1x1x0x2 18 reps18_83 :=
    close reps18_83 [x25,x26,x1,x31,x45,x4,x30,x32,x33,x2,x39,x40,x41,x3,x52] [946130981743811575308740465000452, 946130977210339751753864953724931, 946091377351669874354595723214856, 946091363751254403685620535001094, 946149469259616906467308086755330, 946148159086259899104661449474049] sub18_83 (by decide +kernel)
  private theorem end18_83_0x1x1x0 : Remainder graph18_83.1 u18_83_0x1x1x0 18 reps18_83 := by
    apply split_at [x23]
    have h : ends graph18_83.1 u18_83_0x1x1x0 [x23] = [u18_83_0x1x1x0x0,u18_83_0x1x1x0x1,u18_83_0x1x1x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x1x1x0x0,List.forall_mem_cons.mpr ⟨end18_83_0x1x1x0x1,List.forall_mem_cons.mpr ⟨end18_83_0x1x1x0x2,(by simp)⟩⟩⟩
  private theorem end18_83_0x1x1 : Remainder graph18_83.1 u18_83_0x1x1 18 reps18_83 := by
    apply split_at [x35]
    have h : ends graph18_83.1 u18_83_0x1x1 [x35] = [u18_83_0x1x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x1x1x0,(by simp)⟩
  private theorem end18_83_0x1 : Remainder graph18_83.1 u18_83_0x1 18 reps18_83 := by
    apply split_at [x48]
    have h : ends graph18_83.1 u18_83_0x1 [x48] = [u18_83_0x1x0,u18_83_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x1x0,List.forall_mem_cons.mpr ⟨end18_83_0x1x1,(by simp)⟩⟩
  private theorem end18_83_0x2x0x0x0 : Remainder graph18_83.1 u18_83_0x2x0x0x0 18 reps18_83 :=
    close reps18_83 [x23,x24,x11,x34,x56,x17,x2,x4,x5,x6,x0,x32,x33,x12,x46] [946109873899001103804494495612935, 946108636261193273327828571783173, 946109873899001103804494495612936, 946073810130644725029030418710529, 946109642691938102497870887518214, 946091363751254403685620535001088] sub18_83 (by decide +kernel)
  private theorem end18_83_0x2x0x0x1 : Remainder graph18_83.1 u18_83_0x2x0x0x1 18 reps18_83 :=
    close reps18_83 [x23,x24,x1,x34,x56,x7,x12,x14,x15,x16,x0,x32,x33,x2,x46] [946133302899094109777610999595015, 946148086533001847915892036599808, 946112195054283638207652030578692, 946093544333492659336176409509890, 946112117985262637775009930805251, 946133298365622286222735488319493] sub18_83 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_83_0x2x0x0x2 : Remainder graph18_83.1 u18_83_0x2x0x0x2 18 reps18_83 :=
    close reps18_83 [x23,x24,x1,x34,x56,x7,x30,x32,x33,x2,x38,x39,x40,x3,x46] [946133302899094109777610999595016, 946073882683902776217799831584774, 946093698471534660201943792877572, 946073891733137549021138276057091, 946072581577489415845074629296130, 946091073609057696104250935083009] sub18_83 (by decide +kernel)
  private theorem end18_83_0x2x0x0 : Remainder graph18_83.1 u18_83_0x2x0x0 18 reps18_83 := by
    apply split_at [x26]
    have h : ends graph18_83.1 u18_83_0x2x0x0 [x26] = [u18_83_0x2x0x0x0,u18_83_0x2x0x0x1,u18_83_0x2x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x2x0x0x0,List.forall_mem_cons.mpr ⟨end18_83_0x2x0x0x1,List.forall_mem_cons.mpr ⟨end18_83_0x2x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_83_0x2x0 : Remainder graph18_83.1 u18_83_0x2x0 18 reps18_83 := by
    apply split_at [x53]
    have h : ends graph18_83.1 u18_83_0x2x0 [x53] = [u18_83_0x2x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x2x0x0,(by simp)⟩
  private theorem end18_83_0x2x1x0x0 : Remainder graph18_83.1 u18_83_0x2x1x0x0 18 reps18_83 :=
    close reps18_83 [x24,x26,x11,x31,x46,x14,x2,x5,x6,x7,x0,x32,x33,x12,x56] [946149478308851679266539468750856, 946113414540495300281615205531649, 946149478308851679266539468750855, 946148240671043848789873544921093, 946149247101788677959915860656134, 946071561546329116059690529456128] sub18_83 (by decide +kernel)
  private theorem end18_83_0x2x1x0x1 : Remainder graph18_83.1 u18_83_0x2x1x0x1 18 reps18_83 :=
    close reps18_83 [x24,x26,x1,x31,x46,x4,x12,x15,x16,x17,x0,x32,x33,x2,x56] [946151799464134213669697003716612, 946133148743343234601082383761410, 946093698489243534512705025343495, 946108482123151272453847063461888, 946151722395113213237054903943171, 946073891750846423331899508523013] sub18_83 (by decide +kernel)
  private theorem end18_83_0x2x1x0x2 : Remainder graph18_83.1 u18_83_0x2x1x0x2 18 reps18_83 :=
    close reps18_83 [x24,x26,x1,x31,x46,x4,x30,x32,x33,x2,x39,x40,x41,x3,x56] [946133302881385235466849767129092, 946133298347913411911974255853571, 946093698489243534512705025343496, 946093684888828063843729837129734, 946151790397190566559704389255170, 946150480223833559192950689497089] sub18_83 (by decide +kernel)
  private theorem end18_83_0x2x1x0 : Remainder graph18_83.1 u18_83_0x2x1x0 18 reps18_83 := by
    apply split_at [x23]
    have h : ends graph18_83.1 u18_83_0x2x1x0 [x23] = [u18_83_0x2x1x0x0,u18_83_0x2x1x0x1,u18_83_0x2x1x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x2x1x0x0,List.forall_mem_cons.mpr ⟨end18_83_0x2x1x0x1,List.forall_mem_cons.mpr ⟨end18_83_0x2x1x0x2,(by simp)⟩⟩⟩
  private theorem end18_83_0x2x1 : Remainder graph18_83.1 u18_83_0x2x1 18 reps18_83 := by
    apply split_at [x35]
    have h : ends graph18_83.1 u18_83_0x2x1 [x35] = [u18_83_0x2x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x2x1x0,(by simp)⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_83_0x2 : Remainder graph18_83.1 u18_83_0x2 18 reps18_83 := by
    apply split_at [x48]
    have h : ends graph18_83.1 u18_83_0x2 [x48] = [u18_83_0x2x0,u18_83_0x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x2x0,List.forall_mem_cons.mpr ⟨end18_83_0x2x1,(by simp)⟩⟩
  private theorem end18_83_0x3x0x0x0 : Remainder graph18_83.1 u18_83_0x3x0x0x0 18 reps18_83 :=
    close reps18_83 [x23,x24,x11,x33,x56,x16,x2,x4,x5,x7,x0,x31,x34,x12,x52] [946091377333961000043834490748936, 946148159068551024793900217008129, 946091377333961000043834490748935, 946071570595563888863028973928453, 946091363733545529374859302535174, 946109642709646976808632119984128] sub18_83 (by decide +kernel)
  private theorem end18_83_0x3x0x0x1 : Remainder graph18_83.1 u18_83_0x3x0x0x1 18 reps18_83 :=
    close reps18_83 [x23,x24,x1,x33,x56,x6,x12,x14,x15,x17,x0,x31,x34,x2,x52] [946130981761520449619501697466372, 946149469241908032156546854289410, 946151799464134213669697003716615, 946073882666193901907038599118848, 946130977228048626064626186190851, 946151722395113213237054903943173] sub18_83 (by decide +kernel)
  private theorem end18_83_0x3x0x0x2 : Remainder graph18_83.1 u18_83_0x3x0x0x2 18 reps18_83 :=
    close reps18_83 [x23,x24,x1,x33,x56,x6,x30,x31,x34,x2,x38,x39,x41,x3,x52] [946149478308851679266539468750852, 946148240671043848789873544921091, 946151799464134213669697003716616, 946148086550710722226653269065734, 946128506485904788665445074075650, 946109932851843684390001719902209] sub18_83 (by decide +kernel)
  private theorem end18_83_0x3x0x0 : Remainder graph18_83.1 u18_83_0x3x0x0 18 reps18_83 := by
    apply split_at [x25]
    have h : ends graph18_83.1 u18_83_0x3x0x0 [x25] = [u18_83_0x3x0x0x0,u18_83_0x3x0x0x1,u18_83_0x3x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x3x0x0x0,List.forall_mem_cons.mpr ⟨end18_83_0x3x0x0x1,List.forall_mem_cons.mpr ⟨end18_83_0x3x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_83_0x3x0 : Remainder graph18_83.1 u18_83_0x3x0 18 reps18_83 := by
    apply split_at [x48]
    have h : ends graph18_83.1 u18_83_0x3x0 [x48] = [u18_83_0x3x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x3x0x0,(by simp)⟩
  private theorem end18_83_0x3x1 : Remainder graph18_83.1 u18_83_0x3x1 18 reps18_83 :=
    close reps18_83 [x35,x23,x24,x1,x11,x22,x4,x14,x31,x38,x52,x5,x15,x32,x7,x17,x34,x41,x0,x2,x3,x12,x13] [946151790379481692248943156789250, 946133302899094109777610999595012, 946151799446425339358935771250692, 946151722377404338926293671477251, 946150480206124684882189457031169, 946093698471534660201943792877576, 946149478326560553577300701216776, 946149247119497552270677093122054, 946093698471534660201943792877575, 946073891733137549021138276057093, 946149478326560553577300701216775, 946071561528620241748929296990208, 946093684871119189532968604663814, 946108482140860146764608295927808, 946133298365622286222735488319491, 946148240688752723100634777387013, 946113414558204174592376437997569, 946133148761052108911843616227330] sub18_83 (by decide +kernel)
  private theorem end18_83_0x3 : Remainder graph18_83.1 u18_83_0x3 18 reps18_83 := by
    apply split_at [x53]
    have h : ends graph18_83.1 u18_83_0x3 [x53] = [u18_83_0x3x0,u18_83_0x3x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x3x0,List.forall_mem_cons.mpr ⟨end18_83_0x3x1,(by simp)⟩⟩
  theorem end18_83_0 : Remainder graph18_83.1 s18_83_0 18 reps18_83 := by
    apply split_at [x27]
    have h : ends graph18_83.1 s18_83_0 [x27] = [u18_83_0x0,u18_83_0x1,u18_83_0x2,u18_83_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_83_0x0,List.forall_mem_cons.mpr ⟨end18_83_0x1,List.forall_mem_cons.mpr ⟨end18_83_0x2,List.forall_mem_cons.mpr ⟨end18_83_0x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_83_0 : Remainder graph18_83.1 s18_83_1 18 reps18_83 := by
    apply branch18_83_0
    unfold kids18_83_0
    exact List.forall_mem_cons.mpr ⟨end18_83_0,(by simp)⟩
  private theorem joined18_83_1 : Remainder graph18_83.1 s18_83_2 18 reps18_83 := by
    apply branch18_83_1
    unfold kids18_83_1
    exact List.forall_mem_cons.mpr ⟨joined18_83_0,(by simp)⟩
end
theorem checked18_83 : Pack.Checked graph18_83.1 18 reps18_83 :=
  Orchard.Stage.finish joined18_83_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_83 : passes 18 reps18_83 = true := by decide +kernel
theorem valid18_83 : ∀ k ∈ reps18_83, Packing (Keys.row 18 k) := sound good18_83
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_83 : List Nat := []
def set18_83_0 : List Pair := (Classify.Pack.Term.reps18_83.drop 0).zip [.s 0xc000004050000000000010000000004020001000100010201000d0201,.s 0x1100000100001000000000020001000008030800100008031b,.s 0x10000000040114000000000304001000040200010000040511,.s 0x10000000000000001000000010000000000010004000400010001000d0101,.s 0x2000000010000001000000000000200100200010100010001010d,.s 0x140402000000000001000000000001020101100402000101080108,.s 0x40000000000000001000000010000000000020401000100020401000d0101,.s 0x260403000305020002000000000002032101010001010103210012]
def set18_83_8 : List Pair := (Classify.Pack.Term.reps18_83.drop 8).zip [.s 0x40000000500000001000000000202000100010001020000100107]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_83_0 : good 18 openCases18_83 set18_83_0 = true := by decide +kernel
  private theorem pass18_83_8 : good 18 openCases18_83 set18_83_8 = true := by decide +kernel
end
def table18_83 := set18_83_0 ++ set18_83_8
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_83 : Eliminate 18 Classify.Pack.Term.reps18_83 openCases18_83 := by
  exact Audit.Short.finish table18_83 (Audit.Short.merge pass18_83_0 pass18_83_8) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_83 : List Nat := []
theorem final18_83 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_83 retained18_83 :=
  finish18 _ _ _ screened18_83 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_84 : Certificate := ([(0,9),(0,10),(0,11),(1,9),(2,10),(3,11),(4,11),(5,11),(6,11),(7,11),(8,11),(9,10)],[0,11,1,2,9,10,3,4,5,6,7,8],2521236,1440)
end Orchard.Orbit
namespace Orchard.Stage
def s18_84_0 : List Triple := Classify.Keys.row 6 0x1ab29b018027036045
def s18_84_1 : List Triple := Classify.Keys.row 6 0x1ab29b012038047056
def s18_84_2 : List Triple := Classify.Keys.row 2 0x1ab29b
def s18_84_3 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_84_0 : List (List Triple) := [s18_84_0,s18_84_1]
private def maps18_84_0 : List Nat := [946109855782822683825450437050369,946112176920396343917846739550209,946130746020985624626093395017729,946109873916709978115255728078849,946112195054283638207652030578689,946130764154872918915898686046209,946109946452259155058976908115969,946112412660931168911255041998849,946130981761520449619501697466369,946113428158619645261351626211329,946113573229717999021233457594369,946133302899094109777610999595009,946150566359798206739692466208769,946150711430896560499574297591809,941295361690052539321677041369089,946088728387414973240033751072768,946091049524988633328322991095808,946109618625577914032704175996928,946088746521302267463869351067648,946091067658875927552158591090688,946109636759465208256539775991808,946088819056851444345743002042368,946091285265523458189807010971648,946109854366112738894188195872768,946092300763211934482163128598528,946092445834310288237937897504768,946112175503686398986584498372608,946129438964390495894790968967168,946129584035488849650565737873408,946130744604275679694831153840128,946088728670756962278183161561088,946091049808330622366472401584128,946109618908919903070853586485248,946088747938012212395131592245248,946091069075585872483420832268288,946109638176175153187802017169408,946088820473561389277005243219968,946091286682233403121069252149248,946109855782822683825450437050368,946092302179921879413425369776128,946092447251020233169200138682368,946112176920396343917846739550208,946129440381100440826053210144768,946129585452198794581827979051008,946130746020985624626093395017728,946088751338116080122848864370688,946091072475689740211138104393728,946109641576279020915519289294848,946088752471484036015961695059968,946091073609057696104250935083008,946109642709646976808632119984128,946088829540505036456817919787008,946091304816120697410874543177728,946109873916709978115255728078848,946092311246865526593238046343168,946092465384907527459005429710848,946112195054283638207652030578688,946129449448044088005865886711808,946129603586086088871633270079488,946130764154872918915898686046208,946088896409214433948443695382528,946091362617886447792507704311808,946109931718475728496888889212928,946088897542582389841556526071808,946091363751254403685620535001088,946109932851843684390001719902208,946088902076054213400539099824128,946091377351669874354595723214848,946109946452259155058976908115968,946092601389062234174607646261248,946092610456005881284600260722688,946112412660931168911255041998848,946129739590240795587235486629888,946129748657184442697228101091328,946130981761520449619501697466368,946093538684361754194842237534208,946093683755460107950617006440448,946113413424836218699263607308288,946093539817729710087955068223488,946093684888828063843729837129728,946113414558204174592376437997568,946093544351201533646937641975808,946093698489243534512705025343488,946113428158619645261351626211328,946093761957849064284586061856768,946093771024792711394578676318208,946113573229717999021233457594368,946133221296601285789610204725248,946133230363544932899602819186688,946133302899094109777610999595008,946149245986129596377564262432768,946149391057227950133339031339008,946150551626014780177604447305728,946149247119497552270677093122048,946149392190595906026451862028288,946150552759382736070717277995008,946149251652969375829659666874368,946149405791011376695427050242048,946150566359798206739692466208768,946149469259616906467308086755328,946149478326560553577300701216768,946150711430896560499574297591808,946151790397190566559704389255168,946151799464134213669697003716608,941379376556570636219011438215168]
def kids18_84_1 : List (List Triple) := [s18_84_2]
private def maps18_84_1 : List Nat := [941295361690052539321677041369088]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_84_0LLL : allSteps graph18_84.1 kids18_84_0 (List.take 13 (List.take 26 (List.take 52 (starPaths graph18_84.1 s18_84_2 0xba9876543210 8)))) (List.take 13 (List.take 26 (List.take 52 maps18_84_0))) = true := by decide +kernel
  private theorem pass18_84_0LLR : allSteps graph18_84.1 kids18_84_0 (List.drop 13 (List.take 26 (List.take 52 (starPaths graph18_84.1 s18_84_2 0xba9876543210 8)))) (List.drop 13 (List.take 26 (List.take 52 maps18_84_0))) = true := by decide +kernel
  private theorem pass18_84_0LL : allSteps graph18_84.1 kids18_84_0 (List.take 26 (List.take 52 (starPaths graph18_84.1 s18_84_2 0xba9876543210 8))) (List.take 26 (List.take 52 maps18_84_0)) = true := divide 13 pass18_84_0LLL pass18_84_0LLR
  private theorem pass18_84_0LRL : allSteps graph18_84.1 kids18_84_0 (List.take 13 (List.drop 26 (List.take 52 (starPaths graph18_84.1 s18_84_2 0xba9876543210 8)))) (List.take 13 (List.drop 26 (List.take 52 maps18_84_0))) = true := by decide +kernel
  private theorem pass18_84_0LRR : allSteps graph18_84.1 kids18_84_0 (List.drop 13 (List.drop 26 (List.take 52 (starPaths graph18_84.1 s18_84_2 0xba9876543210 8)))) (List.drop 13 (List.drop 26 (List.take 52 maps18_84_0))) = true := by decide +kernel
  private theorem pass18_84_0LR : allSteps graph18_84.1 kids18_84_0 (List.drop 26 (List.take 52 (starPaths graph18_84.1 s18_84_2 0xba9876543210 8))) (List.drop 26 (List.take 52 maps18_84_0)) = true := divide 13 pass18_84_0LRL pass18_84_0LRR
  private theorem pass18_84_0L : allSteps graph18_84.1 kids18_84_0 (List.take 52 (starPaths graph18_84.1 s18_84_2 0xba9876543210 8)) (List.take 52 maps18_84_0) = true := divide 26 pass18_84_0LL pass18_84_0LR
  private theorem pass18_84_0RLL : allSteps graph18_84.1 kids18_84_0 (List.take 13 (List.take 26 (List.drop 52 (starPaths graph18_84.1 s18_84_2 0xba9876543210 8)))) (List.take 13 (List.take 26 (List.drop 52 maps18_84_0))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_84_0RLR : allSteps graph18_84.1 kids18_84_0 (List.drop 13 (List.take 26 (List.drop 52 (starPaths graph18_84.1 s18_84_2 0xba9876543210 8)))) (List.drop 13 (List.take 26 (List.drop 52 maps18_84_0))) = true := by decide +kernel
  private theorem pass18_84_0RL : allSteps graph18_84.1 kids18_84_0 (List.take 26 (List.drop 52 (starPaths graph18_84.1 s18_84_2 0xba9876543210 8))) (List.take 26 (List.drop 52 maps18_84_0)) = true := divide 13 pass18_84_0RLL pass18_84_0RLR
  private theorem pass18_84_0RRL : allSteps graph18_84.1 kids18_84_0 (List.take 13 (List.drop 26 (List.drop 52 (starPaths graph18_84.1 s18_84_2 0xba9876543210 8)))) (List.take 13 (List.drop 26 (List.drop 52 maps18_84_0))) = true := by decide +kernel
  private theorem pass18_84_0RRR : allSteps graph18_84.1 kids18_84_0 (List.drop 13 (List.drop 26 (List.drop 52 (starPaths graph18_84.1 s18_84_2 0xba9876543210 8)))) (List.drop 13 (List.drop 26 (List.drop 52 maps18_84_0))) = true := by decide +kernel
  private theorem pass18_84_0RR : allSteps graph18_84.1 kids18_84_0 (List.drop 26 (List.drop 52 (starPaths graph18_84.1 s18_84_2 0xba9876543210 8))) (List.drop 26 (List.drop 52 maps18_84_0)) = true := divide 13 pass18_84_0RRL pass18_84_0RRR
  private theorem pass18_84_0R : allSteps graph18_84.1 kids18_84_0 (List.drop 52 (starPaths graph18_84.1 s18_84_2 0xba9876543210 8)) (List.drop 52 maps18_84_0) = true := divide 26 pass18_84_0RL pass18_84_0RR
  private theorem pass18_84_0 : allSteps graph18_84.1 kids18_84_0 (starPaths graph18_84.1 s18_84_2 0xba9876543210 8) maps18_84_0 = true := divide 52 pass18_84_0L pass18_84_0R
  theorem branch18_84_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_84_0, Remainder graph18_84.1 B m keys) :
      Remainder graph18_84.1 s18_84_2 m keys :=
    reduce 0xba9876543210 8 maps18_84_0 pass18_84_0 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_84_1 : allSteps graph18_84.1 kids18_84_1 (starPaths graph18_84.1 s18_84_3 0xa9876543210b 4) maps18_84_1 = true := by decide +kernel
  theorem branch18_84_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_84_1, Remainder graph18_84.1 B m keys) :
      Remainder graph18_84.1 s18_84_3 m keys :=
    reduce 0xa9876543210b 4 maps18_84_1 pass18_84_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_84 : List Nat := [0x58a57948946a37a36934529b2672381ab168147125078056024013,0x58957a48a46937936a34529b2672381ab168147125078056024013,0x67a58946945a38a37929b2572482361ab168147135078056034012]
theorem sub18_84 : reps18_84 ⊆ reps18_84 := fun _ h => h
set_option maxHeartbeats 4000000 in
theorem end18_84_0 : Remainder graph18_84.1 s18_84_0 18 reps18_84 :=
  close reps18_84 [x11,x12,x13,x14,x15,x21,x22,x23,x24,x35,x42,x48,x53,x36,x43,x49,x54,x33,x40,x46,x51] [946049133894534012089206418178049, 946049133894534012089206418178048, 946049138428005835710036520992768, 946049138428005835710036520992769, 946049205580057221984192366379009, 946049205580057221984192366379008, 946049282932420211586893059719168, 946049282932420211586893059719169, 946049201046585398429075263193089, 946049201046585398429075263193088, 946049278398948388031775956533248, 946049278398948388031775956533249, 946049056542171022683644723724289, 946049056542171022683644723724288, 946049061075642846304474826539009, 946049061075642846304474826539008] sub18_84 (by decide +kernel)
private def u18_84_1x0 := Classify.Keys.row 7 0x1ab29b012038047056134
private def u18_84_1x1 := Classify.Keys.row 7 0x1ab29b012038047056135
private def u18_84_1x2 := Classify.Keys.row 7 0x1ab29b012038047056136
private def u18_84_1x3 := Classify.Keys.row 7 0x1ab29b012038047056137
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_84_1x0 : Remainder graph18_84.1 u18_84_1x0 18 reps18_84 :=
    close reps18_84 [x14,x15,x21,x22,x23,x24,x25,x35,x36,x42,x43,x48,x53,x57,x49,x54,x58] [946108708247767346637936445882370, 946146920315084112734927993438210, 946092215193931264954009905266690, 946129425363975025229937942724610, 946054003126614499186866812878850, 946071498077723586230069026357250, 946092287729480441831761394270210, 946129352828425848352186453721090, 946108635712218169694215265845250, 946146847779534935856919813029890, 946071570613272763173790206394370, 946054075662163676064874993287170] sub18_84 (by decide +kernel)
  private theorem end18_84_1x1 : Remainder graph18_84.1 u18_84_1x1 18 reps18_84 :=
    close reps18_84 [x13,x15,x16,x21,x23,x22,x24,x25,x35,x36,x48,x49,x42,x53,x57,x43,x54,x58] [946150397487972779312350446747650, 946113332389027372660499388039170, 946050525953725832543474668535810, 946072645046094945543270133137410, 946087591052671239063386345177090, 946128278395603665850767144910850, 946127040757795835374146519564290, 946088828690479069540006970523650, 946073882683902776217799831584770, 946051763591533663020865368096770, 946112094751219541985969689591810, 946149159850164948834959747186690] sub18_84 (by decide +kernel)
  private theorem end18_84_1x2 : Remainder graph18_84.1 u18_84_1x2 18 reps18_84 :=
    close reps18_84 [x13,x14,x16,x21,x24,x22,x23,x25,x35,x36,x53,x54,x42,x48,x57,x43,x49,x58] [946150470023521956190101935751170, 946113259853478195782747899035650, 946050453418176655599753488498690, 946072572510545768665261952729090, 946087663588220416007107525214210, 946128350931152842728775325319170, 946127113293345012252154699972610, 946088901226028246483728150560770, 946073810148353599339791651176450, 946051691055984486077144188059650, 946112022215670365108218200588290, 946149232385714125712711236190210] sub18_84 (by decide +kernel)
  private theorem end18_84_1x3 : Remainder graph18_84.1 u18_84_1x3 18 reps18_84 :=
    close reps18_84 [x14,x13,x15,x21,x25,x22,x23,x24,x35,x36,x57,x58,x42,x48,x53,x43,x49,x54] [946052765488806668512337114431490, 946070260439915755752678326796290, 946148157952891943211548618784770, 946107470609959516161315820535810, 946130663001782855707328642285570, 946093452831739095628539603714050, 946070332975464932696399506833410, 946052838024355845390345294839810, 946130590466233678829577153282050, 946093525367288272506291092717570, 946148085417342766333540438376450, 946107398074410339217594640498690] sub18_84 (by decide +kernel)
  theorem end18_84_1 : Remainder graph18_84.1 s18_84_1 18 reps18_84 := by
    apply split_at [x12]
    have h : ends graph18_84.1 s18_84_1 [x12] = [u18_84_1x0,u18_84_1x1,u18_84_1x2,u18_84_1x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_84_1x0,List.forall_mem_cons.mpr ⟨end18_84_1x1,List.forall_mem_cons.mpr ⟨end18_84_1x2,List.forall_mem_cons.mpr ⟨end18_84_1x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_84_0 : Remainder graph18_84.1 s18_84_2 18 reps18_84 := by
    apply branch18_84_0
    unfold kids18_84_0
    exact List.forall_mem_cons.mpr ⟨end18_84_0,List.forall_mem_cons.mpr ⟨end18_84_1,(by simp)⟩⟩
  private theorem joined18_84_1 : Remainder graph18_84.1 s18_84_3 18 reps18_84 := by
    apply branch18_84_1
    unfold kids18_84_1
    exact List.forall_mem_cons.mpr ⟨joined18_84_0,(by simp)⟩
end
theorem checked18_84 : Pack.Checked graph18_84.1 18 reps18_84 :=
  Orchard.Stage.finish joined18_84_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_84 : passes 18 reps18_84 = true := by decide +kernel
theorem valid18_84 : ∀ k ∈ reps18_84, Packing (Keys.row 18 k) := sound good18_84
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_84 : List Nat := []
def set18_84_0 : List Pair := (Classify.Pack.Term.reps18_84.drop 0).zip [.s 0x200000001000100000001000101000001000101000003,.s 0x200000001000100000001000101000001000101000003,.s 0x1000002001000000100000200080008001001000617]
set_option maxHeartbeats 4000000 in
private theorem pass18_84_0 : good 18 openCases18_84 set18_84_0 = true := by decide +kernel
def table18_84 := set18_84_0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_84 : Eliminate 18 Classify.Pack.Term.reps18_84 openCases18_84 := by
  exact Audit.Short.finish table18_84 pass18_84_0 (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_84 : List Nat := []
theorem final18_84 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_84 retained18_84 :=
  finish18 _ _ _ screened18_84 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_85 : Certificate := ([(0,9),(0,10),(0,11),(1,10),(2,10),(3,10),(4,11),(5,11),(6,11),(7,11),(8,11),(10,11)],[0,9,10,11,1,2,3,4,5,6,7,8],3829716,720)
end Orchard.Orbit
namespace Orchard.Stage
def s18_85_0 : List Triple := Classify.Keys.row 5 0x19b23b49a58a67a
def s18_85_1 : List Triple := Classify.Keys.row 2 0x19b23b
def s18_85_2 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_85_0 : List (List Triple) := [s18_85_0]
private def maps18_85_0 : List Nat := [946072658646510416278199912890368,946128365948278258394967346249728,946130687085851918483256586272768,946072803717608770103794743902208,946128511019376612220562177261568,946130977228048626064626186190848,946073964286395600213773159497728,946133153294523932466960719413248,946133298365622286222735488319488,946148240688752723100634777387008,946151722395113213237054903943168,946151867466211566992829672849408,946130981761520449619501697466368,946133302899094109777610999595008,946091304798411823100113310711808]
def kids18_85_1 : List (List Triple) := [s18_85_1]
private def maps18_85_1 : List Nat := [946151871963158837281760201146368,946151871998576585903282607095808,946070178819714057380230766788608]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_85_0 : allSteps graph18_85.1 kids18_85_0 (starPaths graph18_85.1 s18_85_1 0xb9876543210a 6) maps18_85_0 = true := by decide +kernel
  theorem branch18_85_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_85_0, Remainder graph18_85.1 B m keys) :
      Remainder graph18_85.1 s18_85_1 m keys :=
    reduce 0xb9876543210a 6 maps18_85_0 pass18_85_0 h
  private theorem pass18_85_1 : allSteps graph18_85.1 kids18_85_1 (starPaths graph18_85.1 s18_85_2 0xa9876543210b 4) maps18_85_1 = true := by decide +kernel
  theorem branch18_85_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_85_1, Remainder graph18_85.1 B m keys) :
      Remainder graph18_85.1 s18_85_2 m keys :=
    reduce 0xa9876543210b 4 maps18_85_1 pass18_85_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_85 : List Nat := [0x79a68a58946745a35734926924823b19b156138127078036025014,0x79a58a46a45938936726925724823b19b168147135078056034012,0x69a57a48a45938936727925824623b19b168147135078056034012,0x68a59a56747a46938934527924823b19b158137126078036025014,0x68a57a56949a46738934527924823b19b158137126078036025014,0x68a67959a47a45835734928924623b19b156138127078036025014,0x79a68a56746945a35934828924723b19b158137126078036025014,0x68a67957a49a45835934728924623b19b156138127078036025014,0x68a67957a49a45635934828924723b19b158137126078036025014]
theorem sub18_85 : reps18_85 ⊆ reps18_85 := fun _ h => h
private def u18_85_0x0 := Classify.Keys.row 6 0x19b23b49a58a67a259
private def u18_85_0x0x0 := Classify.Keys.row 7 0x19b23b49a58a67a259369
private def u18_85_0x0x0x0 := Classify.Keys.row 8 0x19b23b49a58a67a259369789
private def u18_85_0x0x0x0x0 := Classify.Keys.row 9 0x19b23b49a58a67a259369789027
private def u18_85_0x0x0x0x1 := Classify.Keys.row 9 0x19b23b49a58a67a259369789127
private def u18_85_0x0x0x0x2 := Classify.Keys.row 9 0x19b23b49a58a67a259369789247
private def u18_85_0x0x1 := Classify.Keys.row 7 0x19b23b49a58a67a259689
private def u18_85_0x0x1x0 := Classify.Keys.row 8 0x19b23b49a58a67a259689379
private def u18_85_0x0x1x0x0 := Classify.Keys.row 9 0x19b23b49a58a67a259689379026
private def u18_85_0x0x1x0x1 := Classify.Keys.row 9 0x19b23b49a58a67a259689379126
private def u18_85_0x0x1x0x2 := Classify.Keys.row 9 0x19b23b49a58a67a259689379246
private def u18_85_0x1 := Classify.Keys.row 6 0x19b23b49a58a67a269
private def u18_85_0x1x0 := Classify.Keys.row 7 0x19b23b49a58a67a269359
private def u18_85_0x1x0x0 := Classify.Keys.row 8 0x19b23b49a58a67a269359789
private def u18_85_0x1x0x0x0 := Classify.Keys.row 9 0x19b23b49a58a67a269359789028
private def u18_85_0x1x0x0x1 := Classify.Keys.row 9 0x19b23b49a58a67a269359789128
private def u18_85_0x1x0x0x2 := Classify.Keys.row 9 0x19b23b49a58a67a269359789248
private def u18_85_0x1x1 := Classify.Keys.row 7 0x19b23b49a58a67a269579
private def u18_85_0x1x1x0 := Classify.Keys.row 8 0x19b23b49a58a67a269579389
private def u18_85_0x1x1x0x0 := Classify.Keys.row 9 0x19b23b49a58a67a269579389025
private def u18_85_0x1x1x0x1 := Classify.Keys.row 9 0x19b23b49a58a67a269579389125
private def u18_85_0x1x1x0x2 := Classify.Keys.row 9 0x19b23b49a58a67a269579389245
private def u18_85_0x2 := Classify.Keys.row 6 0x19b23b49a58a67a279
private def u18_85_0x2x0 := Classify.Keys.row 7 0x19b23b49a58a67a279359
private def u18_85_0x2x0x0 := Classify.Keys.row 8 0x19b23b49a58a67a279359689
private def u18_85_0x2x0x0x0 := Classify.Keys.row 9 0x19b23b49a58a67a279359689028
private def u18_85_0x2x0x0x1 := Classify.Keys.row 9 0x19b23b49a58a67a279359689128
private def u18_85_0x2x0x0x2 := Classify.Keys.row 9 0x19b23b49a58a67a279359689248
private def u18_85_0x2x1 := Classify.Keys.row 7 0x19b23b49a58a67a279569
private def u18_85_0x2x1x0 := Classify.Keys.row 8 0x19b23b49a58a67a279569389
private def u18_85_0x2x1x0x0 := Classify.Keys.row 9 0x19b23b49a58a67a279569389025
private def u18_85_0x2x1x0x1 := Classify.Keys.row 9 0x19b23b49a58a67a279569389125
private def u18_85_0x2x1x0x2 := Classify.Keys.row 9 0x19b23b49a58a67a279569389245
private def u18_85_0x3 := Classify.Keys.row 6 0x19b23b49a58a67a289
private def u18_85_0x3x0 := Classify.Keys.row 7 0x19b23b49a58a67a289369
private def u18_85_0x3x0x0 := Classify.Keys.row 8 0x19b23b49a58a67a289369579
private def u18_85_0x3x0x0x0 := Classify.Keys.row 9 0x19b23b49a58a67a289369579027
private def u18_85_0x3x0x0x1 := Classify.Keys.row 9 0x19b23b49a58a67a289369579127
private def u18_85_0x3x0x0x2 := Classify.Keys.row 9 0x19b23b49a58a67a289369579247
private def u18_85_0x3x1 := Classify.Keys.row 7 0x19b23b49a58a67a289569
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_85_0x0x0x0x0 : Remainder graph18_85.1 u18_85_0x0x0x0x0 18 reps18_85 :=
    close reps18_85 [x24,x26,x11,x33,x46,x16,x2,x4,x5,x7,x0,x31,x34,x12,x45] [946130981743811575308740465000455, 946130977210339751753864953724933, 946130981743811575308740465000456, 946088752453775161705200462594049, 946071561528620241748929296990214, 946149247119497552270677093122048] sub18_85 (by decide +kernel)
  private theorem end18_85_0x0x0x0x1 : Remainder graph18_85.1 u18_85_0x0x0x0x1 18 reps18_85 :=
    close reps18_85 [x24,x26,x1,x33,x46,x6,x12,x14,x15,x17,x0,x31,x34,x2,x45] [946112195054283638207652030578695, 946093684871119189532968604663808, 946091377351669874354595723214852, 946070260422206881441917094330370, 946071570613272763173790206394371, 946112117985262637775009930805253] sub18_85 (by decide +kernel)
  private theorem end18_85_0x0x0x0x2 : Remainder graph18_85.1 u18_85_0x0x0x0x2 18 reps18_85 :=
    close reps18_85 [x24,x26,x1,x33,x46,x6,x30,x31,x34,x2,x38,x39,x41,x3,x45] [946112195054283638207652030578696, 946108482140860146764608295927814, 946109873899001103804494495612932, 946108636261193273327828571783171, 946088902076054213400539099824130, 946070328441993109137416933081089] sub18_85 (by decide +kernel)
  private theorem end18_85_0x0x0x0 : Remainder graph18_85.1 u18_85_0x0x0x0 18 reps18_85 := by
    apply split_at [x25]
    have h : ends graph18_85.1 u18_85_0x0x0x0 [x25] = [u18_85_0x0x0x0x0,u18_85_0x0x0x0x1,u18_85_0x0x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x0x0x0x0,List.forall_mem_cons.mpr ⟨end18_85_0x0x0x0x1,List.forall_mem_cons.mpr ⟨end18_85_0x0x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_85_0x0x0 : Remainder graph18_85.1 u18_85_0x0x0 18 reps18_85 := by
    apply split_at [x57]
    have h : ends graph18_85.1 u18_85_0x0x0 [x57] = [u18_85_0x0x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x0x0x0,(by simp)⟩
  private theorem end18_85_0x0x1x0x0 : Remainder graph18_85.1 u18_85_0x0x1x0x0 18 reps18_85 :=
    close reps18_85 [x25,x26,x11,x32,x45,x15,x2,x4,x6,x7,x0,x31,x34,x12,x46] [946133302881385235466849767129095, 946133298347913411911974255853573, 946133302881385235466849767129096, 946091073591348821793489702617089, 946073882666193901907038599118854, 946148086550710722226653269065728] sub18_85 (by decide +kernel)
  private theorem end18_85_0x0x1x0x1 : Remainder graph18_85.1 u18_85_0x0x1x0x1 18 reps18_85 :=
    close reps18_85 [x25,x26,x1,x32,x45,x5,x12,x14,x16,x17,x0,x31,x34,x2,x46] [946109873916709978115255728078855, 946091363733545529374859302535168, 946093698489243534512705025343492, 946072581559780541534313396830210, 946073891750846423331899508523011, 946108636278902147638589804249093] sub18_85 (by decide +kernel)
  private theorem end18_85_0x0x1x0x2 : Remainder graph18_85.1 u18_85_0x0x1x0x2 18 reps18_85 :=
    close reps18_85 [x25,x26,x1,x32,x45,x5,x30,x31,x34,x2,x38,x40,x41,x3,x46] [946109873916709978115255728078856, 946109642709646976808632119984134, 946112195036574763896890798112772, 946112117967553763464248698339331, 946093544351201533646937641975810, 946073810148353599339791651176449] sub18_85 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_85_0x0x1x0 : Remainder graph18_85.1 u18_85_0x0x1x0 18 reps18_85 := by
    apply split_at [x24]
    have h : ends graph18_85.1 u18_85_0x0x1x0 [x24] = [u18_85_0x0x1x0x0,u18_85_0x0x1x0x1,u18_85_0x0x1x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x0x1x0x0,List.forall_mem_cons.mpr ⟨end18_85_0x0x1x0x1,List.forall_mem_cons.mpr ⟨end18_85_0x0x1x0x2,(by simp)⟩⟩⟩
  private theorem end18_85_0x0x1 : Remainder graph18_85.1 u18_85_0x0x1 18 reps18_85 := by
    apply split_at [x35]
    have h : ends graph18_85.1 u18_85_0x0x1 [x35] = [u18_85_0x0x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x0x1x0,(by simp)⟩
  private theorem end18_85_0x0 : Remainder graph18_85.1 u18_85_0x0 18 reps18_85 := by
    apply split_at [x53]
    have h : ends graph18_85.1 u18_85_0x0 [x53] = [u18_85_0x0x0,u18_85_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x0x0,List.forall_mem_cons.mpr ⟨end18_85_0x0x1,(by simp)⟩⟩
  private theorem end18_85_0x1x0x0x0 : Remainder graph18_85.1 u18_85_0x1x0x0x0 18 reps18_85 :=
    close reps18_85 [x23,x25,x11,x34,x52,x17,x2,x4,x5,x6,x0,x32,x33,x12,x45] [946112195036574763896890798112775, 946112117967553763464248698339333, 946112195036574763896890798112776, 946070328424284234826655700615169, 946108482123151272453847063461894, 946093684888828063843729837129728] sub18_85 (by decide +kernel)
  private theorem end18_85_0x1x0x0x1 : Remainder graph18_85.1 u18_85_0x1x0x0x1 18 reps18_85 :=
    close reps18_85 [x23,x25,x1,x34,x52,x7,x12,x14,x15,x16,x0,x32,x33,x2,x45] [946130981761520449619501697466375, 946149247101788677959915860656128, 946109873916709978115255728078852, 946088902058345339089777867358210, 946108636278902147638589804249091, 946130977228048626064626186190853] sub18_85 (by decide +kernel)
  private theorem end18_85_0x1x0x0x2 : Remainder graph18_85.1 u18_85_0x1x0x0x2 18 reps18_85 :=
    close reps18_85 [x23,x25,x1,x34,x52,x7,x30,x32,x33,x2,x38,x39,x40,x3,x45] [946130981761520449619501697466376, 946071561546329116059690529456134, 946091377333961000043834490748932, 946071570595563888863028973928451, 946070260439915755752678326796290, 946088752471484036015961695059969] sub18_85 (by decide +kernel)
  private theorem end18_85_0x1x0x0 : Remainder graph18_85.1 u18_85_0x1x0x0 18 reps18_85 := by
    apply split_at [x26]
    have h : ends graph18_85.1 u18_85_0x1x0x0 [x26] = [u18_85_0x1x0x0x0,u18_85_0x1x0x0x1,u18_85_0x1x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x1x0x0x0,List.forall_mem_cons.mpr ⟨end18_85_0x1x0x0x1,List.forall_mem_cons.mpr ⟨end18_85_0x1x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_85_0x1x0 : Remainder graph18_85.1 u18_85_0x1x0 18 reps18_85 := by
    apply split_at [x57]
    have h : ends graph18_85.1 u18_85_0x1x0 [x57] = [u18_85_0x1x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x1x0x0,(by simp)⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_85_0x1x1x0x0 : Remainder graph18_85.1 u18_85_0x1x1x0x0 18 reps18_85 :=
    close reps18_85 [x25,x26,x11,x31,x45,x14,x2,x5,x6,x7,x0,x32,x33,x12,x52] [946151799446425339358935771250696, 946109932834134810079240487436289, 946151799446425339358935771250695, 946151722377404338926293671477253, 946148086533001847915892036599814, 946073882683902776217799831584768] sub18_85 (by decide +kernel)
  private theorem end18_85_0x1x1x0x1 : Remainder graph18_85.1 u18_85_0x1x1x0x1 18 reps18_85 :=
    close reps18_85 [x25,x26,x1,x31,x45,x4,x12,x15,x16,x17,x0,x32,x33,x2,x52] [946149478326560553577300701216772, 946128506468195914354683841609730, 946091377351669874354595723214855, 946109642691938102497870887518208, 946148240688752723100634777387011, 946071570613272763173790206394373] sub18_85 (by decide +kernel)
  private theorem end18_85_0x1x1x0x2 : Remainder graph18_85.1 u18_85_0x1x1x0x2 18 reps18_85 :=
    close reps18_85 [x25,x26,x1,x31,x45,x4,x30,x32,x33,x2,x39,x40,x41,x3,x52] [946130981743811575308740465000452, 946130977210339751753864953724931, 946091377351669874354595723214856, 946091363751254403685620535001094, 946149469259616906467308086755330, 946148159086259899104661449474049] sub18_85 (by decide +kernel)
  private theorem end18_85_0x1x1x0 : Remainder graph18_85.1 u18_85_0x1x1x0 18 reps18_85 := by
    apply split_at [x23]
    have h : ends graph18_85.1 u18_85_0x1x1x0 [x23] = [u18_85_0x1x1x0x0,u18_85_0x1x1x0x1,u18_85_0x1x1x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x1x1x0x0,List.forall_mem_cons.mpr ⟨end18_85_0x1x1x0x1,List.forall_mem_cons.mpr ⟨end18_85_0x1x1x0x2,(by simp)⟩⟩⟩
  private theorem end18_85_0x1x1 : Remainder graph18_85.1 u18_85_0x1x1 18 reps18_85 := by
    apply split_at [x35]
    have h : ends graph18_85.1 u18_85_0x1x1 [x35] = [u18_85_0x1x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x1x1x0,(by simp)⟩
  private theorem end18_85_0x1 : Remainder graph18_85.1 u18_85_0x1 18 reps18_85 := by
    apply split_at [x48]
    have h : ends graph18_85.1 u18_85_0x1 [x48] = [u18_85_0x1x0,u18_85_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x1x0,List.forall_mem_cons.mpr ⟨end18_85_0x1x1,(by simp)⟩⟩
  private theorem end18_85_0x2x0x0x0 : Remainder graph18_85.1 u18_85_0x2x0x0x0 18 reps18_85 :=
    close reps18_85 [x23,x24,x11,x34,x56,x17,x2,x4,x5,x6,x0,x32,x33,x12,x46] [946109873899001103804494495612935, 946108636261193273327828571783173, 946109873899001103804494495612936, 946073810130644725029030418710529, 946109642691938102497870887518214, 946091363751254403685620535001088] sub18_85 (by decide +kernel)
  private theorem end18_85_0x2x0x0x1 : Remainder graph18_85.1 u18_85_0x2x0x0x1 18 reps18_85 :=
    close reps18_85 [x23,x24,x1,x34,x56,x7,x12,x14,x15,x16,x0,x32,x33,x2,x46] [946133302899094109777610999595015, 946148086533001847915892036599808, 946112195054283638207652030578692, 946093544333492659336176409509890, 946112117985262637775009930805251, 946133298365622286222735488319493] sub18_85 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_85_0x2x0x0x2 : Remainder graph18_85.1 u18_85_0x2x0x0x2 18 reps18_85 :=
    close reps18_85 [x23,x24,x1,x34,x56,x7,x30,x32,x33,x2,x38,x39,x40,x3,x46] [946133302899094109777610999595016, 946073882683902776217799831584774, 946093698471534660201943792877572, 946073891733137549021138276057091, 946072581577489415845074629296130, 946091073609057696104250935083009] sub18_85 (by decide +kernel)
  private theorem end18_85_0x2x0x0 : Remainder graph18_85.1 u18_85_0x2x0x0 18 reps18_85 := by
    apply split_at [x26]
    have h : ends graph18_85.1 u18_85_0x2x0x0 [x26] = [u18_85_0x2x0x0x0,u18_85_0x2x0x0x1,u18_85_0x2x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x2x0x0x0,List.forall_mem_cons.mpr ⟨end18_85_0x2x0x0x1,List.forall_mem_cons.mpr ⟨end18_85_0x2x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_85_0x2x0 : Remainder graph18_85.1 u18_85_0x2x0 18 reps18_85 := by
    apply split_at [x53]
    have h : ends graph18_85.1 u18_85_0x2x0 [x53] = [u18_85_0x2x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x2x0x0,(by simp)⟩
  private theorem end18_85_0x2x1x0x0 : Remainder graph18_85.1 u18_85_0x2x1x0x0 18 reps18_85 :=
    close reps18_85 [x24,x26,x11,x31,x46,x14,x2,x5,x6,x7,x0,x32,x33,x12,x56] [946149478308851679266539468750856, 946113414540495300281615205531649, 946149478308851679266539468750855, 946148240671043848789873544921093, 946149247101788677959915860656134, 946071561546329116059690529456128] sub18_85 (by decide +kernel)
  private theorem end18_85_0x2x1x0x1 : Remainder graph18_85.1 u18_85_0x2x1x0x1 18 reps18_85 :=
    close reps18_85 [x24,x26,x1,x31,x46,x4,x12,x15,x16,x17,x0,x32,x33,x2,x56] [946151799464134213669697003716612, 946133148743343234601082383761410, 946093698489243534512705025343495, 946108482123151272453847063461888, 946151722395113213237054903943171, 946073891750846423331899508523013] sub18_85 (by decide +kernel)
  private theorem end18_85_0x2x1x0x2 : Remainder graph18_85.1 u18_85_0x2x1x0x2 18 reps18_85 :=
    close reps18_85 [x24,x26,x1,x31,x46,x4,x30,x32,x33,x2,x39,x40,x41,x3,x56] [946133302881385235466849767129092, 946133298347913411911974255853571, 946093698489243534512705025343496, 946093684888828063843729837129734, 946151790397190566559704389255170, 946150480223833559192950689497089] sub18_85 (by decide +kernel)
  private theorem end18_85_0x2x1x0 : Remainder graph18_85.1 u18_85_0x2x1x0 18 reps18_85 := by
    apply split_at [x23]
    have h : ends graph18_85.1 u18_85_0x2x1x0 [x23] = [u18_85_0x2x1x0x0,u18_85_0x2x1x0x1,u18_85_0x2x1x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x2x1x0x0,List.forall_mem_cons.mpr ⟨end18_85_0x2x1x0x1,List.forall_mem_cons.mpr ⟨end18_85_0x2x1x0x2,(by simp)⟩⟩⟩
  private theorem end18_85_0x2x1 : Remainder graph18_85.1 u18_85_0x2x1 18 reps18_85 := by
    apply split_at [x35]
    have h : ends graph18_85.1 u18_85_0x2x1 [x35] = [u18_85_0x2x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x2x1x0,(by simp)⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_85_0x2 : Remainder graph18_85.1 u18_85_0x2 18 reps18_85 := by
    apply split_at [x48]
    have h : ends graph18_85.1 u18_85_0x2 [x48] = [u18_85_0x2x0,u18_85_0x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x2x0,List.forall_mem_cons.mpr ⟨end18_85_0x2x1,(by simp)⟩⟩
  private theorem end18_85_0x3x0x0x0 : Remainder graph18_85.1 u18_85_0x3x0x0x0 18 reps18_85 :=
    close reps18_85 [x23,x24,x11,x33,x56,x16,x2,x4,x5,x7,x0,x31,x34,x12,x52] [946091377333961000043834490748936, 946148159068551024793900217008129, 946091377333961000043834490748935, 946071570595563888863028973928453, 946091363733545529374859302535174, 946109642709646976808632119984128] sub18_85 (by decide +kernel)
  private theorem end18_85_0x3x0x0x1 : Remainder graph18_85.1 u18_85_0x3x0x0x1 18 reps18_85 :=
    close reps18_85 [x23,x24,x1,x33,x56,x6,x12,x14,x15,x17,x0,x31,x34,x2,x52] [946130981761520449619501697466372, 946149469241908032156546854289410, 946151799464134213669697003716615, 946073882666193901907038599118848, 946130977228048626064626186190851, 946151722395113213237054903943173] sub18_85 (by decide +kernel)
  private theorem end18_85_0x3x0x0x2 : Remainder graph18_85.1 u18_85_0x3x0x0x2 18 reps18_85 :=
    close reps18_85 [x23,x24,x1,x33,x56,x6,x30,x31,x34,x2,x38,x39,x41,x3,x52] [946149478308851679266539468750852, 946148240671043848789873544921091, 946151799464134213669697003716616, 946148086550710722226653269065734, 946128506485904788665445074075650, 946109932851843684390001719902209] sub18_85 (by decide +kernel)
  private theorem end18_85_0x3x0x0 : Remainder graph18_85.1 u18_85_0x3x0x0 18 reps18_85 := by
    apply split_at [x25]
    have h : ends graph18_85.1 u18_85_0x3x0x0 [x25] = [u18_85_0x3x0x0x0,u18_85_0x3x0x0x1,u18_85_0x3x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x3x0x0x0,List.forall_mem_cons.mpr ⟨end18_85_0x3x0x0x1,List.forall_mem_cons.mpr ⟨end18_85_0x3x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_85_0x3x0 : Remainder graph18_85.1 u18_85_0x3x0 18 reps18_85 := by
    apply split_at [x48]
    have h : ends graph18_85.1 u18_85_0x3x0 [x48] = [u18_85_0x3x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x3x0x0,(by simp)⟩
  private theorem end18_85_0x3x1 : Remainder graph18_85.1 u18_85_0x3x1 18 reps18_85 :=
    close reps18_85 [x35,x23,x24,x1,x11,x22,x4,x14,x31,x38,x52,x5,x15,x32,x7,x17,x34,x41,x0,x2,x3,x12,x13] [946151790379481692248943156789250, 946133302899094109777610999595012, 946151799446425339358935771250692, 946151722377404338926293671477251, 946150480206124684882189457031169, 946093698471534660201943792877576, 946149478326560553577300701216776, 946149247119497552270677093122054, 946093698471534660201943792877575, 946073891733137549021138276057093, 946149478326560553577300701216775, 946071561528620241748929296990208, 946093684871119189532968604663814, 946108482140860146764608295927808, 946133298365622286222735488319491, 946148240688752723100634777387013, 946113414558204174592376437997569, 946133148761052108911843616227330] sub18_85 (by decide +kernel)
  private theorem end18_85_0x3 : Remainder graph18_85.1 u18_85_0x3 18 reps18_85 := by
    apply split_at [x53]
    have h : ends graph18_85.1 u18_85_0x3 [x53] = [u18_85_0x3x0,u18_85_0x3x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x3x0,List.forall_mem_cons.mpr ⟨end18_85_0x3x1,(by simp)⟩⟩
  theorem end18_85_0 : Remainder graph18_85.1 s18_85_0 18 reps18_85 := by
    apply split_at [x27]
    have h : ends graph18_85.1 s18_85_0 [x27] = [u18_85_0x0,u18_85_0x1,u18_85_0x2,u18_85_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_85_0x0,List.forall_mem_cons.mpr ⟨end18_85_0x1,List.forall_mem_cons.mpr ⟨end18_85_0x2,List.forall_mem_cons.mpr ⟨end18_85_0x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_85_0 : Remainder graph18_85.1 s18_85_1 18 reps18_85 := by
    apply branch18_85_0
    unfold kids18_85_0
    exact List.forall_mem_cons.mpr ⟨end18_85_0,(by simp)⟩
  private theorem joined18_85_1 : Remainder graph18_85.1 s18_85_2 18 reps18_85 := by
    apply branch18_85_1
    unfold kids18_85_1
    exact List.forall_mem_cons.mpr ⟨joined18_85_0,(by simp)⟩
end
theorem checked18_85 : Pack.Checked graph18_85.1 18 reps18_85 :=
  Orchard.Stage.finish joined18_85_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_85 : passes 18 reps18_85 = true := by decide +kernel
theorem valid18_85 : ∀ k ∈ reps18_85, Packing (Keys.row 18 k) := sound good18_85
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_85 : List Nat := []
def set18_85_0 : List Pair := (Classify.Pack.Term.reps18_85.drop 0).zip [.s 0xc000004050000000000010000000004020001000100010201000d0201,.s 0x1100000100001000000000020001000008030800100008031b,.s 0x10000000040114000000000304001000040200010000040511,.s 0x10000000000000001000000010000000000010004000400010001000d0101,.s 0x2000000010000001000000000000200100200010100010001010d,.s 0x140402000000000001000000000001020101100402000101080108,.s 0x40000000000000001000000010000000000020401000100020401000d0101,.s 0x260403000305020002000000000002032101010001010103210012]
def set18_85_8 : List Pair := (Classify.Pack.Term.reps18_85.drop 8).zip [.s 0x40000000500000001000000000202000100010001020000100107]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_85_0 : good 18 openCases18_85 set18_85_0 = true := by decide +kernel
  private theorem pass18_85_8 : good 18 openCases18_85 set18_85_8 = true := by decide +kernel
end
def table18_85 := set18_85_0 ++ set18_85_8
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_85 : Eliminate 18 Classify.Pack.Term.reps18_85 openCases18_85 := by
  exact Audit.Short.finish table18_85 (Audit.Short.merge pass18_85_0 pass18_85_8) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_85 : List Nat := []
theorem final18_85 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_85 retained18_85 :=
  finish18 _ _ _ screened18_85 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_86 : Certificate := ([(0,9),(0,10),(0,11),(1,10),(2,11),(3,11),(4,11),(5,11),(6,11),(7,11),(8,11),(10,11)],[11,0,1,9,10,2,3,4,5,6,7,8],5070756,10080)
end Orchard.Orbit
namespace Orchard.Stage
def s18_86_0 : List Triple := Classify.Keys.row 5 0x19b018027036045
def s18_86_1 : List Triple := Classify.Keys.row 1 0x19b
def s18_86_2 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_86_0 : List (List Triple) := [s18_86_0]
private def maps18_86_0 : List Nat := [946088728281161727305097993781248,946091049418735387393387233804288,946109618519324668097768418705408,946088746415049021528933593776128,946091067552622681617222833799168,946109636653211962321604018700288,946088818950598198410807244750848,946091285159270212254871253680128,946109854259859492959252438581248,946092300656958688547227371307008,946092445728057042303002140213248,946112175397433153051648741081088,946129438858137249959855211675648,946129583929235603715629980581888,946130744498022433759895396548608,946088728387414973240033751072768,946091049524988633328322991095808,946109618625577914032704175996928,946088746521302267463869351067648,946091067658875927552158591090688,946109636759465208256539775991808,946088819056851444345743002042368,946091285265523458189807010971648,946109854366112738894188195872768,946092300763211934482163128598528,946092445834310288237937897504768,946112175503686398986584498372608,946129438964390495894790968967168,946129584035488849650565737873408,946130744604275679694831153840128,946088728670756962278183161561088,946091049808330622366472401584128,946109618908919903070853586485248,946088747938012212395131592245248,946091069075585872483420832268288,946109638176175153187802017169408,946088820473561389277005243219968,946091286682233403121069252149248,946109855782822683825450437050368,946092302179921879413425369776128,946092447251020233169200138682368,946112176920396343917846739550208,946129440381100440826053210144768,946129585452198794581827979051008,946130746020985624626093395017728,946088751338116080122848864370688,946091072475689740211138104393728,946109641576279020915519289294848,946088752471484036015961695059968,946091073609057696104250935083008,946109642709646976808632119984128,946088829540505036456817919787008,946091304816120697410874543177728,946109873916709978115255728078848,946092311246865526593238046343168,946092465384907527459005429710848,946112195054283638207652030578688,946129449448044088005865886711808,946129603586086088871633270079488,946130764154872918915898686046208,946088896409214433948443695382528,946091362617886447792507704311808,946109931718475728496888889212928,946088897542582389841556526071808,946091363751254403685620535001088,946109932851843684390001719902208,946088902076054213400539099824128,946091377351669874354595723214848,946109946452259155058976908115968,946092601389062234174607646261248,946092610456005881284600260722688,946112412660931168911255041998848,946129739590240795587235486629888,946129748657184442697228101091328,946130981761520449619501697466368,946093538684361754194842237534208,946093683755460107950617006440448,946113413424836218699263607308288,946093539817729710087955068223488,946093684888828063843729837129728,946113414558204174592376437997568,946093544351201533646937641975808,946093698489243534512705025343488,946113428158619645261351626211328,946093761957849064284586061856768,946093771024792711394578676318208,946113573229717999021233457594368,946133221296601285789610204725248,946133230363544932899602819186688,946133302899094109777610999595008,946149245986129596377564262432768,946149391057227950133339031339008,946150551626014780177604447305728,946149247119497552270677093122048,946149392190595906026451862028288,946150552759382736070717277995008,946149251652969375829659666874368,946149405791011376695427050242048,946150566359798206739692466208768,946149469259616906467308086755328,946149478326560553577300701216768,946150711430896560499574297591808,946151790397190566559704389255168,946151799464134213669697003716608,946145445714829129957861788745728]
def kids18_86_1 : List (List Triple) := [s18_86_1]
private def maps18_86_1 : List Nat := [892786598731404853321359419670528]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_86_0LLL : allSteps graph18_86.1 kids18_86_0 (List.take 13 (List.take 26 (List.take 52 (starPaths graph18_86.1 s18_86_1 0xba9876543210 8)))) (List.take 13 (List.take 26 (List.take 52 maps18_86_0))) = true := by decide +kernel
  private theorem pass18_86_0LLR : allSteps graph18_86.1 kids18_86_0 (List.drop 13 (List.take 26 (List.take 52 (starPaths graph18_86.1 s18_86_1 0xba9876543210 8)))) (List.drop 13 (List.take 26 (List.take 52 maps18_86_0))) = true := by decide +kernel
  private theorem pass18_86_0LL : allSteps graph18_86.1 kids18_86_0 (List.take 26 (List.take 52 (starPaths graph18_86.1 s18_86_1 0xba9876543210 8))) (List.take 26 (List.take 52 maps18_86_0)) = true := divide 13 pass18_86_0LLL pass18_86_0LLR
  private theorem pass18_86_0LRL : allSteps graph18_86.1 kids18_86_0 (List.take 13 (List.drop 26 (List.take 52 (starPaths graph18_86.1 s18_86_1 0xba9876543210 8)))) (List.take 13 (List.drop 26 (List.take 52 maps18_86_0))) = true := by decide +kernel
  private theorem pass18_86_0LRR : allSteps graph18_86.1 kids18_86_0 (List.drop 13 (List.drop 26 (List.take 52 (starPaths graph18_86.1 s18_86_1 0xba9876543210 8)))) (List.drop 13 (List.drop 26 (List.take 52 maps18_86_0))) = true := by decide +kernel
  private theorem pass18_86_0LR : allSteps graph18_86.1 kids18_86_0 (List.drop 26 (List.take 52 (starPaths graph18_86.1 s18_86_1 0xba9876543210 8))) (List.drop 26 (List.take 52 maps18_86_0)) = true := divide 13 pass18_86_0LRL pass18_86_0LRR
  private theorem pass18_86_0L : allSteps graph18_86.1 kids18_86_0 (List.take 52 (starPaths graph18_86.1 s18_86_1 0xba9876543210 8)) (List.take 52 maps18_86_0) = true := divide 26 pass18_86_0LL pass18_86_0LR
  private theorem pass18_86_0RLL : allSteps graph18_86.1 kids18_86_0 (List.take 13 (List.take 26 (List.drop 52 (starPaths graph18_86.1 s18_86_1 0xba9876543210 8)))) (List.take 13 (List.take 26 (List.drop 52 maps18_86_0))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_86_0RLR : allSteps graph18_86.1 kids18_86_0 (List.drop 13 (List.take 26 (List.drop 52 (starPaths graph18_86.1 s18_86_1 0xba9876543210 8)))) (List.drop 13 (List.take 26 (List.drop 52 maps18_86_0))) = true := by decide +kernel
  private theorem pass18_86_0RL : allSteps graph18_86.1 kids18_86_0 (List.take 26 (List.drop 52 (starPaths graph18_86.1 s18_86_1 0xba9876543210 8))) (List.take 26 (List.drop 52 maps18_86_0)) = true := divide 13 pass18_86_0RLL pass18_86_0RLR
  private theorem pass18_86_0RRL : allSteps graph18_86.1 kids18_86_0 (List.take 13 (List.drop 26 (List.drop 52 (starPaths graph18_86.1 s18_86_1 0xba9876543210 8)))) (List.take 13 (List.drop 26 (List.drop 52 maps18_86_0))) = true := by decide +kernel
  private theorem pass18_86_0RRR : allSteps graph18_86.1 kids18_86_0 (List.drop 13 (List.drop 26 (List.drop 52 (starPaths graph18_86.1 s18_86_1 0xba9876543210 8)))) (List.drop 13 (List.drop 26 (List.drop 52 maps18_86_0))) = true := by decide +kernel
  private theorem pass18_86_0RR : allSteps graph18_86.1 kids18_86_0 (List.drop 26 (List.drop 52 (starPaths graph18_86.1 s18_86_1 0xba9876543210 8))) (List.drop 26 (List.drop 52 maps18_86_0)) = true := divide 13 pass18_86_0RRL pass18_86_0RRR
  private theorem pass18_86_0R : allSteps graph18_86.1 kids18_86_0 (List.drop 52 (starPaths graph18_86.1 s18_86_1 0xba9876543210 8)) (List.drop 52 maps18_86_0) = true := divide 26 pass18_86_0RL pass18_86_0RR
  private theorem pass18_86_0 : allSteps graph18_86.1 kids18_86_0 (starPaths graph18_86.1 s18_86_1 0xba9876543210 8) maps18_86_0 = true := divide 52 pass18_86_0L pass18_86_0R
  theorem branch18_86_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_86_0, Remainder graph18_86.1 B m keys) :
      Remainder graph18_86.1 s18_86_1 m keys :=
    reduce 0xba9876543210 8 maps18_86_0 pass18_86_0 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_86_1 : allSteps graph18_86.1 kids18_86_1 (starPaths graph18_86.1 s18_86_2 0xa9876543210b 2) maps18_86_1 = true := by decide +kernel
  theorem branch18_86_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_86_1, Remainder graph18_86.1 B m keys) :
      Remainder graph18_86.1 s18_86_2 m keys :=
    reduce 0xa9876543210b 2 maps18_86_1 pass18_86_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_86 : List Nat := [0x67959a46a45838937a28a25724923619b168147135078056034012,0x67a58946945a38a37929a25724823619b168147135078056034012]
theorem sub18_86 : reps18_86 ⊆ reps18_86 := fun _ h => h
private def u18_86_0x0 := Classify.Keys.row 6 0x19b018027036045123
private def u18_86_0x0x0 := Classify.Keys.row 7 0x19b018027036045123146
private def u18_86_0x0x0x0 := Classify.Keys.row 8 0x19b018027036045123146157
private def u18_86_0x0x0x0x0 := Classify.Keys.row 9 0x19b018027036045123146157248
private def u18_86_0x0x0x0x1 := Classify.Keys.row 9 0x19b018027036045123146157249
private def u18_86_0x0x0x0x2 := Classify.Keys.row 9 0x19b01802703604512314615724a
private def u18_86_0x0x1 := Classify.Keys.row 7 0x19b018027036045123147
private def u18_86_0x0x1x0 := Classify.Keys.row 8 0x19b018027036045123147156
private def u18_86_0x0x1x0x0 := Classify.Keys.row 9 0x19b018027036045123147156258
private def u18_86_0x0x1x0x1 := Classify.Keys.row 9 0x19b018027036045123147156259
private def u18_86_0x0x1x0x2 := Classify.Keys.row 9 0x19b01802703604512314715625a
private def u18_86_0x1 := Classify.Keys.row 6 0x19b018027036045124
private def u18_86_0x1x0 := Classify.Keys.row 7 0x19b018027036045124135
private def u18_86_0x1x1 := Classify.Keys.row 7 0x19b018027036045124137
private def u18_86_0x2 := Classify.Keys.row 6 0x19b018027036045125
private def u18_86_0x2x0 := Classify.Keys.row 7 0x19b018027036045125134
private def u18_86_0x2x1 := Classify.Keys.row 7 0x19b018027036045125137
private def u18_86_0x3 := Classify.Keys.row 6 0x19b018027036045126
private def u18_86_0x3x0 := Classify.Keys.row 7 0x19b018027036045126134
private def u18_86_0x3x1 := Classify.Keys.row 7 0x19b018027036045126147
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_86_0x0x0x0x0 : Remainder graph18_86.1 u18_86_0x0x0x0x0 18 reps18_86 :=
    close reps18_86 [x23,x24,x27,x30,x40,x42,x31,x33,x34,x35,x45,x47,x51,x52,x56,x60] [892852354863064839973186803499008, 946031652490713772713104956981248, 946034040744921070717375971852288, 946031652490713772713104956981249, 892846033131404509989764338188288, 946034040744921070717375971852289] sub18_86 (by decide +kernel)
  private theorem end18_86_0x0x0x0x1 : Remainder graph18_86.1 u18_86_0x0x0x0x1 18 reps18_86 :=
    close reps18_86 [x23,x24,x26,x30,x40,x41,x31,x33,x35,x34,x45,x48,x51,x53,x57,x60] [946032947310476752438595151986688, 892847166517069272949132230033408, 892845009115747490031894532620288, 946030621674849017482954643079169, 946029326855086037625525066006528, 946028233420641719808532083376129] sub18_86 (by decide +kernel)
  private theorem end18_86_0x0x0x0x2 : Remainder graph18_86.1 u18_86_0x0x0x0x2 18 reps18_86 :=
    close reps18_86 [x23,x24,x26,x30,x40,x41,x31,x33,x36,x34,x45,x49,x51,x54,x58,x61] [892850821115169658990498303868928, 946028233420641719808532083376128, 946030621674849017482954643079168, 946032947310476752438595151986689, 892850051823960725417389692715008, 946029326855086037625525066006529] sub18_86 (by decide +kernel)
  private theorem end18_86_0x0x0x0 : Remainder graph18_86.1 u18_86_0x0x0x0 18 reps18_86 := by
    apply split_at [x22]
    have h : ends graph18_86.1 u18_86_0x0x0x0 [x22] = [u18_86_0x0x0x0x0,u18_86_0x0x0x0x1,u18_86_0x0x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_86_0x0x0x0x0,List.forall_mem_cons.mpr ⟨end18_86_0x0x0x0x1,List.forall_mem_cons.mpr ⟨end18_86_0x0x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_86_0x0x0 : Remainder graph18_86.1 u18_86_0x0x0 18 reps18_86 := by
    apply split_at [x14]
    have h : ends graph18_86.1 u18_86_0x0x0 [x14] = [u18_86_0x0x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_86_0x0x0x0,(by simp)⟩
  private theorem end18_86_0x0x1x0x0 : Remainder graph18_86.1 u18_86_0x0x1x0x0 18 reps18_86 :=
    close reps18_86 [x22,x24,x27,x31,x46,x48,x30,x33,x34,x35,x39,x41,x51,x52,x56,x60] [892852372996952134197022403493888, 946031647957241949092274854166528, 946034036211449247162258868666368, 946031647957241949092274854166529, 892846005930573568590239167315968, 946034036211449247162258868666369] sub18_86 (by decide +kernel)
  private theorem end18_86_0x0x1x0x1 : Remainder graph18_86.1 u18_86_0x0x1x0x1 18 reps18_86 :=
    close reps18_86 [x22,x24,x26,x31,x46,x47,x30,x33,x35,x34,x39,x42,x51,x53,x57,x60] [946032942777004928883734740205568, 892847193717900214348657400905728, 892845018182691137141887147081728, 946030626208320841037815054860289, 946029331388557861246355168821248, 946028237954113543363649186562049] sub18_86 (by decide +kernel)
  private theorem end18_86_0x0x1x0x2 : Remainder graph18_86.1 u18_86_0x0x1x0x2 18 reps18_86 :=
    close reps18_86 [x22,x24,x26,x31,x46,x47,x30,x33,x36,x34,x39,x43,x51,x54,x58,x61] [892850812048226011880505689407488, 946028237954113543363649186562048, 946030626208320841037815054860288, 946032942777004928883734740205569, 892850033690073431193554092720128, 946029331388557861246355168821249] sub18_86 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_86_0x0x1x0 : Remainder graph18_86.1 u18_86_0x0x1x0 18 reps18_86 := by
    apply split_at [x23]
    have h : ends graph18_86.1 u18_86_0x0x1x0 [x23] = [u18_86_0x0x1x0x0,u18_86_0x0x1x0x1,u18_86_0x0x1x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_86_0x0x1x0x0,List.forall_mem_cons.mpr ⟨end18_86_0x0x1x0x1,List.forall_mem_cons.mpr ⟨end18_86_0x0x1x0x2,(by simp)⟩⟩⟩
  private theorem end18_86_0x0x1 : Remainder graph18_86.1 u18_86_0x0x1 18 reps18_86 := by
    apply split_at [x14]
    have h : ends graph18_86.1 u18_86_0x0x1 [x14] = [u18_86_0x0x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_86_0x0x1x0,(by simp)⟩
  private theorem end18_86_0x0 : Remainder graph18_86.1 u18_86_0x0 18 reps18_86 := by
    apply split_at [x13]
    have h : ends graph18_86.1 u18_86_0x0 [x13] = [u18_86_0x0x0,u18_86_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_86_0x0x0,List.forall_mem_cons.mpr ⟨end18_86_0x0x1,(by simp)⟩⟩
  private theorem end18_86_0x1x0 : Remainder graph18_86.1 u18_86_0x1x0 18 reps18_86 :=
    close reps18_86 [x15,x21,x23,x24,x26,x27,x30,x33,x34,x35,x39,x40,x41,x42,x45,x46,x47,x48,x52,x53,x56,x57,x60] [892852136406391342418727434354688, 946031941499542524401361726210048, 892846324406969173460123663106048, 946034258068226612378707410812929, 946034258068226612378707410812928, 946031941499542524401361726210049, 946032875624953542477639512752128, 892847093698178107033232274259968, 946029398540609247520511014207488, 946028016097336178081230953381889, 892844790659073992477435163475968, 946030332666020265926637255917569, 892851112390734322460857628786688, 946028016097336178081230953381888, 892849979005069559501489736941568, 946029398540609247520511014207489, 946030332666020265926637255917568, 946032875624953542477639512752129] sub18_86 (by decide +kernel)
  private theorem end18_86_0x1x1 : Remainder graph18_86.1 u18_86_0x1x1 18 reps18_86 :=
    close reps18_86 [x14,x21,x23,x24,x26,x27,x30,x31,x34,x35,x40,x39,x41,x42,x46,x51,x56,x57,x47,x48,x52,x53,x60] [946031864147179534798661032869888, 892852445815843300051075773923328, 892847557812356043673070096252928, 946032798272590553072847892512768, 946028093449699167486792647835648, 892850957686008343650459015610368, 946030410018383255331428876156928, 946032798272590553072847892512769, 892844945363799971287833776652288, 946030410018383255331428876156929, 892849669595617601869141397372928, 946029475892972237123211707547649, 946034180715863622973145716359168, 946031864147179534798661032869889, 946029475892972237123211707547648, 946028093449699167486792647835649, 892845860292791236820285841113088, 946034180715863622973145716359169] sub18_86 (by decide +kernel)
  private theorem end18_86_0x1 : Remainder graph18_86.1 u18_86_0x1 18 reps18_86 := by
    apply split_at [x12]
    have h : ends graph18_86.1 u18_86_0x1 [x12] = [u18_86_0x1x0,u18_86_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_86_0x1x0,List.forall_mem_cons.mpr ⟨end18_86_0x1x1,(by simp)⟩⟩
  private theorem end18_86_0x2x0 : Remainder graph18_86.1 u18_86_0x2x0 18 reps18_86 :=
    close reps18_86 [x15,x21,x22,x24,x26,x27,x31,x33,x34,x35,x39,x40,x41,x42,x45,x46,x47,x48,x52,x53,x56,x57,x60] [892852127339447695308734819893248, 946031936966070700846501314428928, 892846333473912820570116277567488, 946034262601698435933567822594049, 946034262601698435933567822594048, 946031936966070700846501314428929, 946032880158425366032756615938048, 892847111832065401257067874254848, 946029394007137423965393911021568, 946028011563864354460400850567169, 892844772525186698253599563481088, 946030337199492089547467358732289, 892851139591565263860382799659008, 946028011563864354460400850567168, 892849951804238618101964566069248, 946029394007137423965393911021569, 946030337199492089547467358732288, 946032880158425366032756615938049] sub18_86 (by decide +kernel)
  private theorem end18_86_0x2x1 : Remainder graph18_86.1 u18_86_0x2x1 18 reps18_86 :=
    close reps18_86 [x13,x21,x22,x24,x26,x27,x31,x30,x34,x35,x46,x45,x47,x48,x40,x51,x56,x57,x41,x42,x52,x53,x60] [946031859613707711243800621088768, 892852436748899652941083159461888, 892847575946243337896905696247808, 946032802806062376627964995698688, 946028088916227343865962545020928, 892850984886839285049984186482688, 946030414551855078952258978971648, 946032802806062376627964995698689, 892844927229912677063998176657408, 946030414551855078952258978971649, 892849642394786660469616226500608, 946029471359500413568094604361729, 946034185249335446528006128140288, 946031859613707711243800621088769, 946029471359500413568094604361728, 946028088916227343865962545020929, 892845869359734883930278455574528, 946034185249335446528006128140289] sub18_86 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_86_0x2 : Remainder graph18_86.1 u18_86_0x2 18 reps18_86 := by
    apply split_at [x12]
    have h : ends graph18_86.1 u18_86_0x2 [x12] = [u18_86_0x2x0,u18_86_0x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_86_0x2x0,List.forall_mem_cons.mpr ⟨end18_86_0x2x1,(by simp)⟩⟩
  private theorem end18_86_0x3x0 : Remainder graph18_86.1 u18_86_0x3x0 18 reps18_86 :=
    close reps18_86 [x14,x21,x22,x23,x26,x27,x31,x33,x34,x35,x39,x40,x41,x42,x45,x51,x52,x53,x47,x48,x56,x57,x60] [892852200158338861162788190322688, 946031575138350783308313336741888, 946033024662839741844156846440448, 892847475926521230581480569602048, 892851285229347595630336125861888, 946028156068278730205831390035968, 946029249502723048219963371552768, 946028156068278730205831390035969, 892849587709782788777551870722048, 946029249502723048219963371552769, 892846187836130488800162951364608, 946034118097284060122167592091649, 946030699027212007085655336419328, 946033024662839741844156846440449, 946034118097284060122167592091648, 946031575138350783308313336741889, 892844699706295532399546193051648, 946030699027212007085655336419329] sub18_86 (by decide +kernel)
  private theorem end18_86_0x3x1 : Remainder graph18_86.1 u18_86_0x3x1 18 reps18_86 :=
    close reps18_86 [x12,x22,x21,x23,x26,x27,x39,x30,x41,x42,x51,x45,x52,x53,x33,x46,x56,x57,x34,x35,x47,x48,x60] [946031570604878959687483233927168, 892852218292226155386623790317568, 892847503127352171981005740474368, 946033020129367918289296434659328, 946028160601750553760948493221888, 892851276162403948520343511400448, 946030703560683830640515748200448, 946033020129367918289296434659329, 892844708773239179509538807513088, 946030703560683830640515748200449, 892849569575895494553716270727168, 946029254036194871840793474367489, 946034113563812236567050488905728, 946031570604878959687483233927169, 946029254036194871840793474367488, 946028160601750553760948493221889, 892846160635299547400637780492288, 946034113563812236567050488905729] sub18_86 (by decide +kernel)
  private theorem end18_86_0x3 : Remainder graph18_86.1 u18_86_0x3 18 reps18_86 := by
    apply split_at [x13]
    have h : ends graph18_86.1 u18_86_0x3 [x13] = [u18_86_0x3x0,u18_86_0x3x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_86_0x3x0,List.forall_mem_cons.mpr ⟨end18_86_0x3x1,(by simp)⟩⟩
  theorem end18_86_0 : Remainder graph18_86.1 s18_86_0 18 reps18_86 := by
    apply split_at [x11]
    have h : ends graph18_86.1 s18_86_0 [x11] = [u18_86_0x0,u18_86_0x1,u18_86_0x2,u18_86_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_86_0x0,List.forall_mem_cons.mpr ⟨end18_86_0x1,List.forall_mem_cons.mpr ⟨end18_86_0x2,List.forall_mem_cons.mpr ⟨end18_86_0x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_86_0 : Remainder graph18_86.1 s18_86_1 18 reps18_86 := by
    apply branch18_86_0
    unfold kids18_86_0
    exact List.forall_mem_cons.mpr ⟨end18_86_0,(by simp)⟩
  private theorem joined18_86_1 : Remainder graph18_86.1 s18_86_2 18 reps18_86 := by
    apply branch18_86_1
    unfold kids18_86_1
    exact List.forall_mem_cons.mpr ⟨joined18_86_0,(by simp)⟩
end
theorem checked18_86 : Pack.Checked graph18_86.1 18 reps18_86 :=
  Orchard.Stage.finish joined18_86_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_86 : passes 18 reps18_86 = true := by decide +kernel
theorem valid18_86 : ∀ k ∈ reps18_86, Packing (Keys.row 18 k) := sound good18_86
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_86 : List Nat := []
def set18_86_0 : List Pair := (Classify.Pack.Term.reps18_86.drop 0).zip [.s 0x9000000000000010000000004000004040002010a0008051000020204,.s 0x1000002001000000100000200080008001001000617]
set_option maxHeartbeats 4000000 in
private theorem pass18_86_0 : good 18 openCases18_86 set18_86_0 = true := by decide +kernel
def table18_86 := set18_86_0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_86 : Eliminate 18 Classify.Pack.Term.reps18_86 openCases18_86 := by
  exact Audit.Short.finish table18_86 pass18_86_0 (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_86 : List Nat := []
theorem final18_86 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_86 retained18_86 :=
  finish18 _ _ _ screened18_86 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_87 : Certificate := ([(0,7),(0,8),(0,9),(0,10),(0,11),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(5,6)],[0,5,6,1,2,3,4,7,8,9,10,11],2701852,5760)
end Orchard.Orbit
namespace Orchard.Stage
def s18_87_0 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_87_0 : List (List Triple) := []
private def maps18_87_0 : List Nat := []
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_87_0 : allSteps graph18_87.1 kids18_87_0 (starPaths graph18_87.1 s18_87_0 0xba9876543210 6) maps18_87_0 = true := by decide +kernel
  theorem branch18_87_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_87_0, Remainder graph18_87.1 B m keys) :
      Remainder graph18_87.1 s18_87_0 m keys :=
    reduce 0xba9876543210 6 maps18_87_0 pass18_87_0 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_87 : List Nat := []
theorem sub18_87 : reps18_87 ⊆ reps18_87 := fun _ h => h
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxHeartbeats 4000000 in
private theorem joined18_87_0 : Remainder graph18_87.1 s18_87_0 18 reps18_87 := by
  apply branch18_87_0
  unfold kids18_87_0
  exact (by simp)
theorem checked18_87 : Pack.Checked graph18_87.1 18 reps18_87 :=
  Orchard.Stage.finish joined18_87_0
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_87 : passes 18 reps18_87 = true := by decide +kernel
theorem valid18_87 : ∀ k ∈ reps18_87, Packing (Keys.row 18 k) := sound good18_87
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_87 : List Nat := []
theorem screened18_87 : Eliminate 18 Classify.Pack.Term.reps18_87 openCases18_87 := empty
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_87 : List Nat := []
theorem final18_87 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_87 retained18_87 :=
  finish18 _ _ _ screened18_87 (by decide +kernel) K
end Audit.Short
namespace Classify.Site
open Classify.Twelve Classify.Pack.Term
theorem index18_0 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 0) : Pack.Match xs 18 reps18_0 :=
  by_index hp hu he Orchard.Stage.checked18_0 (by decide +kernel)
theorem index18_1 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 1) : Pack.Match xs 18 reps18_1 :=
  by_index hp hu he Orchard.Stage.checked18_1 (by decide +kernel)
theorem index18_2 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 2) : Pack.Match xs 18 reps18_2 :=
  by_index hp hu he Orchard.Stage.checked18_2 (by decide +kernel)
theorem index18_3 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 3) : Pack.Match xs 18 reps18_3 :=
  by_index hp hu he Orchard.Stage.checked18_3 (by decide +kernel)
theorem index18_4 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 4) : Pack.Match xs 18 reps18_4 :=
  by_index hp hu he Orchard.Stage.checked18_4 (by decide +kernel)
theorem index18_5 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 5) : Pack.Match xs 18 reps18_5 :=
  by_index hp hu he Orchard.Stage.checked18_5 (by decide +kernel)
theorem index18_77 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 6) : Pack.Match xs 18 reps18_77 :=
  by_index hp hu he Orchard.Stage.checked18_77 (by decide +kernel)
theorem index18_78 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 7) : Pack.Match xs 18 reps18_78 :=
  by_index hp hu he Orchard.Stage.checked18_78 (by decide +kernel)
theorem index18_79 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 8) : Pack.Match xs 18 reps18_79 :=
  by_index hp hu he Orchard.Stage.checked18_79 (by decide +kernel)
theorem index18_80 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 9) : Pack.Match xs 18 reps18_80 :=
  by_index hp hu he Orchard.Stage.checked18_80 (by decide +kernel)
theorem index18_81 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 10) : Pack.Match xs 18 reps18_81 :=
  by_index hp hu he Orchard.Stage.checked18_81 (by decide +kernel)
theorem index18_82 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 11) : Pack.Match xs 18 reps18_82 :=
  by_index hp hu he Orchard.Stage.checked18_82 (by decide +kernel)
theorem index18_83 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 12) : Pack.Match xs 18 reps18_83 :=
  by_index hp hu he Orchard.Stage.checked18_83 (by decide +kernel)
theorem index18_84 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 13) : Pack.Match xs 18 reps18_84 :=
  by_index hp hu he Orchard.Stage.checked18_84 (by decide +kernel)
theorem index18_85 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 14) : Pack.Match xs 18 reps18_85 :=
  by_index hp hu he Orchard.Stage.checked18_85 (by decide +kernel)
theorem index18_86 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 15) : Pack.Match xs 18 reps18_86 :=
  by_index hp hu he Orchard.Stage.checked18_86 (by decide +kernel)
theorem index18_87 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 16) : Pack.Match xs 18 reps18_87 :=
  by_index hp hu he Orchard.Stage.checked18_87 (by decide +kernel)
end Classify.Site
namespace Classify.Site
open Lean.Grind Classify.Twelve Classify.Pack.Term
set_option maxHeartbeats 5000000 in
theorem group18_C2 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]
    : let V := Fin 12
    ∀ p : V → K × K × K,
    (∀ i j, i ≠ j → ∀ r : K, p i ≠ (r*(p j).1,r*(p j).2.1,r*(p j).2.2)) →
    let D := fun (a b c : K × K × K) =>
      (a.2.1*b.2.2-a.2.2*b.2.1)*c.1+(a.2.2*b.1-a.1*b.2.2)*c.2.1+(a.1*b.2.1-a.2.1*b.1)*c.2.2
    let E := fun i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, D (p i) (p j) (p l) = 0 ↔ l=i ∨ l=j ∨ l=k
    ∀ T : List (V × V × V), T.length = 18 →
    (∀ i j k, (i,j,k) ∈ T ↔ i<j ∧ j<k ∧ E i j k) →
    let U := T.flatMap fun (i,j,k) => [(i,j),(i,k),(j,k)]
    U.Nodup →
    (∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 17 ∧
      ∀ i j : V, i < j → ((0x802010103003b4bfa01804000000002f881e010000000003f30280c000000001f881a030000000003c30e80c000000003e047007000000000b821c81c000000000fca0a020100000003c28e8080400000007d80e0201000000060411860141020001112220a050408000460188442020410012108611080810400444118442020410010300e11080810400 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
        (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) →
    ∃ r ∈ ([0x58947945636935734827826a23b17a16814b12508a06705b024013] : List Nat), ∃ f : V → V, Function.Injective f ∧
    ∀ a : Nat, a < 18 →
      let d := fun b : Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
      E (d 8) (d 4) (d 0) := by
  intro V₀ p np D E T size shape U disj code
  have hp := to_packing p shape disj
  obtain ⟨u,hu,b,hb,he⟩ := code
  have h : Survives p 18 [0x58947945636935734827826a23b17a16814b12508a06705b024013] := by
    have range : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 := by omega
    rcases range with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact result np shape size (index18_0 hp hu he) valid18_0 (Audit.Short.final18_0 K) (by decide +kernel)
    · exact result np shape size (index18_1 hp hu he) valid18_1 (Audit.Short.final18_1 K) (by decide +kernel)
    · exact result np shape size (index18_2 hp hu he) valid18_2 (Audit.Short.final18_2 K) (by decide +kernel)
    · exact result np shape size (index18_3 hp hu he) valid18_3 (Audit.Short.final18_3 K) (by decide +kernel)
    · exact result np shape size (index18_4 hp hu he) valid18_4 (Audit.Short.final18_4 K) (by decide +kernel)
    · exact result np shape size (index18_5 hp hu he) valid18_5 (Audit.Short.final18_5 K) (by decide +kernel)
    · exact result np shape size (index18_77 hp hu he) valid18_77 (Audit.Short.final18_77 K) (by decide +kernel)
    · exact result np shape size (index18_78 hp hu he) valid18_78 (Audit.Short.final18_78 K) (by decide +kernel)
    · exact result np shape size (index18_79 hp hu he) valid18_79 (Audit.Short.final18_79 K) (by decide +kernel)
    · exact result np shape size (index18_80 hp hu he) valid18_80 (Audit.Short.final18_80 K) (by decide +kernel)
    · exact result np shape size (index18_81 hp hu he) valid18_81 (Audit.Short.final18_81 K) (by decide +kernel)
    · exact result np shape size (index18_82 hp hu he) valid18_82 (Audit.Short.final18_82 K) (by decide +kernel)
    · exact result np shape size (index18_83 hp hu he) valid18_83 (Audit.Short.final18_83 K) (by decide +kernel)
    · exact result np shape size (index18_84 hp hu he) valid18_84 (Audit.Short.final18_84 K) (by decide +kernel)
    · exact result np shape size (index18_85 hp hu he) valid18_85 (Audit.Short.final18_85 K) (by decide +kernel)
    · exact result np shape size (index18_86 hp hu he) valid18_86 (Audit.Short.final18_86 K) (by decide +kernel)
    · exact result np shape size (index18_87 hp hu he) valid18_87 (Audit.Short.final18_87 K) (by decide +kernel)
  exact h
end Classify.Site

theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H3_R1.H2 :=
  Classify.Site.group18_C2 ℝ
