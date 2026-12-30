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
  -- Level 18, row 3490, extra triple (1, 7, 10)
  (0x17a,(0x69b68a58b5794673ab34829a25624b23718914513607804a035012,0xb243aa0429918578073472346f4510613250123512350,0x20040000,1,[0xc0000158b])),
  -- Level 18, row 8883, extra triple (0, 8, 11)
  (0x8b,(0x78969a56745939b34826825a24b2371ab15814713607a046035012,0xb1a24a072594578815264607172356f61300123512350,0x20000000,1,[])),
  -- Level 18, row 8911, extra triple (0, 8, 11)
  (0x8b,(0x9ab78946945836835934726725a23b16a15714b12807a056024013,0xb142393546812364027325a67a0716f71500135613560,0x20000000,1,[])),
  -- Level 18, row 8934, extra triple (0, 8, 11)
  (0x8b,(0x9ab78956745936934826a25824723b16815a14b13707a046035012,0xb14239364581625460726a275a0715f71300123512350,0x20000000,1,[]))]

def keys : List Nat := cases.map (fun r => r.2.1)

set_option maxHeartbeats 6000000 in
theorem accepted : cases.all checked = true := by decide +kernel

theorem rejected {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (an : Aniso K)
    (k : Nat) (hk : k ∈ keys) (p : I → V K)
    (hf : Full p (Classify.Keys.row 18 k)) : False :=
  batch an accepted k hk p hf

end Audit.Forced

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


def entries18 : List Entry := [
  -- packing 18, line 8870
  ((0x78969a56745939b3583472ab24823616815a14b12707a046025013,0xb142aa071594578816244607371256f62300132513250,0x6002236a,4,[0x240000139b]), [0x39ba]),
  -- packing 18, line 8921
  ((0x9ab78956745936935834726a24823b16815a14b12707a046025013,0xb14239364581624460736a275a0715f71200132513250,0x20043586,2,[0xc00001789]), [0x26a9])]

def keys18 := entries18.map (fun r => r.1.1)
set_option maxHeartbeats 6000000 in
theorem verified18 : entries18.all (check 18) = true := by decide +kernel
theorem banned18 : ∀ k ∈ keys18, Audit.Cert.Reject 18 k := batch verified18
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
  ∀ k ∈ allKeys, ∀ p : I → V K, Forced.Full p (Classify.Keys.row n k) → k ∈ retained
theorem finish18 (keys retained R : List Nat) (h : Eliminate 18 keys R)
    (cov : R.all (fun k => (retained ++ Products.keys18 ++ Forced.keys).contains k) = true)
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
  · exact False.elim (Products.banned18 k ht K p hyp)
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
def graph18_18 : Certificate := ([(0,6),(0,9),(0,11),(1,7),(1,10),(1,11),(2,8),(3,9),(4,9),(5,10),(6,10),(6,11)],[0,9,1,5,6,7,10,11,2,8,3,4],1601068,8)
end Orchard.Orbit
namespace Orchard.Stage
def s18_18_0 : List Triple := Classify.Keys.row 8 0x1802a03704516929b58979a
def s18_18_1 : List Triple := Classify.Keys.row 8 0x1802a03704516929b57989a
def s18_18_2 : List Triple := Classify.Keys.row 8 0x1802a03704516927959b89a
def s18_18_3 : List Triple := Classify.Keys.row 8 0x1802a0370451692795899ab
def s18_18_4 : List Triple := Classify.Keys.row 8 0x1802a03704516925979b89a
def s18_18_5 : List Triple := Classify.Keys.row 8 0x1802a03704516925979a89b
def s18_18_6 : List Triple := Classify.Keys.row 8 0x1802a0370451692597899ab
def s18_18_7 : List Triple := Classify.Keys.row 8 0x1802a03704515929b68979a
def s18_18_8 : List Triple := Classify.Keys.row 8 0x1802a03704515929b67989a
def s18_18_9 : List Triple := Classify.Keys.row 8 0x1802a03704515926979b89a
def s18_18_10 : List Triple := Classify.Keys.row 8 0x1802a03704515926979a89b
def s18_18_11 : List Triple := Classify.Keys.row 8 0x1802a03704512959b67989a
def s18_18_12 : List Triple := Classify.Keys.row 8 0x1802a03704512956979b89a
def s18_18_13 : List Triple := Classify.Keys.row 8 0x1802a03405716929b58979a
def s18_18_14 : List Triple := Classify.Keys.row 8 0x1802a03405716927959b89a
def s18_18_15 : List Triple := Classify.Keys.row 8 0x1802a0340571692795899ab
def s18_18_16 : List Triple := Classify.Keys.row 8 0x1802a03405716925979b89a
def s18_18_17 : List Triple := Classify.Keys.row 8 0x1802a03405716925979a89b
def s18_18_18 : List Triple := Classify.Keys.row 8 0x1802a0340571692597899ab
def s18_18_19 : List Triple := Classify.Keys.row 8 0x1802a03405715929b68979a
def s18_18_20 : List Triple := Classify.Keys.row 8 0x1802a03405715929b67989a
def s18_18_21 : List Triple := Classify.Keys.row 8 0x1802a03405715926979b89a
def s18_18_22 : List Triple := Classify.Keys.row 8 0x1802a03405715926979a89b
def s18_18_23 : List Triple := Classify.Keys.row 8 0x1802a03405712959b67989a
def s18_18_24 : List Triple := Classify.Keys.row 8 0x1802a03405712956979b89a
def s18_18_25 : List Triple := Classify.Keys.row 4 0x1802703a045
def s18_18_26 : List Triple := Classify.Keys.row 4 0x1802503a047
def s18_18_27 : List Triple := Classify.Keys.row 7 0x1802503407a129136145
def s18_18_28 : List Triple := Classify.Keys.row 7 0x1802503407a124136159
def s18_18_29 : List Triple := Classify.Keys.row 7 0x1802503407a124135169
def s18_18_30 : List Triple := Classify.Keys.row 4 0x1802403a057
def s18_18_31 : List Triple := Classify.Keys.row 4 0x1802403507a
def s18_18_32 : List Triple := Classify.Keys.row 4 0x1502703a048
def s18_18_33 : List Triple := Classify.Keys.row 8 0x1502403807a18929a59b679
def s18_18_34 : List Triple := Classify.Keys.row 8 0x1502403807a18929a56979b
def s18_18_35 : List Triple := Classify.Keys.row 8 0x1502403807a1892795699ab
def s18_18_36 : List Triple := Classify.Keys.row 8 0x1502403807a1892695799ab
def s18_18_37 : List Triple := Classify.Keys.row 8 0x1502403807a1892596799ab
def s18_18_38 : List Triple := Classify.Keys.row 8 0x1502403807a1692795899ab
def s18_18_39 : List Triple := Classify.Keys.row 8 0x1402703a05818929b56979a
def s18_18_40 : List Triple := Classify.Keys.row 8 0x1402703a05818929a59b679
def s18_18_41 : List Triple := Classify.Keys.row 8 0x1402703a05818929a56979b
def s18_18_42 : List Triple := Classify.Keys.row 8 0x1402703a05818926959b79a
def s18_18_43 : List Triple := Classify.Keys.row 8 0x1402703a0581892695799ab
def s18_18_44 : List Triple := Classify.Keys.row 8 0x1402703a0581892596799ab
def s18_18_45 : List Triple := Classify.Keys.row 8 0x1402703a05816929b57989a
def s18_18_46 : List Triple := Classify.Keys.row 8 0x1402703a05816925979b89a
def s18_18_47 : List Triple := Classify.Keys.row 8 0x1402703a05816925979a89b
def s18_18_48 : List Triple := Classify.Keys.row 8 0x1402703a0581692597899ab
def s18_18_49 : List Triple := Classify.Keys.row 8 0x1402703a05815929b68979a
def s18_18_50 : List Triple := Classify.Keys.row 8 0x1402703a05815929b67989a
def s18_18_51 : List Triple := Classify.Keys.row 8 0x1402703a05815926979b89a
def s18_18_52 : List Triple := Classify.Keys.row 8 0x1402703a05815926979a89b
def s18_18_53 : List Triple := Classify.Keys.row 8 0x1402703a05812959b67989a
def s18_18_54 : List Triple := Classify.Keys.row 8 0x1402703a05812956979b89a
def s18_18_55 : List Triple := Classify.Keys.row 4 0x1802a037045
def s18_18_56 : List Triple := Classify.Keys.row 4 0x1802a034057
def s18_18_57 : List Triple := Classify.Keys.row 4 0x1802503407a
def s18_18_58 : List Triple := Classify.Keys.row 4 0x1502403807a
def s18_18_59 : List Triple := Classify.Keys.row 4 0x1402703a058
def s18_18_60 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_18_0 : List (List Triple) := [s18_18_0,s18_18_1,s18_18_2,s18_18_3,s18_18_4,s18_18_5,s18_18_6,s18_18_7,s18_18_8,s18_18_9,s18_18_10,s18_18_11,s18_18_12]
private def maps18_18_0 : List Nat := [494747336446656629774019199500292,494747336446656629774019199500297,494747336446656629774019199500300,494747336446656629774019199500289,494747336446656629774019199500290,494747336446656629774019199500299,494747336446656629774019199500296,494747336446656629774019199500293,494747336446656629774019199500298,946151871999683390547705184124937,494747336446656629774019199500288,946151871999683390547705184124936,494747336446656629774019199500295,494747336446656629774019199500294,946151871999683390547705184124933,946151871999683390547705184124932,494747336446656629774019199500291,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_18_1 : List (List Triple) := [s18_18_13,s18_18_14,s18_18_15,s18_18_16,s18_18_17,s18_18_18,s18_18_19,s18_18_20,s18_18_21,s18_18_22,s18_18_23,s18_18_24]
private def maps18_18_1 : List Nat := [494747336729998618746198918955011,494747336729998618746198918955016,494747336446656629774019199500299,494747336729998618746198918955009,494747336446656629774019199500298,494747336729998618746198918955015,494747336729998618746198918955012,494747336446656629774019199500297,946151871716341401575525464670216,494747336729998618746198918955008,946151871716341401575525464670215,494747336446656629774019199500294,494747336446656629774019199500293,946151871716341401575525464670212,946151871716341401575525464670211,494747336446656629774019199500290,946151871716341401575525464670209,946151871716341401575525464670208]
def kids18_18_2 : List (List Triple) := [s18_18_27,s18_18_28,s18_18_29]
private def maps18_18_2 : List Nat := [946151871716341401575525464670210,946151871716341401575525464670209,946151871999683390547705184124930,946151871999683390547705184124929,946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_18_3 : List (List Triple) := [s18_18_33,s18_18_34,s18_18_35,s18_18_36,s18_18_37,s18_18_38]
private def maps18_18_3 : List Nat := [946033029479653554371227176665090,946033029479653554371227176665089,946033029479653554371227176665091,946033029479653554371227176665092,946033029479653554371227176665088,946033029479653554371227176665093,494866178966686465950497206960130,494747336446656629774019199500293,494866178966686465950497206960132,494747336446656629774019199500291,494747336446656629774019199500290,494747336446656629774019199500292,494866178966686465950497206960131,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,494747336446656629774019199500289,494747336446656629774019199500288]
def kids18_18_4 : List (List Triple) := [s18_18_39,s18_18_40,s18_18_41,s18_18_42,s18_18_43,s18_18_44,s18_18_45,s18_18_46,s18_18_47,s18_18_48,s18_18_49,s18_18_50,s18_18_51,s18_18_52,s18_18_53,s18_18_54]
private def maps18_18_4 : List Nat := [494747336446656629774019199500295,494747336446656629774019199500300,494747336446656629774019199500303,494747336446656629774019199500294,494747336446656629774019199500302,494747336446656629774019199500299,494747336446656629774019199500296,494747336446656629774019199500301,946151871999683390547705184124940,494747336446656629774019199500291,494747336446656629774019199500288,946151871999683390547705184124939,494747336446656629774019199500298,494747336446656629774019199500297,946151871999683390547705184124936,946151871999683390547705184124935,494747336446656629774019199500292,494747336446656629774019199500293,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,494747336446656629774019199500290,494747336446656629774019199500289,946151871999683390547705184124928]
def kids18_18_5 : List (List Triple) := [s18_18_55,s18_18_56,s18_18_25,s18_18_26,s18_18_57,s18_18_30,s18_18_31,s18_18_32,s18_18_58,s18_18_59]
private def maps18_18_5 : List Nat := [946033029762995543343406896119809,946033029762995543343406896119812,946033029479653554371227176665088,946033029762995543343406896119814,946033029479653554371227176665090,946033029762995543343406896119808,946033029479653554371227176665091,946033029479653554371227176665094,946033029479653554371227176665093,946033029762995543343406896119810,946033029762995543343406896119811,946033029762995543343406896119813,494866178966686465950497206960133,494747336729998618746198918955015,494866178966686465950497206960130,494866178966686465950497206960135,946033029479653554371227176665097,494866178966686465950497206960131,946151871716341401575525464670217,494747336729998618746198918955011,494747336729998618746198918955010,494747336729998618746198918955013,494866178683344476978317487505413,494747336446656629774019199500295,494866178683344476978317487505410,494866178683344476978317487505415,946033029762995543343406896119817,494866178683344476978317487505411,494747336446656629774019199500297,494747336446656629774019199500291,494747336446656629774019199500290,494747336446656629774019199500293,494866178683344476978317487505414,946151871716341401575525464670216,946033029479653554371227176665095,494866178966686465950497206960134,494747336446656629774019199500296,946033029762995543343406896119815,494866178966686465950497206960132,946151871716341401575525464670215,946151871999683390547705184124935,494747336729998618746198918955012,494747336729998618746198918955014,494747336446656629774019199500294,946151871716341401575525464670214,946151871716341401575525464670213,946151871999683390547705184124934,946151871999683390547705184124933,946151871716341401575525464670212,946151871716341401575525464670211,946151871999683390547705184124931,946151871716341401575525464670210,946151871999683390547705184124930,494747336446656629774019199500289,946151871716341401575525464670208,494747336446656629774019199500288]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_18_0L : allSteps graph18_18.1 kids18_18_0 (List.take 10 (starPaths graph18_18.1 s18_18_55 0xba8765432109 8)) (List.take 10 maps18_18_0) = true := by decide +kernel
  private theorem pass18_18_0R : allSteps graph18_18.1 kids18_18_0 (List.drop 10 (starPaths graph18_18.1 s18_18_55 0xba8765432109 8)) (List.drop 10 maps18_18_0) = true := by decide +kernel
  private theorem pass18_18_0 : allSteps graph18_18.1 kids18_18_0 (starPaths graph18_18.1 s18_18_55 0xba8765432109 8) maps18_18_0 = true := divide 10 pass18_18_0L pass18_18_0R
  theorem branch18_18_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_18_0, Remainder graph18_18.1 B m keys) :
      Remainder graph18_18.1 s18_18_55 m keys :=
    reduce 0xba8765432109 8 maps18_18_0 pass18_18_0 h
  private theorem pass18_18_1L : allSteps graph18_18.1 kids18_18_1 (List.take 9 (starPaths graph18_18.1 s18_18_56 0xba8765432109 8)) (List.take 9 maps18_18_1) = true := by decide +kernel
  private theorem pass18_18_1R : allSteps graph18_18.1 kids18_18_1 (List.drop 9 (starPaths graph18_18.1 s18_18_56 0xba8765432109 8)) (List.drop 9 maps18_18_1) = true := by decide +kernel
  private theorem pass18_18_1 : allSteps graph18_18.1 kids18_18_1 (starPaths graph18_18.1 s18_18_56 0xba8765432109 8) maps18_18_1 = true := divide 9 pass18_18_1L pass18_18_1R
  theorem branch18_18_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_18_1, Remainder graph18_18.1 B m keys) :
      Remainder graph18_18.1 s18_18_56 m keys :=
    reduce 0xba8765432109 8 maps18_18_1 pass18_18_1 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_18_2 : allSteps graph18_18.1 kids18_18_2 (starPaths graph18_18.1 s18_18_57 0xba9876543201 8) maps18_18_2 = true := by decide +kernel
  theorem branch18_18_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_18_2, Remainder graph18_18.1 B m keys) :
      Remainder graph18_18.1 s18_18_57 m keys :=
    reduce 0xba9876543201 8 maps18_18_2 pass18_18_2 h
  private theorem pass18_18_3L : allSteps graph18_18.1 kids18_18_3 (List.take 9 (starPaths graph18_18.1 s18_18_58 0xba8765432109 8)) (List.take 9 maps18_18_3) = true := by decide +kernel
  private theorem pass18_18_3R : allSteps graph18_18.1 kids18_18_3 (List.drop 9 (starPaths graph18_18.1 s18_18_58 0xba8765432109 8)) (List.drop 9 maps18_18_3) = true := by decide +kernel
  private theorem pass18_18_3 : allSteps graph18_18.1 kids18_18_3 (starPaths graph18_18.1 s18_18_58 0xba8765432109 8) maps18_18_3 = true := divide 9 pass18_18_3L pass18_18_3R
  theorem branch18_18_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_18_3, Remainder graph18_18.1 B m keys) :
      Remainder graph18_18.1 s18_18_58 m keys :=
    reduce 0xba8765432109 8 maps18_18_3 pass18_18_3 h
  private theorem pass18_18_4L : allSteps graph18_18.1 kids18_18_4 (List.take 12 (starPaths graph18_18.1 s18_18_59 0xba8765432109 8)) (List.take 12 maps18_18_4) = true := by decide +kernel
  private theorem pass18_18_4R : allSteps graph18_18.1 kids18_18_4 (List.drop 12 (starPaths graph18_18.1 s18_18_59 0xba8765432109 8)) (List.drop 12 maps18_18_4) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_18_4 : allSteps graph18_18.1 kids18_18_4 (starPaths graph18_18.1 s18_18_59 0xba8765432109 8) maps18_18_4 = true := divide 12 pass18_18_4L pass18_18_4R
  theorem branch18_18_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_18_4, Remainder graph18_18.1 B m keys) :
      Remainder graph18_18.1 s18_18_59 m keys :=
    reduce 0xba8765432109 8 maps18_18_4 pass18_18_4 h
  private theorem pass18_18_5LL : allSteps graph18_18.1 kids18_18_5 (List.take 14 (List.take 28 (starPaths graph18_18.1 s18_18_60 0xba9876543210 8))) (List.take 14 (List.take 28 maps18_18_5)) = true := by decide +kernel
  private theorem pass18_18_5LR : allSteps graph18_18.1 kids18_18_5 (List.drop 14 (List.take 28 (starPaths graph18_18.1 s18_18_60 0xba9876543210 8))) (List.drop 14 (List.take 28 maps18_18_5)) = true := by decide +kernel
  private theorem pass18_18_5L : allSteps graph18_18.1 kids18_18_5 (List.take 28 (starPaths graph18_18.1 s18_18_60 0xba9876543210 8)) (List.take 28 maps18_18_5) = true := divide 14 pass18_18_5LL pass18_18_5LR
  private theorem pass18_18_5RL : allSteps graph18_18.1 kids18_18_5 (List.take 14 (List.drop 28 (starPaths graph18_18.1 s18_18_60 0xba9876543210 8))) (List.take 14 (List.drop 28 maps18_18_5)) = true := by decide +kernel
  private theorem pass18_18_5RR : allSteps graph18_18.1 kids18_18_5 (List.drop 14 (List.drop 28 (starPaths graph18_18.1 s18_18_60 0xba9876543210 8))) (List.drop 14 (List.drop 28 maps18_18_5)) = true := by decide +kernel
  private theorem pass18_18_5R : allSteps graph18_18.1 kids18_18_5 (List.drop 28 (starPaths graph18_18.1 s18_18_60 0xba9876543210 8)) (List.drop 28 maps18_18_5) = true := divide 14 pass18_18_5RL pass18_18_5RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_18_5 : allSteps graph18_18.1 kids18_18_5 (starPaths graph18_18.1 s18_18_60 0xba9876543210 8) maps18_18_5 = true := divide 28 pass18_18_5L pass18_18_5R
  theorem branch18_18_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_18_5, Remainder graph18_18.1 B m keys) :
      Remainder graph18_18.1 s18_18_60 m keys :=
    reduce 0xba9876543210 8 maps18_18_5 pass18_18_5 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_18 : List Nat := [0x89a79b58b5694673ab35734827a24b23616814512907804a025013,0x89a79b56948b46737835b34a2ab25723616814512907a058024013,0x89a79b5694ab47838b35734626725b23a16814512907a058024013,0x9ab78956948a47b38b35734626725b23a16814512907a058024013,0x89a67959b4ab47838b35734627b25623a16814512907a058024013,0x9ab78957b48b46738a35627a26924523b16815913405804a037012,0x89a79b5784ab45638b36726925b24723a16815913407a048035012,0x9ab78958b47b45638a36726925724a23b16815913407a048035012,0x89a79b58b4784563ab36727a26924b23516815913405704a038012,0x89b79a67847b45638a35b2ab26925723415914813605804a037012,0x89b79a67857b45638a34b2ab26924723515914813605804a037012,0x89b79a67847b4563ab35826925b24a23715914813608a057034012,0x89b79a6784ab45637b35826925b24723a15914813608a057034012,0x89a79b67858b45637a34b2ab26924723515914813605704a038012,0x89a79b67858b4563ab34727a26924b23515914813605704a038012,0x89a79b6784ab45638b35726925b24723a15914813607a058034012,0x89b79a56846745b3ab37827b26924a23515914813608a057034012,0x89b79a5684ab46737835b27b26924523a15914813608a057034012,0x89a79b56846745b38b37a2ab26925723415914813607804a035012,0x89b79a56846745b38a37b2ab26925723415914813607804a035012,0x89b79a57b56846738a34b2ab26924523715914813607804a035012,0x89a79b67848b4573ab35627a26925b23415914613805804a037012,0x89a79b56848b4573ab36727a26925b23415914613807804a035012,0x89b79a56747b45838a35b3462ab26923716815912407804a025013,0x89b78a67947b4583ab35629a25b24623716815913405704a038012,0x89b78a67956845b3ab34729a27b24623515914813605704a038012,0x89b78a67956847b3ab34529a25b24623715914813605704a038012,0x89b6795784ab45638a37b29a25b24723616815913407a048035012,0x89b7ab67956845738a34b29a25b24623715914813607804a035012,0x89b7ab67956845b38a34729a25724623b15914813607804a035012,0x89b7ab67947845638a35b29a25724b23616815913405804a037012,0x89b7ab67947845b38a35629a25724623b16815913405804a037012,0x89a67957b56848b3ab34729b27a24523615914613807804a035012,0x89a78b67956845b3ab34729b27a24623515914813605704a038012,0x89a67957b48b4563ab35834729b27a23616815912407804a025013,0x89a67958b47b4563ab35734829b27a23616815912407804a025013,0x89a67958b47b4563ab36835729b27a23415914812607804a025013,0x89a67958b47b4563ab37829b25724a23616815913407a048035012,0x89a78b67956845b3ab34729b25724a23615914613807a048035012,0x89a78b6794ab45636835b34729b25723a15914812607a058024013,0x89a7ab67956845b38b34729b25724623a15914813607804a035012,0x89a7ab67947845b38b35629b25724623a16815913405804a037012,0x89a7ab67956845b38b35734629b24723a15914812607804a025013,0x89a7ab67958b45636835734b29b24723a15914812607804a025013,0x8ab79b68946745b37835634a29a25723b15914812607a058024013,0x8ab79a68956745b37b35834629b24723a15914812607804a025013,0x9ab78a68956747b38b34527925b24623a15914813605804a037012,0x79a78b68946745b3ab35829b25624a23715914813608a057034012,0x9ab78b68946745b38a35727925624a23b15914813607a058034012,0x9ab78a68957b46738b34527925624b23a15914813605804a037012,0x79b78a68958b4673ab34529a25624b23715914813605704a038012,0x9ab78a68958b46737b34527925624b23a15914813605704a038012,0x79a68958b47b4563ab37829b26724a23515914813608a057034012,0x79b78a68958b4563ab34729a26724b23515914813605704a038012,0x8ab79b68956745837a34b29a25b24723615914613807804a035012,0x79b78a68956748b3ab34529a25b24723615914613805804a037012,0x8ab79b68957845b36734a29a25624723b15914613807a048035012,0x8ab79a68957b45836734b29b25624723a15914613807804a035012,0x8ab79a68957b47835634b29b26724523a15914613805804a037012,0x79b78a68948b4573ab35629a26725b23415914613805804a037012,0x89b79a56746845b3ab37827b25924a23616915813408a047035012,0x78959b5674ab46838b37a29a27b24523616915813408a047035012,0x9ab78956746845b38b37a27b25924a23616915813408a047035012,0x9ab78957b48b45637a36826725924a23b16915813408a047035012,0x89a78b57946745b3ab36829b25624a23716915813407a048035012,0x89b6785794ab45638a37b29a25b24723616915813407a048035012,0x89a59b56747b46838b37a2ab27924523616915813407804a035012,0x89a79b56746845b38b37a2ab25924723616915813407804a035012,0x89b79a56746845b38a37b2ab25924723616915813407804a035012,0x89a7ab57946845b38b36729b25624723a16915813407804a035012,0x89a7ab59b46845738b36727925624b23a16915813407804a035012,0x89b7ab57946845b38a36729a25624723b16915813407804a035012,0x89a79b67848b45637a35b2ab25924723616915813405704a038012,0x8ab78959b47b46837a35629a26724523b16915813405704a038012,0x89b79a56846745b3ab37827b25924a23616914813508a057034012,0x9ab67858947b45638b37a27925b24a23616914813508a057034012,0x9ab78956846745b38b37a27b25924a23616914813508a057034012,0x9ab78956847a45b38b36727b25924623a16914813508a057034012,0x79a78b58946745b3ab36829b25624a23716914813508a057034012,0x9ab78b58946745b37a36827925624a23b16914813508a057034012,0x9ab78958b47a45637b36826725924b23a16914813508a057034012,0x9ab78958b47b45637a36826725924a23b16914813508a057034012,0x89a78b59b56846737a34b2ab27924523616914813505704a038012,0x8ab78959b56846737a34b29a27b24523616914813505704a038012,0x8ab78959b56847b37a34629a26724523b16914813505704a038012,0x89a79b67858b45637a34b2ab25924723616914813505704a038012,0x8ab79b67858945637a34b29a25b24723616914813505704a038012,0x89a79b67858b4563ab34727a25924b23616914813505704a038012,0x8ab79a67858945b37b34629b25624723a16914813505704a038012,0x8ab79b67858945b37a34629a25624723b16914813505704a038012,0x89a78b57946745b3ab36829b25624a23716914813507a058034012,0x89a78b57946745b3ab36829b27a25623416914813505804a037012,0x89b78a57946745b3ab36829a27b25623416914813505804a037012,0x89b78a57947b4563ab36829a26725b23416914813505804a037012,0x89b6785794ab45638a37b29a25b24723616914813507a058034012,0x89b79a67857b45638a34b2ab25924723616914813505804a037012,0x89b7ab67857945638a34b29a25b24723616914813505804a037012,0x89a7ab67857945b38b34629b25624723a16914813505804a037012,0x89a7ab67859b45738b34627925624b23a16914813505804a037012,0x89b7ab67857945b38a34629a25624723b16914813505804a037012,0x9ab78958b56746837a34b27b25924a23616914513808a047035012,0x9ab78b58956746837a34b27925b24a23616914513808a047035012,0x79a67858957b48b3ab34629b25624a23716914513808a047035012,0x8ab78959b56846737b34a29a25724b23616914513807a048035012,0x8ab78959b56847b36734a29a25724623b16914513807a048035012,0x89a67858b57947b3ab34629b25624a23716914513807a048035012,0x89a67858b5794ab37b34629b25624723a16914513807a048035012,0x89a79b58b56746837a34b2ab25924723616914513807804a035012,0x8ab79b58956746837a34b29a25b24723616914513807804a035012,0x89a79b58b5674683ab34727a25924b23616914513807804a035012,0x89a58b57947b4683ab36729b27a25623416914513807804a035012,0x89a7ab58b57946836734b29b25624723a16914513807804a035012,0x8ab79a58957b46836734b29b25624723a16914513807804a035012,0x89b78a57947b4683ab35629a26725b23416914513805804a037012,0x89a7ab67857948b35b34629b25624723a16914513805804a037012,0x89a59b56747b46838b37a3452ab27923616915812407804a025013,0x89a7ab57946845b38b35634729b26723a16915812407804a025013,0x89a7ab57948b45636835b34729b26723a16915812407804a025013,0x89a67859b47b45638b35734a2ab27923616914812507a058024013,0x89b6785794ab45638a35b34729a27b23616914812507a058024013,0x89a78b5794ab45636835b34729b26723a16914812507a058024013,0x8ab78959b47b45636835734a29a26723b16914812507a058024013,0x9ab78b57956846738a34b26925b24a23718914513607a048035012,0x9ab57956848b46738a37b27a26925b23418914513607804a035012,0x9ab67857948a45b38b35634727b26923a18914612507a058024013,0x9ab58b57947b46838a36727a26924523b18915613407804a035012,0x9ab78a57948b46736835b27b26924523a18915613405804a037012,0x9ab58b57947b46838a36734527a26923b18915612407804a025013,0x79a78b59b56746838a34b2ab26924723518914513605804a037012,0x79a59b56848b46738a37b2ab26925723418914513607804a035012,0x8ab79a59b56846737b34826925724b23a18914513607804a035012,0x79a59b5684ab47838b36727b26924523a18914613508a057034012,0x8ab79a59b56847836734b27b26924523a18914613505704a038012,0x8ab79a59b56747836834b27b26924523a18914613505804a037012,0x79a59b5784ab46838b36727b26924523a18915613408a047035012,0x8ab79a59b46745837b36826925724b23a18915613407804a035012,0x8ab79a59b46745836835734b27b26923a18915612407804a025013,0x8ab79a59b46845736735834b27b26923a18915612407804a025013,0x8ab79a57b56946836735834b29b24723a18914512607804a025013,0x9ab67856948a47b38b35734627925b23a18914512607a058024013,0x9ab78b56948a46736835734b27925b23a18914512607a058024013,0x79a67858b5694ab37b34829b25724623a18914513608a047035012,0x79b67858b5694ab38a34729a25724623b18914513607a048035012,0x8ab79a67856947b35b34829b25724623a18914513605804a037012,0x79b5785694ab46838b37a29a26725b23418914513608a047035012,0x79b78a58b5694683ab34729a26724b23518914513605704a038012,0x79b6785694ab45838b37a29a25b24723618914613508a057034012,0x9ab67856947b45838b37a27925b24a23618914613508a057034012,0x8ab79b67856945837a34b29a25b24723618914613505704a038012,0x9ab67856948b45738a37b27925b24a23618914613507a058034012,0x79b78a56948b4573ab36829a26725b23418914613505804a037012,0x79b58b5694ab47837a36829a26724523b18914613508a057034012,0x8ab79b56947845b36835734a29a26723b18914612507a058024013,0x79a58b5694ab47837b36829b26724523a18914613508a057034012,0x8ab79a57b56947836834b29b26724523a18914613505804a037012,0x9ab67957846845b38b37a27b25924a23618915613408a047035012,0x9ab67958b46845738a37b27a25924b23618915613407804a035012,0x9ab78b67946845738a35b27a25924b23618915613405804a037012,0x9ab67956847845b38b37a27b25924a23618914613508a057034012,0x9ab78a67948b45736835b27b25924623a18915613405804a037012,0x9ab67957b56848b38a34727a25924623b18914513607804a035012,0x9ab78a67956848b35b34727b25924623a18914513605704a038012,0x78b67959b4ab46838a35634729a25723b18914512607a058024013,0x8ab67959b47b46837835634a29a25723b18914512607a058024013,0x78b67959b4ab45837a36829a25724623b18915613408a047035012,0x8ab67959b47b45837a36829a25724623b18915613407804a035012,0x78b67959b5684ab38a34729a25724623b18914513607a048035012,0x8ab67959b56847b37834a29a25724623b18914513607a048035012,0x7ab67959b56848b38a34729a25724623b18914513607804a035012,0x8ab67959b56847b37a34829a25724623b18914513607804a035012,0x78b67959b4ab45837a36829a25624723b18914613508a057034012,0x78b67959b47a4583ab36829a25624b23718914613508a057034012,0x78b67959b48a4573ab36829a25624b23718914613507a058034012,0x8ab67959b56847837a34b29a27b24523618914613505704a038012,0x8ab67959b56847837a34b29a27b24623518914513605704a038012,0x8ab67959b46845737a35834b29a27b23618915612407804a025013,0x67959b5784ab46838b37a29a27b24523618915613408a047035012,0x67959b5784ab46838b37a29a27b25623418914513608a047035012,0x67959b5684ab47838b37a29a27b24523618914613508a057034012,0x78a67959b48b4573ab36829a27b24623518915613405804a037012,0x78a67959b48b4573ab36829a27b25623418914613505804a037012,0x78a67959b56848b3ab34729a27b24523618914613505704a038012,0x78a67959b56848b3ab34729a27b24623518914513605704a038012,0x67959b56848b47a3ab37829a27b24523618914613508a057034012]
theorem sub18_18 : reps18_18 ⊆ reps18_18 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_18_0 : Remainder graph18_18.1 s18_18_0 18 reps18_18 :=
    close reps18_18 [x14,x11,x12,x61,x65,x36,x23,x24,x25,x21,x45,x50,x52,x56] [946033029479653554371227176665148] sub18_18 (by decide +kernel)
  theorem end18_18_1 : Remainder graph18_18.1 s18_18_1 18 reps18_18 :=
    close reps18_18 [x14,x11,x12,x58,x65,x36,x23,x24,x25,x21] [] sub18_18 (by decide +kernel)
  theorem end18_18_2 : Remainder graph18_18.1 s18_18_2 18 reps18_18 :=
    close reps18_18 [x14,x11,x12,x58,x65,x36,x23,x24,x29,x45,x46,x47,x51,x52,x56,x62] [946033029479653554371227176665149, 494866178966686465950497206960283] sub18_18 (by decide +kernel)
  theorem end18_18_3 : Remainder graph18_18.1 s18_18_3 18 reps18_18 :=
    close reps18_18 [x14,x11,x12,x58,x61,x36,x23,x24,x29,x45,x46,x50,x51,x52,x32,x56,x59,x62,x37] [946033029479653554371227176665150, 946033029479653554371227176665151, 494866178966686465950497206960228, 946033029479653554371227176665188, 494866178966686465950497206960190, 494866178966686465950497206960191] sub18_18 (by decide +kernel)
  theorem end18_18_4 : Remainder graph18_18.1 s18_18_4 18 reps18_18 :=
    close reps18_18 [x14,x11,x58,x65,x24,x25,x29] [] sub18_18 (by decide +kernel)
  theorem end18_18_5 : Remainder graph18_18.1 s18_18_5 18 reps18_18 :=
    close reps18_18 [x14,x11,x61,x65,x24,x25,x29,x45,x46,x47,x32,x56] [946033029479653554371227176665190] sub18_18 (by decide +kernel)
  theorem end18_18_6 : Remainder graph18_18.1 s18_18_6 18 reps18_18 :=
    close reps18_18 [x14,x11,x58,x61,x24,x25,x29,x45,x46,x47,x52,x32,x62,x37] [946033029479653554371227176665189, 494866178966686465950497206960229] sub18_18 (by decide +kernel)
  theorem end18_18_7 : Remainder graph18_18.1 s18_18_7 18 reps18_18 :=
    close reps18_18 [x11,x15,x12,x61,x65,x36,x23,x24,x25,x21,x45,x46,x47,x50,x51,x32] [] sub18_18 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_18_8 : Remainder graph18_18.1 s18_18_8 18 reps18_18 :=
    close reps18_18 [x58,x11,x15,x12,x65,x36,x23,x24,x25,x21,x46,x50,x52,x62] [494866178966686465950497206960262] sub18_18 (by decide +kernel)
  theorem end18_18_9 : Remainder graph18_18.1 s18_18_9 18 reps18_18 :=
    close reps18_18 [x58,x11,x15,x65,x23,x25,x29,x45,x47,x50,x51,x34] [494866178966686465950497206960269] sub18_18 (by decide +kernel)
  theorem end18_18_10 : Remainder graph18_18.1 s18_18_10 18 reps18_18 :=
    close reps18_18 [x11,x15,x61,x65,x23,x25,x29,x45,x46,x47,x50,x51,x52] [] sub18_18 (by decide +kernel)
  theorem end18_18_11 : Remainder graph18_18.1 s18_18_11 18 reps18_18 :=
    close reps18_18 [x14,x15,x12,x58,x65,x36,x23,x24,x25,x29,x21,x45,x46,x47,x52,x56,x62,x34] [494866178966686465950497206960305, 946033029479653554371227176665265, 494866178966686465950497206960304, 494866178966686465950497206960292, 946033029479653554371227176665252, 946033029479653554371227176665264] sub18_18 (by decide +kernel)
  theorem end18_18_12 : Remainder graph18_18.1 s18_18_12 18 reps18_18 :=
    close reps18_18 [x14,x15,x58,x65,x23,x24,x25,x29,x21,x46,x47,x51,x52,x62,x34] [946033029479653554371227176665232, 494866178966686465950497206960272] sub18_18 (by decide +kernel)
  theorem end18_18_13 : Remainder graph18_18.1 s18_18_13 18 reps18_18 :=
    close reps18_18 [x12,x11,x14,x61,x65,x36,x23,x25,x50,x51,x52,x32,x56] [946033029479653554371227176665162, 946033029762995543343406896119882] sub18_18 (by decide +kernel)
  theorem end18_18_14 : Remainder graph18_18.1 s18_18_14 18 reps18_18 :=
    close reps18_18 [x12,x11,x14,x58,x65,x36,x23,x29,x47,x51,x52,x32,x56] [494866178683344476978317487505566, 494866178966686465950497206960286] sub18_18 (by decide +kernel)
  theorem end18_18_15 : Remainder graph18_18.1 s18_18_15 18 reps18_18 :=
    close reps18_18 [x12,x11,x14,x58,x61,x36,x23,x24,x29,x45,x50,x51,x52,x32,x56,x59,x62] [946033029479653554371227176665165, 946033029479653554371227176665168, 946033029479653554371227176665164, 946033029479653554371227176665169, 946033029762995543343406896119884, 946033029762995543343406896119889, 946033029762995543343406896119885, 946033029762995543343406896119888] sub18_18 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_18_16 : Remainder graph18_18.1 s18_18_16 18 reps18_18 :=
    close reps18_18 [x11,x14,x58,x65,x24,x25,x29,x45,x47,x50,x52,x56] [494866178683344476978317487505555, 494866178966686465950497206960275] sub18_18 (by decide +kernel)
  theorem end18_18_17 : Remainder graph18_18.1 s18_18_17 18 reps18_18 :=
    close reps18_18 [x11,x14,x61,x65,x24,x25,x29,x45,x47,x50,x51,x56] [946033029479653554371227176665166, 946033029762995543343406896119886] sub18_18 (by decide +kernel)
  theorem end18_18_18 : Remainder graph18_18.1 s18_18_18 18 reps18_18 :=
    close reps18_18 [x11,x14,x58,x61,x24,x25,x29,x45,x47,x50,x51,x52,x32,x59,x62] [946033029479653554371227176665167, 946033029479653554371227176665163, 946033029762995543343406896119887, 946033029762995543343406896119883] sub18_18 (by decide +kernel)
  theorem end18_18_19 : Remainder graph18_18.1 s18_18_19 18 reps18_18 :=
    close reps18_18 [x12,x11,x15,x61,x65,x36,x23,x24,x25,x45,x47,x50,x31,x51,x56,x59] [946033029479653554371227176665099, 946033029479653554371227176665104, 946033029479653554371227176665100, 946033029479653554371227176665105, 946033029762995543343406896119820, 946033029762995543343406896119825, 946033029762995543343406896119819, 946033029762995543343406896119824] sub18_18 (by decide +kernel)
  theorem end18_18_20 : Remainder graph18_18.1 s18_18_20 18 reps18_18 :=
    close reps18_18 [x12,x11,x15,x58,x65,x36,x23,x24,x25,x47,x50,x31,x52,x56] [494866178966686465950497206960259, 494866178683344476978317487505539] sub18_18 (by decide +kernel)
  theorem end18_18_21 : Remainder graph18_18.1 s18_18_21 18 reps18_18 :=
    close reps18_18 [x11,x15,x58,x65,x23,x25,x45,x47,x31,x51,x62] [494866178966686465950497206960281, 494866178683344476978317487505561] sub18_18 (by decide +kernel)
  theorem end18_18_22 : Remainder graph18_18.1 s18_18_22 18 reps18_18 :=
    close reps18_18 [x11,x15,x61,x65,x23,x25,x45,x47,x50,x31,x51,x56,x59] [946033029479653554371227176665135, 946033029479653554371227176665140, 946033029762995543343406896119855, 946033029762995543343406896119860] sub18_18 (by decide +kernel)
  theorem end18_18_23 : Remainder graph18_18.1 s18_18_23 18 reps18_18 :=
    close reps18_18 [x12,x14,x15,x58,x65,x36,x23,x24,x25,x29,x21,x45,x47,x52,x56,x62] [946033029762995543343406896119978, 946033029762995543343406896119986, 946033029762995543343406896119979, 946033029762995543343406896119991, 946033029479653554371227176665259, 946033029479653554371227176665271, 946033029479653554371227176665258, 946033029479653554371227176665266] sub18_18 (by decide +kernel)
  theorem end18_18_24 : Remainder graph18_18.1 s18_18_24 18 reps18_18 :=
    close reps18_18 [x14,x15,x58,x65,x23,x24,x25,x29,x21,x47,x51,x52,x56,x62] [946033029762995543343406896119954, 946033029762995543343406896119959, 946033029479653554371227176665234, 946033029479653554371227176665239] sub18_18 (by decide +kernel)
end
private def u18_18_25x0 := Classify.Keys.row 5 0x01802703a045124
private def u18_18_25x1 := Classify.Keys.row 5 0x01802703a045134
private def u18_18_25x1x0 := Classify.Keys.row 6 0x01802703a045134125
private def u18_18_25x1x1 := Classify.Keys.row 6 0x01802703a045134126
private def u18_18_25x1x2 := Classify.Keys.row 6 0x01802703a045134129
private def u18_18_25x2 := Classify.Keys.row 5 0x01802703a045146
private def u18_18_25x2x0 := Classify.Keys.row 6 0x01802703a045146123
private def u18_18_25x2x1 := Classify.Keys.row 6 0x01802703a045146135
private def u18_18_26x0 := Classify.Keys.row 5 0x01802503a047129
private def u18_18_26x0x0 := Classify.Keys.row 6 0x01802503a047129134
private def u18_18_26x0x1 := Classify.Keys.row 6 0x01802503a047129135
private def u18_18_26x0x2 := Classify.Keys.row 6 0x01802503a047129136
private def u18_18_26x1 := Classify.Keys.row 5 0x01802503a047159
private def u18_18_26x1x0 := Classify.Keys.row 6 0x01802503a047159123
private def u18_18_26x1x1 := Classify.Keys.row 6 0x01802503a047159124
private def u18_18_26x1x2 := Classify.Keys.row 6 0x01802503a047159126
private def u18_18_26x2 := Classify.Keys.row 5 0x01802503a047169
private def u18_18_30x0 := Classify.Keys.row 5 0x01802403a057134
private def u18_18_30x0x0 := Classify.Keys.row 6 0x01802403a057134125
private def u18_18_30x0x1 := Classify.Keys.row 6 0x01802403a057134126
private def u18_18_30x0x2 := Classify.Keys.row 6 0x01802403a057134129
private def u18_18_30x1 := Classify.Keys.row 5 0x01802403a057145
private def u18_18_30x1x0 := Classify.Keys.row 6 0x01802403a057145123
private def u18_18_30x1x1 := Classify.Keys.row 6 0x01802403a057145136
private def u18_18_30x2 := Classify.Keys.row 5 0x01802403a057146
private def u18_18_30x2x0 := Classify.Keys.row 6 0x01802403a057146123
private def u18_18_30x2x1 := Classify.Keys.row 6 0x01802403a057146135
private def u18_18_31x0 := Classify.Keys.row 5 0x01802403507a123
private def u18_18_31x1 := Classify.Keys.row 5 0x01802403507a134
private def u18_18_31x2 := Classify.Keys.row 5 0x01802403507a136
private def u18_18_32x0 := Classify.Keys.row 5 0x01502703a048124
private def u18_18_32x1 := Classify.Keys.row 5 0x01502703a048134
private def u18_18_32x2 := Classify.Keys.row 5 0x01502703a048146
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_18_25x0 : Remainder graph18_18.1 u18_18_25x0 18 reps18_18 :=
    close reps18_18 [x12,x14,x15,x28,x21,x23,x24,x43,x30,x39,x40,x41,x58,x61,x31,x32,x33,x34,x45,x46,x47,x51,x52,x57,x60] [946033029479653554371227176665195, 946033029479653554371227176665199, 946033029479653554371227176665197, 946033029479653554371227176665198, 946033029479653554371227176665196, 946033029479653554371227176665200, 946033029479653554371227176665120, 946033029479653554371227176665110, 946033029479653554371227176665142, 946033029479653554371227176665145] sub18_18 (by decide +kernel)
  private theorem end18_18_25x1x0 : Remainder graph18_18.1 u18_18_25x1x0 18 reps18_18 :=
    close reps18_18 [x15,x21,x22,x28,x24,x27,x31,x32,x33,x34,x43,x39,x40,x41,x45,x46,x47,x48,x58,x61,x56,x57,x60] [946033029479653554371227176665159, 946033029479653554371227176665156, 946033029479653554371227176665158, 946033029479653554371227176665154, 946033029479653554371227176665155, 946033029479653554371227176665157] sub18_18 (by decide +kernel)
  private theorem end18_18_25x1x1 : Remainder graph18_18.1 u18_18_25x1x1 18 reps18_18 :=
    close reps18_18 [x14,x21,x22,x28,x23,x27,x32,x33,x34,x39,x43,x40,x41,x45] [] sub18_18 (by decide +kernel)
  private theorem end18_18_25x1x2 : Remainder graph18_18.1 u18_18_25x1x2 18 reps18_18 :=
    close reps18_18 [x14,x21,x22,x28,x23,x24,x31,x32,x33,x34,x43,x39,x40,x41,x63,x48,x53,x58,x46] [946033029479653554371227176665223, 946033029479653554371227176665253, 946033029479653554371227176665244, 946033029479653554371227176665213] sub18_18 (by decide +kernel)
  private theorem end18_18_25x1 : Remainder graph18_18.1 u18_18_25x1 18 reps18_18 := by
    apply split_at [x11]
    have h : ends graph18_18.1 u18_18_25x1 [x11] = [u18_18_25x1x0,u18_18_25x1x1,u18_18_25x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_18_25x1x0,List.forall_mem_cons.mpr ⟨end18_18_25x1x1,List.forall_mem_cons.mpr ⟨end18_18_25x1x2,(by simp)⟩⟩⟩
  private theorem end18_18_25x2x0 : Remainder graph18_18.1 u18_18_25x2x0 18 reps18_18 :=
    close reps18_18 [x14,x22,x24,x28,x23,x27,x30,x32,x31,x33,x34,x43,x40,x41,x45,x51,x52,x58,x61,x63,x46,x47,x57,x60] [946033029479653554371227176665117, 946033029479653554371227176665107, 946033029479653554371227176665108, 946033029479653554371227176665116, 946033029479653554371227176665128, 946033029479653554371227176665106] sub18_18 (by decide +kernel)
  private theorem end18_18_25x2x1 : Remainder graph18_18.1 u18_18_25x2x1 18 reps18_18 :=
    close reps18_18 [x11,x30,x32,x21,x33,x34,x43,x22,x40,x41,x45,x23,x46,x47,x48,x24,x51,x52,x28,x58,x61,x63] [946033029479653554371227176665218, 946033029479653554371227176665257, 946033029479653554371227176665256, 946033029479653554371227176665248, 946033029479653554371227176665217, 946033029479653554371227176665211] sub18_18 (by decide +kernel)
  private theorem end18_18_25x2 : Remainder graph18_18.1 u18_18_25x2 18 reps18_18 := by
    apply split_at [x12]
    have h : ends graph18_18.1 u18_18_25x2 [x12] = [u18_18_25x2x0,u18_18_25x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_18_25x2x0,List.forall_mem_cons.mpr ⟨end18_18_25x2x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_18_25 : Remainder graph18_18.1 s18_18_25 18 reps18_18 := by
    apply split_at [x13]
    have h : ends graph18_18.1 s18_18_25 [x13] = [u18_18_25x0,u18_18_25x1,u18_18_25x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_18_25x0,List.forall_mem_cons.mpr ⟨end18_18_25x1,List.forall_mem_cons.mpr ⟨end18_18_25x2,(by simp)⟩⟩⟩
  private theorem end18_18_26x0x0 : Remainder graph18_18.1 u18_18_26x0x0 18 reps18_18 :=
    close reps18_18 [x14,x21,x22,x28,x24,x25,x31,x32,x33,x34,x43,x38,x39,x63,x48,x53,x58,x56] [946033029479653554371227176665245, 946033029479653554371227176665247, 946033029479653554371227176665267, 946033029479653554371227176665214] sub18_18 (by decide +kernel)
  private theorem end18_18_26x0x1 : Remainder graph18_18.1 u18_18_26x0x1 18 reps18_18 :=
    close reps18_18 [x13,x21,x28,x22,x24,x25,x30,x32,x33,x48,x38,x45,x46,x63,x53,x57,x60,x43,x61] [946033029479653554371227176665231, 946033029479653554371227176665216] sub18_18 (by decide +kernel)
  private theorem end18_18_26x0x2 : Remainder graph18_18.1 u18_18_26x0x2 18 reps18_18 :=
    close reps18_18 [x13,x21,x24,x28,x30,x31,x33,x34,x53,x39,x45,x51,x63,x48,x57,x60,x43,x46,x47,x56] [946033029479653554371227176665242, 946033029479653554371227176665221, 946033029479653554371227176665238, 946033029479653554371227176665268] sub18_18 (by decide +kernel)
  private theorem end18_18_26x0 : Remainder graph18_18.1 u18_18_26x0 18 reps18_18 := by
    apply split_at [x12]
    have h : ends graph18_18.1 u18_18_26x0 [x12] = [u18_18_26x0x0,u18_18_26x0x1,u18_18_26x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_18_26x0x0,List.forall_mem_cons.mpr ⟨end18_18_26x0x1,List.forall_mem_cons.mpr ⟨end18_18_26x0x2,(by simp)⟩⟩⟩
  private theorem end18_18_26x1x0 : Remainder graph18_18.1 u18_18_26x1x0 18 reps18_18 :=
    close reps18_18 [x13,x27,x28,x22,x24,x25,x31,x30,x32,x33,x34,x38,x45,x46,x47,x63,x53,x57,x43,x61] [946033029479653554371227176665137, 946033029479653554371227176665134, 946033029479653554371227176665097, 946033029479653554371227176665098] sub18_18 (by decide +kernel)
  private theorem end18_18_26x1x1 : Remainder graph18_18.1 u18_18_26x1x1 18 reps18_18 :=
    close reps18_18 [x12,x27,x28,x21,x24,x38,x43,x30,x39,x31,x45,x46,x47,x63,x53,x57,x60,x58,x33,x51] [946033029479653554371227176665143, 946033029479653554371227176665147, 946033029479653554371227176665146, 946033029479653554371227176665109] sub18_18 (by decide +kernel)
  private theorem end18_18_26x1x2 : Remainder graph18_18.1 u18_18_26x1x2 18 reps18_18 :=
    close reps18_18 [x12,x27,x28,x21,x22,x45,x31,x38,x46,x47,x53,x32,x39,x63,x60,x43,x58,x34,x41] [946033029479653554371227176665093, 946033029479653554371227176665129, 946033029479653554371227176665118, 946033029479653554371227176665119] sub18_18 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_18_26x1 : Remainder graph18_18.1 u18_18_26x1 18 reps18_18 := by
    apply split_at [x11]
    have h : ends graph18_18.1 u18_18_26x1 [x11] = [u18_18_26x1x0,u18_18_26x1x1,u18_18_26x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_18_26x1x0,List.forall_mem_cons.mpr ⟨end18_18_26x1x1,List.forall_mem_cons.mpr ⟨end18_18_26x1x2,(by simp)⟩⟩⟩
  private theorem end18_18_26x2 : Remainder graph18_18.1 u18_18_26x2 18 reps18_18 :=
    close reps18_18 [x11,x12,x13,x24,x32,x39,x45,x51,x63,x27,x48,x57,x60,x28,x43,x58,x61,x21,x22,x25,x30,x31,x33,x34,x38,x41,x46,x47,x56] [946033029479653554371227176665181, 946033029479653554371227176665179, 946033029479653554371227176665180, 946033029479653554371227176665185, 946033029479653554371227176665186, 946033029479653554371227176665187, 946033029479653554371227176665183, 946033029479653554371227176665184, 946033029479653554371227176665201, 946033029479653554371227176665202] sub18_18 (by decide +kernel)
  theorem end18_18_26 : Remainder graph18_18.1 s18_18_26 18 reps18_18 := by
    apply split_at [x18]
    have h : ends graph18_18.1 s18_18_26 [x18] = [u18_18_26x0,u18_18_26x1,u18_18_26x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_18_26x0,List.forall_mem_cons.mpr ⟨end18_18_26x1,List.forall_mem_cons.mpr ⟨end18_18_26x2,(by simp)⟩⟩⟩
  theorem end18_18_27 : Remainder graph18_18.1 s18_18_27 18 reps18_18 :=
    close reps18_18 [x24,x21,x22,x28,x25,x31,x36,x33,x34,x39,x43,x40,x45,x48,x47,x53,x63,x57] [946033029479653554371227176665260, 946033029479653554371227176665237] sub18_18 (by decide +kernel)
  theorem end18_18_28 : Remainder graph18_18.1 s18_18_28 18 reps18_18 :=
    close reps18_18 [x24,x21,x27,x28,x25,x31,x36,x33,x34,x38,x39,x43,x40,x45,x46,x47,x53,x63,x57] [946033029762995543343406896119823, 946033029762995543343406896119856] sub18_18 (by decide +kernel)
  theorem end18_18_29 : Remainder graph18_18.1 s18_18_29 18 reps18_18 :=
    close reps18_18 [x24,x21,x27,x28,x25,x32,x36,x33,x38,x39,x43,x40,x45,x48,x46,x47,x63,x60] [946033029762995543343406896119898, 946033029762995543343406896119902] sub18_18 (by decide +kernel)
  private theorem end18_18_30x0x0 : Remainder graph18_18.1 u18_18_30x0x0 18 reps18_18 :=
    close reps18_18 [x15,x21,x28,x24,x25,x27,x31,x32,x33,x38,x43,x39,x40,x41,x45,x47,x48,x58,x61,x63,x51,x57] [946033029479653554371227176665161, 946033029479653554371227176665160] sub18_18 (by decide +kernel)
  private theorem end18_18_30x0x1 : Remainder graph18_18.1 u18_18_30x0x1 18 reps18_18 :=
    close reps18_18 [x14,x21,x28,x23,x25,x27,x32,x31,x33,x34,x39,x43,x38,x40,x41,x45,x51,x52,x58,x61,x63,x47,x57] [946033029479653554371227176665112, 946033029479653554371227176665096] sub18_18 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_18_30x0x2 : Remainder graph18_18.1 u18_18_30x0x2 18 reps18_18 :=
    close reps18_18 [x14,x21,x28,x23,x24,x31,x32,x33,x43,x38,x39] [] sub18_18 (by decide +kernel)
  private theorem end18_18_30x0 : Remainder graph18_18.1 u18_18_30x0 18 reps18_18 := by
    apply split_at [x11]
    have h : ends graph18_18.1 u18_18_30x0 [x11] = [u18_18_30x0x0,u18_18_30x0x1,u18_18_30x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_18_30x0x0,List.forall_mem_cons.mpr ⟨end18_18_30x0x1,List.forall_mem_cons.mpr ⟨end18_18_30x0x2,(by simp)⟩⟩⟩
  private theorem end18_18_30x1x0 : Remainder graph18_18.1 u18_18_30x1x0 18 reps18_18 :=
    close reps18_18 [x15,x23,x28,x24,x25,x27,x30,x31,x32,x33,x34,x43,x39,x40,x41,x45,x47,x48,x58,x61,x63,x51,x56,x57,x60] [946033029479653554371227176665170, 946033029479653554371227176665172, 946033029479653554371227176665171, 946033029479653554371227176665177, 946033029479653554371227176665176, 946033029479653554371227176665174, 946033029479653554371227176665175, 946033029479653554371227176665173] sub18_18 (by decide +kernel)
  private theorem end18_18_30x1x1 : Remainder graph18_18.1 u18_18_30x1x1 18 reps18_18 :=
    close reps18_18 [x11,x30,x31,x21,x33,x34,x39,x43,x45,x23,x47,x48,x24,x51,x52,x28,x58,x61,x56,x57] [946033029479653554371227176665269, 946033029479653554371227176665236, 946033029479653554371227176665220, 946033029479653554371227176665261] sub18_18 (by decide +kernel)
  private theorem end18_18_30x1 : Remainder graph18_18.1 u18_18_30x1 18 reps18_18 := by
    apply split_at [x12]
    have h : ends graph18_18.1 u18_18_30x1 [x12] = [u18_18_30x1x0,u18_18_30x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_18_30x1x0,List.forall_mem_cons.mpr ⟨end18_18_30x1x1,(by simp)⟩⟩
  private theorem end18_18_30x2x0 : Remainder graph18_18.1 u18_18_30x2x0 18 reps18_18 :=
    close reps18_18 [x14,x24,x28,x23,x25,x27,x30,x32,x31,x33,x34,x43,x38,x40,x41,x45,x51,x52,x58,x61,x63,x47,x56,x57,x60] [946033029479653554371227176665114, 946033029479653554371227176665113, 946033029479653554371227176665121, 946033029479653554371227176665102, 946033029479653554371227176665101, 946033029479653554371227176665139, 946033029479653554371227176665138, 946033029479653554371227176665141] sub18_18 (by decide +kernel)
  private theorem end18_18_30x2x1 : Remainder graph18_18.1 u18_18_30x2x1 18 reps18_18 :=
    close reps18_18 [x11,x30,x32,x21,x33,x34,x38,x43,x45,x23,x47,x48,x24,x51,x52,x28,x61,x63,x56,x57] [946033029479653554371227176665233, 946033029479653554371227176665270, 946033029479653554371227176665249, 946033029479653554371227176665262] sub18_18 (by decide +kernel)
  private theorem end18_18_30x2 : Remainder graph18_18.1 u18_18_30x2 18 reps18_18 := by
    apply split_at [x12]
    have h : ends graph18_18.1 u18_18_30x2 [x12] = [u18_18_30x2x0,u18_18_30x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_18_30x2x0,List.forall_mem_cons.mpr ⟨end18_18_30x2x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_18_30 : Remainder graph18_18.1 s18_18_30 18 reps18_18 := by
    apply split_at [x13]
    have h : ends graph18_18.1 s18_18_30 [x13] = [u18_18_30x0,u18_18_30x1,u18_18_30x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_18_30x0,List.forall_mem_cons.mpr ⟨end18_18_30x1,List.forall_mem_cons.mpr ⟨end18_18_30x2,(by simp)⟩⟩⟩
  private theorem end18_18_31x0 : Remainder graph18_18.1 u18_18_31x0 18 reps18_18 :=
    close reps18_18 [x13,x14,x15,x28,x23,x24,x25,x36,x30,x32,x33,x34,x43,x61,x38,x39,x40,x41,x45,x46,x47,x48,x51,x57,x60] [946033029762995543343406896119914, 946033029762995543343406896119913, 946033029762995543343406896119912, 946033029762995543343406896119911, 946033029762995543343406896119846, 946033029762995543343406896119864] sub18_18 (by decide +kernel)
  private theorem end18_18_31x1 : Remainder graph18_18.1 u18_18_31x1 18 reps18_18 :=
    close reps18_18 [x43,x11,x14,x15,x36,x21,x32,x33,x34,x38,x39,x40,x28,x61,x63,x23,x24,x25,x27,x45,x46,x47,x51,x52,x57,x60] [946033029762995543343406896119872, 946033029762995543343406896119815, 946033029762995543343406896119845, 946033029762995543343406896119873, 946033029762995543343406896119835, 946033029762995543343406896119814] sub18_18 (by decide +kernel)
  private theorem end18_18_31x2 : Remainder graph18_18.1 u18_18_31x2 18 reps18_18 :=
    close reps18_18 [x13,x11,x36,x21,x30,x33,x34,x24,x39,x45,x51,x52,x28,x43,x61,x63,x23,x25,x40,x46,x47,x48,x57] [946033029762995543343406896119974, 946033029762995543343406896119950, 946033029762995543343406896119930, 946033029762995543343406896119975] sub18_18 (by decide +kernel)
  theorem end18_18_31 : Remainder graph18_18.1 s18_18_31 18 reps18_18 := by
    apply split_at [x12]
    have h : ends graph18_18.1 s18_18_31 [x12] = [u18_18_31x0,u18_18_31x1,u18_18_31x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_18_31x0,List.forall_mem_cons.mpr ⟨end18_18_31x1,List.forall_mem_cons.mpr ⟨end18_18_31x2,(by simp)⟩⟩⟩
  private theorem end18_18_32x0 : Remainder graph18_18.1 u18_18_32x0 18 reps18_18 :=
    close reps18_18 [x12,x15,x17,x28,x21,x23,x24,x43,x30,x38,x39,x58,x61,x31,x32,x33,x45,x46,x47,x51,x57,x60] [494747336729998618746198918955147, 494747336729998618746198918955132, 494747336729998618746198918955148, 494747336729998618746198918955011] sub18_18 (by decide +kernel)
  private theorem end18_18_32x1 : Remainder graph18_18.1 u18_18_32x1 18 reps18_18 :=
    close reps18_18 [x11,x15,x17,x21,x31,x32,x33,x34,x43,x22,x38,x39,x40,x28,x58,x61,x63,x23,x24,x27,x45,x46,x47,x48,x51,x57] [494747336729998618746198918955052, 494747336729998618746198918955171, 494747336729998618746198918955129, 494747336729998618746198918955160, 494747336729998618746198918955009, 494747336729998618746198918955126] sub18_18 (by decide +kernel)
  private theorem end18_18_32x2 : Remainder graph18_18.1 u18_18_32x2 18 reps18_18 :=
    close reps18_18 [x11,x12,x17,x43,x22,x30,x38,x40,x24,x32,x45,x51,x52,x28,x58,x61,x63,x21,x23,x27,x31,x33,x34,x46,x47,x48,x56,x57] [494747336729998618746198918955127, 494747336729998618746198918955170, 494747336729998618746198918955128, 494747336729998618746198918955047, 494747336729998618746198918955012, 494747336729998618746198918955010] sub18_18 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_18_32 : Remainder graph18_18.1 s18_18_32 18 reps18_18 := by
    apply split_at [x13]
    have h : ends graph18_18.1 s18_18_32 [x13] = [u18_18_32x0,u18_18_32x1,u18_18_32x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_18_32x0,List.forall_mem_cons.mpr ⟨end18_18_32x1,List.forall_mem_cons.mpr ⟨end18_18_32x2,(by simp)⟩⟩⟩
  theorem end18_18_33 : Remainder graph18_18.1 s18_18_33 18 reps18_18 :=
    close reps18_18 [x11,x15,x12,x61,x65,x36,x23,x24,x25,x29,x45,x46,x47,x31,x52,x32] [] sub18_18 (by decide +kernel)
  theorem end18_18_34 : Remainder graph18_18.1 s18_18_34 18 reps18_18 :=
    close reps18_18 [x11,x15,x12,x61,x65,x36,x23,x24,x25,x29,x46,x47,x31,x52] [] sub18_18 (by decide +kernel)
  theorem end18_18_35 : Remainder graph18_18.1 s18_18_35 18 reps18_18 :=
    close reps18_18 [x28,x11,x12,x61,x23,x46,x47,x31] [] sub18_18 (by decide +kernel)
  theorem end18_18_36 : Remainder graph18_18.1 s18_18_36 18 reps18_18 :=
    close reps18_18 [x11,x15,x28] [] sub18_18 (by decide +kernel)
  theorem end18_18_37 : Remainder graph18_18.1 s18_18_37 18 reps18_18 :=
    close reps18_18 [x28,x11,x12,x61,x25,x45,x46,x47,x50,x52,x32] [] sub18_18 (by decide +kernel)
  theorem end18_18_38 : Remainder graph18_18.1 s18_18_38 18 reps18_18 :=
    close reps18_18 [x11,x17,x28] [] sub18_18 (by decide +kernel)
  theorem end18_18_39 : Remainder graph18_18.1 s18_18_39 18 reps18_18 :=
    close reps18_18 [x28,x11,x14,x15,x61,x23,x24] [] sub18_18 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_18_40 : Remainder graph18_18.1 s18_18_40 18 reps18_18 :=
    close reps18_18 [x29,x11,x14,x15,x58,x61,x65,x23,x24,x45] [] sub18_18 (by decide +kernel)
  theorem end18_18_41 : Remainder graph18_18.1 s18_18_41 18 reps18_18 :=
    close reps18_18 [x14,x11,x15,x58,x61,x65,x23,x24,x29,x21,x46,x50,x51,x52,x62,x34] [494866178966686465950497206960128, 946033029479653554371227176665088] sub18_18 (by decide +kernel)
  theorem end18_18_42 : Remainder graph18_18.1 s18_18_42 18 reps18_18 :=
    close reps18_18 [x11,x14,x15,x28,x61,x23,x29,x21,x45,x46,x31,x51,x52,x32,x56,x59,x62,x34,x37] [494866178966686465950497206960170, 494866178966686465950497206960171, 494866178966686465950497206960163, 494866178966686465950497206960162, 494866178966686465950497206960164] sub18_18 (by decide +kernel)
  theorem end18_18_43 : Remainder graph18_18.1 s18_18_43 18 reps18_18 :=
    close reps18_18 [x28,x11,x14,x15,x58,x23,x29,x45,x50,x31,x51,x52,x59,x62] [494866178966686465950497206960245, 494866178966686465950497206960244] sub18_18 (by decide +kernel)
  theorem end18_18_44 : Remainder graph18_18.1 s18_18_44 18 reps18_18 :=
    close reps18_18 [x28,x11,x14,x58,x24,x29,x45,x46,x52,x33,x62] [494866178966686465950497206960243] sub18_18 (by decide +kernel)
  theorem end18_18_45 : Remainder graph18_18.1 s18_18_45 18 reps18_18 :=
    close reps18_18 [x17,x11,x28,x58,x24,x45,x50,x51,x33,x62] [494866178966686465950497206960255] sub18_18 (by decide +kernel)
  theorem end18_18_46 : Remainder graph18_18.1 s18_18_46 18 reps18_18 :=
    close reps18_18 [x11,x14] [] sub18_18 (by decide +kernel)
  theorem end18_18_47 : Remainder graph18_18.1 s18_18_47 18 reps18_18 :=
    close reps18_18 [x11,x14] [] sub18_18 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_18_48 : Remainder graph18_18.1 s18_18_48 18 reps18_18 :=
    close reps18_18 [x11,x14] [] sub18_18 (by decide +kernel)
  theorem end18_18_49 : Remainder graph18_18.1 s18_18_49 18 reps18_18 :=
    close reps18_18 [x17,x11,x28,x61,x23,x45,x46,x50,x51,x32,x56,x59,x37] [494866178966686465950497206960151, 946033029479653554371227176665111] sub18_18 (by decide +kernel)
  theorem end18_18_50 : Remainder graph18_18.1 s18_18_50 18 reps18_18 :=
    close reps18_18 [x28,x11,x15,x17,x58,x23,x45,x46,x50,x32,x56,x62] [494866178966686465950497206960264, 494866178966686465950497206960265] sub18_18 (by decide +kernel)
  theorem end18_18_51 : Remainder graph18_18.1 s18_18_51 18 reps18_18 :=
    close reps18_18 [x11,x15,x28,x58,x23,x45,x46,x50,x32,x56,x62] [494866178966686465950497206960266] sub18_18 (by decide +kernel)
  theorem end18_18_52 : Remainder graph18_18.1 s18_18_52 18 reps18_18 :=
    close reps18_18 [x11,x15,x28,x61,x23,x45,x46,x50,x51,x32,x56,x59,x37] [494866178966686465950497206960173, 946033029479653554371227176665133] sub18_18 (by decide +kernel)
  theorem end18_18_53 : Remainder graph18_18.1 s18_18_53 18 reps18_18 :=
    close reps18_18 [x14,x15,x17,x28,x58,x23,x24,x29,x21,x45,x46,x52,x32,x56,x62,x37] [494866178966686465950497206960303, 946033029479653554371227176665263] sub18_18 (by decide +kernel)
  theorem end18_18_54 : Remainder graph18_18.1 s18_18_54 18 reps18_18 :=
    close reps18_18 [x14,x15,x28,x58,x23,x24,x46] [] sub18_18 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_18_0 : Remainder graph18_18.1 s18_18_55 18 reps18_18 := by
    apply branch18_18_0
    unfold kids18_18_0
    exact List.forall_mem_cons.mpr ⟨end18_18_0,List.forall_mem_cons.mpr ⟨end18_18_1,List.forall_mem_cons.mpr ⟨end18_18_2,List.forall_mem_cons.mpr ⟨end18_18_3,List.forall_mem_cons.mpr ⟨end18_18_4,List.forall_mem_cons.mpr ⟨end18_18_5,List.forall_mem_cons.mpr ⟨end18_18_6,List.forall_mem_cons.mpr ⟨end18_18_7,List.forall_mem_cons.mpr ⟨end18_18_8,List.forall_mem_cons.mpr ⟨end18_18_9,List.forall_mem_cons.mpr ⟨end18_18_10,List.forall_mem_cons.mpr ⟨end18_18_11,List.forall_mem_cons.mpr ⟨end18_18_12,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_18_1 : Remainder graph18_18.1 s18_18_56 18 reps18_18 := by
    apply branch18_18_1
    unfold kids18_18_1
    exact List.forall_mem_cons.mpr ⟨end18_18_13,List.forall_mem_cons.mpr ⟨end18_18_14,List.forall_mem_cons.mpr ⟨end18_18_15,List.forall_mem_cons.mpr ⟨end18_18_16,List.forall_mem_cons.mpr ⟨end18_18_17,List.forall_mem_cons.mpr ⟨end18_18_18,List.forall_mem_cons.mpr ⟨end18_18_19,List.forall_mem_cons.mpr ⟨end18_18_20,List.forall_mem_cons.mpr ⟨end18_18_21,List.forall_mem_cons.mpr ⟨end18_18_22,List.forall_mem_cons.mpr ⟨end18_18_23,List.forall_mem_cons.mpr ⟨end18_18_24,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_18_2 : Remainder graph18_18.1 s18_18_57 18 reps18_18 := by
    apply branch18_18_2
    unfold kids18_18_2
    exact List.forall_mem_cons.mpr ⟨end18_18_27,List.forall_mem_cons.mpr ⟨end18_18_28,List.forall_mem_cons.mpr ⟨end18_18_29,(by simp)⟩⟩⟩
  private theorem joined18_18_3 : Remainder graph18_18.1 s18_18_58 18 reps18_18 := by
    apply branch18_18_3
    unfold kids18_18_3
    exact List.forall_mem_cons.mpr ⟨end18_18_33,List.forall_mem_cons.mpr ⟨end18_18_34,List.forall_mem_cons.mpr ⟨end18_18_35,List.forall_mem_cons.mpr ⟨end18_18_36,List.forall_mem_cons.mpr ⟨end18_18_37,List.forall_mem_cons.mpr ⟨end18_18_38,(by simp)⟩⟩⟩⟩⟩⟩
  private theorem joined18_18_4 : Remainder graph18_18.1 s18_18_59 18 reps18_18 := by
    apply branch18_18_4
    unfold kids18_18_4
    exact List.forall_mem_cons.mpr ⟨end18_18_39,List.forall_mem_cons.mpr ⟨end18_18_40,List.forall_mem_cons.mpr ⟨end18_18_41,List.forall_mem_cons.mpr ⟨end18_18_42,List.forall_mem_cons.mpr ⟨end18_18_43,List.forall_mem_cons.mpr ⟨end18_18_44,List.forall_mem_cons.mpr ⟨end18_18_45,List.forall_mem_cons.mpr ⟨end18_18_46,List.forall_mem_cons.mpr ⟨end18_18_47,List.forall_mem_cons.mpr ⟨end18_18_48,List.forall_mem_cons.mpr ⟨end18_18_49,List.forall_mem_cons.mpr ⟨end18_18_50,List.forall_mem_cons.mpr ⟨end18_18_51,List.forall_mem_cons.mpr ⟨end18_18_52,List.forall_mem_cons.mpr ⟨end18_18_53,List.forall_mem_cons.mpr ⟨end18_18_54,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_18_5 : Remainder graph18_18.1 s18_18_60 18 reps18_18 := by
    apply branch18_18_5
    unfold kids18_18_5
    exact List.forall_mem_cons.mpr ⟨joined18_18_0,List.forall_mem_cons.mpr ⟨joined18_18_1,List.forall_mem_cons.mpr ⟨end18_18_25,List.forall_mem_cons.mpr ⟨end18_18_26,List.forall_mem_cons.mpr ⟨joined18_18_2,List.forall_mem_cons.mpr ⟨end18_18_30,List.forall_mem_cons.mpr ⟨end18_18_31,List.forall_mem_cons.mpr ⟨end18_18_32,List.forall_mem_cons.mpr ⟨joined18_18_3,List.forall_mem_cons.mpr ⟨joined18_18_4,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_18 : Pack.Checked graph18_18.1 18 reps18_18 :=
  Orchard.Stage.finish joined18_18_5
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_18LLL : passes 18 (((reps18_18.take 92).take 46).take 23) = true := by decide +kernel
  private theorem good18_18LLR : passes 18 (((reps18_18.take 92).take 46).drop 23) = true := by decide +kernel
  private theorem good18_18LL : passes 18 ((reps18_18.take 92).take 46) = true := divide 23 good18_18LLL good18_18LLR
  private theorem good18_18LRL : passes 18 (((reps18_18.take 92).drop 46).take 23) = true := by decide +kernel
  private theorem good18_18LRR : passes 18 (((reps18_18.take 92).drop 46).drop 23) = true := by decide +kernel
  private theorem good18_18LR : passes 18 ((reps18_18.take 92).drop 46) = true := divide 23 good18_18LRL good18_18LRR
  private theorem good18_18L : passes 18 (reps18_18.take 92) = true := divide 46 good18_18LL good18_18LR
  private theorem good18_18RLL : passes 18 (((reps18_18.drop 92).take 46).take 23) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_18RLR : passes 18 (((reps18_18.drop 92).take 46).drop 23) = true := by decide +kernel
  private theorem good18_18RL : passes 18 ((reps18_18.drop 92).take 46) = true := divide 23 good18_18RLL good18_18RLR
  private theorem good18_18RRL : passes 18 (((reps18_18.drop 92).drop 46).take 23) = true := by decide +kernel
  private theorem good18_18RRR : passes 18 (((reps18_18.drop 92).drop 46).drop 23) = true := by decide +kernel
  private theorem good18_18RR : passes 18 ((reps18_18.drop 92).drop 46) = true := divide 23 good18_18RRL good18_18RRR
  private theorem good18_18R : passes 18 (reps18_18.drop 92) = true := divide 46 good18_18RL good18_18RR
  private theorem good18_18 : passes 18 reps18_18 = true := divide 92 good18_18L good18_18R
end
theorem valid18_18 : ∀ k ∈ reps18_18, Packing (Keys.row 18 k) := sound good18_18
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_18 : List Nat := []
def set18_18_0 : List Pair := (Classify.Pack.Term.reps18_18.drop 0).zip [.s 0x400000005000a014401040202000202000004000800000005001100980316,.s 0x400110406000600020002010200110500020900000001001101920149,.s 0x20000000200200180040a0306011a030802020030021502192400050902f901de0616,.s 0xc0c0c000600400041004803200104000803004000000402980500000102010056024c,.s 0x40082140400200085044201860002120220122010010002190c00050801e901d2035d,.s 0x604110806001103820041001100140040090845440610101000d21220010014900126,.s 0x605140109000000210050038205201100040e2020031a1498011400020410000a026c,.a 0xb2347a0724915268041672536f6450f41300123512350 0x81030000 22 [0xc110c0862040602120105a00590001001900040938a,0x30831841281044080404360212c00d20055001c800080100b58b,0x810801789,0x14108019ab]]
def set18_18_8 : List Pair := (Classify.Pack.Term.reps18_18.drop 8).zip [.a 0xb243aa042791526201351346867345f47800385738570 0xa0060000 3 [0x81404840140c0102000458b,0x90408c0000279b,0x11080941000289a],.s 0x30706020100000b0021024807a0025a05c00442039e04820190012a00a000a2207e0543,.s 0x20022004b000200001206000000421126086001a801020a00113a00a0030001060626,.a 0x9152661345120488a035a24b3b2547f23700345734570 0xa0080000 1 [0x90300c0807010003678,0xdc0000179a],.s 0x102020109020301020000000300020006090200f0000408f0011601ca00580154013d,.s 0x300000103020a0103000004800242002001080382000404720016000e02800096016c,.s 0x3020000000b00060006000000060006065002b801900406030001a0030001060203,.s 0x20000010b000201220002000205200006090a0022040208120036000a007800d20524]
def set18_18_16 : List Pair := (Classify.Pack.Term.reps18_18.drop 16).zip [.a 0x9152661374120488a037a24b3b2745f23500345734570 0x40000349 3 [0x1820001568],.s 0x202000303020003010300000000220036013000c201000116011800c20022015e0241,.s 0x90009000200220082020000000402019000000514000602000080010a0148,.a 0x915266137412048807a3725b3b2a45f23400354a354a0 0x100080000 1 [0xda181320808d82014800004568,0x28c0000179a],.s 0x200020202020001020206000200440022008401e200000200010a00b2033000840001,.s 0x2000002020002020202000122002a032000820098020400240100002800a20016046d,.s 0x60009000a0201001003e202000310041201940004052e0104000200120188052f,.s 0x3060600020000010100024e01a00012025100c02029020000a001ca001502a00496061b]
def set18_18_24 : List Pair := (Classify.Pack.Term.reps18_18.drop 24).zip [.s 0xa02020006000902a200030020004400220030094c0100060000ca05040112004e040b,.s 0x12000b00060006000000060006052a023c0900040600020900030001060306,.s 0x3020802110006000500060301004200220004033c080610a0052c0928121205420007,.s 0x14201000003000300010003100000060140000a0012001001ce1142001201080120,.s 0x20a03110000090700061000000a0082050200ba0912021000260104129003020305,.s 0x10000401110100200000040240000009060006100028120606013000b2001201860200,.s 0x200020003010a000002020202004a04400036002800180108010804a6002001d60268,.a 0x915a2681241203423b57b457af58018a3470374a374a0 0x80020125 1 [0x8080a0204800003356,0x441000189b]]
def set18_18_32 : List Pair := (Classify.Pack.Term.reps18_18.drop 32).zip [.s 0x101901081010301020803014011060a06013801240992000c00ee00b403a0410e2303,.s 0x12000b00060006000000060006052a023c0900040600020900030001060306,.s 0x40182100104050814000c04e4045011010200020804110290019402b1003000b6020f,.s 0x2018102051000000c000a0544011611420222023001090099001003b000301010031c,.s 0x1200000280020004030a0000080052004002a202082000000402020381001112a60017,.s 0x8800011200012300020002110a008600020132010805800006000200080194264f,.s 0x410104211210080140020701c005060102008000280c92040c10f222800498019a2249,.s 0x10124008800050020110001000998110000000200048402f12010000800f10116064b]
def set18_18_40 : List Pair := (Classify.Pack.Term.reps18_18.drop 40).zip [.s 0x5000200030001004101420203060a0080002a2012050600e6012c008001120014020e,.a 0x915b2681241203423a57580b4b387af84700374a374a0 0xa0040123 11 [0x90c080202b0403800004356,0x2410001679,0x581000189a],.s 0x10000021101010406000c0816000600040232000208050365093c0335012103ba0100,.s 0x10002010001000406010c01120300000000910012001403e5021803b50130031e060e,.s 0x50000000000050005010e00040120000002022200000000d400020001021001400954,.a 0xb2937a0423915688071472456f4630f61200132513250 0xa01810254 19934950532270059400598 [0x1837506dfae867de140ec2188e15914d742de2418af41085f6501ca5c90ccb0b3591085ea8d6a6472b360ed45a083989fb32f6f1a76995c07c4189b6113bc08d43ca8b25a20a3e3126de08c0a17c7f7a1045c58a116c91cd9dde21a8638d3a17936a95c0c7be1c022027a756adddbdbd2a41f418d01e408dccc3d1134700604613efa6f8049eb29c07ea8228bc0bcff7b1cde5ea592c110c22d27705c94fd392b60190757c1c7f9e8a8a6f81f90480c18e901af57aea469fe02384d3d075543a42b553d700140666a1defe72c1c254d00087079de9e1f718f3c28c900600cd9792ce970073672a04399ce29b5ae62fe2cf6a2c21454f946f96473932375d00100eb7d3c6e198eb0620880070fe28477a4214b9bcf1286206d5d1b4fe379d522393010dabf3c16648a05526483418a54608e968c627aedad850c304dababff04ce0c05c1704180d8367752aeb34a43c7040c5ca60f80c54b15e16a5228e272e8afe8cd44e3f93d0146031f438a8ac7928b7ede0a287bfa2a6878a2f478a5345102229c4e296593eee4b50286012dc7b1891289590dd01870180d5df8dc3df9955e08c30086a1190863a6d637ac0614028d46c0e884d5b638e0308023360130cbe7cdaed511830a32c463b82005e976240a403912a360d54185388504408008d40ad1e32cafe81803040482eefcdd7d09bd59680c205918ec6fe75bea6de60841003d237d3a009099f10a05080432f72a9fc7bd76b792084011f781b628ae8d5a570101002fbe02bd24a380a7b00c081e21ece0a781eb07cb2030407c9fffa8f7cf918a27210206b2a836ca6aaed0b7811410438ad0371347d27ad96020809cb79d12b1a7c1eb8b400c35358,0x186d15cb8b864911f145821007f0f7247fe4f52ffc721062fb280e52e48665859ad086094d4b7ab51bef210cd70428dad1d95f88db0158f57c10c757c1c7f9e8a8a6f81f808c06a6f53f0bbc819307c60452bae7b5e1fe7479f469e822017b2a500a2f1c388b7b800c2a7ca37cb239c991baea00c11fb12c29d5ae7e77eff00508ad17ae58a540e3d2d2802142791472e39f51e4edf010816c4e38c605497d18e080042bc30eb13bf421ff34030820de622209a00bf505a9006183afbca09bd4ffc419e343080fbaba953a45793452be18a23d7fb04d616af3dedb30c40130e327667885894fa488180a477dabe9a8d06a07a0408012dc7b1891289590dd020a009e801a66f5f8968b8510405196231dc1002f4bb12063000636ebbacbf86083a80404102ebb3287be03afc0e21820f8691f7926c0006bfbc0810ab36c6abcf0d65123660208017df015e9251c053d844000c769a5fe31e2c1e289018006e05e23a0312aadf09008001248c5224f64bee3a008200103b173522620ede2d900042145b,0x947ad9e6a2e82515e8e84204dbc5d38a1fc506c4e9020c5f6501ca5c90ccb0b35a10c129a96f56a37de4219ae0851fdab863afddff72fbdc0218eaf838ff3d1514df03f01180d4dea7e177903260f8c08a65decfa5f5aabe49bb9304413a96dbb3797004ee23c801854f946f96473932375d401823f625853ab5cfcefdfe00a5a9aa979da44445371fa00413ab5c4a15a1f6ec41138210751a1f37ceceea431e6400892e0c824f4ae9547c6a81042d44af51499845b214810c3037e7e0bd44e097ec07d06101f75752a748af268a57c3143ce40306ad72ee5f2470188017302b2308b334ecd9c10301af62e090c95d745fb28810025b8f63122512b21ba0414013d0034cdebf12d170a2080a32c463b82005e976240c6007f32641e2135afd08808080d4e49741de95563d3d4304441a88d3efd05f2ca1ca1020106b38f54448c6bd490041040ec5cd489883b78b648008035b5c314c937f0bca604001b8790d036df21a20e221801496f1fd5bbcb9d8a891080074fb9543a0a075c1032020021c5681b89a3e93d6cb40002279a,0x2fb280e52e48665859ac8419d5f071fe7a2a29be07e010c54f946f96473932375d2006480bf8bde6be485dd0880421c9a3ba1c9e95a4bedb8801029f54be96762a75099442080b0fec63044ae695b932184012dc7b1891289590dd01020a32c463b82005e97624061802987170258ab20240844040e4463f6a7802e54cee0182025a911c676331366e50081208c5a51c59920c2df888208017df015e9251c053d844000ee340837dfa79a6ac801800d96127b45a914f3ce010800a68ee3c48b39bae1858820033230f776594444a49c0004128ab],.s 0x200020002060006000602030028000600180020010003000400002e002006180340,.s 0xa0000000b001000020003000005060002009200001002010600020002009e0249]
def set18_18_48 : List Pair := (Classify.Pack.Term.reps18_18.drop 48).zip [.s 0x600000409002800020140042206040402014040420202084211320008006a03d2016c,.s 0x602000600020200000146021200240012035640600000008011000386002200900102,.s 0x80080000a2002002420020200000000321006420601000800030211a6009000960205,.s 0x600080009000000210042000106040000004240420002180200300002111200100029,.s 0xa0008000b00020003000005020002009200000402010a00020002009e044f,.s 0x40009000a00220006024000020004060001b005020c020032000200101110026e,.s 0x20210401d12001080500400010120001000200002200960524022200b40022029a0303,.s 0x120002001100010006000003830004120000f4000018040022020c0800000200540069]
def set18_18_56 : List Pair := (Classify.Pack.Term.reps18_18.drop 56).zip [.s 0x100000000010900040005000100000004060003000000030200d6000604d002080106,.s 0x20006030502000203002700000044001602b6103000060320093201860022011a0106,.a 0x915b2614721203823a455807bb348af84700374a374a0 0x40060000 1 [0x4081400002356,0x80000179a],.s 0x28002052008001020000122004000120400000202040024080800ae00a241420063,.s 0x60006000800090203002302a1002e0030011201000000050001dc00060412008c0301,.s 0x500820301081200c3040000620a0200004092010e00100110101406860000001e0266,.s 0x6051400020003020100610062020011840062010600001030009603020080019c0259,.a 0xb2348a0824916258153670426f6450f41300123512350 0xe1810000 82 [0x11810d90108141109020c942046021054011180094c1043c00c0a37a,0x6c1084420c641106030894305a0208bc206681046030c080089c00e90004b40105c10c0e57b,0x7c1092020060204342091000a901006000d1410408789,0x9020430209481046000c8c108059ab]]
def set18_18_64 : List Pair := (Classify.Pack.Term.reps18_18.drop 64).zip [.a 0xb293aa072491657723466258380415f41300123512350 0x20080126 1 [0xc0000145b,0xc0000189a],.s 0x3014100030200010012000202004801a600c41000000001b800021184001201960003,.s 0x3012100110291050300030006090600a801320918009011dc0414010000040c06,.a 0xb2a38a0437916258071572456f6230f41300123512350 0xe1030000 115 [0x1800c600083020850108b820170102280000c20c1410c0945b,0x1c10c5c008341082c3082400cbc004bc30174102280000c208081100830c0c468,0xc1040179b,0x34108bc1000810c0389a],.s 0x60606000200030201024300a102480060015401060000010001de030601a2019c0341,.a 0xb2938916578071572436f6250a0423f41300123512350 0x160830000 130 [0x8c2002981000245b,0x143430899430712820a520205e3c10613410973020c9a410caa430c1780042f400c2980080c468,0xaa0200eb4100027ab,0x883044d82044402086941045e41080589a],.s 0x600030003001a031205b203000526003610100318048005160602000201120e46,.s 0x300060300000001000210035100440106016c1030001800b0000a0204002201860303]
def set18_18_72 : List Pair := (Classify.Pack.Term.reps18_18.drop 72).zip [.s 0xa0a220081124a003300090682024205a42184000214080108034a0300208000040164,.s 0x8000a0a00005302910203000100120074202001420000000201dc0006201200c80002,.a 0xb273aa082491625201366748581437f13500345734570 0x200a0000 1 [0xc0000145b],.a 0xb2538a08249162781467f705162345f51300123412340 0x140030000 171 [0x155c304cf8209360800900814d43019e88125c101116283368308cf8415220818502001cc5000d37a,0x18704085d041266080008200450808b90c10e42002643000847b,0x2840025ec0008a84082f0411ca10009c10006589,0x33e08255c100029ab],.a 0xb2738a0824916258145670546f6230f51300123412340 0xa0830349 16 [0x20041842040237a,0x800040145b,0x8000401789,0x84000019ab],.s 0x10508000301020013018002060100050000220012045a04a4010000ba0190031a,.s 0xca2109000b0050220000022406050600a040b600061520002621001110011c031a,.s 0x20300040201020210034000200116003001120004012a0196030a00da0598033c]
def set18_18_80 : List Pair := (Classify.Pack.Term.reps18_18.drop 80).zip [.s 0x3050102010001021303830312001001120030001000d8108a010a01c001c60531,.s 0x30003010201002b02120342061a052800320130050601b800a2030805c20192075f,.s 0x1008001300810027000010830206040400aa03020c02100201b011a0038000860067,.s 0x20308000200000022000600100046022400a2002205041030010000a2030200d2046a,.s 0x1000a0a0002010047020600010012007420240242000010c200140006021200ce0001,.s 0x22008910091006000004830206000608a002201100080a0190000c0380008e0444,.s 0x10002000000080021000203010006010000a20020050004c0008000a2010000c6060e,.s 0x2000831008100300040040020001020600013a1102000a012200ae001201880628]
def set18_18_88 : List Pair := (Classify.Pack.Term.reps18_18.drop 88).zip [.s 0x300020103030100030000000000440114012a0032000600fa0026002a01100114034b,.s 0x10a00010500090047000603080002010421220242000204d80234000a020208d20364,.s 0x1000a0001000b001000020002000005060102019200061060012c0008006000de0348,.s 0x50418000302011012001200e000000000002a01c603061062003810860100101e0407,.s 0x10008030101010201020001030020008801020052001611aa002600aa1180005c0364,.s 0x2000a020200280202030100180450009001840500000a00000000008200d80404,.s 0x14b000000020002100000020000000609401018000008180100110a005000d60101,.s 0x300140008b010610020403080a1102050212221102001001ae000e00a20110076b]
def set18_18_96 : List Pair := (Classify.Pack.Term.reps18_18.drop 96).zip [.s 0x2010900000006000400020000000609c0020000000a1803000000030000d80101,.s 0x20006000000060004001000000014008800100000000202100102000209c00042,.s 0x4000000040601020601470011000c0100034220000000008022a400ae00220a0c0302,.s 0x20006000000060004001000000014004802120000000202100102030009c00003,.s 0x30303010000070007011102280010022202020010008402d20106008a0004003f,.s 0xc0012030300300900004441420a2e111242000020090604a600280000030001020605,.s 0x120103002202a2080408040101000a0112020201e800001004021a0086009a41860242,.s 0x1000300000103030100050011000801720200010e0010000a00dc030400c8000c026f]
def set18_18_104 : List Pair := (Classify.Pack.Term.reps18_18.drop 104).zip [.s 0x100000000000100040004000100000000030003000000000600c4000600c200140100,.a 0xb293aa072491657723868041362534f45100123512350 0x20020127 2 [0xc0000158b,0x80000189a],.a 0xb2937a072391657724868041362534f45100123512350 0x20060127 1 [0x80000158b],.s 0x30012031100820903000301810244112400b20006000605a200fa0100038001000349,.s 0x10002010000000006000500030004000602b003020002010002f401a4032001120165,.s 0x10001002900092000608060041020230000222020600000000021008a400b041140041,.s 0x800020200000202200202020000280082013800cc050000040000003621a0009c0605,.s 0x1000600020203020202030010000c011403ba11100006012c007001320020009e0243]
def set18_18_112 : List Pair := (Classify.Pack.Term.reps18_18.drop 112).zip [.s 0x101200006002200005000400020006010002a40040000001040202008600200086034a,.s 0x202080001020302130002020200400418013000d4000400aa010601aa112000cc0265,.a 0xb2935916578051362534f5140a0423f47200123712370 0x200030586 1 [0xc3c1043245482100374104007c080798104414400431dd002145e42108c7f108321c084100f802040b48b,0x8d5208600dd04272e0822000f8104a20208cee81045132004329084214510010ee9f108420c084180f802080c678,0x288082289004110a20210a240108401000218080020c067ab,0xbc800801700037542086ee8100357d48211b10400809c8082003e040288080214400119dd0008a35c104414400431dd002145e42108c7f108321c084100f802041289a],.s 0x8001000a5081403b404060006081800020802063005000218050004a1222109b20210,.a 0xb2938916578071572634f6350a0423f41200132513250 0xa0830000 2 [0x18042b81040245b,0x60432010870031800900015410406468,0x6c000017ab,0x2c1080189a],.s 0x2000000000400140404000600080000020200900000040000020015009001100019,.s 0x2500c206041404010c104404800120002000821239210500682006110800e801ca0158,.s 0x10000000104050001010801820080000002030001000500e101ba008902e000461249]
def set18_18_120 : List Pair := (Classify.Pack.Term.reps18_18.drop 120).zip [.s 0x200021401010000000103041006009c004203100040001100090132004110b000060416,.s 0x101090a0100410024000c000e0112001203420041051412e121b0030902f001400001,.a 0x918266137412045503b2b34783728af24a00487a487a0 0x400c0000 1 [0x21804280830003568,0x106020804080800004579,0x188050c06100c100049ab],.s 0x110241003001110a9301000400080009184100080808c604b800200ca2003000020609,.a 0x918266143513025580b4b2738f8a403a2470247a247a0 0xc0020000 26 [0x80800c00002579,0x30401a040100404e1811400005678,0x81004c100029ab],.s 0x303020021000300210113035102160542000401660cc0012a01cc0a060132019c0642,.a 0xb2735918268053661574f5240a0423f41300123712370 0x240830378 12996 [0x79203101dd68618f15d0c21be7e10ad47a820cf8ed84102e3f08428a500890db1c10cf55a82157eb804180c42102707103040e3d8028f8060034d77c00467e9c01000ee84400102087036fc10c034101243614823847c704601acc09003414020003180386e66006358d408a822940041d48b,0xf24860a694a0811cd5a08038014200dd3f820859f40c0034220020077021411aa82281f3800404e1608802220014016f842006f100313b4808603d5420c3c9c80108d04042018881041c9e000014579,0xf240a183bad14216542208169dc409c3298610e44f0c5491201882117830c2ceb881dc9dd081e62501824da4420d51c2880ac473084cf87c1047d9602142cfa8a0a5fcb0422487a08a4ba0811076e0021801dd1070020420c02ca032012198630400c08601a0811202b1c22038d3843812200c70c2c408e0018c1200e6e82300d050490246420a4c2901042478a,0x1a7f01027a2b0100fccb820a75ad0801501400203414114026f00200d040050282408811eb400c35a602180de50020abba084191740000e9ab],.s 0x2002210a00000500040306080200010011001008090008095400210201099a0453]
def set18_18_128 : List Pair := (Classify.Pack.Term.reps18_18.drop 128).zip [.s 0x92001202820107200400802206090200d801ac00020012023010080022119c0424,.a 0xb2a37a0438918268075672546f6130451230123512350 0x100040000 38 [0x3e8603982000248b,0x7e18067080740201300000459b,0x7e1814c080748201340000479a],.s 0x7030003000001000302060290000601200072206000e4003a010602820022001c0208,.a 0xb2738a0823918268475670536f6140513240123412340 0x60040000 4 [0x204028301c502c200044ab,0x34103c0000259b,0x3030142000279a],.s 0x200040001000102050123001302220300000a10200006002a01bc01a8001003d4044a,.a 0x91826614831203558024847abb2734f23a00374a374a0 0x180040126 1052 [0x45e50007f24036c9000c3470020430125c1405e20802c4c30008567,0x45e2001b00c012f04006041000459b,0x145a1804f808041b0201bbc0000479a],.a 0xb2738a0823918268465770436f6150413520123512350 0x20000476 1 [0xc0000159b],.s 0x200040602010200020240012303040100007410200208003a000400b2003220aa0666]
def set18_18_136 : List Pair := (Classify.Pack.Term.reps18_18.drop 136).zip [.s 0x4000c0005002500040024050600030000100004000001018e0024001000020154,.s 0x40004000400050010002e0532003602020301300002090221011406a4003001a6101a,.s 0x1030602150581000009200110030609020181105000e402b800280285002028920654,.s 0xc0000000600400041004803200006060a030040000600029805000001020109521348,.s 0x406000200040001010001040036002802120200010000090412000100b9005c064c,.s 0x6009311000000000012420301030a08a4001e10100080001009180002000200082048,.s 0x12008100220a0309440042030a0846001800820a40418000000300030211082101,.s 0x22002200c111011005030400060048092609060030010600ba013a02280000028a130a]
def set18_18_144 : List Pair := (Classify.Pack.Term.reps18_18.drop 144).zip [.s 0x20321001209c00600020200500048002210c20906053000300506004200181111,.s 0x1440003032208040006004021020020030001b228420580022600020002135a206c,.a 0xb2538a0829918568456770524f5130614230123412340 0x40040578 1 [0x2100a100c1000337a,0x6080c0000279b],.s 0x15103020400090000211020010a010000000820002404320094120a09f0080c0a0c,.s 0x20000001003090a24000200020042002200060124050600220220090a000002c81002,.a 0x91827614231203524a5bb3748a0738f74500345834580 0x80080000 1 [0x20200800002569,0x10281110050601c20004678,0x20801c300029ab],.s 0x8000300020213020000020008010a008200d80002000a013604041180005c0465,.s 0x30003000200020000000000040004003401060002000201b40002000201d8006f]
def set18_18_152 : List Pair := (Classify.Pack.Term.reps18_18.drop 152).zip [.s 0x80a0a0309000d01700008010820120012034300510005042904b8030902c101dc0217,.s 0x11200820202020200020a0109000012009400800080010004100080001200942143,.s 0x3030a021203810120000300020956098201a0007205e6002a00220006110000963500,.s 0x3000900430029002205000800000c00a40040000405c8052a10060804094209081266,.a 0x91825615231203424b7ab3758807a3f74500354a354a0 0x1c0060000 1 [0x18823810e70603e078a076bc1007d6e18032b820006468,0xc4108031780801cfc00003679,0x621140243820015bc300039ab],.s 0x30102030a0229010803010202002c00760056003605e0010a0046058e010200861269,.a 0x91825614231203524a7bb3845a0837f84700345734570 0x60060000 18 [0xc2018102c00003568,0xc2008102c000039ab],.s 0x3010003050109000200290403000a00b2000c004003e8032202800780002009121242]
def set18_18_160 : List Pair := (Classify.Pack.Term.reps18_18.drop 160).zip [.s 0x500120010008309000140004202040926002a400003c41130010400060332019c1366,.s 0x21012001d1100001050104020010000800000e000000e20382012000a8001202ca010f,.a 0xb234aa072991867805467253461235f51400132413240 0x20060137 1 [0x80000138a],.s 0x20081120712050010040a21020002004203010674010500b9012c000802f10814024d,.s 0x20000000a00080260020000010048005000040014050001020010050000d201161215,.s 0x70041030a0209002010130041114605040020217405c0002a00d8008001320102326e,.s 0x40000008101000805010001500908014201021200004440a801160380025a010e236e,.s 0x40093120300031207020702220006091209282256000600ba002e000000d200000300]
def set18_18_168 : List Pair := (Classify.Pack.Term.reps18_18.drop 168).zip [.s 0x400120000002302060142015203060914002a12220a40010a0104038003300016230c,.s 0x200120000002302000004001200440812002a003009000000010403860322011c100e,.s 0x202000001000201020000000000040104003a01120002000200b6000200b800d00264,.s 0x202060002020800400000002300420124000608f6030001000104050a05fa00441310,.s 0x8000300810100001108010000090000221000000a0046002841b20088045201922001,.s 0x80003000300000001000222010006000001a200280006002801a20006210002c00103,.s 0x3020100020002030000020006001000a6000401b2010400060002000e0165,.s 0x8020a00000125000902060100211200220203022004000410008800b522300014030f]
def set18_18_176 : List Pair := (Classify.Pack.Term.reps18_18.drop 176).zip [.a 0xb2738a08299186784657f704161523413520123512350 0xc0000129 42 [0xa0802608014000034ab,0x15080ac081740000359b],.s 0x32200a3000203030922022200600248001000da098401280010030001c21102111e,.a 0xb2738a08299186784756f705161423513240123412340 0x20000349 2 [0xc0000159b],.a 0xb273aa042991867805366152452374f41300123712370 0x800004ab 1 [0x100808820200000348b,0x404012180d08080201c0000578a],.s 0x200030300030002010000000300200060002a00120086002a00220002000200560066,.a 0xb273aa042991867705344615262385f51300123812380 0xe0080000 4 [0x120201c4101180000359b,0x905024c403b8302242000478a],.s 0x10001811191008309010800020009021000000a413400e21090002400ae00800156206a,.s 0x1200a0082200a2040000010044000010aa000009000000011805820100414a1013]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_18_0 : good 18 openCases18_18 set18_18_0 = true := by decide +kernel
  private theorem pass18_18_8 : good 18 openCases18_18 set18_18_8 = true := by decide +kernel
  private theorem pass18_18_16 : good 18 openCases18_18 set18_18_16 = true := by decide +kernel
  private theorem pass18_18_24 : good 18 openCases18_18 set18_18_24 = true := by decide +kernel
  private theorem pass18_18_32 : good 18 openCases18_18 set18_18_32 = true := by decide +kernel
  private theorem pass18_18_40 : good 18 openCases18_18 set18_18_40 = true := by decide +kernel
  private theorem pass18_18_48 : good 18 openCases18_18 set18_18_48 = true := by decide +kernel
  private theorem pass18_18_56 : good 18 openCases18_18 set18_18_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_18_64 : good 18 openCases18_18 set18_18_64 = true := by decide +kernel
  private theorem pass18_18_72 : good 18 openCases18_18 set18_18_72 = true := by decide +kernel
  private theorem pass18_18_80 : good 18 openCases18_18 set18_18_80 = true := by decide +kernel
  private theorem pass18_18_88 : good 18 openCases18_18 set18_18_88 = true := by decide +kernel
  private theorem pass18_18_96 : good 18 openCases18_18 set18_18_96 = true := by decide +kernel
  private theorem pass18_18_104 : good 18 openCases18_18 set18_18_104 = true := by decide +kernel
  private theorem pass18_18_112 : good 18 openCases18_18 set18_18_112 = true := by decide +kernel
  private theorem pass18_18_120 : good 18 openCases18_18 set18_18_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_18_128 : good 18 openCases18_18 set18_18_128 = true := by decide +kernel
  private theorem pass18_18_136 : good 18 openCases18_18 set18_18_136 = true := by decide +kernel
  private theorem pass18_18_144 : good 18 openCases18_18 set18_18_144 = true := by decide +kernel
  private theorem pass18_18_152 : good 18 openCases18_18 set18_18_152 = true := by decide +kernel
  private theorem pass18_18_160 : good 18 openCases18_18 set18_18_160 = true := by decide +kernel
  private theorem pass18_18_168 : good 18 openCases18_18 set18_18_168 = true := by decide +kernel
  private theorem pass18_18_176 : good 18 openCases18_18 set18_18_176 = true := by decide +kernel
end
def table18_18 := set18_18_0 ++ set18_18_8 ++ set18_18_16 ++ set18_18_24 ++ set18_18_32 ++ set18_18_40 ++ set18_18_48 ++ set18_18_56 ++ set18_18_64 ++ set18_18_72 ++ set18_18_80 ++ set18_18_88 ++ set18_18_96 ++ set18_18_104 ++ set18_18_112 ++ set18_18_120 ++ set18_18_128 ++ set18_18_136 ++ set18_18_144 ++ set18_18_152 ++ set18_18_160 ++ set18_18_168 ++ set18_18_176
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_18 : Eliminate 18 Classify.Pack.Term.reps18_18 openCases18_18 := by
  exact Audit.Short.finish table18_18 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_18_0 pass18_18_8) pass18_18_16) pass18_18_24) pass18_18_32) pass18_18_40) pass18_18_48) pass18_18_56) pass18_18_64) pass18_18_72) pass18_18_80) pass18_18_88) pass18_18_96) pass18_18_104) pass18_18_112) pass18_18_120) pass18_18_128) pass18_18_136) pass18_18_144) pass18_18_152) pass18_18_160) pass18_18_168) pass18_18_176) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_18 : List Nat := []
theorem final18_18 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_18 retained18_18 :=
  finish18 _ _ _ screened18_18 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_19 : Certificate := ([(0,6),(0,9),(0,11),(1,7),(1,10),(1,11),(2,8),(3,9),(4,9),(5,10),(7,10),(7,11)],[0,5,6,9,10,11,1,7,2,8,3,4],1840684,8)
end Orchard.Orbit
namespace Orchard.Stage
def s18_19_0 : List Triple := Classify.Keys.row 4 0x1802a037045
def s18_19_1 : List Triple := Classify.Keys.row 7 0x1802a034057129136145
def s18_19_2 : List Triple := Classify.Keys.row 7 0x1802a034057124136159
def s18_19_3 : List Triple := Classify.Keys.row 7 0x1802a034057124135169
def s18_19_4 : List Triple := Classify.Keys.row 7 0x1802703a0452ab48a69a
def s18_19_5 : List Triple := Classify.Keys.row 7 0x1802703a0452ab46a89a
def s18_19_6 : List Triple := Classify.Keys.row 7 0x1802703a04529a4ab68a
def s18_19_7 : List Triple := Classify.Keys.row 7 0x1802703a04529a48a6ab
def s18_19_8 : List Triple := Classify.Keys.row 7 0x1802703a04526a48a9ab
def s18_19_9 : List Triple := Classify.Keys.row 4 0x1802503a047
def s18_19_10 : List Triple := Classify.Keys.row 4 0x1802403a057
def s18_19_11 : List Triple := Classify.Keys.row 4 0x1502a038047
def s18_19_12 : List Triple := Classify.Keys.row 7 0x1402a0370583ab48a69a
def s18_19_13 : List Triple := Classify.Keys.row 7 0x1402a0370583ab46a89a
def s18_19_14 : List Triple := Classify.Keys.row 7 0x1402a03705838a46a9ab
def s18_19_15 : List Triple := Classify.Keys.row 7 0x1402a03705834a6ab89a
def s18_19_16 : List Triple := Classify.Keys.row 7 0x1402a03705834a69a8ab
def s18_19_17 : List Triple := Classify.Keys.row 7 0x1402a03705834a68a9ab
def s18_19_18 : List Triple := Classify.Keys.row 4 0x1802a034057
def s18_19_19 : List Triple := Classify.Keys.row 4 0x1802703a045
def s18_19_20 : List Triple := Classify.Keys.row 4 0x1402a037058
def s18_19_21 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_19_0 : List (List Triple) := [s18_19_1,s18_19_2,s18_19_3]
private def maps18_19_0 : List Nat := [946151871716341401575525464670210,946151871716341401575525464670209,946151871999683390547705184124930,946151871999683390547705184124929,946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_19_1 : List (List Triple) := [s18_19_4,s18_19_5,s18_19_6,s18_19_7,s18_19_8]
private def maps18_19_1 : List Nat := [946025602123202552893138253119492,946025602123202552893138253119488,946025602123202552893138253119491,946151871999683390547705184124932,946025602123202552893138253119490,946025602123202552893138253119489,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_19_2 : List (List Triple) := [s18_19_12,s18_19_13,s18_19_14,s18_19_15,s18_19_16,s18_19_17]
private def maps18_19_2 : List Nat := [946144444076548411125256821669893,946144444076548411125256821669892,946144444076548411125256821669891,946144444076548411125256821669890,946144444076548411125256821669889,946151871999683390547705184124930,946144444076548411125256821669888,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_19_3 : List (List Triple) := [s18_19_0,s18_19_18,s18_19_19,s18_19_9,s18_19_10,s18_19_11,s18_19_20]
private def maps18_19_3 : List Nat := [946033029762995543343406896119809,946033029479653554371227176665088,946144444076548411125256821669890,946033029762995543343406896119808,946033029479653554371227176665091,946033029479653554371227176665092,946144444359890400097436541124610,946033029762995543343406896119811,946033029762995543343406896119812,946025601839860563920958533664773,946033029479653554371227176665094,946144444076548411125256821669891,946025602123202552893138253119488,946025601839860563920958533664771,946144444359890400097436541124608,946151871716341401575525464670214,946144444076548411125256821669893,946025602123202552893138253119493,946033029762995543343406896119814,946144444359890400097436541124611,946025601839860563920958533664768,946025602123202552893138253119491,946144444076548411125256821669888,946144444076548411125256821669894,946144444359890400097436541124613,946033029762995543343406896119813,946144444076548411125256821669892,946033029479653554371227176665093,946144444359890400097436541124612,946025602123202552893138253119489,946025601839860563920958533664772,946025602123202552893138253119492,946144444359890400097436541124609,946151871716341401575525464670213,946151871999683390547705184124933,946151871716341401575525464670212,946151871999683390547705184124932,946151871716341401575525464670211,946151871999683390547705184124931,946151871716341401575525464670210,946025602123202552893138253119490,946151871716341401575525464670209,946151871716341401575525464670208,946151871999683390547705184124928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_19_0 : allSteps graph18_19.1 kids18_19_0 (starPaths graph18_19.1 s18_19_18 0xba9876543201 8) maps18_19_0 = true := by decide +kernel
  theorem branch18_19_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_19_0, Remainder graph18_19.1 B m keys) :
      Remainder graph18_19.1 s18_19_18 m keys :=
    reduce 0xba9876543201 8 maps18_19_0 pass18_19_0 h
  private theorem pass18_19_1 : allSteps graph18_19.1 kids18_19_1 (starPaths graph18_19.1 s18_19_19 0xb9876543210a 8) maps18_19_1 = true := by decide +kernel
  theorem branch18_19_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_19_1, Remainder graph18_19.1 B m keys) :
      Remainder graph18_19.1 s18_19_19 m keys :=
    reduce 0xb9876543210a 8 maps18_19_1 pass18_19_1 h
  private theorem pass18_19_2 : allSteps graph18_19.1 kids18_19_2 (starPaths graph18_19.1 s18_19_20 0xb9876543210a 8) maps18_19_2 = true := by decide +kernel
  theorem branch18_19_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_19_2, Remainder graph18_19.1 B m keys) :
      Remainder graph18_19.1 s18_19_20 m keys :=
    reduce 0xb9876543210a 8 maps18_19_2 pass18_19_2 h
  private theorem pass18_19_3LL : allSteps graph18_19.1 kids18_19_3 (List.take 11 (List.take 22 (starPaths graph18_19.1 s18_19_21 0xba9876543210 8))) (List.take 11 (List.take 22 maps18_19_3)) = true := by decide +kernel
  private theorem pass18_19_3LR : allSteps graph18_19.1 kids18_19_3 (List.drop 11 (List.take 22 (starPaths graph18_19.1 s18_19_21 0xba9876543210 8))) (List.drop 11 (List.take 22 maps18_19_3)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_19_3L : allSteps graph18_19.1 kids18_19_3 (List.take 22 (starPaths graph18_19.1 s18_19_21 0xba9876543210 8)) (List.take 22 maps18_19_3) = true := divide 11 pass18_19_3LL pass18_19_3LR
  private theorem pass18_19_3RL : allSteps graph18_19.1 kids18_19_3 (List.take 11 (List.drop 22 (starPaths graph18_19.1 s18_19_21 0xba9876543210 8))) (List.take 11 (List.drop 22 maps18_19_3)) = true := by decide +kernel
  private theorem pass18_19_3RR : allSteps graph18_19.1 kids18_19_3 (List.drop 11 (List.drop 22 (starPaths graph18_19.1 s18_19_21 0xba9876543210 8))) (List.drop 11 (List.drop 22 maps18_19_3)) = true := by decide +kernel
  private theorem pass18_19_3R : allSteps graph18_19.1 kids18_19_3 (List.drop 22 (starPaths graph18_19.1 s18_19_21 0xba9876543210 8)) (List.drop 22 maps18_19_3) = true := divide 11 pass18_19_3RL pass18_19_3RR
  private theorem pass18_19_3 : allSteps graph18_19.1 kids18_19_3 (starPaths graph18_19.1 s18_19_21 0xba9876543210 8) maps18_19_3 = true := divide 22 pass18_19_3L pass18_19_3R
  theorem branch18_19_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_19_3, Remainder graph18_19.1 B m keys) :
      Remainder graph18_19.1 s18_19_21 m keys :=
    reduce 0xba9876543210 8 maps18_19_3 pass18_19_3 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_19 : List Nat := [0x9ab67958b46845738a36b26a25924b23718915613407804a035012,0x89a57956b48b4673ab36829b26a24523716915813407804a035012,0x9ab68a57946b45838b36726925b24723a18915613407804a035012,0x89a6ab57946845b38b36729b25624723a16915813407804a035012,0x89a6ab59b46845738b36727925624b23a16915813407804a035012,0x89b6ab57946845b38a36729a25624723b16915813407804a035012,0x69b68a58b5794673ab34829a25624b23718914513607804a035012,0x89b6ab67956845738a34b29a25b24623715914813607804a035012,0x89b6ab67947845638a35b29a25724b23616815913405804a037012,0x89b6ab67947845b38a35629a25724623b16815913405804a037012,0x89b69a56747845b38a36b2ab27924623516815913405804a037012,0x89b69a56747846b38a35b2ab27924523616815913405804a037012,0x89a69b56747845b38b36a2ab27924623516815913405804a037012,0x89a6ab67947845b38b35629b25724623a16815913405804a037012,0x89b69a67846b45738a35b2ab27925623415914813605804a037012,0x89b69a67856b45738a34b2ab27924623515914813605804a037012,0x9ab78968a56746b38b34526925b24723a15914813605804a037012,0x9ab78968a56b46738b34526925724b23a15914813605804a037012,0x89a68b67947845b3ab35629b26a25723415914613805804a037012,0x89b68a67947845b3ab35629a26b25723415914613805804a037012,0x89b68a67956b4783ab34529a25724b23615914613805804a037012,0x89a69b67848b45736a35b2ab27925623415914613805804a037012,0x78969b68a48b4573ab35629a26725b23415914613805804a037012,0x89a69b67848b4573ab35627926a25b23415914613805804a037012,0x78969b68a56748b3ab34529a25b24723615914613805804a037012,0x9ab78968a56748b36b34526925b24723a15914613805804a037012,0x89b6ab67857945638a34b29a25b24723616914813505804a037012,0x89b6ab67857945b38a34629a25624723b16914813505804a037012,0x89a67859b46b45738b36a2ab27925623416914813505804a037012,0x89a6ab67857945b38b34629b25624723a16914813505804a037012,0x89a6ab67859b45738b34627925624b23a16914813505804a037012,0x9ab78968a56745b38b34626b25924723a16914813505804a037012,0x9ab78968b56745b38a34626a25924723b16914813505804a037012,0x9ab78968a56b45738b34626725924b23a16914813505804a037012,0x78968a59b48b4673ab35629a26b25723416914513805804a037012,0x89b68a57947846b3ab35629a26725b23416914513805804a037012,0x89a67857956b48b3ab34629b26a24723516914513805804a037012,0x78968a59b56748b3ab34629a26b24723516914513805804a037012,0x89a6ab67857948b35b34629b25624723a16914513805804a037012,0x9ab78968a56748b35b34626b25924723a16914513805804a037012,0x89b68a57956b4783ab34629a26724b23516914513805804a037012,0x89a68b59b5674783ab34627926a24b23516914513805804a037012,0x89a68b59b56747836a34b2ab27924623516914513805804a037012,0x8ab78959b56746836a34b29a26b24723516914513805804a037012,0x8ab69a57947846b36835b29b26724523a18915613405804a037012,0x69a68b59b56747838a34b2ab27924523618914613505804a037012,0x8ab69a57956b47836834b29b26724523a18914613505804a037012,0x8ab69a59b56747836834b27926b24523a18914613505804a037012,0x69a68b59b56747838a34b2ab27924623518914513605804a037012,0x8ab69a67857945b36b34829b25624723a18914613505804a037012,0x8ab69b67857945b36a34829a25624723b18914613505804a037012,0x8ab69a67857946b35b34829b25624723a18914513605804a037012,0x69a67859b48b45738a36b2ab27924623518915613405804a037012,0x69a67859b48b45738a36b2ab27925623418914613505804a037012,0x9ab67856948b45738a36b27926a25b23418914613505804a037012,0x8ab69a67859b45736b34827925624b23a18914613505804a037012,0x78968a59b48b4673ab35629a26b24523716915813405704a038012,0x89a67958b47846b3ab35629b26a24523716815913405704a038012,0x8ab78969b46745836a35b29a25624b23716815913405704a038012,0x78968a59b48b4563ab36729a26b24723516915813405704a038012,0x9ab78968a48b45636735b26b25924723a16915813405704a038012,0x8ab78969a46b45836735b29b25624723a16815913405704a038012,0x89a68b59b4784563ab36727926a24b23516915813405704a038012,0x89a69b58b4784563ab36727926a24b23516815913405704a038012,0x8ab67959b56847836a34b29a26b24523718914613505704a038012,0x8ab69a59b56847836734b27926b24523a18914613505704a038012,0x9ab68a58b56947836734b27926b24523a18914613505704a038012,0x8ab69a67859b45836b34727925624b23a18914613505704a038012,0x8ab78959b56846736a34b29a26b24523716914813505704a038012,0x8ab78959b56846b36a34729a26724523b16914813505704a038012,0x9ab78968a58b45636734b26b25924723a16914813505704a038012,0x9ab78968a58b45636b34726725924b23a16914813505704a038012,0x78969b68a58b4673ab34529a25624b23715914813605704a038012,0x8ab78969a56846b35b34729b26724523a15914813605704a038012,0x78969b68a58b4563ab34729a26724b23515914813605704a038012,0x89a69b67858b4563ab34727926a24b23515914813605704a038012,0x89b67956846a45b3ab37829a26b24723515914813608a057034012,0x89b67956b46a4583ab37829a25724b23616815913408a047035012,0x89b67956b4ab45837836a29a25724623b16815913408a047035012,0x89b67956846a45b3ab37829a26b25723415914813608a047035012,0x89b6ab67956845b37834a29a25724623b15914813608a047035012,0x78969b58b4ab45636a35734829a26723b16815912408a047025013,0x78969b5684ab46738b36a34529a25b23715914812608a057024013,0x78969b5674ab45838b36a29a25b24623716815913408a047035012,0x89b67857946a45b3ab35634829a26b23716915812408a047025013,0x89b6785794ab45636a35b34829a26b23716915812408a047025013,0x89b57956b4ab46837836a29a26724523b16915813408a047035012,0x89b57956b4ab46837836a34529a26723b16915812408a047025013,0x89b6ab57946845b37835634a29a26723b16915812408a047025013,0x7896ab59b56848b36734a29a25724623b16914513808a047035012,0x78959b56848b46a3ab36729a26b25723416914513808a047035012,0x78968b59b4ab45636a35834729a26723b16914812508a057024013,0x78959b5684ab46738b36a29a26b24523716914813508a057034012,0x78959b5684ab46738b36a34529a26b23716914812508a057024013,0x78959b56748b46a3ab36829a26b24523716915813408a047035012,0x78959b5674ab46838b36a29a26b24523716915813408a047035012,0x78968b59b4ab45636a35734829a26723b16915812408a047025013,0x7896ab59b48b45636835734a29a26723b16915812408a047025013,0x69b58b5794ab46837836a29a26724523b18915613408a047035012,0x69b58b5794ab46837836a34529a26723b18915612408a047025013,0x69b6785794ab45838b36a29a25b24623718915613408a047035012,0x69b67858b57946a3ab34829a25624b23718914513608a047035012,0x69b57956848b46a3ab37829a26725b23418914513608a047035012,0x6ab67959b56848b37834a29a25724623b18914513608a047035012,0x68b67959b4ab45837836a29a25724623b18915613408a047035012,0x68b67959b4ab45837836a29a25624723b18914613508a057034012,0x6ab67959b57846838b34a29a25624b23718914513608a047035012,0x68b67959b46a4583ab37829a25724b23618915613408a047035012,0x68b67959b57846a3ab34829a25624b23718914513608a047035012,0x67959b5684ab47838b36a29a26b24523718914613508a057034012,0x67959b5684ab47838b36a34529a26b23718914612508a057024013,0x67959b5784ab46838b36a29a26b24523718915613408a047035012,0x67959b5784ab46838b36a34529a26b23718915612408a047025013,0x67959b56848b46a3ab37829a26b25723418914513608a047035012,0x67959b57848b46a3ab36829a26b24523718915613408a047035012,0x67959b57848b46a3ab36834529a26b23718915612408a047025013,0x78969a59b48b46736b35834a2ab25623716814512908a057024013,0x89b69a56846745b3ab37827926b24a23515914813608a057034012,0x89b69a5684ab46737835b27926b24523a15914813608a057034012,0x89b69a56746b4583ab37827925b24a23616815913408a047035012,0x89b69a5674ab45837836b27925b24623a16815913408a047035012,0x89b69a56846745b37836b34a2ab27923515914812608a057024013,0x89b69a5684ab46737836b34527925b23a15914812608a057024013,0x89b69a6784ab45636b35834727925b23a15914812608a057024013,0x89b69a56746b45837835b34a2ab27923616815912408a047025013,0x89b69a5674ab45837835b34627926b23a16815912408a047025013,0x89b69a5784ab45636735b34827926b23a16815912408a047025013,0x78969a56b4ab45838b36729b25724623a16815913408a047035012,0x78969a56b4ab45838b35734629b26723a16815912408a047025013,0x78969a58b4ab45636b35734829b26723a16815912408a047025013,0x78969a68b46745b3ab35829b25624a23715914813608a057034012,0x69a59b5784ab46838b36727926b24523a18915613408a047035012,0x69a67859b46b45838b35734a2ab27923618915612408a047025013,0x69a59b5784ab46838b36734527926b23a18915612408a047025013,0x69a67859b4ab45838b35734627926b23a18915612408a047025013,0x69a59b5684ab47838b36727926b24523a18914613508a057034012,0x69a59b5684ab47838b36734527926b23a18914612508a057024013,0x69a67859b4ab45838b35634727926b23a18914612508a057024013,0x69a59b56847846b38b36734a2ab27923518914512608a057024013,0x69a59b56848b46737836b34a2ab27923518914512608a057024013,0x69a58b5794ab46837836b29b26724523a18915613408a047035012,0x69a58b5794ab46837836b34529b26723a18915612408a047025013,0x69a68b5794ab45837835b34629b26723a18915612408a047025013,0x69a67858b57946b3ab34829b25624a23718914513608a047035012,0x9ab78956b46a45838b36726925724b23a16815913408a047035012,0x9ab67858b56946a36b35734827924b23a18914512608a047025013,0x9ab68b57856946a36735b34827924b23a18914512608a047025013,0x9ab68957856b46a38b36734527924b23a15914812608a047025013,0x9ab68958b56746a37836b34527924b23a15914812608a047025013,0x9ab68b56947846a36735834b27925b23a18914512608a057024013,0x9ab67856948b46a36b35834727925b23a18914512608a057024013,0x9ab78956948b46a36b35834726725b23a16814512908a057024013,0x9ab78956846a45b38b36726b25924723a16914813508a057034012,0x9ab68958b56746a37834b27926b24523a15914813608a047035012,0x9ab67858946a45b38b35634727926b23a16914812508a057024013,0x9ab68b58946745b37836a27925624a23b16914813508a057034012,0x9ab67858b56946b36a35734827924a23b18914512608a047025013,0x9ab68958b56746b37836a34527924a23b15914812608a047025013,0x9ab78968b56745836a34b26925b24a23715914613808a047035012,0x9ab67857946b45838b36a26925b24a23718915613408a047035012,0x9ab78956746b45838b36a26925b24a23716815913408a047035012,0x9ab67956847845b38b36a26b25924a23718914613508a057034012,0x9ab78956846745b38b36a26b25924a23716914813508a057034012,0x9ab67957846845b38b36a26b25924a23718915613408a047035012,0x9ab78956746845b38b36a26b25924a23716915813408a047035012,0x9ab78958b56746836a34b26b25924a23716914513808a047035012,0x9ab67958947846b38b35634a26a25b23716814512908a057024013,0x9ab78956948b46736b35834a26a25b23716814512908a057024013,0x9ab78958b56746836b34a26a25924b23716914513808a047035012,0x9ab67957856b46838b34a26a25924b23718914513608a047035012,0x9ab68958b56746b37834a27926a24523b15914813608a047035012,0x9ab68957856b48b36734a27926a24523b15914613808a047035012,0x9ab68b56947845b36735834a27926a23b18914612508a057024013,0x9ab68b58946745b37835634a27926a23b16914812508a057024013]
theorem sub18_19 : reps18_19 ⊆ reps18_19 := fun _ h => h
private def u18_19_0x0 := Classify.Keys.row 5 0x01802a037045124
private def u18_19_0x1 := Classify.Keys.row 5 0x01802a037045134
private def u18_19_0x1x0 := Classify.Keys.row 6 0x01802a037045134125
private def u18_19_0x1x1 := Classify.Keys.row 6 0x01802a037045134126
private def u18_19_0x1x2 := Classify.Keys.row 6 0x01802a037045134129
private def u18_19_0x2 := Classify.Keys.row 5 0x01802a037045146
private def u18_19_9x0 := Classify.Keys.row 5 0x01802503a047129
private def u18_19_9x1 := Classify.Keys.row 5 0x01802503a047159
private def u18_19_9x1x0 := Classify.Keys.row 6 0x01802503a047159123
private def u18_19_9x1x1 := Classify.Keys.row 6 0x01802503a047159124
private def u18_19_9x1x2 := Classify.Keys.row 6 0x01802503a047159126
private def u18_19_9x2 := Classify.Keys.row 5 0x01802503a047169
private def u18_19_9x2x0 := Classify.Keys.row 6 0x01802503a047169123
private def u18_19_9x2x1 := Classify.Keys.row 6 0x01802503a047169124
private def u18_19_10x0 := Classify.Keys.row 5 0x01802403a057134
private def u18_19_10x1 := Classify.Keys.row 5 0x01802403a057145
private def u18_19_10x1x0 := Classify.Keys.row 6 0x01802403a057145123
private def u18_19_10x1x1 := Classify.Keys.row 6 0x01802403a057145136
private def u18_19_10x2 := Classify.Keys.row 5 0x01802403a057146
private def u18_19_11x0 := Classify.Keys.row 5 0x01502a038047123
private def u18_19_11x1 := Classify.Keys.row 5 0x01502a038047134
private def u18_19_11x2 := Classify.Keys.row 5 0x01502a038047136
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_19_0x0 : Remainder graph18_19.1 u18_19_0x0 18 reps18_19 :=
    close reps18_19 [x12,x14,x18,x25,x21,x23,x27,x29,x40,x43,x30,x41,x44,x46,x56,x57,x36,x61,x63,x65,x31,x34,x47,x48,x50,x60,x62] [946033029479653554371227176665256, 946033029479653554371227176665253, 946033029479653554371227176665177, 946033029479653554371227176665178, 946033029479653554371227176665259, 946033029479653554371227176665246] sub18_19 (by decide +kernel)
  private theorem end18_19_0x1x0 : Remainder graph18_19.1 u18_19_0x1x0 18 reps18_19 :=
    close reps18_19 [x18,x21,x22,x25,x27,x31,x36,x40,x43,x41,x44,x46,x47,x48,x50,x56,x61,x63,x62] [946033029479653554371227176665174, 946033029479653554371227176665183, 946033029479653554371227176665252, 946033029479653554371227176665182] sub18_19 (by decide +kernel)
  private theorem end18_19_0x1x1 : Remainder graph18_19.1 u18_19_0x1x1 18 reps18_19 :=
    close reps18_19 [x14,x21,x22,x25,x23,x27,x36,x32,x34,x40,x43,x39,x41,x46,x51,x56,x54,x61,x63,x45,x47,x52,x53,x60] [946033029479653554371227176665165, 946033029479653554371227176665207, 946033029479653554371227176665166, 946033029479653554371227176665208, 946033029479653554371227176665232, 946033029479653554371227176665248, 946033029479653554371227176665215, 946033029479653554371227176665171] sub18_19 (by decide +kernel)
  private theorem end18_19_0x1x2 : Remainder graph18_19.1 u18_19_0x1x2 18 reps18_19 :=
    close reps18_19 [x14,x21,x22,x25,x23,x29,x36,x31,x34,x37,x40,x43,x41,x44,x57,x46,x56,x63,x48,x60,x64,x47,x62] [946033029479653554371227176665195, 946033029479653554371227176665192, 946033029479653554371227176665247, 946033029479653554371227176665188, 946033029479653554371227176665186, 946033029479653554371227176665228, 946033029479653554371227176665251, 946033029479653554371227176665219, 946033029479653554371227176665199, 946033029479653554371227176665202] sub18_19 (by decide +kernel)
  private theorem end18_19_0x1 : Remainder graph18_19.1 u18_19_0x1 18 reps18_19 := by
    apply split_at [x11]
    have h : ends graph18_19.1 u18_19_0x1 [x11] = [u18_19_0x1x0,u18_19_0x1x1,u18_19_0x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_19_0x1x0,List.forall_mem_cons.mpr ⟨end18_19_0x1x1,List.forall_mem_cons.mpr ⟨end18_19_0x1x2,(by simp)⟩⟩⟩
  private theorem end18_19_0x2 : Remainder graph18_19.1 u18_19_0x2 18 reps18_19 :=
    close reps18_19 [x12,x11,x14,x40,x43,x22,x30,x41,x25,x46,x51,x56,x36,x54,x61,x63,x21,x23,x24,x27,x31,x32,x34,x45,x47,x48,x52,x53,x60] [946033029479653554371227176665258, 946033029479653554371227176665168, 946033029479653554371227176665241, 946033029479653554371227176665167, 946033029479653554371227176665191, 946033029479653554371227176665201, 946033029479653554371227176665190, 946033029479653554371227176665257, 946033029479653554371227176665194, 946033029479653554371227176665196, 946033029479653554371227176665189, 946033029479653554371227176665231] sub18_19 (by decide +kernel)
  theorem end18_19_0 : Remainder graph18_19.1 s18_19_0 18 reps18_19 := by
    apply split_at [x13]
    have h : ends graph18_19.1 s18_19_0 [x13] = [u18_19_0x0,u18_19_0x1,u18_19_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_19_0x0,List.forall_mem_cons.mpr ⟨end18_19_0x1,List.forall_mem_cons.mpr ⟨end18_19_0x2,(by simp)⟩⟩⟩
  theorem end18_19_1 : Remainder graph18_19.1 s18_19_1 18 reps18_19 :=
    close reps18_19 [x33,x21,x22,x23,x25,x24,x31,x36,x40,x43,x39,x41,x48,x45,x47,x57,x63,x52] [946033029479653554371227176665223, 946033029479653554371227176665197, 946033029479653554371227176665249, 946033029479653554371227176665193] sub18_19 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_19_2 : Remainder graph18_19.1 s18_19_2 18 reps18_19 :=
    close reps18_19 [x33,x21,x23,x25,x27,x24,x31,x36,x38,x40,x43,x45,x57,x63,x60,x52] [946033029762995543343406896119925, 946033029762995543343406896119884, 946033029762995543343406896119926, 946033029762995543343406896119938] sub18_19 (by decide +kernel)
  theorem end18_19_3 : Remainder graph18_19.1 s18_19_3 18 reps18_19 :=
    close reps18_19 [x40,x21,x23,x25,x27,x24,x33,x36,x32,x34,x38,x43,x48,x45,x47,x57,x63,x52] [946033029762995543343406896119963, 946033029762995543343406896119900, 946033029762995543343406896119970, 946033029762995543343406896119960] sub18_19 (by decide +kernel)
  theorem end18_19_4 : Remainder graph18_19.1 s18_19_4 18 reps18_19 :=
    close reps18_19 [x18,x11,x13,x12,x14,x22,x27,x21,x23,x40] [] sub18_19 (by decide +kernel)
  theorem end18_19_5 : Remainder graph18_19.1 s18_19_5 18 reps18_19 :=
    close reps18_19 [x13,x11,x18,x12,x14,x22,x27,x21,x40,x41,x44,x56,x57] [] sub18_19 (by decide +kernel)
  theorem end18_19_6 : Remainder graph18_19.1 s18_19_6 18 reps18_19 :=
    close reps18_19 [x18,x11,x13,x12,x22,x29,x21,x23,x40,x41,x30,x56,x57,x33,x60,x62,x34,x64,x50] [946144444076548411125256821669894, 946033029479653554371227176665089] sub18_19 (by decide +kernel)
  theorem end18_19_7 : Remainder graph18_19.1 s18_19_7 18 reps18_19 :=
    close reps18_19 [x18,x11,x13,x12,x22,x29,x21,x23,x40,x44,x56,x57,x33,x46,x60,x62,x34,x47,x64,x37] [946144444076548411125256821669893, 946144444076548411125256821669895, 946033029479653554371227176665091, 946033029479653554371227176665092] sub18_19 (by decide +kernel)
  theorem end18_19_8 : Remainder graph18_19.1 s18_19_8 18 reps18_19 :=
    close reps18_19 [x27,x11,x13,x18,x12,x14,x22,x29,x21,x40,x44,x56,x57,x33,x46,x60,x62,x34,x37] [946033029479653554371227176665090, 946144444076548411125256821669888] sub18_19 (by decide +kernel)
  private theorem end18_19_9x0 : Remainder graph18_19.1 u18_19_9x0 18 reps18_19 :=
    close reps18_19 [x25,x12,x13,x14,x28,x21,x22,x29,x57,x33,x46,x56,x63,x48,x60,x64,x43,x61,x65,x30,x31,x34,x37,x38,x41,x44,x47,x50,x62] [946033029479653554371227176665132, 946033029479653554371227176665136, 946033029479653554371227176665133, 946033029479653554371227176665134, 946033029479653554371227176665135, 946033029479653554371227176665140, 946033029479653554371227176665139, 946033029479653554371227176665141, 946033029479653554371227176665142, 946033029479653554371227176665137, 946033029479653554371227176665138, 946033029479653554371227176665143] sub18_19 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_19_9x1x0 : Remainder graph18_19.1 u18_19_9x1x0 18 reps18_19 :=
    close reps18_19 [x13,x25,x27,x28,x22,x29,x31,x33,x30,x34,x37,x46,x38,x47,x50,x57,x63,x60,x64,x43,x61] [946033029479653554371227176665102, 946033029479653554371227176665103, 946033029479653554371227176665105, 946033029479653554371227176665104] sub18_19 (by decide +kernel)
  private theorem end18_19_9x1x1 : Remainder graph18_19.1 u18_19_9x1x1 18 reps18_19 :=
    close reps18_19 [x12,x25,x27,x28,x21,x29,x38,x43,x30,x41,x44,x46,x31,x47,x50,x57,x33,x56,x63,x60,x64,x61,x34,x62] [946033029479653554371227176665106, 946033029479653554371227176665108, 946033029479653554371227176665107, 946033029479653554371227176665111, 946033029479653554371227176665109, 946033029479653554371227176665113, 946033029479653554371227176665112, 946033029479653554371227176665110] sub18_19 (by decide +kernel)
  private theorem end18_19_9x1x2 : Remainder graph18_19.1 u18_19_9x1x2 18 reps18_19 :=
    close reps18_19 [x12,x25,x27,x28,x21,x22,x46,x31,x38,x45,x47,x57,x33,x51,x63,x53,x60,x43,x54,x61,x32,x34,x39,x41] [946033029479653554371227176665100, 946033029479653554371227176665101, 946033029479653554371227176665099, 946033029479653554371227176665098, 946033029479653554371227176665096, 946033029479653554371227176665097] sub18_19 (by decide +kernel)
  private theorem end18_19_9x1 : Remainder graph18_19.1 u18_19_9x1 18 reps18_19 := by
    apply split_at [x11]
    have h : ends graph18_19.1 u18_19_9x1 [x11] = [u18_19_9x1x0,u18_19_9x1x1,u18_19_9x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_19_9x1x0,List.forall_mem_cons.mpr ⟨end18_19_9x1x1,List.forall_mem_cons.mpr ⟨end18_19_9x1x2,(by simp)⟩⟩⟩
  private theorem end18_19_9x2x0 : Remainder graph18_19.1 u18_19_9x2x0 18 reps18_19 :=
    close reps18_19 [x13,x25,x27,x28,x22,x24,x33,x30,x31,x32,x34,x57,x46,x51,x63,x48,x60,x43,x54,x61,x39,x41,x45,x47,x52] [946033029479653554371227176665118, 946033029479653554371227176665116, 946033029479653554371227176665117, 946033029479653554371227176665115, 946033029479653554371227176665114, 946033029479653554371227176665120, 946033029479653554371227176665121, 946033029479653554371227176665119] sub18_19 (by decide +kernel)
  private theorem end18_19_9x2x1 : Remainder graph18_19.1 u18_19_9x2x1 18 reps18_19 :=
    close reps18_19 [x12,x25,x27,x28,x21,x24,x43,x30,x38,x57,x33,x46,x51,x63,x48,x60,x54,x61,x32,x34,x45,x47,x52] [946033029479653554371227176665130, 946033029479653554371227176665129, 946033029479653554371227176665128, 946033029479653554371227176665123, 946033029479653554371227176665126, 946033029479653554371227176665124, 946033029479653554371227176665127, 946033029479653554371227176665125, 946033029479653554371227176665122, 946033029479653554371227176665131] sub18_19 (by decide +kernel)
  private theorem end18_19_9x2 : Remainder graph18_19.1 u18_19_9x2 18 reps18_19 := by
    apply split_at [x11]
    have h : ends graph18_19.1 u18_19_9x2 [x11] = [u18_19_9x2x0,u18_19_9x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_19_9x2x0,List.forall_mem_cons.mpr ⟨end18_19_9x2x1,(by simp)⟩⟩
  theorem end18_19_9 : Remainder graph18_19.1 s18_19_9 18 reps18_19 := by
    apply split_at [x18]
    have h : ends graph18_19.1 s18_19_9 [x18] = [u18_19_9x0,u18_19_9x1,u18_19_9x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_19_9x0,List.forall_mem_cons.mpr ⟨end18_19_9x1,List.forall_mem_cons.mpr ⟨end18_19_9x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_19_10x0 : Remainder graph18_19.1 u18_19_10x0 18 reps18_19 :=
    close reps18_19 [x40,x11,x14,x18,x33,x21,x31,x34,x37,x43,x38,x25,x56,x57,x28,x61,x63,x65,x23,x27,x29,x47,x48,x60,x62,x64] [946033029479653554371227176665150, 946033029479653554371227176665148, 946033029479653554371227176665147, 946033029479653554371227176665151, 946033029479653554371227176665149, 946033029479653554371227176665144, 946033029479653554371227176665145, 946033029479653554371227176665146] sub18_19 (by decide +kernel)
  private theorem end18_19_10x1x0 : Remainder graph18_19.1 u18_19_10x1x0 18 reps18_19 :=
    close reps18_19 [x18,x23,x25,x28,x30,x31,x33,x34,x37,x40,x43,x41,x44,x47,x48,x50,x56,x61,x63,x62] [946033029479653554371227176665157, 946033029479653554371227176665156, 946033029479653554371227176665159, 946033029479653554371227176665158] sub18_19 (by decide +kernel)
  private theorem end18_19_10x1x1 : Remainder graph18_19.1 u18_19_10x1x1 18 reps18_19 :=
    close reps18_19 [x11,x30,x31,x33,x21,x34,x40,x43,x39,x41,x23,x45,x47,x48,x25,x51,x56,x28,x54,x61,x63,x52] [946033029479653554371227176665155, 946033029479653554371227176665153, 946033029479653554371227176665154, 946033029479653554371227176665152] sub18_19 (by decide +kernel)
  private theorem end18_19_10x1 : Remainder graph18_19.1 u18_19_10x1 18 reps18_19 := by
    apply split_at [x12]
    have h : ends graph18_19.1 u18_19_10x1 [x12] = [u18_19_10x1x0,u18_19_10x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_19_10x1x0,List.forall_mem_cons.mpr ⟨end18_19_10x1x1,(by simp)⟩⟩
  private theorem end18_19_10x2 : Remainder graph18_19.1 u18_19_10x2 18 reps18_19 :=
    close reps18_19 [x12,x11,x14,x40,x43,x30,x38,x25,x33,x51,x56,x28,x54,x61,x63,x21,x23,x31,x32,x34,x45,x53,x60] [946033029479653554371227176665161, 946033029479653554371227176665163, 946033029479653554371227176665162, 946033029479653554371227176665160] sub18_19 (by decide +kernel)
  theorem end18_19_10 : Remainder graph18_19.1 s18_19_10 18 reps18_19 := by
    apply split_at [x13]
    have h : ends graph18_19.1 s18_19_10 [x13] = [u18_19_10x0,u18_19_10x1,u18_19_10x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_19_10x0,List.forall_mem_cons.mpr ⟨end18_19_10x1,List.forall_mem_cons.mpr ⟨end18_19_10x2,(by simp)⟩⟩⟩
  private theorem end18_19_11x0 : Remainder graph18_19.1 u18_19_11x0 18 reps18_19 :=
    close reps18_19 [x13,x17,x18,x25,x22,x23,x27,x29,x33,x36,x30,x31,x37,x46,x56,x43,x61,x63,x65,x38,x41,x44,x47,x48,x62] [946025601839860563920958533664917, 946025601839860563920958533664940, 946025601839860563920958533664906, 946025601839860563920958533664904, 946025601839860563920958533664934, 946025601839860563920958533664878] sub18_19 (by decide +kernel)
  private theorem end18_19_11x1 : Remainder graph18_19.1 u18_19_11x1 18 reps18_19 :=
    close reps18_19 [x11,x17,x33,x36,x21,x31,x43,x22,x38,x41,x44,x25,x46,x56,x57,x61,x63,x23,x27,x29,x47,x48,x62] [946025601839860563920958533664922, 946025601839860563920958533664891, 946025601839860563920958533664918, 946025601839860563920958533664905, 946025601839860563920958533664859, 946025601839860563920958533664919] sub18_19 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_19_11x2 : Remainder graph18_19.1 u18_19_11x2 18 reps18_19 :=
    close reps18_19 [x11,x13,x17,x33,x36,x21,x30,x31,x25,x46,x51,x56,x43,x54,x61,x63,x22,x23,x24,x27,x38,x39,x41,x45,x47,x48,x52,x53] [946025601839860563920958533664941, 946025601839860563920958533664889, 946025601839860563920958533664890, 946025601839860563920958533664907, 946025601839860563920958533664861, 946025601839860563920958533664850, 946025601839860563920958533664935, 946025601839860563920958533664884] sub18_19 (by decide +kernel)
  theorem end18_19_11 : Remainder graph18_19.1 s18_19_11 18 reps18_19 := by
    apply split_at [x12]
    have h : ends graph18_19.1 s18_19_11 [x12] = [u18_19_11x0,u18_19_11x1,u18_19_11x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_19_11x0,List.forall_mem_cons.mpr ⟨end18_19_11x1,List.forall_mem_cons.mpr ⟨end18_19_11x2,(by simp)⟩⟩⟩
  theorem end18_19_12 : Remainder graph18_19.1 s18_19_12 18 reps18_19 :=
    close reps18_19 [x34,x12,x17,x18,x11,x14,x30,x21,x31,x40,x44,x56,x57,x25,x46,x60,x62,x64,x29,x50] [946033029479653554371227176665229, 946033029479653554371227176665221, 946033029479653554371227176665230, 946033029479653554371227176665222, 946033029479653554371227176665217, 946033029479653554371227176665214, 946033029479653554371227176665213, 946033029479653554371227176665216] sub18_19 (by decide +kernel)
  theorem end18_19_13 : Remainder graph18_19.1 s18_19_13 18 reps18_19 :=
    close reps18_19 [x17,x12,x18,x11,x14,x30,x34,x21,x31,x40,x41,x44,x56,x57,x25,x46,x62,x64,x29,x50] [946033029479653554371227176665187, 946033029479653554371227176665200, 946033029479653554371227176665169, 946025602123202552893138253119572, 946033029479653554371227176665184, 946033029479653554371227176665173, 946033029479653554371227176665175, 946025602123202552893138253119603] sub18_19 (by decide +kernel)
  theorem end18_19_14 : Remainder graph18_19.1 s18_19_14 18 reps18_19 :=
    close reps18_19 [x17,x12,x18,x11,x14,x30,x37,x21,x31,x40,x41,x44,x22,x56,x57,x25,x46,x60,x62,x27,x48,x29,x50] [946033029479653554371227176665245, 946033029479653554371227176665244, 946025602123202552893138253119636, 946025602123202552893138253119633, 946025602123202552893138253119634, 946025602123202552893138253119635] sub18_19 (by decide +kernel)
  theorem end18_19_15 : Remainder graph18_19.1 s18_19_15 18 reps18_19 :=
    close reps18_19 [x17,x12,x18,x11,x14,x34,x37,x21,x31,x40,x41,x44,x22,x38,x56,x57,x25,x46,x64] [946033029479653554371227176665185, 946033029479653554371227176665176, 946025602123202552893138253119576, 946025602123202552893138253119585] sub18_19 (by decide +kernel)
  theorem end18_19_16 : Remainder graph18_19.1 s18_19_16 18 reps18_19 :=
    close reps18_19 [x34,x12,x17,x18,x11,x14,x37,x21,x31,x40,x41,x44,x22,x38,x56,x57,x25,x46,x64] [946033029479653554371227176665220, 946033029479653554371227176665212, 946025602123202552893138253119612, 946025602123202552893138253119620] sub18_19 (by decide +kernel)
  theorem end18_19_17 : Remainder graph18_19.1 s18_19_17 18 reps18_19 :=
    close reps18_19 [x17,x12,x18,x11,x14,x34,x37,x21,x31,x40,x41,x44,x22,x38,x56,x57,x25,x46] [] sub18_19 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_19_0 : Remainder graph18_19.1 s18_19_18 18 reps18_19 := by
    apply branch18_19_0
    unfold kids18_19_0
    exact List.forall_mem_cons.mpr ⟨end18_19_1,List.forall_mem_cons.mpr ⟨end18_19_2,List.forall_mem_cons.mpr ⟨end18_19_3,(by simp)⟩⟩⟩
  private theorem joined18_19_1 : Remainder graph18_19.1 s18_19_19 18 reps18_19 := by
    apply branch18_19_1
    unfold kids18_19_1
    exact List.forall_mem_cons.mpr ⟨end18_19_4,List.forall_mem_cons.mpr ⟨end18_19_5,List.forall_mem_cons.mpr ⟨end18_19_6,List.forall_mem_cons.mpr ⟨end18_19_7,List.forall_mem_cons.mpr ⟨end18_19_8,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_19_2 : Remainder graph18_19.1 s18_19_20 18 reps18_19 := by
    apply branch18_19_2
    unfold kids18_19_2
    exact List.forall_mem_cons.mpr ⟨end18_19_12,List.forall_mem_cons.mpr ⟨end18_19_13,List.forall_mem_cons.mpr ⟨end18_19_14,List.forall_mem_cons.mpr ⟨end18_19_15,List.forall_mem_cons.mpr ⟨end18_19_16,List.forall_mem_cons.mpr ⟨end18_19_17,(by simp)⟩⟩⟩⟩⟩⟩
  private theorem joined18_19_3 : Remainder graph18_19.1 s18_19_21 18 reps18_19 := by
    apply branch18_19_3
    unfold kids18_19_3
    exact List.forall_mem_cons.mpr ⟨end18_19_0,List.forall_mem_cons.mpr ⟨joined18_19_0,List.forall_mem_cons.mpr ⟨joined18_19_1,List.forall_mem_cons.mpr ⟨end18_19_9,List.forall_mem_cons.mpr ⟨end18_19_10,List.forall_mem_cons.mpr ⟨end18_19_11,List.forall_mem_cons.mpr ⟨joined18_19_2,(by simp)⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_19 : Pack.Checked graph18_19.1 18 reps18_19 :=
  Orchard.Stage.finish joined18_19_3
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_19LLL : passes 18 (((reps18_19.take 87).take 43).take 21) = true := by decide +kernel
  private theorem good18_19LLR : passes 18 (((reps18_19.take 87).take 43).drop 21) = true := by decide +kernel
  private theorem good18_19LL : passes 18 ((reps18_19.take 87).take 43) = true := divide 21 good18_19LLL good18_19LLR
  private theorem good18_19LRL : passes 18 (((reps18_19.take 87).drop 43).take 22) = true := by decide +kernel
  private theorem good18_19LRR : passes 18 (((reps18_19.take 87).drop 43).drop 22) = true := by decide +kernel
  private theorem good18_19LR : passes 18 ((reps18_19.take 87).drop 43) = true := divide 22 good18_19LRL good18_19LRR
  private theorem good18_19L : passes 18 (reps18_19.take 87) = true := divide 43 good18_19LL good18_19LR
  private theorem good18_19RLL : passes 18 (((reps18_19.drop 87).take 43).take 21) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_19RLR : passes 18 (((reps18_19.drop 87).take 43).drop 21) = true := by decide +kernel
  private theorem good18_19RL : passes 18 ((reps18_19.drop 87).take 43) = true := divide 21 good18_19RLL good18_19RLR
  private theorem good18_19RRL : passes 18 (((reps18_19.drop 87).drop 43).take 22) = true := by decide +kernel
  private theorem good18_19RRR : passes 18 (((reps18_19.drop 87).drop 43).drop 22) = true := by decide +kernel
  private theorem good18_19RR : passes 18 ((reps18_19.drop 87).drop 43) = true := divide 22 good18_19RRL good18_19RRR
  private theorem good18_19R : passes 18 (reps18_19.drop 87) = true := divide 43 good18_19RL good18_19RR
  private theorem good18_19 : passes 18 reps18_19 = true := divide 87 good18_19L good18_19R
end
theorem valid18_19 : ∀ k ∈ reps18_19, Packing (Keys.row 18 k) := sound good18_19
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_19 : List Nat := [0x69b68a58b5794673ab34829a25624b23718914513607804a035012]
def set18_19_0 : List Pair := (Classify.Pack.Term.reps18_19.drop 0).zip [.a 0xb2436a04269182580746f615072345f41300123512350 0x80830000 11 [0x201018001c820f41000438a,0x4860182028102b0416821381000658b,0x242028083700168013810005679],.s 0x2011100000601091002110682005002a6041000100918010014d4052201aa001a0607,.s 0x501000009050900a305510112000201000412400006c804981580031600220084022f,.a 0xb2938916578071572436f6250a0423f41300123512350 0x160830000 10 [0x167020e390208c2c10e844109cbc1041bc30c3703085283040a4204050004e8400889400c0c468,0x1b820452c200edc10156c104046ab,0x16020852c2040f81051241080489a],.a 0xb2438a042391627201566738441357f15800357835780 0x40040000 1 [0xc000016ab,0x188030c0610141000489a],.s 0x3000a03030001010902000302004c0446002a0128001000a20194000209200186006c,.k,.s 0x1103000040010708030001000208000004033a0010001201c801060020129c006f]
def set18_19_8 : List Pair := (Classify.Pack.Term.reps18_19.drop 8).zip [.s 0x900090903002b001a01030000000201042800003805ca0038005c000608200104066c,.s 0x600000003000300090053000000060052090a0300000000da0000010001000404,.a 0xb2a36a0438915278051662475f5230f41300123712370 0x62030123 1 [0xc0080145b,0x810c8012400d000804478,0x80080169a,0x100000189b],.s 0x4000100030003000300060000010005120100000001de000c010004060500,.s 0x3000a000b0020051200810206000405b2001e038a0008105c010401800102056b,.s 0x600000003000300090093000000060092080803000000019a0000000201000445,.s 0x1000300020003012200030200000a050801780096041601a6016601ac0000000c0b28,.s 0x12000000820006000000820a000006006203e60900000000040000030003000206]
def set18_19_16 : List Pair := (Classify.Pack.Term.reps18_19.drop 16).zip [.s 0x4404c022031204000620420291000a0206000a41280100020206500aa4000005140202,.s 0x4200c0200800061200210002830006000a034400420000008205000006092811000101,.s 0x101210081100a04430209014114120282040203b8040608ae01e404ac00aa0016000c,.s 0x20205000500030203000a02e300400328000000d8020400ea090a00ac012009000461,.s 0x90112090300840023080503c0000201062000057a0016092001ee080a00a200060367,.s 0x100000001000a012302030600000a0500014202960412010c016c042e0028000e0b02,.s 0x50001000b0000020001a300080000068201d6030401e4010e040e018a00000360,.s 0x50001000b0123020002a20500000a06820090061400aa010e040e0082000e0800]
def set18_19_24 : List Pair := (Classify.Pack.Term.reps18_19.drop 24).zip [.s 0x50004220431005100402000182300c0282002204d011001046030a188401aa050c0207,.s 0x110101000600000000020500080000000401021110024000541004012a0404026c,.s 0xa00080009012000040a00000200060c0202e205020a00012e000a0a0201080469,.s 0x100000003030101050004000300040016002c0300001602aa03b001a603020004006c,.s 0x3020b00090009002a030300000042052001100142001608ea01b4010e010000120a2f,.s 0x400060005030b004400420391060a0084042228080012020802200020002009060041,.s 0x4000000040601020601470011000c0100034220000000008022a400ae00220a0c0302,.a 0xb2638916258051463475f5130a0423f47200123712370 0x60830586 1 [0x201040145b,0x1020501040268a,0x1430903050201420b4105c001400407789,0x20104019ab]]
def set18_19_32 : List Pair := (Classify.Pack.Term.reps18_19.drop 32).zip [.s 0x20900110211010b084002040102012a1440050200a000d002180008188842ea0108056b,.s 0x10a0204000a002200060712001c0410060608200004103002000022002a0010006c,.s 0x4000500010002020a0160001000820002000e030401a60802000e008a0002056b,.s 0xb0302090700330023020302210058050801a0019a031609a001ee01aa008a0504036c,.s 0x2002030301008200060a06014000142a820032408a21140120020000240028001c050f,.s 0x1100050081012300050a060040091200820100403c095400ac0b1a11020000010a2503,.s 0x2000006000000040006010700000314000a0088000001060a040104008809000302,.s 0x5000000010004000000440187030003020002400000c4002000080008000a0504062b]
def set18_19_40 : List Pair := (Classify.Pack.Term.reps18_19.drop 40).zip [.s 0x303100000008102020803010000400010012240020002018600ec080e008a0010006f,.s 0x20214001001200206000601c1092002220022000a001001060a0408ae0028031e092c,.s 0x230200000101210207200501820242092002100018281600ae0b6e01a800a80318086e,.s 0x20203000101000204000403000044002400220000001400a4021000a8032201180001,.s 0x1030603070100030300210141031400200120084802e000a2008a00a600220416210e,.s 0x30000010100050006018202000000000201900000009a010800000080020c0043,.s 0x40005030203010106012203210014012401342802022400fa009a01ae0120021e0545,.s 0x200050001000300060327000300000022011c08220206037200be01a4012202000001]
def set18_19_48 : List Pair := (Classify.Pack.Term.reps18_19.drop 48).zip [.s 0x300000003020200000003018202000006006a01b8000600b2016001000380000c0043,.s 0x400030026120101030305008a000c08b40028200a100600f000b801ae0122080c0001,.s 0x400000027120201000200004b000c0956012e21001000020a019601a4032809060302,.s 0x5030000000006000000440083030000200006204000c2030000200002000205002146,.s 0x60004050003030002021000410044000600622116008801020080010c0022090a0205,.s 0x400000002000200120082020000000102019a000000020004000c0080090a0244,.s 0x1060309000900210212030305100222050a000a002604a800b00404002809180a2c,.s 0x400030021000b022300030183140000280606200a1006006a00a200a2012200060001]
def set18_19_56 : List Pair := (Classify.Pack.Term.reps18_19.drop 56).zip [.s 0x70081030300020a030042090400a6012200020048008a00c20004010808082168,.s 0x20a000500110040020a0143051202800022012004080180011c002a008a04082248,.s 0x4000c2210c200901090242030b220a0244090601140408018801980528000a01dc0300,.s 0x50081010800820810000209020600000240320048058a0012000200800980226b,.s 0x50000000b020a009000020040052403020002400a00c8000800000002090a008a062a,.s 0x1000300030303000301020001000c01a00036000800d200180192010a000200c00240,.s 0x3030309000200280003052203060006056a002a0690008004c40504010000020901,.s 0x3000602000203010300100221023203200028003201480120011c002e0002019c0266]
def set18_19_64 : List Pair := (Classify.Pack.Term.reps18_19.drop 64).zip [.s 0x100170312000200070042000803020a4401900a0e00c6032801220904000202c6206b,.s 0x303030311022101250206000905160a600022006a0ce000420184000a0100031a0829,.s 0x110115011200c0000200010002000000060198080200c00142001a0106010808c60041,.s 0x1030500010500000100400103000a01220000084200c0005a212e010c010000ca0201,.s 0x100030012000303070140030803040a0001b2023a0a5001d001120006010801c22060,.s 0x10003001203000a050000010900040334042e020c091000d800080104010200c0006e,.s 0x100080009000503040603000601000308000200120c1200b0002009080018034a,.s 0x4100c02003200900030307000912000000060a000800c0040a00981000000200ca0040]
def set18_19_72 : List Pair := (Classify.Pack.Term.reps18_19.drop 72).zip [.s 0x2030300030103000000070000000e0054034e00300180008000d00022030201940367,.s 0x203000003020003000001010100500110010401280006003201ea000e000001c8050a,.s 0x103030009000300070003010000060002004802ba0190081403d0012609000112020d,.s 0x8000a010600060800000000060600039000000c020106000c030001080001,.a 0xb263aa082991567613858143770524f52300123412340 0x60020126 1 [0x102008101c0000345b,0x1440083008102020240000546a],.s 0x300020000010100020100000200060006012c001a000801180002011200940065,.s 0x1000603020203000100110241020600000068018e0288002001da00d4010001860024,.s 0x3000302400808008106000003005000a0000a4110000601a200280914000001000111]
def set18_19_80 : List Pair := (Classify.Pack.Term.reps18_19.drop 80).zip [.s 0x1200030040080600050020000400000568020a00020002012a0a02030002860164,.a 0xb234aa082991578816346724570435f41200132513250 0x1a000013b 7 [0x6b1803e40502ba510036e83000436a,0x1e3a0c03b242000258b,0x6b0c004042000269b],.s 0x88210000030004212522000004018200000320120100811004042c0001000000de0145,.s 0x4100140109020301810411006122080c8404040022001a091011d02286051800140265,.s 0x20002000401000005020600200044015000a3040803410200008603d000080138065e,.s 0x20002000802050020010000060144015000a300090541020140dc03d4040901380715,.s 0x1100820a0000020100094003020804401000840a48011000080002011a0512226b,.s 0x840a05004500140c2240000000020106810000000141dc0600020901020010]
def set18_19_88 : List Pair := (Classify.Pack.Term.reps18_19.drop 88).zip [.s 0xc0000000d000c000c000c0808000002010a0000000601011e0004020900000241,.a 0xb2348a082991678813566247370425f45100123512350 0x4006012b 1 [0x410141000234a,0xc0000159b],.s 0x4100810040000309400a0001032d120082002200b2055405a201122806001840042500,.s 0x3000a00880a0000e005020000010a09000332008805500810200000010000411e0545,.s 0x8100c1080002000811092009040a00402600080042000215b40a8000080146206a,.a 0xb2638a08299167881456f674070523512340132413240 0x80020000 28 [0x1840400000236a,0x18401c100024ab],.s 0x810002010000e10e1205400c100682002600040508008a455006800002400c046b,.s 0x810002080001020100010009040000403400040048018a000400940002011e226a]
def set18_19_96 : List Pair := (Classify.Pack.Term.reps18_19.drop 96).zip [.s 0x501090385080c008001060126081409020102064000d1029001000095000800ba040d,.s 0xc30005210521000014060c210e0028210003120c0000d106910012220012100000001b,.s 0x502010003020001420002044002460106003808a0010000b8040405d6000a00801457,.s 0x50201000102050141000204440000024201020aa1010000b941d005d4000810a8001c,.s 0x60000000900430001002100000400001008080000000200d2060000020082000f,.a 0xb243aa0829918578346770423f4510613250123512350 0x20080129 2 [0xc4000146a,0xc0000169b],.s 0x900000053020309c00401080104420900012240a20102059000ec09c0001208901733,.s 0x110000001100610005000400010040000400020300090401a201c4090203020006117e]
def set18_19_104 : List Pair := (Classify.Pack.Term.reps18_19.drop 104).zip [.s 0x30005008b0a0a0122001100600a4201040012008e050000b8001a03000102011a1219,.s 0x30000000a0009026202000300004800500012000c050000d201000500001201001010,.s 0xa002202a100230a000000000000260024001c0c00000a0002000008101010000e,.s 0x303000a000901600003010100420020050600240528052201d4050000100112131a,.s 0x220081100000060a060101080008260382000c100401a2021000420012400e0024,.a 0xb2638a08299186784756f614070523513240123412340 0xe0020000 28 [0x68200f81000236a,0xd4201f4100024ab,0x13c102600000259b],.s 0x31100a500050004091403240004005003410200098100c12084030000010118141b,.s 0x500a300a308120042080000420a42050040900804090000a800000584000211021419]
def set18_19_112 : List Pair := (Classify.Pack.Term.reps18_19.drop 112).zip [.s 0x32000a4001400050914062400040050064004000988020004140300000121bc121b,.s 0x9300a208030000080002020800000a00100092080411b0010000c000104114012b,.s 0x32200a20900008106120041005006c61092000409880000415403000002001a101a,.s 0x200001400240014004600000000060000100000000104000600001108080004,.s 0x3000300050005000600000022000a00420204004400880c0c0200010100000018,.s 0x300090302012a000b00010203042205240800003a010600a000fe0000053801c8060b,.s 0x1100110042000300030109220000000000009e0102280601f600660802031200100141,.a 0xb253aa0824915272013668175f1340837450354735470 0x40020126 1 [0x30c0410101000346b,0x408080000289b]]
def set18_19_120 : List Pair := (Classify.Pack.Term.reps18_19.drop 120).zip [.s 0x30100000a004101000002000404060120000a00520008011e0400011a0184012f,.s 0x4000400040006000200020000020000000200010000010001009e015b,.s 0x400040004000600020000000202000000020001000001000100dc015b,.s 0x210040000401050006000200041009000202210100000009661101032901c20059,.s 0x30000000c010900060406002000020003027105490009011c0201020001920056,.s 0x20201020402090545020c040001060033002300c00149000941dc04d40219048a010a,.s 0x202080204020c00e0020a000c00040032062202c101000400450200d5001808320055,.s 0x120082080a018004000003000c00060024000a000a0900110a0084010001100201]
def set18_19_128 : List Pair := (Classify.Pack.Term.reps18_19.drop 128).zip [.s 0x4122000000000500040006010600020003210302610010001100c821010211010a0246,.s 0x30009008c0a0001e1060a010a050c0010033200810351041840160800000001ae0702,.s 0x1004100c000030502120801401100002600a200060192011441620302013002922355,.s 0x600210081000000810c0003230a100500000c08080008018a101c0002010210040669,.s 0xa0109090d0348050c010c002008820202030202e100a00091040e0084081900a0101f,.s 0xa002000a4000003610a000204000e0010002000280c00021105000500000801bc020b,.s 0x220040000400000400000a002201041210000200280000020100041100000901b60304,.s 0x500110021000100200001002306000900000c08000c0601e000ac0000010000dc0502]
def set18_19_136 : List Pair := (Classify.Pack.Term.reps18_19.drop 136).zip [.s 0x303110020002501e005060104000a0500094302280ca502e925980501021908c4154a,.s 0x600060005000c00c0060c0034000c001100210a280000000100a80500020001100004,.a 0xb2a38a0834918278475670536f6120514230132413240 0x60060000 4 [0x8400c302020281000446b,0x1c10280000259b,0xc2000169a],.s 0x4000400040006000200020000000100000001010000010001019c0059,.s 0x202000000220003010108010003000600000028014a0800001201d80052011208000041,.s 0x12103800205000409040306000a09110120028000a0008940c00085000929380c58,.s 0x303000009014503060500000a0011033000210021009901d00500000108100a00,.s 0x3010900010300030500070900000a00a0020a00240022009a00f00006081801900001]
def set18_19_144 : List Pair := (Classify.Pack.Term.reps18_19.drop 144).zip [.s 0x6030202000203030202330308003e002e000802800008011a001001080196046f,.s 0x10c0001000500060006002e0808030003020202002402b0030c00010a1801920151,.s 0x5030c0000000400000002004e0a0a00020a22402000c002011310010100010126014c,.s 0x2200180010410041020000080600060006004100430000080003c40005030901180005,.a 0xb2436a0823915278143770456f6120f45300132513250 0xe0030000 69 [0xa82083c2015420604106e0100901080646a,0xa8104e4000900040358b,0x701051c0006000403689,0x11c1043c101c8000f4004049ab],.s 0x11030500410010092005080308000c00094221000100c5063010cc04000301004c071c,.s 0x10000010014002005060106000001000003002000240230018c0500003900560702,.s 0x110003004100050a2000060006000a0312410300290514068414d40500000005540100]
def set18_19_152 : List Pair := (Classify.Pack.Term.reps18_19.drop 152).zip [.a 0xb2638a08239162581456f673070524f51300123412340 0xe1030000 2 [0x16030578208603086020dc030038205cc1045810dd42007c1080a45b,0x3244058c30af8304c0209244086430dc4403903018420488109d81045c20dd42000d46a,0xc42086410dc420594108480085c00dd010407789],.s 0x20001000102000001010002030200020000009001e0000401e6005001d6000200800178,.s 0x3000e000001000001030a0190080a00120362004000c00880000600110009019e1203,.s 0x30a030304090009031300220028010000220028000609ba00260300050a05060310,.s 0x10c0001000500030002002e0808030000020002002402b0030e00010a1801920155,.s 0x110000051400000810002000000001002000000800010100380301001100200044,.a 0xb2534a0824915268134561475f4701f72300123512350 0x160830000 279 [0xe004037a4301f80306da820304c2047002084b0100b581043941080936a,0x700305d94204e002095d81047241080568b,0xa8030521c2057bc105500208a501081f8004ab400807789,0xa80201c9c101500104f60000ab4004059ab],.a 0xb2538a08249182684567f615070423f41300123512350 0x160030128 449 [0x204504204500700404700400204308f0430470430080020aa40205e10200300108e001043440090140040e36a,0x1710100204600204400514300f0c20080010a8401043043090443041005003440090140041842088242040e46b,0x300209040204e1020018410882410470c10006579,0x200200104100029ab]]
def set18_19_160 : List Pair := (Classify.Pack.Term.reps18_19.drop 160).zip [.s 0x1103000000110100000003000800000102000a001a111000500004050000000365,.a 0xb2638a08249182584756f614070523f51300123412340 0x41010000 1 [0x1020a040a002c0000436a,0x20406002c0000345b],.s 0x5050300000302030200510362030c000a002a103a03d40122018203020000009e0151,.s 0xa000000080108004200000202000c0580404a000200080512000600160502001a006b,.s 0x9000000020108024b00010100050c05044000000400c8040a008400140002019e062b,.s 0x2000112010102120806020503010000110602e80138000605a203f001d4001a01840319,.s 0x103000202010025060c0114000200020320001d0604028c0c180001013909960743,.s 0x300030010030106000002000a02020008001c0410000c141400110100059c0012]
def set18_19_168 : List Pair := (Classify.Pack.Term.reps18_19.drop 168).zip [.a 0xb2436a08269162581346f675070423f45100123512350 0x161030000 608 [0xdc0101b010c16800c70c1085740081b020855c205398104da8004e402004c01017c40000c34a,0x1b00081b010855c10455c004e401021400000658b,0xdc01024000c1b010c70c10852c0081b020939810455c204f700044c0100e402009840000c789],.s 0x3000302010021080109060023010a004c0342011e00c2059a006c0212011211100427,.s 0x1100000010000008040002000400020022000009020202013400020310090c026d,.s 0x1400010320090300260000030400001026010a09100382088400000300019e0b2b,.s 0x140301010509040204080c0000011100000a010024062104a000000038018a010a,.s 0x30a03010104000902060406000001210000002800140aa91122000000380008010a]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_19_0 : good 18 openCases18_19 set18_19_0 = true := by decide +kernel
  private theorem pass18_19_8 : good 18 openCases18_19 set18_19_8 = true := by decide +kernel
  private theorem pass18_19_16 : good 18 openCases18_19 set18_19_16 = true := by decide +kernel
  private theorem pass18_19_24 : good 18 openCases18_19 set18_19_24 = true := by decide +kernel
  private theorem pass18_19_32 : good 18 openCases18_19 set18_19_32 = true := by decide +kernel
  private theorem pass18_19_40 : good 18 openCases18_19 set18_19_40 = true := by decide +kernel
  private theorem pass18_19_48 : good 18 openCases18_19 set18_19_48 = true := by decide +kernel
  private theorem pass18_19_56 : good 18 openCases18_19 set18_19_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_19_64 : good 18 openCases18_19 set18_19_64 = true := by decide +kernel
  private theorem pass18_19_72 : good 18 openCases18_19 set18_19_72 = true := by decide +kernel
  private theorem pass18_19_80 : good 18 openCases18_19 set18_19_80 = true := by decide +kernel
  private theorem pass18_19_88 : good 18 openCases18_19 set18_19_88 = true := by decide +kernel
  private theorem pass18_19_96 : good 18 openCases18_19 set18_19_96 = true := by decide +kernel
  private theorem pass18_19_104 : good 18 openCases18_19 set18_19_104 = true := by decide +kernel
  private theorem pass18_19_112 : good 18 openCases18_19 set18_19_112 = true := by decide +kernel
  private theorem pass18_19_120 : good 18 openCases18_19 set18_19_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_19_128 : good 18 openCases18_19 set18_19_128 = true := by decide +kernel
  private theorem pass18_19_136 : good 18 openCases18_19 set18_19_136 = true := by decide +kernel
  private theorem pass18_19_144 : good 18 openCases18_19 set18_19_144 = true := by decide +kernel
  private theorem pass18_19_152 : good 18 openCases18_19 set18_19_152 = true := by decide +kernel
  private theorem pass18_19_160 : good 18 openCases18_19 set18_19_160 = true := by decide +kernel
  private theorem pass18_19_168 : good 18 openCases18_19 set18_19_168 = true := by decide +kernel
end
def table18_19 := set18_19_0 ++ set18_19_8 ++ set18_19_16 ++ set18_19_24 ++ set18_19_32 ++ set18_19_40 ++ set18_19_48 ++ set18_19_56 ++ set18_19_64 ++ set18_19_72 ++ set18_19_80 ++ set18_19_88 ++ set18_19_96 ++ set18_19_104 ++ set18_19_112 ++ set18_19_120 ++ set18_19_128 ++ set18_19_136 ++ set18_19_144 ++ set18_19_152 ++ set18_19_160 ++ set18_19_168
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_19 : Eliminate 18 Classify.Pack.Term.reps18_19 openCases18_19 := by
  exact Audit.Short.finish table18_19 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_19_0 pass18_19_8) pass18_19_16) pass18_19_24) pass18_19_32) pass18_19_40) pass18_19_48) pass18_19_56) pass18_19_64) pass18_19_72) pass18_19_80) pass18_19_88) pass18_19_96) pass18_19_104) pass18_19_112) pass18_19_120) pass18_19_128) pass18_19_136) pass18_19_144) pass18_19_152) pass18_19_160) pass18_19_168) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_19 : List Nat := []
theorem final18_19 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_19 retained18_19 :=
  finish18 _ _ _ screened18_19 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_20 : Certificate := ([(0,6),(0,9),(0,11),(1,7),(1,10),(1,11),(2,8),(3,9),(4,10),(5,11),(9,11),(10,11)],[5,11,2,8,0,6,9,3,1,4,7,10],2697108,16)
end Orchard.Orbit
namespace Orchard.Stage
def s18_20_0 : List Triple := Classify.Keys.row 8 0x27b38b46b05a159256357458
def s18_20_1 : List Triple := Classify.Keys.row 8 0x27b38b46b05a159256345578
def s18_20_2 : List Triple := Classify.Keys.row 8 0x27b38b46b05a159245357568
def s18_20_3 : List Triple := Classify.Keys.row 8 0x27b38b46b05a159245356578
def s18_20_4 : List Triple := Classify.Keys.row 8 0x27b38b46b05a158259356457
def s18_20_5 : List Triple := Classify.Keys.row 8 0x27b38b46b05a158259345567
def s18_20_6 : List Triple := Classify.Keys.row 8 0x27b38b46b05a158256357459
def s18_20_7 : List Triple := Classify.Keys.row 8 0x27b38b46b05a158256345579
def s18_20_8 : List Triple := Classify.Keys.row 8 0x27b38b46b05a158245357569
def s18_20_9 : List Triple := Classify.Keys.row 8 0x27b38b46b05a158245356579
def s18_20_10 : List Triple := Classify.Keys.row 8 0x27b38b46b05a158235459567
def s18_20_11 : List Triple := Classify.Keys.row 8 0x27b38b46b05a158235457569
def s18_20_12 : List Triple := Classify.Keys.row 8 0x27b38b46b05a156245357589
def s18_20_13 : List Triple := Classify.Keys.row 8 0x27b38b46b05a156235459578
def s18_20_14 : List Triple := Classify.Keys.row 8 0x27b38b46b05a156235458579
def s18_20_15 : List Triple := Classify.Keys.row 8 0x27b38b46b05a156235457589
def s18_20_16 : List Triple := Classify.Keys.row 8 0x27b38b46b05a145256357589
def s18_20_17 : List Triple := Classify.Keys.row 8 0x27b38b46b05a145235569578
def s18_20_18 : List Triple := Classify.Keys.row 8 0x27b38b46b05a145235568579
def s18_20_19 : List Triple := Classify.Keys.row 8 0x27b38b46b05a145235567589
def s18_20_20 : List Triple := Classify.Keys.row 8 0x27b38b46b05a135256458579
def s18_20_21 : List Triple := Classify.Keys.row 8 0x27b38b46b05a135256457589
def s18_20_22 : List Triple := Classify.Keys.row 8 0x27b38b46b05a135245568579
def s18_20_23 : List Triple := Classify.Keys.row 8 0x27b38b46b05a135245567589
def s18_20_24 : List Triple := Classify.Keys.row 8 0x27b38b46b05a125356457589
def s18_20_25 : List Triple := Classify.Keys.row 8 0x27b38b46b05a125345567589
def s18_20_26 : List Triple := Classify.Keys.row 8 0x27b38b46b05815925a356457
def s18_20_27 : List Triple := Classify.Keys.row 8 0x27b38b46b05815925a345567
def s18_20_28 : List Triple := Classify.Keys.row 8 0x27b38b46b05815925635a457
def s18_20_29 : List Triple := Classify.Keys.row 8 0x27b38b46b05815925634557a
def s18_20_30 : List Triple := Classify.Keys.row 8 0x27b38b46b05815924535a567
def s18_20_31 : List Triple := Classify.Keys.row 8 0x27b38b46b05815924535756a
def s18_20_32 : List Triple := Classify.Keys.row 8 0x27b38b46b05815924535657a
def s18_20_33 : List Triple := Classify.Keys.row 8 0x27b38b46b05815923545756a
def s18_20_34 : List Triple := Classify.Keys.row 8 0x27b38b46b05815625a357459
def s18_20_35 : List Triple := Classify.Keys.row 8 0x27b38b46b05815625a345579
def s18_20_36 : List Triple := Classify.Keys.row 8 0x27b38b46b05815625935a457
def s18_20_37 : List Triple := Classify.Keys.row 8 0x27b38b46b05815625934557a
def s18_20_38 : List Triple := Classify.Keys.row 8 0x27b38b46b05815624535a579
def s18_20_39 : List Triple := Classify.Keys.row 8 0x27b38b46b05815624535759a
def s18_20_40 : List Triple := Classify.Keys.row 8 0x27b38b46b05815623545957a
def s18_20_41 : List Triple := Classify.Keys.row 8 0x27b38b46b05815623545759a
def s18_20_42 : List Triple := Classify.Keys.row 8 0x27b38b46b05814525a357569
def s18_20_43 : List Triple := Classify.Keys.row 8 0x27b38b46b05814525a356579
def s18_20_44 : List Triple := Classify.Keys.row 8 0x27b38b46b05814525935a567
def s18_20_45 : List Triple := Classify.Keys.row 8 0x27b38b46b05814525935756a
def s18_20_46 : List Triple := Classify.Keys.row 8 0x27b38b46b05814525935657a
def s18_20_47 : List Triple := Classify.Keys.row 8 0x27b38b46b05814525635a579
def s18_20_48 : List Triple := Classify.Keys.row 8 0x27b38b46b05814525635759a
def s18_20_49 : List Triple := Classify.Keys.row 8 0x27b38b46b05814523556a579
def s18_20_50 : List Triple := Classify.Keys.row 8 0x27b38b46b05814523556957a
def s18_20_51 : List Triple := Classify.Keys.row 8 0x27b38b46b05814523556759a
def s18_20_52 : List Triple := Classify.Keys.row 8 0x27b38b46b05813525945756a
def s18_20_53 : List Triple := Classify.Keys.row 8 0x27b38b46b05813525645957a
def s18_20_54 : List Triple := Classify.Keys.row 8 0x27b38b46b05813525645759a
def s18_20_55 : List Triple := Classify.Keys.row 8 0x27b38b46b05813524556a579
def s18_20_56 : List Triple := Classify.Keys.row 8 0x27b38b46b05813524556957a
def s18_20_57 : List Triple := Classify.Keys.row 8 0x27b38b46b05813524556759a
def s18_20_58 : List Triple := Classify.Keys.row 8 0x27b38b46b05812535a459567
def s18_20_59 : List Triple := Classify.Keys.row 8 0x27b38b46b05812535a457569
def s18_20_60 : List Triple := Classify.Keys.row 8 0x27b38b46b05812535745956a
def s18_20_61 : List Triple := Classify.Keys.row 8 0x27b38b46b05812535645957a
def s18_20_62 : List Triple := Classify.Keys.row 8 0x27b38b46b05812535645759a
def s18_20_63 : List Triple := Classify.Keys.row 8 0x27b38b46b05812534556a579
def s18_20_64 : List Triple := Classify.Keys.row 8 0x27b38b46b05812534556957a
def s18_20_65 : List Triple := Classify.Keys.row 8 0x27b38b46b05812534556759a
def s18_20_66 : List Triple := Classify.Keys.row 8 0x27b38b46b05715925635a458
def s18_20_67 : List Triple := Classify.Keys.row 8 0x27b38b46b05715925634558a
def s18_20_68 : List Triple := Classify.Keys.row 8 0x27b38b46b05715924535a568
def s18_20_69 : List Triple := Classify.Keys.row 8 0x27b38b46b05715924535658a
def s18_20_70 : List Triple := Classify.Keys.row 8 0x27b38b46b05715923545856a
def s18_20_71 : List Triple := Classify.Keys.row 8 0x27b38b46b05715825934556a
def s18_20_72 : List Triple := Classify.Keys.row 8 0x27b38b46b05715825635a459
def s18_20_73 : List Triple := Classify.Keys.row 8 0x27b38b46b05715825634559a
def s18_20_74 : List Triple := Classify.Keys.row 8 0x27b38b46b05715824535a569
def s18_20_75 : List Triple := Classify.Keys.row 8 0x27b38b46b05715824535659a
def s18_20_76 : List Triple := Classify.Keys.row 8 0x27b38b46b05715823545956a
def s18_20_77 : List Triple := Classify.Keys.row 8 0x27b38b46b05715625934558a
def s18_20_78 : List Triple := Classify.Keys.row 8 0x27b38b46b05715624535a589
def s18_20_79 : List Triple := Classify.Keys.row 8 0x27b38b46b05715623545958a
def s18_20_80 : List Triple := Classify.Keys.row 8 0x27b38b46b05715623545859a
def s18_20_81 : List Triple := Classify.Keys.row 8 0x27b38b46b05714525935658a
def s18_20_82 : List Triple := Classify.Keys.row 8 0x27b38b46b05714525635a589
def s18_20_83 : List Triple := Classify.Keys.row 8 0x27b38b46b05714523556a589
def s18_20_84 : List Triple := Classify.Keys.row 8 0x27b38b46b05714523556958a
def s18_20_85 : List Triple := Classify.Keys.row 8 0x27b38b46b05714523556859a
def s18_20_86 : List Triple := Classify.Keys.row 8 0x27b38b46b05713525945856a
def s18_20_87 : List Triple := Classify.Keys.row 8 0x27b38b46b05713525645958a
def s18_20_88 : List Triple := Classify.Keys.row 8 0x27b38b46b05713525645859a
def s18_20_89 : List Triple := Classify.Keys.row 8 0x27b38b46b05713524556a589
def s18_20_90 : List Triple := Classify.Keys.row 8 0x27b38b46b05713524556958a
def s18_20_91 : List Triple := Classify.Keys.row 8 0x27b38b46b05713524556859a
def s18_20_92 : List Triple := Classify.Keys.row 8 0x27b38b46b05712535645958a
def s18_20_93 : List Triple := Classify.Keys.row 8 0x27b38b46b05712535645859a
def s18_20_94 : List Triple := Classify.Keys.row 8 0x27b38b46b05712534556a589
def s18_20_95 : List Triple := Classify.Keys.row 8 0x27b38b46b05712534556958a
def s18_20_96 : List Triple := Classify.Keys.row 8 0x27b38b46b05712534556859a
def s18_20_97 : List Triple := Classify.Keys.row 8 0x27b38b46b04515925635758a
def s18_20_98 : List Triple := Classify.Keys.row 8 0x27b38b46b04515923556a578
def s18_20_99 : List Triple := Classify.Keys.row 8 0x27b38b46b04515923556857a
def s18_20_100 : List Triple := Classify.Keys.row 8 0x27b38b46b04515923556758a
def s18_20_101 : List Triple := Classify.Keys.row 8 0x27b38b46b04515825935756a
def s18_20_102 : List Triple := Classify.Keys.row 8 0x27b38b46b04515825935657a
def s18_20_103 : List Triple := Classify.Keys.row 8 0x27b38b46b04515825635759a
def s18_20_104 : List Triple := Classify.Keys.row 8 0x27b38b46b04515823556a579
def s18_20_105 : List Triple := Classify.Keys.row 8 0x27b38b46b04515823556957a
def s18_20_106 : List Triple := Classify.Keys.row 8 0x27b38b46b04515823556759a
def s18_20_107 : List Triple := Classify.Keys.row 8 0x27b38b46b04515625935758a
def s18_20_108 : List Triple := Classify.Keys.row 8 0x27b38b46b04515623557a589
def s18_20_109 : List Triple := Classify.Keys.row 8 0x27b38b46b04515623557958a
def s18_20_110 : List Triple := Classify.Keys.row 8 0x27b38b46b04515623557859a
def s18_20_111 : List Triple := Classify.Keys.row 8 0x27b38b46b04513525956857a
def s18_20_112 : List Triple := Classify.Keys.row 8 0x27b38b46b04513525956758a
def s18_20_113 : List Triple := Classify.Keys.row 8 0x27b38b46b04513525657a589
def s18_20_114 : List Triple := Classify.Keys.row 8 0x27b38b46b04513525657958a
def s18_20_115 : List Triple := Classify.Keys.row 8 0x27b38b46b04513525657859a
def s18_20_116 : List Triple := Classify.Keys.row 8 0x27b38b46b04512535756a589
def s18_20_117 : List Triple := Classify.Keys.row 8 0x27b38b46b04512535756958a
def s18_20_118 : List Triple := Classify.Keys.row 8 0x27b38b46b04512535756859a
def s18_20_119 : List Triple := Classify.Keys.row 8 0x27b38b46b04512535657a589
def s18_20_120 : List Triple := Classify.Keys.row 8 0x27b38b46b04512535657958a
def s18_20_121 : List Triple := Classify.Keys.row 8 0x27b38b46b04512535657859a
def s18_20_122 : List Triple := Classify.Keys.row 8 0x27b38b46b03515925645857a
def s18_20_123 : List Triple := Classify.Keys.row 8 0x27b38b46b03515925645758a
def s18_20_124 : List Triple := Classify.Keys.row 8 0x27b38b46b03515924556857a
def s18_20_125 : List Triple := Classify.Keys.row 8 0x27b38b46b03515924556758a
def s18_20_126 : List Triple := Classify.Keys.row 8 0x27b38b46b03515825645957a
def s18_20_127 : List Triple := Classify.Keys.row 8 0x27b38b46b03515825645759a
def s18_20_128 : List Triple := Classify.Keys.row 8 0x27b38b46b03515824556957a
def s18_20_129 : List Triple := Classify.Keys.row 8 0x27b38b46b03515824556759a
def s18_20_130 : List Triple := Classify.Keys.row 8 0x27b38b46b03515625945758a
def s18_20_131 : List Triple := Classify.Keys.row 8 0x27b38b46b03515624557a589
def s18_20_132 : List Triple := Classify.Keys.row 8 0x27b38b46b03515624557958a
def s18_20_133 : List Triple := Classify.Keys.row 8 0x27b38b46b03515624557859a
def s18_20_134 : List Triple := Classify.Keys.row 8 0x27b38b46b03514525956758a
def s18_20_135 : List Triple := Classify.Keys.row 8 0x27b38b46b03514525657a589
def s18_20_136 : List Triple := Classify.Keys.row 8 0x27b38b46b03514525657958a
def s18_20_137 : List Triple := Classify.Keys.row 8 0x27b38b46b03514525657859a
def s18_20_138 : List Triple := Classify.Keys.row 8 0x27b38b46b03512545956758a
def s18_20_139 : List Triple := Classify.Keys.row 8 0x27b38b46b03512545856759a
def s18_20_140 : List Triple := Classify.Keys.row 8 0x27b38b46b03512545756958a
def s18_20_141 : List Triple := Classify.Keys.row 8 0x27b38b46b03512545756859a
def s18_20_142 : List Triple := Classify.Keys.row 8 0x27b38b46b02515935645758a
def s18_20_143 : List Triple := Classify.Keys.row 8 0x27b38b46b02515934556758a
def s18_20_144 : List Triple := Classify.Keys.row 8 0x27b38b46b02515835645759a
def s18_20_145 : List Triple := Classify.Keys.row 8 0x27b38b46b02515834556759a
def s18_20_146 : List Triple := Classify.Keys.row 8 0x27b38b46b02515635745958a
def s18_20_147 : List Triple := Classify.Keys.row 8 0x27b38b46b02515635745859a
def s18_20_148 : List Triple := Classify.Keys.row 8 0x27b38b46b02515634557958a
def s18_20_149 : List Triple := Classify.Keys.row 8 0x27b38b46b02515634557859a
def s18_20_150 : List Triple := Classify.Keys.row 8 0x27b38b46b02514535756958a
def s18_20_151 : List Triple := Classify.Keys.row 8 0x27b38b46b02514535756859a
def s18_20_152 : List Triple := Classify.Keys.row 8 0x27b38b46b02514535657958a
def s18_20_153 : List Triple := Classify.Keys.row 8 0x27b38b46b02514535657859a
def s18_20_154 : List Triple := Classify.Keys.row 8 0x27b38b46b02513545856759a
def s18_20_155 : List Triple := Classify.Keys.row 8 0x27b38b46b02513545756859a
def s18_20_156 : List Triple := Classify.Keys.row 8 0x27b38b46b01525635745859a
def s18_20_157 : List Triple := Classify.Keys.row 8 0x27b38b46b01525634557859a
def s18_20_158 : List Triple := Classify.Keys.row 8 0x27b38b46b01524535756859a
def s18_20_159 : List Triple := Classify.Keys.row 8 0x27b38b46b01524535657859a
def s18_20_160 : List Triple := Classify.Keys.row 8 0x27b36b48b05a159256358457
def s18_20_161 : List Triple := Classify.Keys.row 8 0x27b36b48b05a159256345578
def s18_20_162 : List Triple := Classify.Keys.row 8 0x27b36b48b05a159245357568
def s18_20_163 : List Triple := Classify.Keys.row 8 0x27b36b48b05a159235457568
def s18_20_164 : List Triple := Classify.Keys.row 8 0x27b36b48b05a158259357456
def s18_20_165 : List Triple := Classify.Keys.row 8 0x27b36b48b05a158259345567
def s18_20_166 : List Triple := Classify.Keys.row 8 0x27b36b48b05a158256357459
def s18_20_167 : List Triple := Classify.Keys.row 8 0x27b36b48b05a158256345579
def s18_20_168 : List Triple := Classify.Keys.row 8 0x27b36b48b05a158245357569
def s18_20_169 : List Triple := Classify.Keys.row 8 0x27b36b48b05a158235459567
def s18_20_170 : List Triple := Classify.Keys.row 8 0x27b36b48b05a158235457569
def s18_20_171 : List Triple := Classify.Keys.row 8 0x27b36b48b05a158235456579
def s18_20_172 : List Triple := Classify.Keys.row 8 0x27b36b48b05a156259358457
def s18_20_173 : List Triple := Classify.Keys.row 8 0x27b36b48b05a156259345578
def s18_20_174 : List Triple := Classify.Keys.row 8 0x27b36b48b05a156245358579
def s18_20_175 : List Triple := Classify.Keys.row 8 0x27b36b48b05a156245357589
def s18_20_176 : List Triple := Classify.Keys.row 8 0x27b36b48b05a156235459578
def s18_20_177 : List Triple := Classify.Keys.row 8 0x27b36b48b05a156235457589
def s18_20_178 : List Triple := Classify.Keys.row 8 0x27b36b48b05a145259358567
def s18_20_179 : List Triple := Classify.Keys.row 8 0x27b36b48b05a145259357568
def s18_20_180 : List Triple := Classify.Keys.row 8 0x27b36b48b05a145256358579
def s18_20_181 : List Triple := Classify.Keys.row 8 0x27b36b48b05a145256357589
def s18_20_182 : List Triple := Classify.Keys.row 8 0x27b36b48b05a145235569578
def s18_20_183 : List Triple := Classify.Keys.row 8 0x27b36b48b05a145235568579
def s18_20_184 : List Triple := Classify.Keys.row 8 0x27b36b48b05a145235567589
def s18_20_185 : List Triple := Classify.Keys.row 8 0x27b36b48b05a135259457568
def s18_20_186 : List Triple := Classify.Keys.row 8 0x27b36b48b05a135259456578
def s18_20_187 : List Triple := Classify.Keys.row 8 0x27b36b48b05a135256459578
def s18_20_188 : List Triple := Classify.Keys.row 8 0x27b36b48b05a135256457589
def s18_20_189 : List Triple := Classify.Keys.row 8 0x27b36b48b05a135245569578
def s18_20_190 : List Triple := Classify.Keys.row 8 0x27b36b48b05a135245568579
def s18_20_191 : List Triple := Classify.Keys.row 8 0x27b36b48b05a135245567589
def s18_20_192 : List Triple := Classify.Keys.row 8 0x27b36b48b05a125358459567
def s18_20_193 : List Triple := Classify.Keys.row 8 0x27b36b48b05a125358457569
def s18_20_194 : List Triple := Classify.Keys.row 8 0x27b36b48b05a125358456579
def s18_20_195 : List Triple := Classify.Keys.row 8 0x27b36b48b05a125357459568
def s18_20_196 : List Triple := Classify.Keys.row 8 0x27b36b48b05a125357456589
def s18_20_197 : List Triple := Classify.Keys.row 8 0x27b36b48b05a125345569578
def s18_20_198 : List Triple := Classify.Keys.row 8 0x27b36b48b05a125345568579
def s18_20_199 : List Triple := Classify.Keys.row 8 0x27b36b48b05a125345567589
def s18_20_200 : List Triple := Classify.Keys.row 8 0x27b36b48b05815625a357459
def s18_20_201 : List Triple := Classify.Keys.row 8 0x27b36b48b05815625a345579
def s18_20_202 : List Triple := Classify.Keys.row 8 0x27b36b48b05815625935a457
def s18_20_203 : List Triple := Classify.Keys.row 8 0x27b36b48b05815625934557a
def s18_20_204 : List Triple := Classify.Keys.row 8 0x27b36b48b05815624535a579
def s18_20_205 : List Triple := Classify.Keys.row 8 0x27b36b48b05815623545957a
def s18_20_206 : List Triple := Classify.Keys.row 8 0x27b36b48b05814525a357569
def s18_20_207 : List Triple := Classify.Keys.row 8 0x27b36b48b05814525935756a
def s18_20_208 : List Triple := Classify.Keys.row 8 0x27b36b48b05814525635a579
def s18_20_209 : List Triple := Classify.Keys.row 8 0x27b36b48b05814523556a579
def s18_20_210 : List Triple := Classify.Keys.row 8 0x27b36b48b05814523556957a
def s18_20_211 : List Triple := Classify.Keys.row 8 0x27b36b48b05813525a459567
def s18_20_212 : List Triple := Classify.Keys.row 8 0x27b36b48b05813525a457569
def s18_20_213 : List Triple := Classify.Keys.row 8 0x27b36b48b05813525a456579
def s18_20_214 : List Triple := Classify.Keys.row 8 0x27b36b48b05813525945756a
def s18_20_215 : List Triple := Classify.Keys.row 8 0x27b36b48b05813525645957a
def s18_20_216 : List Triple := Classify.Keys.row 8 0x27b36b48b05813524556a579
def s18_20_217 : List Triple := Classify.Keys.row 8 0x27b36b48b05813524556957a
def s18_20_218 : List Triple := Classify.Keys.row 8 0x27b36b48b05812535a459567
def s18_20_219 : List Triple := Classify.Keys.row 8 0x27b36b48b05812535a457569
def s18_20_220 : List Triple := Classify.Keys.row 8 0x27b36b48b05812535a456579
def s18_20_221 : List Triple := Classify.Keys.row 8 0x27b36b48b05812535745956a
def s18_20_222 : List Triple := Classify.Keys.row 8 0x27b36b48b05812534556a579
def s18_20_223 : List Triple := Classify.Keys.row 8 0x27b36b48b05812534556957a
def s18_20_224 : List Triple := Classify.Keys.row 8 0x27b36b48b05715825a345569
def s18_20_225 : List Triple := Classify.Keys.row 8 0x27b36b48b05715825635a459
def s18_20_226 : List Triple := Classify.Keys.row 8 0x27b36b48b05715824535a569
def s18_20_227 : List Triple := Classify.Keys.row 8 0x27b36b48b05715823545956a
def s18_20_228 : List Triple := Classify.Keys.row 8 0x27b36b48b05715623545958a
def s18_20_229 : List Triple := Classify.Keys.row 8 0x27b36b48b05714525a358569
def s18_20_230 : List Triple := Classify.Keys.row 8 0x27b36b48b05714523556958a
def s18_20_231 : List Triple := Classify.Keys.row 8 0x27b36b48b05713525645958a
def s18_20_232 : List Triple := Classify.Keys.row 8 0x27b36b48b05713524556958a
def s18_20_233 : List Triple := Classify.Keys.row 8 0x27b36b48b05712534556958a
def s18_20_234 : List Triple := Classify.Keys.row 8 0x27b36b48b03515825a457569
def s18_20_235 : List Triple := Classify.Keys.row 8 0x27b36b48b03515824556957a
def s18_20_236 : List Triple := Classify.Keys.row 8 0x27b36b48b03512545756958a
def s18_20_237 : List Triple := Classify.Keys.row 3 0x27b38b46b
def s18_20_238 : List Triple := Classify.Keys.row 3 0x27b36b48b
def s18_20_239 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_20_0 : List (List Triple) := [s18_20_0,s18_20_1,s18_20_2,s18_20_3,s18_20_4,s18_20_5,s18_20_6,s18_20_7,s18_20_8,s18_20_9,s18_20_10,s18_20_11,s18_20_12,s18_20_13,s18_20_14,s18_20_15,s18_20_16,s18_20_17,s18_20_18,s18_20_19,s18_20_20,s18_20_21,s18_20_22,s18_20_23,s18_20_24,s18_20_25,s18_20_26,s18_20_27,s18_20_28,s18_20_29,s18_20_30,s18_20_31,s18_20_32,s18_20_33,s18_20_34,s18_20_35,s18_20_36,s18_20_37,s18_20_38,s18_20_39,s18_20_40,s18_20_41,s18_20_42,s18_20_43,s18_20_44,s18_20_45,s18_20_46,s18_20_47,s18_20_48,s18_20_49,s18_20_50,s18_20_51,s18_20_52,s18_20_53,s18_20_54,s18_20_55,s18_20_56,s18_20_57,s18_20_58,s18_20_59,s18_20_60,s18_20_61,s18_20_62,s18_20_63,s18_20_64,s18_20_65,s18_20_66,s18_20_67,s18_20_68,s18_20_69,s18_20_70,s18_20_71,s18_20_72,s18_20_73,s18_20_74,s18_20_75,s18_20_76,s18_20_77,s18_20_78,s18_20_79,s18_20_80,s18_20_81,s18_20_82,s18_20_83,s18_20_84,s18_20_85,s18_20_86,s18_20_87,s18_20_88,s18_20_89,s18_20_90,s18_20_91,s18_20_92,s18_20_93,s18_20_94,s18_20_95,s18_20_96,s18_20_97,s18_20_98,s18_20_99,s18_20_100,s18_20_101,s18_20_102,s18_20_103,s18_20_104,s18_20_105,s18_20_106,s18_20_107,s18_20_108,s18_20_109,s18_20_110,s18_20_111,s18_20_112,s18_20_113,s18_20_114,s18_20_115,s18_20_116,s18_20_117,s18_20_118,s18_20_119,s18_20_120,s18_20_121,s18_20_122,s18_20_123,s18_20_124,s18_20_125,s18_20_126,s18_20_127,s18_20_128,s18_20_129,s18_20_130,s18_20_131,s18_20_132,s18_20_133,s18_20_134,s18_20_135,s18_20_136,s18_20_137,s18_20_138,s18_20_139,s18_20_140,s18_20_141,s18_20_142,s18_20_143,s18_20_144,s18_20_145,s18_20_146,s18_20_147,s18_20_148,s18_20_149,s18_20_150,s18_20_151,s18_20_152,s18_20_153,s18_20_154,s18_20_155,s18_20_156,s18_20_157,s18_20_158,s18_20_159]
private def sub18_20_0b1 : List Triple := Classify.Keys.row 4 0x27b38b46b015
private def maps18_20_0b1 : List Nat := [892786598731404853321359419670687,892786598731404853321359419670681,892786598731404853321359419670649,892786598731404853321359419670685,892786598731404853321359419670665,892786598731404853321359419670643,892786598731404853321359419670677,892786598731404853321359419670661,892786598731404853321359419670638,946151871999683390547705184125087,892786598731404853321359419670683,892786598731404853321359419670669,892786598731404853321359419670686,892786598731404853321359419670679,892786598731404853321359419670646,892786598731404853321359419670624,892786598731404853321359419670619,892786598731404853321359419670613,946151871999683390547705184125085,892786598731404853321359419670682,892786598731404853321359419670667,892786598731404853321359419670684,892786598731404853321359419670675,892786598731404853321359419670621,892786598731404853321359419670616,892786598731404853321359419670608,892786598731404853321359419670673,892786598731404853321359419670657,892786598731404853321359419670634,892786598731404853321359419670672,892786598731404853321359419670655,892786598731404853321359419670631,892786598731404853321359419670603,892786598731404853321359419670601,892786598731404853321359419670593,892786598731404853321359419670585,892786598731404853321359419670579,892786598731404853321359419670590,892786598731404853321359419670582,892786598731404853321359419670569,892786598731404853321359419670576,892786598731404853321359419670567]
private def sub18_20_0b2 : List Triple := Classify.Keys.row 4 0x27b38b46b025
private def maps18_20_0b2 : List Nat := [946151871999683390547705184125083,892786598731404853321359419670680,892786598731404853321359419670648,946151871999683390547705184125082,892786598731404853321359419670664,892786598731404853321359419670642,892786598731404853321359419670676,892786598731404853321359419670660,892786598731404853321359419670637,946151871999683390547705184125081,946151871999683390547705184125080,892786598731404853321359419670668,946151871999683390547705184125079,892786598731404853321359419670678,892786598731404853321359419670645,892786598731404853321359419670623,892786598731404853321359419670618,892786598731404853321359419670612,946151871999683390547705184125077,946151871999683390547705184125076,892786598731404853321359419670666,946151871999683390547705184125075,892786598731404853321359419670674,892786598731404853321359419670620,892786598731404853321359419670615,892786598731404853321359419670607,946151871999683390547705184125073,892786598731404853321359419670662,892786598731404853321359419670640,946151871999683390547705184125072,892786598731404853321359419670658,892786598731404853321359419670635,892786598731404853321359419670609,892786598731404853321359419670605,892786598731404853321359419670671,892786598731404853321359419670653,892786598731404853321359419670628,892786598731404853321359419670670,892786598731404853321359419670651,892786598731404853321359419670625,892786598731404853321359419670597,892786598731404853321359419670595]
private def sub18_20_0b3 : List Triple := Classify.Keys.row 4 0x27b38b46b035
private def maps18_20_0b3 : List Nat := [946151871999683390547705184125069,946151871999683390547705184125068,892786598731404853321359419670647,946151871999683390547705184125067,892786598731404853321359419670663,892786598731404853321359419670641,946151871999683390547705184125066,892786598731404853321359419670659,892786598731404853321359419670636,946151871999683390547705184125065,946151871999683390547705184125064,946151871999683390547705184125063,946151871999683390547705184125062,892786598731404853321359419670656,892786598731404853321359419670633,892786598731404853321359419670592,892786598731404853321359419670584,892786598731404853321359419670578,946151871999683390547705184125061,946151871999683390547705184125060,946151871999683390547705184125059,946151871999683390547705184125058,892786598731404853321359419670654,892786598731404853321359419670589,892786598731404853321359419670581,892786598731404853321359419670568,946151871999683390547705184125057,946151871999683390547705184125056,892786598731404853321359419670639,946151871999683390547705184125055,946151871999683390547705184125054,892786598731404853321359419670630,892786598731404853321359419670574,892786598731404853321359419670565,946151871999683390547705184125053,892786598731404853321359419670652,892786598731404853321359419670627,946151871999683390547705184125051,892786598731404853321359419670650,892786598731404853321359419670560,892786598731404853321359419670557]
private def sub18_20_0b4 : List Triple := Classify.Keys.row 4 0x27b38b46b045
private def maps18_20_0b4 : List Nat := [946151871999683390547705184125049,946151871999683390547705184125048,946151871999683390547705184125047,946151871999683390547705184125046,946151871999683390547705184125045,892786598731404853321359419670644,892786598731404853321359419670622,892786598731404853321359419670617,892786598731404853321359419670611,946151871999683390547705184125043,946151871999683390547705184125042,946151871999683390547705184125041,946151871999683390547705184125040,946151871999683390547705184125039,892786598731404853321359419670632,892786598731404853321359419670591,892786598731404853321359419670583,892786598731404853321359419670577,946151871999683390547705184125038,946151871999683390547705184125037,946151871999683390547705184125036,946151871999683390547705184125035,892786598731404853321359419670604,892786598731404853321359419670588,946151871999683390547705184125034,946151871999683390547705184125033,946151871999683390547705184125032,946151871999683390547705184125031,892786598731404853321359419670614,946151871999683390547705184125030,892786598731404853321359419670629,892786598731404853321359419670599,892786598731404853321359419670580,892786598731404853321359419670573,946151871999683390547705184125028,946151871999683390547705184125027,892786598731404853321359419670626,946151871999683390547705184125025,892786598731404853321359419670598,892786598731404853321359419670561,892786598731404853321359419670559]
private def sub18_20_0b7 : List Triple := Classify.Keys.row 4 0x27b38b46b057
private def maps18_20_0b7 : List Nat := [946151871999683390547705184125024,946151871999683390547705184125023,946151871999683390547705184125022,946151871999683390547705184125021,946151871999683390547705184125020,892786598731404853321359419670610,892786598731404853321359419670606,946151871999683390547705184125019,946151871999683390547705184125018,946151871999683390547705184125017,946151871999683390547705184125016,946151871999683390547705184125015,946151871999683390547705184125014,892786598731404853321359419670575,892786598731404853321359419670566,946151871999683390547705184125013,946151871999683390547705184125012,946151871999683390547705184125011,946151871999683390547705184125010,946151871999683390547705184125009,892786598731404853321359419670602,892786598731404853321359419670587,946151871999683390547705184125008,946151871999683390547705184125007,946151871999683390547705184125006,946151871999683390547705184125005,892786598731404853321359419670600,892786598731404853321359419670586,946151871999683390547705184125004,946151871999683390547705184125003,946151871999683390547705184125002,946151871999683390547705184125001,946151871999683390547705184125000,946151871999683390547705184124999,892786598731404853321359419670572,892786598731404853321359419670564,946151871999683390547705184124998,946151871999683390547705184124997,892786598731404853321359419670596,946151871999683390547705184124995,892786598731404853321359419670594,892786598731404853321359419670558,892786598731404853321359419670556]
private def sub18_20_0b8 : List Triple := Classify.Keys.row 4 0x27b38b46b058
private def maps18_20_0b8 : List Nat := [946151871999683390547705184124993,946151871999683390547705184124992,946151871999683390547705184124991,946151871999683390547705184124990,946151871999683390547705184124989,946151871999683390547705184124988,946151871999683390547705184124987,946151871999683390547705184124986,946151871999683390547705184124985,946151871999683390547705184124984,946151871999683390547705184124983,946151871999683390547705184124982,946151871999683390547705184124981,946151871999683390547705184124980,892786598731404853321359419670571,892786598731404853321359419670563,946151871999683390547705184124979,946151871999683390547705184124978,946151871999683390547705184124977,946151871999683390547705184124976,946151871999683390547705184124975,946151871999683390547705184124974,946151871999683390547705184124973,946151871999683390547705184124972,946151871999683390547705184124971,892786598731404853321359419670570,946151871999683390547705184124969,946151871999683390547705184124968,946151871999683390547705184124967,946151871999683390547705184124966,946151871999683390547705184124965,946151871999683390547705184124964,946151871999683390547705184124963,892786598731404853321359419670562,946151871999683390547705184124961,946151871999683390547705184124960,946151871999683390547705184124959,946151871999683390547705184124958,946151871999683390547705184124957,946151871999683390547705184124956,892786598731404853321359419670555,892786598731404853321359419670554]
private def sub18_20_0b10 : List Triple := Classify.Keys.row 4 0x27b38b46b05a
private def maps18_20_0b10 : List Nat := [892786598731404853321359419670553,892786598731404853321359419670551,892786598731404853321359419670547,892786598731404853321359419670552,892786598731404853321359419670549,892786598731404853321359419670543,892786598731404853321359419670544,892786598731404853321359419670540,946151871999683390547705184124951,892786598731404853321359419670550,892786598731404853321359419670546,946151871999683390547705184124949,892786598731404853321359419670548,892786598731404853321359419670542,892786598731404853321359419670537,892786598731404853321359419670535,946151871999683390547705184124947,946151871999683390547705184124946,892786598731404853321359419670545,946151871999683390547705184124944,892786598731404853321359419670539,892786598731404853321359419670536,946151871999683390547705184124943,946151871999683390547705184124942,892786598731404853321359419670541,946151871999683390547705184124940,892786598731404853321359419670538,892786598731404853321359419670534,946151871999683390547705184124939,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,946151871999683390547705184124935,946151871999683390547705184124934,892786598731404853321359419670533,892786598731404853321359419670532,892786598731404853321359419670531,892786598731404853321359419670529,946151871999683390547705184124931,892786598731404853321359419670530,946151871999683390547705184124929,892786598731404853321359419670528]
private def first18_20_0 : List (List Triple) := [sub18_20_0b1,sub18_20_0b2,sub18_20_0b3,sub18_20_0b4,sub18_20_0b7,sub18_20_0b8,sub18_20_0b10]
private def id18_20_0 : List Nat := [946151871999683390547705184124928,946151871999683390547705184124929,946151871999683390547705184124930,946151871999683390547705184124931,946151871999683390547705184124932,946151871999683390547705184124933,946151871999683390547705184124934]
def kids18_20_1 : List (List Triple) := [s18_20_160,s18_20_161,s18_20_162,s18_20_163,s18_20_164,s18_20_165,s18_20_166,s18_20_167,s18_20_168,s18_20_169,s18_20_170,s18_20_171,s18_20_172,s18_20_173,s18_20_174,s18_20_175,s18_20_176,s18_20_177,s18_20_178,s18_20_179,s18_20_180,s18_20_181,s18_20_182,s18_20_183,s18_20_184,s18_20_185,s18_20_186,s18_20_187,s18_20_188,s18_20_189,s18_20_190,s18_20_191,s18_20_192,s18_20_193,s18_20_194,s18_20_195,s18_20_196,s18_20_197,s18_20_198,s18_20_199,s18_20_200,s18_20_201,s18_20_202,s18_20_203,s18_20_204,s18_20_205,s18_20_206,s18_20_207,s18_20_208,s18_20_209,s18_20_210,s18_20_211,s18_20_212,s18_20_213,s18_20_214,s18_20_215,s18_20_216,s18_20_217,s18_20_218,s18_20_219,s18_20_220,s18_20_221,s18_20_222,s18_20_223,s18_20_224,s18_20_225,s18_20_226,s18_20_227,s18_20_228,s18_20_229,s18_20_230,s18_20_231,s18_20_232,s18_20_233,s18_20_234,s18_20_235,s18_20_236]
private def sub18_20_1b1 : List Triple := Classify.Keys.row 4 0x27b36b48b015
private def maps18_20_1b1 : List Nat := [943299426092122401220214053552129,900393895242019714103548806955040,900393895242019714103548806955026,943299426092122401220214053552128,900393895242019714103548806955041,900393895242019714103548806955020,900393895242019714103548806955042,900393895242019714103548806955028,900393895242019714103548806955022,900393895242019714103548806955009,900393895242019714103548806955045,900393895242019714103548806955021,943299426092122401220214053552130,900393895242019714103548806955030,900393895242019714103548806955024,900393895242019714103548806955034,900393895242019714103548806955035,900393895242019714103548806955037,900393895242019714103548806955010,900393895242019714103548806955043,900393895242019714103548806955027,900393895242019714103548806955046,943299426092122401220214053552131,900393895242019714103548806955031,900393895242019714103548806955033,900393895242019714103548806955038,900393895242019714103548806955044,900393895242019714103548806955029,900393895242019714103548806955023,900393895242019714103548806955047,900393895242019714103548806955032,900393895242019714103548806955025,900393895242019714103548806955039,900393895242019714103548806955036,900393895242019714103548806955012,900393895242019714103548806955014,900393895242019714103548806955016,900393895242019714103548806955013,900393895242019714103548806955015,900393895242019714103548806955017,900393895242019714103548806955018,900393895242019714103548806955019]
private def sub18_20_1b2 : List Triple := Classify.Keys.row 4 0x27b36b48b025
private def maps18_20_1b2 : List Nat := [943299426092122401220214053552141,900393895242019714103548806955066,943299426092122401220214053552171,943299426092122401220214053552140,900393895242019714103548806955067,943299426092122401220214053552170,900393895242019714103548806955068,900393895242019714103548806955056,900393895242019714103548806955052,943299426092122401220214053552146,900393895242019714103548806955071,900393895242019714103548806955051,943299426092122401220214053552147,900393895242019714103548806955058,900393895242019714103548806955053,943299426092122401220214053552175,900393895242019714103548806955063,900393895242019714103548806955065,943299426092122401220214053552154,900393895242019714103548806955069,900393895242019714103548806955055,900393895242019714103548806955070,943299426092122401220214053552153,900393895242019714103548806955057,943299426092122401220214053552182,900393895242019714103548806955064,943299426092122401220214053552132,900393895242019714103548806955054,900393895242019714103548806955048,943299426092122401220214053552133,900393895242019714103548806955049,900393895242019714103548806955059,900393895242019714103548806955060,900393895242019714103548806955061,897541449334458724776057676382247,897541449334458724776057676382232,897541449334458724776057676382239,897541449334458724776057676382244,897541449334458724776057676382229,897541449334458724776057676382236,897541449334458724776057676382223,897541449334458724776057676382225]
private def sub18_20_1b3 : List Triple := Classify.Keys.row 4 0x27b36b48b035
private def maps18_20_1b3 : List Nat := [943299426092122401220214053552165,943299426092122401220214053552201,943299426092122401220214053552191,943299426092122401220214053552161,897541449334458724776057676382284,943299426092122401220214053552187,897541449334458724776057676382281,897541449334458724776057676382278,897541449334458724776057676382280,943299426092122401220214053552150,943299426092122401220214053552198,943299426092122401220214053552178,897541449334458724776057676382271,897541449334458724776057676382258,897541449334458724776057676382265,943299426092122401220214053552174,943299426092122401220214053552197,900393895242019714103548806955083,943299426092122401220214053552157,943299426092122401220214053552200,943299426092122401220214053552185,897541449334458724776057676382267,943299426092122401220214053552180,897541449334458724776057676382274,943299426092122401220214053552136,943299426092122401220214053552203,943299426092122401220214053552194,943299426092122401220214053552138,897541449334458724776057676382277,897541449334458724776057676382254,897541449334458724776057676382260,943299426092122401220214053552192,897541449334458724776057676382282,897541449334458724776057676382272,897541449334458724776057676382245,897541449334458724776057676382230,897541449334458724776057676382237,897541449334458724776057676382241,897541449334458724776057676382216,897541449334458724776057676382218]
private def sub18_20_1b4 : List Triple := Classify.Keys.row 4 0x27b36b48b045
private def maps18_20_1b4 : List Nat := [943299426092122401220214053552160,900393895242019714103548806955081,943299426092122401220214053552186,943299426092122401220214053552163,900393895242019714103548806955078,900393895242019714103548806955076,943299426092122401220214053552189,900393895242019714103548806955079,900393895242019714103548806955080,943299426092122401220214053552144,943299426092122401220214053552196,943299426092122401220214053552173,897541449334458724776057676382270,897541449334458724776057676382257,897541449334458724776057676382264,943299426092122401220214053552168,900393895242019714103548806955073,900393895242019714103548806955074,943299426092122401220214053552155,943299426092122401220214053552199,943299426092122401220214053552183,897541449334458724776057676382268,897541449334458724776057676382256,897541449334458724776057676382252,943299426092122401220214053552179,900393895242019714103548806955075,943299426092122401220214053552134,900393895242019714103548806955077,943299426092122401220214053552193,943299426092122401220214053552137,943299426092122401220214053552195,897541449334458724776057676382261,897541449334458724776057676382249,900393895242019714103548806955072,897541449334458724776057676382246,897541449334458724776057676382231,897541449334458724776057676382238,897541449334458724776057676382242,897541449334458724776057676382228,897541449334458724776057676382222,897541449334458724776057676382219,897541449334458724776057676382215]
private def sub18_20_1b7 : List Triple := Classify.Keys.row 4 0x27b36b48b057
private def maps18_20_1b7 : List Nat := [943299426092122401220214053552162,946151871999683390547705184125001,943299426092122401220214053552188,943299426092122401220214053552166,897541449334458724776057676382279,943299426092122401220214053552190,897541449334458724776057676382276,943299426092122401220214053552142,946151871999683390547705184125000,943299426092122401220214053552172,946151871999683390547705184124999,897541449334458724776057676382269,943299426092122401220214053552169,897541449334458724776057676382275,943299426092122401220214053552148,946151871999683390547705184124998,943299426092122401220214053552176,943299426092122401220214053552151,943299426092122401220214053552177,897541449334458724776057676382263,897541449334458724776057676382253,946151871999683390547705184124997,946151871999683390547705184124996,943299426092122401220214053552158,943299426092122401220214053552184,897541449334458724776057676382266,943299426092122401220214053552181,897541449334458724776057676382273,943299426092122401220214053552135,946151871999683390547705184124995,946151871999683390547705184124994,943299426092122401220214053552139,946151871999683390547705184124993,897541449334458724776057676382259,897541449334458724776057676382248,946151871999683390547705184124992,897541449334458724776057676382243,897541449334458724776057676382235,897541449334458724776057676382224,897541449334458724776057676382240,897541449334458724776057676382217,897541449334458724776057676382214]
private def sub18_20_1b8 : List Triple := Classify.Keys.row 4 0x27b36b48b058
private def maps18_20_1b8 : List Nat := [943299426092122401220214053552164,946151871999683390547705184124991,946151871999683390547705184124990,943299426092122401220214053552167,946151871999683390547705184124989,946151871999683390547705184124988,946151871999683390547705184124987,946151871999683390547705184124986,943299426092122401220214053552143,946151871999683390547705184124985,946151871999683390547705184124984,943299426092122401220214053552145,946151871999683390547705184124983,897541449334458724776057676382255,897541449334458724776057676382262,946151871999683390547705184124981,946151871999683390547705184124980,946151871999683390547705184124979,943299426092122401220214053552149,946151871999683390547705184124978,946151871999683390547705184124977,943299426092122401220214053552152,946151871999683390547705184124976,946151871999683390547705184124975,897541449334458724776057676382251,946151871999683390547705184124974,943299426092122401220214053552156,946151871999683390547705184124973,943299426092122401220214053552159,946151871999683390547705184124972,946151871999683390547705184124971,897541449334458724776057676382250,946151871999683390547705184124969,946151871999683390547705184124968,897541449334458724776057676382227,897541449334458724776057676382233,897541449334458724776057676382234,897541449334458724776057676382221,897541449334458724776057676382226,897541449334458724776057676382220,897541449334458724776057676382213,897541449334458724776057676382212]
private def sub18_20_1b10 : List Triple := Classify.Keys.row 4 0x27b36b48b05a
private def maps18_20_1b10 : List Nat := [946151871999683390547705184124967,946151871999683390547705184124966,946151871999683390547705184124965,946151871999683390547705184124964,946151871999683390547705184124963,946151871999683390547705184124962,946151871999683390547705184124961,946151871999683390547705184124960,946151871999683390547705184124959,946151871999683390547705184124958,946151871999683390547705184124957,946151871999683390547705184124956,946151871999683390547705184124955,946151871999683390547705184124954,946151871999683390547705184124953,946151871999683390547705184124952,946151871999683390547705184124951,946151871999683390547705184124950,946151871999683390547705184124949,946151871999683390547705184124948,946151871999683390547705184124947,946151871999683390547705184124946,946151871999683390547705184124945,946151871999683390547705184124944,946151871999683390547705184124943,946151871999683390547705184124942,946151871999683390547705184124941,946151871999683390547705184124940,946151871999683390547705184124939,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,897541449334458724776057676382210,897541449334458724776057676382211,946151871999683390547705184124930,897541449334458724776057676382209,946151871999683390547705184124929,897541449334458724776057676382208]
private def first18_20_1 : List (List Triple) := [sub18_20_1b1,sub18_20_1b2,sub18_20_1b3,sub18_20_1b4,sub18_20_1b7,sub18_20_1b8,sub18_20_1b10]
private def id18_20_1 : List Nat := [946151871999683390547705184124928,946151871999683390547705184124929,946151871999683390547705184124930,946151871999683390547705184124931,946151871999683390547705184124932,946151871999683390547705184124933,946151871999683390547705184124934]
def kids18_20_2 : List (List Triple) := [s18_20_237,s18_20_238]
private def maps18_20_2 : List Nat := [892905440968092700525657707675648,938544575489068377756661889384449,938544575489068377756661889384448,900512737478707561307847094960129,897660291571146571980355964387328,900512737478707561307847094960128,895757886875653841862002745704448,941397021396629519093006927413248,941397021396629519093006927413249,943299426092122401220214053552128,897541449334458724776057676382209,892786598731404853321359419670528]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_20_0b1LL : allSteps graph18_20.1 kids18_20_0 (List.take 10 (List.take 21 (starPaths graph18_20.1 sub18_20_0b1 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_20_0b1)) = true := by decide +kernel
  private theorem pass18_20_0b1LR : allSteps graph18_20.1 kids18_20_0 (List.drop 10 (List.take 21 (starPaths graph18_20.1 sub18_20_0b1 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_20_0b1)) = true := by decide +kernel
  private theorem pass18_20_0b1L : allSteps graph18_20.1 kids18_20_0 (List.take 21 (starPaths graph18_20.1 sub18_20_0b1 0xba9876432105 10)) (List.take 21 maps18_20_0b1) = true := divide 10 pass18_20_0b1LL pass18_20_0b1LR
  private theorem pass18_20_0b1RL : allSteps graph18_20.1 kids18_20_0 (List.take 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_0b1 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_20_0b1)) = true := by decide +kernel
  private theorem pass18_20_0b1RR : allSteps graph18_20.1 kids18_20_0 (List.drop 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_0b1 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_20_0b1)) = true := by decide +kernel
  private theorem pass18_20_0b1R : allSteps graph18_20.1 kids18_20_0 (List.drop 21 (starPaths graph18_20.1 sub18_20_0b1 0xba9876432105 10)) (List.drop 21 maps18_20_0b1) = true := divide 10 pass18_20_0b1RL pass18_20_0b1RR
  private theorem pass18_20_0b1 : allSteps graph18_20.1 kids18_20_0 (starPaths graph18_20.1 sub18_20_0b1 0xba9876432105 10) maps18_20_0b1 = true := divide 21 pass18_20_0b1L pass18_20_0b1R
  private theorem pass18_20_0b2LL : allSteps graph18_20.1 kids18_20_0 (List.take 10 (List.take 21 (starPaths graph18_20.1 sub18_20_0b2 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_20_0b2)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_20_0b2LR : allSteps graph18_20.1 kids18_20_0 (List.drop 10 (List.take 21 (starPaths graph18_20.1 sub18_20_0b2 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_20_0b2)) = true := by decide +kernel
  private theorem pass18_20_0b2L : allSteps graph18_20.1 kids18_20_0 (List.take 21 (starPaths graph18_20.1 sub18_20_0b2 0xba9876432105 10)) (List.take 21 maps18_20_0b2) = true := divide 10 pass18_20_0b2LL pass18_20_0b2LR
  private theorem pass18_20_0b2RL : allSteps graph18_20.1 kids18_20_0 (List.take 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_0b2 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_20_0b2)) = true := by decide +kernel
  private theorem pass18_20_0b2RR : allSteps graph18_20.1 kids18_20_0 (List.drop 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_0b2 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_20_0b2)) = true := by decide +kernel
  private theorem pass18_20_0b2R : allSteps graph18_20.1 kids18_20_0 (List.drop 21 (starPaths graph18_20.1 sub18_20_0b2 0xba9876432105 10)) (List.drop 21 maps18_20_0b2) = true := divide 10 pass18_20_0b2RL pass18_20_0b2RR
  private theorem pass18_20_0b2 : allSteps graph18_20.1 kids18_20_0 (starPaths graph18_20.1 sub18_20_0b2 0xba9876432105 10) maps18_20_0b2 = true := divide 21 pass18_20_0b2L pass18_20_0b2R
  private theorem pass18_20_0b3LL : allSteps graph18_20.1 kids18_20_0 (List.take 10 (List.take 20 (starPaths graph18_20.1 sub18_20_0b3 0xba9876432105 10))) (List.take 10 (List.take 20 maps18_20_0b3)) = true := by decide +kernel
  private theorem pass18_20_0b3LR : allSteps graph18_20.1 kids18_20_0 (List.drop 10 (List.take 20 (starPaths graph18_20.1 sub18_20_0b3 0xba9876432105 10))) (List.drop 10 (List.take 20 maps18_20_0b3)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_20_0b3L : allSteps graph18_20.1 kids18_20_0 (List.take 20 (starPaths graph18_20.1 sub18_20_0b3 0xba9876432105 10)) (List.take 20 maps18_20_0b3) = true := divide 10 pass18_20_0b3LL pass18_20_0b3LR
  private theorem pass18_20_0b3RL : allSteps graph18_20.1 kids18_20_0 (List.take 10 (List.drop 20 (starPaths graph18_20.1 sub18_20_0b3 0xba9876432105 10))) (List.take 10 (List.drop 20 maps18_20_0b3)) = true := by decide +kernel
  private theorem pass18_20_0b3RR : allSteps graph18_20.1 kids18_20_0 (List.drop 10 (List.drop 20 (starPaths graph18_20.1 sub18_20_0b3 0xba9876432105 10))) (List.drop 10 (List.drop 20 maps18_20_0b3)) = true := by decide +kernel
  private theorem pass18_20_0b3R : allSteps graph18_20.1 kids18_20_0 (List.drop 20 (starPaths graph18_20.1 sub18_20_0b3 0xba9876432105 10)) (List.drop 20 maps18_20_0b3) = true := divide 10 pass18_20_0b3RL pass18_20_0b3RR
  private theorem pass18_20_0b3 : allSteps graph18_20.1 kids18_20_0 (starPaths graph18_20.1 sub18_20_0b3 0xba9876432105 10) maps18_20_0b3 = true := divide 20 pass18_20_0b3L pass18_20_0b3R
  private theorem pass18_20_0b4LL : allSteps graph18_20.1 kids18_20_0 (List.take 10 (List.take 20 (starPaths graph18_20.1 sub18_20_0b4 0xba9876432105 10))) (List.take 10 (List.take 20 maps18_20_0b4)) = true := by decide +kernel
  private theorem pass18_20_0b4LR : allSteps graph18_20.1 kids18_20_0 (List.drop 10 (List.take 20 (starPaths graph18_20.1 sub18_20_0b4 0xba9876432105 10))) (List.drop 10 (List.take 20 maps18_20_0b4)) = true := by decide +kernel
  private theorem pass18_20_0b4L : allSteps graph18_20.1 kids18_20_0 (List.take 20 (starPaths graph18_20.1 sub18_20_0b4 0xba9876432105 10)) (List.take 20 maps18_20_0b4) = true := divide 10 pass18_20_0b4LL pass18_20_0b4LR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_20_0b4RL : allSteps graph18_20.1 kids18_20_0 (List.take 10 (List.drop 20 (starPaths graph18_20.1 sub18_20_0b4 0xba9876432105 10))) (List.take 10 (List.drop 20 maps18_20_0b4)) = true := by decide +kernel
  private theorem pass18_20_0b4RR : allSteps graph18_20.1 kids18_20_0 (List.drop 10 (List.drop 20 (starPaths graph18_20.1 sub18_20_0b4 0xba9876432105 10))) (List.drop 10 (List.drop 20 maps18_20_0b4)) = true := by decide +kernel
  private theorem pass18_20_0b4R : allSteps graph18_20.1 kids18_20_0 (List.drop 20 (starPaths graph18_20.1 sub18_20_0b4 0xba9876432105 10)) (List.drop 20 maps18_20_0b4) = true := divide 10 pass18_20_0b4RL pass18_20_0b4RR
  private theorem pass18_20_0b4 : allSteps graph18_20.1 kids18_20_0 (starPaths graph18_20.1 sub18_20_0b4 0xba9876432105 10) maps18_20_0b4 = true := divide 20 pass18_20_0b4L pass18_20_0b4R
  private theorem pass18_20_0b7LL : allSteps graph18_20.1 kids18_20_0 (List.take 10 (List.take 21 (starPaths graph18_20.1 sub18_20_0b7 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_20_0b7)) = true := by decide +kernel
  private theorem pass18_20_0b7LR : allSteps graph18_20.1 kids18_20_0 (List.drop 10 (List.take 21 (starPaths graph18_20.1 sub18_20_0b7 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_20_0b7)) = true := by decide +kernel
  private theorem pass18_20_0b7L : allSteps graph18_20.1 kids18_20_0 (List.take 21 (starPaths graph18_20.1 sub18_20_0b7 0xba9876432105 10)) (List.take 21 maps18_20_0b7) = true := divide 10 pass18_20_0b7LL pass18_20_0b7LR
  private theorem pass18_20_0b7RL : allSteps graph18_20.1 kids18_20_0 (List.take 11 (List.drop 21 (starPaths graph18_20.1 sub18_20_0b7 0xba9876432105 10))) (List.take 11 (List.drop 21 maps18_20_0b7)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_20_0b7RR : allSteps graph18_20.1 kids18_20_0 (List.drop 11 (List.drop 21 (starPaths graph18_20.1 sub18_20_0b7 0xba9876432105 10))) (List.drop 11 (List.drop 21 maps18_20_0b7)) = true := by decide +kernel
  private theorem pass18_20_0b7R : allSteps graph18_20.1 kids18_20_0 (List.drop 21 (starPaths graph18_20.1 sub18_20_0b7 0xba9876432105 10)) (List.drop 21 maps18_20_0b7) = true := divide 11 pass18_20_0b7RL pass18_20_0b7RR
  private theorem pass18_20_0b7 : allSteps graph18_20.1 kids18_20_0 (starPaths graph18_20.1 sub18_20_0b7 0xba9876432105 10) maps18_20_0b7 = true := divide 21 pass18_20_0b7L pass18_20_0b7R
  private theorem pass18_20_0b8LL : allSteps graph18_20.1 kids18_20_0 (List.take 10 (List.take 21 (starPaths graph18_20.1 sub18_20_0b8 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_20_0b8)) = true := by decide +kernel
  private theorem pass18_20_0b8LR : allSteps graph18_20.1 kids18_20_0 (List.drop 10 (List.take 21 (starPaths graph18_20.1 sub18_20_0b8 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_20_0b8)) = true := by decide +kernel
  private theorem pass18_20_0b8L : allSteps graph18_20.1 kids18_20_0 (List.take 21 (starPaths graph18_20.1 sub18_20_0b8 0xba9876432105 10)) (List.take 21 maps18_20_0b8) = true := divide 10 pass18_20_0b8LL pass18_20_0b8LR
  private theorem pass18_20_0b8RL : allSteps graph18_20.1 kids18_20_0 (List.take 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_0b8 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_20_0b8)) = true := by decide +kernel
  private theorem pass18_20_0b8RR : allSteps graph18_20.1 kids18_20_0 (List.drop 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_0b8 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_20_0b8)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_20_0b8R : allSteps graph18_20.1 kids18_20_0 (List.drop 21 (starPaths graph18_20.1 sub18_20_0b8 0xba9876432105 10)) (List.drop 21 maps18_20_0b8) = true := divide 10 pass18_20_0b8RL pass18_20_0b8RR
  private theorem pass18_20_0b8 : allSteps graph18_20.1 kids18_20_0 (starPaths graph18_20.1 sub18_20_0b8 0xba9876432105 10) maps18_20_0b8 = true := divide 21 pass18_20_0b8L pass18_20_0b8R
  private theorem pass18_20_0b10LL : allSteps graph18_20.1 kids18_20_0 (List.take 10 (List.take 21 (starPaths graph18_20.1 sub18_20_0b10 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_20_0b10)) = true := by decide +kernel
  private theorem pass18_20_0b10LR : allSteps graph18_20.1 kids18_20_0 (List.drop 10 (List.take 21 (starPaths graph18_20.1 sub18_20_0b10 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_20_0b10)) = true := by decide +kernel
  private theorem pass18_20_0b10L : allSteps graph18_20.1 kids18_20_0 (List.take 21 (starPaths graph18_20.1 sub18_20_0b10 0xba9876432105 10)) (List.take 21 maps18_20_0b10) = true := divide 10 pass18_20_0b10LL pass18_20_0b10LR
  private theorem pass18_20_0b10RL : allSteps graph18_20.1 kids18_20_0 (List.take 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_0b10 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_20_0b10)) = true := by decide +kernel
  private theorem pass18_20_0b10RR : allSteps graph18_20.1 kids18_20_0 (List.drop 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_0b10 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_20_0b10)) = true := by decide +kernel
  private theorem pass18_20_0b10R : allSteps graph18_20.1 kids18_20_0 (List.drop 21 (starPaths graph18_20.1 sub18_20_0b10 0xba9876432105 10)) (List.drop 21 maps18_20_0b10) = true := divide 10 pass18_20_0b10RL pass18_20_0b10RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_20_0b10 : allSteps graph18_20.1 kids18_20_0 (starPaths graph18_20.1 sub18_20_0b10 0xba9876432105 10) maps18_20_0b10 = true := divide 21 pass18_20_0b10L pass18_20_0b10R
  private theorem front18_20_0 : allSteps graph18_20.1 first18_20_0 (starPaths graph18_20.1 s18_20_237 0xba9876432105 1) id18_20_0 = true := by decide +kernel
  theorem branch18_20_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_20_0, Remainder graph18_20.1 B m keys) :
      Remainder graph18_20.1 s18_20_237 m keys :=
    by apply reduce 0xba9876432105 1 id18_20_0 front18_20_0
       unfold first18_20_0
       exact List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_20_0b1 pass18_20_0b1 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_20_0b2 pass18_20_0b2 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_20_0b3 pass18_20_0b3 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_20_0b4 pass18_20_0b4 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_20_0b7 pass18_20_0b7 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_20_0b8 pass18_20_0b8 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_20_0b10 pass18_20_0b10 h,(by simp)⟩⟩⟩⟩⟩⟩⟩
  private theorem pass18_20_1b1LL : allSteps graph18_20.1 kids18_20_1 (List.take 10 (List.take 21 (starPaths graph18_20.1 sub18_20_1b1 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_20_1b1)) = true := by decide +kernel
  private theorem pass18_20_1b1LR : allSteps graph18_20.1 kids18_20_1 (List.drop 10 (List.take 21 (starPaths graph18_20.1 sub18_20_1b1 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_20_1b1)) = true := by decide +kernel
  private theorem pass18_20_1b1L : allSteps graph18_20.1 kids18_20_1 (List.take 21 (starPaths graph18_20.1 sub18_20_1b1 0xba9876432105 10)) (List.take 21 maps18_20_1b1) = true := divide 10 pass18_20_1b1LL pass18_20_1b1LR
  private theorem pass18_20_1b1RL : allSteps graph18_20.1 kids18_20_1 (List.take 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b1 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_20_1b1)) = true := by decide +kernel
  private theorem pass18_20_1b1RR : allSteps graph18_20.1 kids18_20_1 (List.drop 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b1 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_20_1b1)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_20_1b1R : allSteps graph18_20.1 kids18_20_1 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b1 0xba9876432105 10)) (List.drop 21 maps18_20_1b1) = true := divide 10 pass18_20_1b1RL pass18_20_1b1RR
  private theorem pass18_20_1b1 : allSteps graph18_20.1 kids18_20_1 (starPaths graph18_20.1 sub18_20_1b1 0xba9876432105 10) maps18_20_1b1 = true := divide 21 pass18_20_1b1L pass18_20_1b1R
  private theorem pass18_20_1b2LL : allSteps graph18_20.1 kids18_20_1 (List.take 10 (List.take 21 (starPaths graph18_20.1 sub18_20_1b2 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_20_1b2)) = true := by decide +kernel
  private theorem pass18_20_1b2LR : allSteps graph18_20.1 kids18_20_1 (List.drop 10 (List.take 21 (starPaths graph18_20.1 sub18_20_1b2 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_20_1b2)) = true := by decide +kernel
  private theorem pass18_20_1b2L : allSteps graph18_20.1 kids18_20_1 (List.take 21 (starPaths graph18_20.1 sub18_20_1b2 0xba9876432105 10)) (List.take 21 maps18_20_1b2) = true := divide 10 pass18_20_1b2LL pass18_20_1b2LR
  private theorem pass18_20_1b2RL : allSteps graph18_20.1 kids18_20_1 (List.take 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b2 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_20_1b2)) = true := by decide +kernel
  private theorem pass18_20_1b2RR : allSteps graph18_20.1 kids18_20_1 (List.drop 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b2 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_20_1b2)) = true := by decide +kernel
  private theorem pass18_20_1b2R : allSteps graph18_20.1 kids18_20_1 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b2 0xba9876432105 10)) (List.drop 21 maps18_20_1b2) = true := divide 10 pass18_20_1b2RL pass18_20_1b2RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_20_1b2 : allSteps graph18_20.1 kids18_20_1 (starPaths graph18_20.1 sub18_20_1b2 0xba9876432105 10) maps18_20_1b2 = true := divide 21 pass18_20_1b2L pass18_20_1b2R
  private theorem pass18_20_1b3LL : allSteps graph18_20.1 kids18_20_1 (List.take 10 (List.take 20 (starPaths graph18_20.1 sub18_20_1b3 0xba9876432105 10))) (List.take 10 (List.take 20 maps18_20_1b3)) = true := by decide +kernel
  private theorem pass18_20_1b3LR : allSteps graph18_20.1 kids18_20_1 (List.drop 10 (List.take 20 (starPaths graph18_20.1 sub18_20_1b3 0xba9876432105 10))) (List.drop 10 (List.take 20 maps18_20_1b3)) = true := by decide +kernel
  private theorem pass18_20_1b3L : allSteps graph18_20.1 kids18_20_1 (List.take 20 (starPaths graph18_20.1 sub18_20_1b3 0xba9876432105 10)) (List.take 20 maps18_20_1b3) = true := divide 10 pass18_20_1b3LL pass18_20_1b3LR
  private theorem pass18_20_1b3RL : allSteps graph18_20.1 kids18_20_1 (List.take 10 (List.drop 20 (starPaths graph18_20.1 sub18_20_1b3 0xba9876432105 10))) (List.take 10 (List.drop 20 maps18_20_1b3)) = true := by decide +kernel
  private theorem pass18_20_1b3RR : allSteps graph18_20.1 kids18_20_1 (List.drop 10 (List.drop 20 (starPaths graph18_20.1 sub18_20_1b3 0xba9876432105 10))) (List.drop 10 (List.drop 20 maps18_20_1b3)) = true := by decide +kernel
  private theorem pass18_20_1b3R : allSteps graph18_20.1 kids18_20_1 (List.drop 20 (starPaths graph18_20.1 sub18_20_1b3 0xba9876432105 10)) (List.drop 20 maps18_20_1b3) = true := divide 10 pass18_20_1b3RL pass18_20_1b3RR
  private theorem pass18_20_1b3 : allSteps graph18_20.1 kids18_20_1 (starPaths graph18_20.1 sub18_20_1b3 0xba9876432105 10) maps18_20_1b3 = true := divide 20 pass18_20_1b3L pass18_20_1b3R
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_20_1b4LL : allSteps graph18_20.1 kids18_20_1 (List.take 10 (List.take 21 (starPaths graph18_20.1 sub18_20_1b4 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_20_1b4)) = true := by decide +kernel
  private theorem pass18_20_1b4LR : allSteps graph18_20.1 kids18_20_1 (List.drop 10 (List.take 21 (starPaths graph18_20.1 sub18_20_1b4 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_20_1b4)) = true := by decide +kernel
  private theorem pass18_20_1b4L : allSteps graph18_20.1 kids18_20_1 (List.take 21 (starPaths graph18_20.1 sub18_20_1b4 0xba9876432105 10)) (List.take 21 maps18_20_1b4) = true := divide 10 pass18_20_1b4LL pass18_20_1b4LR
  private theorem pass18_20_1b4RL : allSteps graph18_20.1 kids18_20_1 (List.take 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b4 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_20_1b4)) = true := by decide +kernel
  private theorem pass18_20_1b4RR : allSteps graph18_20.1 kids18_20_1 (List.drop 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b4 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_20_1b4)) = true := by decide +kernel
  private theorem pass18_20_1b4R : allSteps graph18_20.1 kids18_20_1 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b4 0xba9876432105 10)) (List.drop 21 maps18_20_1b4) = true := divide 10 pass18_20_1b4RL pass18_20_1b4RR
  private theorem pass18_20_1b4 : allSteps graph18_20.1 kids18_20_1 (starPaths graph18_20.1 sub18_20_1b4 0xba9876432105 10) maps18_20_1b4 = true := divide 21 pass18_20_1b4L pass18_20_1b4R
  private theorem pass18_20_1b7LL : allSteps graph18_20.1 kids18_20_1 (List.take 10 (List.take 21 (starPaths graph18_20.1 sub18_20_1b7 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_20_1b7)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_20_1b7LR : allSteps graph18_20.1 kids18_20_1 (List.drop 10 (List.take 21 (starPaths graph18_20.1 sub18_20_1b7 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_20_1b7)) = true := by decide +kernel
  private theorem pass18_20_1b7L : allSteps graph18_20.1 kids18_20_1 (List.take 21 (starPaths graph18_20.1 sub18_20_1b7 0xba9876432105 10)) (List.take 21 maps18_20_1b7) = true := divide 10 pass18_20_1b7LL pass18_20_1b7LR
  private theorem pass18_20_1b7RL : allSteps graph18_20.1 kids18_20_1 (List.take 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b7 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_20_1b7)) = true := by decide +kernel
  private theorem pass18_20_1b7RR : allSteps graph18_20.1 kids18_20_1 (List.drop 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b7 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_20_1b7)) = true := by decide +kernel
  private theorem pass18_20_1b7R : allSteps graph18_20.1 kids18_20_1 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b7 0xba9876432105 10)) (List.drop 21 maps18_20_1b7) = true := divide 10 pass18_20_1b7RL pass18_20_1b7RR
  private theorem pass18_20_1b7 : allSteps graph18_20.1 kids18_20_1 (starPaths graph18_20.1 sub18_20_1b7 0xba9876432105 10) maps18_20_1b7 = true := divide 21 pass18_20_1b7L pass18_20_1b7R
  private theorem pass18_20_1b8LL : allSteps graph18_20.1 kids18_20_1 (List.take 10 (List.take 21 (starPaths graph18_20.1 sub18_20_1b8 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_20_1b8)) = true := by decide +kernel
  private theorem pass18_20_1b8LR : allSteps graph18_20.1 kids18_20_1 (List.drop 10 (List.take 21 (starPaths graph18_20.1 sub18_20_1b8 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_20_1b8)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_20_1b8L : allSteps graph18_20.1 kids18_20_1 (List.take 21 (starPaths graph18_20.1 sub18_20_1b8 0xba9876432105 10)) (List.take 21 maps18_20_1b8) = true := divide 10 pass18_20_1b8LL pass18_20_1b8LR
  private theorem pass18_20_1b8RL : allSteps graph18_20.1 kids18_20_1 (List.take 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b8 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_20_1b8)) = true := by decide +kernel
  private theorem pass18_20_1b8RR : allSteps graph18_20.1 kids18_20_1 (List.drop 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b8 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_20_1b8)) = true := by decide +kernel
  private theorem pass18_20_1b8R : allSteps graph18_20.1 kids18_20_1 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b8 0xba9876432105 10)) (List.drop 21 maps18_20_1b8) = true := divide 10 pass18_20_1b8RL pass18_20_1b8RR
  private theorem pass18_20_1b8 : allSteps graph18_20.1 kids18_20_1 (starPaths graph18_20.1 sub18_20_1b8 0xba9876432105 10) maps18_20_1b8 = true := divide 21 pass18_20_1b8L pass18_20_1b8R
  private theorem pass18_20_1b10LL : allSteps graph18_20.1 kids18_20_1 (List.take 10 (List.take 21 (starPaths graph18_20.1 sub18_20_1b10 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_20_1b10)) = true := by decide +kernel
  private theorem pass18_20_1b10LR : allSteps graph18_20.1 kids18_20_1 (List.drop 10 (List.take 21 (starPaths graph18_20.1 sub18_20_1b10 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_20_1b10)) = true := by decide +kernel
  private theorem pass18_20_1b10L : allSteps graph18_20.1 kids18_20_1 (List.take 21 (starPaths graph18_20.1 sub18_20_1b10 0xba9876432105 10)) (List.take 21 maps18_20_1b10) = true := divide 10 pass18_20_1b10LL pass18_20_1b10LR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_20_1b10RL : allSteps graph18_20.1 kids18_20_1 (List.take 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b10 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_20_1b10)) = true := by decide +kernel
  private theorem pass18_20_1b10RR : allSteps graph18_20.1 kids18_20_1 (List.drop 10 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b10 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_20_1b10)) = true := by decide +kernel
  private theorem pass18_20_1b10R : allSteps graph18_20.1 kids18_20_1 (List.drop 21 (starPaths graph18_20.1 sub18_20_1b10 0xba9876432105 10)) (List.drop 21 maps18_20_1b10) = true := divide 10 pass18_20_1b10RL pass18_20_1b10RR
  private theorem pass18_20_1b10 : allSteps graph18_20.1 kids18_20_1 (starPaths graph18_20.1 sub18_20_1b10 0xba9876432105 10) maps18_20_1b10 = true := divide 21 pass18_20_1b10L pass18_20_1b10R
  private theorem front18_20_1 : allSteps graph18_20.1 first18_20_1 (starPaths graph18_20.1 s18_20_238 0xba9876432105 1) id18_20_1 = true := by decide +kernel
  theorem branch18_20_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_20_1, Remainder graph18_20.1 B m keys) :
      Remainder graph18_20.1 s18_20_238 m keys :=
    by apply reduce 0xba9876432105 1 id18_20_1 front18_20_1
       unfold first18_20_1
       exact List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_20_1b1 pass18_20_1b1 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_20_1b2 pass18_20_1b2 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_20_1b3 pass18_20_1b3 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_20_1b4 pass18_20_1b4 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_20_1b7 pass18_20_1b7 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_20_1b8 pass18_20_1b8 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_20_1b10 pass18_20_1b10 h,(by simp)⟩⟩⟩⟩⟩⟩⟩
  private theorem pass18_20_2 : allSteps graph18_20.1 kids18_20_2 (starPaths graph18_20.1 s18_20_239 0xa9876543210b 6) maps18_20_2 = true := by decide +kernel
  theorem branch18_20_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_20_2, Remainder graph18_20.1 B m keys) :
      Remainder graph18_20.1 s18_20_239 m keys :=
    reduce 0xa9876543210b 6 maps18_20_2 pass18_20_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_20 : List Nat := [0x78b68956a47946b38a35729a26724523b15914813607a058034012,0x78b68957956a46b38a34729a26724523b15814913607a048035012,0x78b68959a56746b38a34727926a24523b15814913607a048035012,0x78b68958a57946b36a34729a26724523b15614913807a048035012,0x79a78b56848946b36735a26a25924723b16914513808a057034012,0x79a78b68946b45836735a26a25924723b15614913808a057034012,0x78b68a57948946b36735a29a25624723b16914513807a058034012,0x79a78b68956746b38a34526a25924723b15814913605a048037012,0x68b67959a47b45837836a27a25624923b18914613508a057034012,0x79a68b56947b45837836a26725a24923b18914613508a057034012,0x79a68b58947b45637836a26725a24923b16914813508a057034012,0x78969a68b47b45637a35826725a24923b15914813608a057034012,0x78969a68b47b45837a35626725a24923b15914613808a057034012,0x78969a68b47b45836735a27a25624923b15914613808a057034012,0x78969a68b47b45836735a27a25924623b15614913808a057034012,0x78968b56a47b45938a36729a25724623b16914813507a058034012,0x78968b59a47b45638a36726a25724923b16914813507a058034012,0x89a68b56747b45937836a27925a24623b16914813507a058034012,0x89a68b57947b45637836a26725a24923b16914813507a058034012,0x78968b56a47b46938a35729a26724523b15914813607a058034012,0x78969a68b47b45638a35726725a24923b15914813607a058034012,0x89a68b56747b46937835a27926a24523b15914813607a058034012,0x89a68b67947b45637835a26a25724923b15914813607a058034012,0x79a68b58947b45638a36726a25724923b16914813507805a034012,0x89a68b56747b46937a35827926a24523b15914813607805a034012,0x89a68b67947b45637a35826a25724923b15914813607805a034012,0x89a68b67947b45837a35626a25724923b15914613807805a034012,0x78969a68b56747b38a34527a25924623b15814913605a048037012,0x67b59a56848b47937836a27a26924523b18914613508a057034012,0x79a67b56848b45937836a26925a24723b18914613508a057034012,0x79a67b58948b45637836a26925a24723b16814913508a057034012,0x69a67b56848b47937835a27a25924623b18914513608a057034012,0x79a67b56848b46937835a26a25924723b18914513608a057034012,0x79a68967b48b45637835a26a25924723b15814913608a057034012,0x89a67b56948b45737836a27925a24623b16814913507a058034012,0x89a67b57948b45637836a26925a24723b16814913507a058034012,0x68a67b56948b47937835a29a25724623b18914513607a058034012,0x69a67b56848b47938a35727a25924623b18914513607805a034012,0x79a68967b48b45638a35726a25924723b15814913607805a034012,0x89a67b56848b47936a35727a25924623b16914513807805a034012,0x89a67b56848b47936a35727a26924523b15914613807805a034012,0x68a67b56948b47937a35829a25724623b18914513607805a034012,0x68a67b58948b47937a35629a25724623b16914513807805a034012,0x79a68967b58a48b35734626a25924723b15614913807804503a012,0x79a68a67b58948b35734626925a24723b15614913807804503a012,0x78a68967b59a48b35734627926a24523b15614913805804703a012,0x78968a67b59a48b35734627a26924523b15614913805804703a012,0x79a78b68a58946736b34526925724b23a15614913805a048037012,0x79a78b68958a46736b34526a25924b23715614913805704803a012,0x79a78b68a58946736b34526925a24b23715614913805704803a012,0x78b68a57948946736b35a29a25624b23716914513807a058034012,0x78b68a67948945736b35a29a25624b23715914613807a058034012,0x89a78b56747946836b35a26a25924b23716914513807a058034012,0x89a78b67946845736b35a26a25924b23715614913807a058034012,0x78b68a59a48946736b35727925624b23a16914513807a058034012,0x89a78b56a47946836b35726725924b23a16914513807a058034012,0x78b59a56848946737a36b27926a24b23516914513808a057034012,0x78b68959a46745837a36b27926a24b23515614913808a057034012,0x79a78b56848946736b35a26a25924b23716914513808a057034012,0x79a78b68946745836b35a26a25924b23715614913808a057034012,0x68b59a56747846938a37b27926a24b23518914513607a058034012,0x78968b56a46945738a37b29a26724b23515914813607a058034012,0x78968b59a46745837b36a27a26924b23515614913808a057034012,0x89a68b56747945837b36a27a26924b23515914613807805a034012,0x89a68b57946745837b36a27a26924b23515614913807805a034012,0x78968b56a46745938a37b29a25724b23616914813507a058034012,0x68b67a58947945638a37b29a25724b23616914813507805a034012,0x78969a68b46745837b35a27a25924b23615614913808a057034012,0x78969a68b58a46737b34527a25924b23615614913805704803a012,0x78a69a68b58946737b34527925a24b23615614913805704803a012,0x68b67a59a47846937b35827925624b23a18914513608a057034012,0x79a68b56a47846937b35826725924b23a18914513608a057034012,0x89a68b67a46945737b35827925624b23a15914813607805a034012,0x89a68b67a47945637b35826925724b23a15914813607805a034012,0x78968b67a59a45637b34826925724b23a15814913608a047035012,0x78969a68b57a45637b34826725924b23a15814913608a047035012,0x68b67a59a57848937b34627925624b23a16914513808a047035012,0x79a68b57856a48937b34626725924b23a16914513808a047035012,0x89a68b57856a47937b34626725924b23a16914513807a048035012,0x78969a68b58a45737b34626725924b23a15614913807a048035012,0x89a68b57856a47937b34626725924b23a16914813507a045038012,0x69a67b56847845938b37a27925a24b23618914613508a057034012,0x69a67b58947845638b37a27925a24b23616814913508a057034012,0x68a67b58947945638b37a29a25724b23616914813507805a034012,0x79a67b56847845938b36a26925a24b23718914613508a057034012,0x79a67b58947845638b36a26925a24b23716814913508a057034012,0x89a67b57947845638b36a26925a24b23716814913507a058034012,0x78a69a67b58945738b34627925624b23a16814913505a048037012,0x67b59a56847846938b37a27926a24b23518914513608a057034012,0x79a67b56847846938b35a26a25924b23718914513608a057034012,0x68a67b59a47846938b35727925624b23a18914513607a058034012,0x78968a67b46945738b35a29a25624b23715914813607a058034012,0x89a67b56846945738b37a27926a24b23515914813607805a034012,0x78968a67b59a45638b34726925724b23a15814913607a048035012,0x68967b59a47845638b37a27926a24b23515814913608a057034012,0x79a68967b47845638b35a26a25924b23715814913608a057034012,0x89a67b56946845738b37a27926a24b23515814913607805a034012,0x89a78b57956846736a34b26b25a24923716914813507a045038012,0x79a78b58956a46836734b26b25724923a16914513808a047035012,0x79a78b68956a45836734b26b25724923a15914613808a047035012,0x78b68957956a46738a34b29a26b24523715814913607a048035012,0x78b68958a56747936a34b29a26b24523715914613807a048035012,0x78b68958a57946736a34b29a26b24523715614913807a048035012,0x89a78b57956846736a34b26b25a24923716914513807a048035012,0x69a57956848b46738a37b27a26b24923518914513607805a034012,0x78959a56848b46737b36a27a26b24923516914513808a057034012,0x89a57956848b46737b36a27a26b24923516914513807805a034012,0x79a67856a48b46937b35826b25924723a18914513608a057034012,0x78968a59a48b46737b35626b25724923a16914513807a058034012,0x79a68a56948b46737b35826b25724923a18914513607805a034012,0x79a68a58948b46737b35626b25724923a16914513807805a034012,0x78969a58a56748b37b34626b25924723a16814913507a045038012,0x78967a59a56848b37b34626b25724923a16914513808a047035012,0x79a67858956a48b37b34626b25724923a16914513808a047035012,0x78a69a58956748b37b34627926b24523a16814913505a047038012,0x79a67856947b45838b36a26b25a24923718914613508a057034012,0x79a67858947b45638b36a26b25a24923716914813508a057034012,0x89a67857947b45638b36a26b25a24923716914813507a058034012,0x78968a59a47b45638b36726b25724923a16914813507a058034012,0x79a68a58947b45638b36726b25724923a16914813507805a034012,0x78967a56847b46938b35a29a26b24523715914813608a057034012,0x78968a56747b46938b35a29a26b24523715914813607a058034012,0x89a67856a47b46938b35727926b24523a15914813607a058034012,0x89a67a56847b46938b35727926b24523a15914813607805a034012,0x78967a56947b46838b35a29a26b24523715814913608a057034012,0x89a67a56947b46838b35727926b24523a15814913607805a034012,0x78a69a58956747b38b34627926b24523a16814913505a048037012,0x78969a68b58a46735734b27b25624923a15914813607a045038012,0x79a68b57856a48936734b27b25924623a16914513808a047035012,0x79a68b57856a48936734b27b26924523a15914613808a047035012,0x89a68b57956a46737834b27b26924523a15814913607a048035012,0x78969a68b58a45736734b27b25624923a15914613807a048035012,0x78969a68b58a45736734b27b25924623a15614913807a048035012,0x89a68b57856a47936734b27b26924523a15914613807a048035012,0x67a59a56848b47937836b27b26924523a18914613508a057034012,0x79a58956a48b46737836b27b26924523a16814913508a057034012,0x89a57956a48b46737836b27b26924523a16814913507a058034012,0x89a67956a48b45737836b27b25924623a16814913507a058034012,0x78959a56848b46737a36b27b26a24923516914513808a057034012,0x68a58956748b47937a36b29a27b24623516914513807805a034012,0x89a57956848b46737a36b27b26a24923516914513807805a034012,0x89a67956848b45737a36b27b26a24923515914613807805a034012,0x78968a59a48b46736b35727b25624923a16914513807a058034012,0x78968a59a48b46736b35727b26924523a15614913807a058034012,0x89a67856a48b47936b35727b25924623a16914513807a058034012,0x89a67856a48b47936b35727b26924523a15914613807a058034012,0x79a68a58948b46736b35727b25624923a16914513807805a034012,0x79a68a58948b46736b35727b26924523a15614913807805a034012,0x78969a58a56748b36b34727b25924623a16814913507a045038012,0x79a68958a48b46736b35727b26a25923415614913807804503a012,0x79a68a58948b46736b35727b26925a23415614913807804503a012,0x68a58956747946b38b37a29a27b24523616914813507805a034012,0x78968a59a46b45738b36727b25624923a16914813507a058034012,0x79a68a58946b45738b36727b25624923a16914813507805a034012,0x79a58956a47846b38b36727b26924523a16814913508a057034012,0x89a57956a47846b38b36727b26924523a16814913507a058034012,0x67959a56847846b38b37a27b26a24923518914513608a057034012,0x68a67959a47846b38b35727b25624923a18914513607a058034012,0x89a67956846b45738b37a27b26a24923515914813607805a034012,0x89a67856a47946b38b35727b26924523a15914813607a058034012,0x89a67a56847946b38b35727b26924523a15914813607805a034012,0x78968a59a56746b38b34727b26924523a15814913607a048035012,0x89a67857956a46b38b34727b26924523a15814913607a048035012]
theorem sub18_20 : reps18_20 ⊆ reps18_20 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_0 : Remainder graph18_20.1 s18_20_0 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x11,x12,x13,x27,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_1 : Remainder graph18_20.1 s18_20_1 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x13,x27,x33,x41,x51,x52] [897660291571146571980355964387391] sub18_20 (by decide +kernel)
  theorem end18_20_2 : Remainder graph18_20.1 s18_20_2 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x13,x21,x24,x27,x32,x40,x41,x51,x56,x60] [946151871999683390547705184125088, 897660291571146571980355964387401] sub18_20 (by decide +kernel)
  theorem end18_20_3 : Remainder graph18_20.1 s18_20_3 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x15,x21,x24,x27,x33,x40,x41,x51,x52,x60] [892786598731404853321359419670686, 941278179159941671888708639408200] sub18_20 (by decide +kernel)
  theorem end18_20_4 : Remainder graph18_20.1 s18_20_4 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x13,x15,x21,x22,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_5 : Remainder graph18_20.1 s18_20_5 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x11,x12,x13,x21,x22,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_6 : Remainder graph18_20.1 s18_20_6 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x11,x12,x13,x22] [] sub18_20 (by decide +kernel)
  theorem end18_20_7 : Remainder graph18_20.1 s18_20_7 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x11,x12,x13,x21,x22] [] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_8 : Remainder graph18_20.1 s18_20_8 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x6,x11,x12,x13,x21,x24,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_9 : Remainder graph18_20.1 s18_20_9 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x15,x21,x24] [] sub18_20 (by decide +kernel)
  theorem end18_20_10 : Remainder graph18_20.1 s18_20_10 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x13,x15,x22] [] sub18_20 (by decide +kernel)
  theorem end18_20_11 : Remainder graph18_20.1 s18_20_11 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x13,x15,x22,x27,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_12 : Remainder graph18_20.1 s18_20_12 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x24,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_13 : Remainder graph18_20.1 s18_20_13 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x17,x22,x24,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_14 : Remainder graph18_20.1 s18_20_14 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x13,x24,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_15 : Remainder graph18_20.1 s18_20_15 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x13,x17,x24,x30,x32] [] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_16 : Remainder graph18_20.1 s18_20_16 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x11,x12,x15,x17,x21,x22,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_17 : Remainder graph18_20.1 s18_20_17 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x17,x22,x24,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_18 : Remainder graph18_20.1 s18_20_18 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x15,x17,x22,x24,x27,x30,x32,x33,x40,x41] [] sub18_20 (by decide +kernel)
  theorem end18_20_19 : Remainder graph18_20.1 s18_20_19 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x15,x17,x24,x30,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_20 : Remainder graph18_20.1 s18_20_20 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x13,x15,x21,x22,x27,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_21 : Remainder graph18_20.1 s18_20_21 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x13,x15,x21,x22,x27,x32,x51,x52,x56,x57] [897660291571146571980355964387389, 946151871999683390547705184125081] sub18_20 (by decide +kernel)
  theorem end18_20_22 : Remainder graph18_20.1 s18_20_22 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x13,x15,x17,x21,x24,x27,x30,x32,x33,x40,x41] [] sub18_20 (by decide +kernel)
  theorem end18_20_23 : Remainder graph18_20.1 s18_20_23 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x13,x15,x17,x21,x24,x27,x30,x32,x33,x40,x52] [946151871999683390547705184125079] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_24 : Remainder graph18_20.1 s18_20_24 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x12,x13,x15,x21,x24,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_25 : Remainder graph18_20.1 s18_20_25 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x12,x13,x15,x17,x21,x22,x24,x27,x32,x33,x40,x52,x57] [892905440968092700525657707675655, 946033029762995543343406896119815] sub18_20 (by decide +kernel)
  theorem end18_20_26 : Remainder graph18_20.1 s18_20_26 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x13,x21] [] sub18_20 (by decide +kernel)
  theorem end18_20_27 : Remainder graph18_20.1 s18_20_27 18 reps18_20 :=
    close reps18_20 [x9,x0,x1,x2,x3,x11,x12,x13,x21] [] sub18_20 (by decide +kernel)
  theorem end18_20_28 : Remainder graph18_20.1 s18_20_28 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x13,x15,x21,x22,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_29 : Remainder graph18_20.1 s18_20_29 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x13,x15,x21,x22,x32,x40,x51,x60] [900512737478707561307847094960218] sub18_20 (by decide +kernel)
  theorem end18_20_30 : Remainder graph18_20.1 s18_20_30 18 reps18_20 :=
    close reps18_20 [x9,x0,x1,x2,x3,x11,x12,x13,x15,x21,x24,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_31 : Remainder graph18_20.1 s18_20_31 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x11,x12,x13,x15,x21,x24,x27,x40,x41,x51,x56,x60] [897660291571146571980355964387394, 946151871999683390547705184125087] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_32 : Remainder graph18_20.1 s18_20_32 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x13,x15,x21,x24,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_33 : Remainder graph18_20.1 s18_20_33 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x13,x22,x24,x27,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_34 : Remainder graph18_20.1 s18_20_34 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x11,x12,x13,x17,x21,x22,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_35 : Remainder graph18_20.1 s18_20_35 18 reps18_20 :=
    close reps18_20 [x9,x0,x1,x2,x3,x11,x12,x13,x21,x33] [] sub18_20 (by decide +kernel)
  theorem end18_20_36 : Remainder graph18_20.1 s18_20_36 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x17,x22] [] sub18_20 (by decide +kernel)
  theorem end18_20_37 : Remainder graph18_20.1 s18_20_37 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x17,x21,x22,x33] [] sub18_20 (by decide +kernel)
  theorem end18_20_38 : Remainder graph18_20.1 s18_20_38 18 reps18_20 :=
    close reps18_20 [x9,x0,x1,x2,x3,x11,x12,x13,x17,x21,x24,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_39 : Remainder graph18_20.1 s18_20_39 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x11,x12,x13,x17,x21,x27,x30] [] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_40 : Remainder graph18_20.1 s18_20_40 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x13,x17,x22,x24,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_41 : Remainder graph18_20.1 s18_20_41 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x13,x24,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_42 : Remainder graph18_20.1 s18_20_42 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x12,x15,x17,x21,x24,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_43 : Remainder graph18_20.1 s18_20_43 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x12,x15,x17,x21] [] sub18_20 (by decide +kernel)
  theorem end18_20_44 : Remainder graph18_20.1 s18_20_44 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x12,x17,x21,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_45 : Remainder graph18_20.1 s18_20_45 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x12,x17,x21,x22,x24,x30,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_46 : Remainder graph18_20.1 s18_20_46 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x12,x17,x21,x33] [] sub18_20 (by decide +kernel)
  theorem end18_20_47 : Remainder graph18_20.1 s18_20_47 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x12,x15,x17,x21,x32,x41,x53,x56] [938544575489068377756661889384550] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_48 : Remainder graph18_20.1 s18_20_48 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x12,x15,x17,x21,x22,x27,x30,x32,x40,x41,x51,x52,x56] [946151871999683390547705184125085, 938544575489068377756661889384549] sub18_20 (by decide +kernel)
  theorem end18_20_49 : Remainder graph18_20.1 s18_20_49 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x12,x15,x17,x22,x24,x27,x30,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_50 : Remainder graph18_20.1 s18_20_50 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x12,x15,x17,x22,x24,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_51 : Remainder graph18_20.1 s18_20_51 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x12,x15,x17,x22,x24,x27,x30,x32,x33] [] sub18_20 (by decide +kernel)
  theorem end18_20_52 : Remainder graph18_20.1 s18_20_52 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x13,x15,x17,x21,x22,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_53 : Remainder graph18_20.1 s18_20_53 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x13,x15,x21,x27,x32,x40,x51,x52,x56,x60] [892905440968092700525657707675651, 897541449334458724776057676382315] sub18_20 (by decide +kernel)
  theorem end18_20_54 : Remainder graph18_20.1 s18_20_54 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x13,x15,x21,x22,x32,x41,x51,x52,x56] [946151871999683390547705184125080, 900512737478707561307847094960219] sub18_20 (by decide +kernel)
  theorem end18_20_55 : Remainder graph18_20.1 s18_20_55 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x13,x15,x17,x21,x24,x27,x30,x32,x33,x40,x60] [946151871999683390547705184125083] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_56 : Remainder graph18_20.1 s18_20_56 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x13,x15,x17,x21,x27,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_57 : Remainder graph18_20.1 s18_20_57 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x13,x15,x17,x21,x24,x27,x30,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_58 : Remainder graph18_20.1 s18_20_58 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x12,x13,x15,x17,x21,x22,x24,x27,x30,x40,x52,x56,x57] [897660291571146571980355964387397, 900512737478707561307847094960214] sub18_20 (by decide +kernel)
  theorem end18_20_59 : Remainder graph18_20.1 s18_20_59 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x12,x13,x15,x17,x21,x22,x24,x27,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_60 : Remainder graph18_20.1 s18_20_60 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x12,x13,x15,x17,x21,x22,x24,x27,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_61 : Remainder graph18_20.1 s18_20_61 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x12,x13,x15,x21,x24] [] sub18_20 (by decide +kernel)
  theorem end18_20_62 : Remainder graph18_20.1 s18_20_62 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x12,x13,x15,x21,x24,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_63 : Remainder graph18_20.1 s18_20_63 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x12,x13,x15,x17,x21,x22,x24,x27,x32,x33,x40,x51,x60] [897541449334458724776057676382319, 895757886875653841862002745704481] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_64 : Remainder graph18_20.1 s18_20_64 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x12,x13,x15,x17,x21,x22] [] sub18_20 (by decide +kernel)
  theorem end18_20_65 : Remainder graph18_20.1 s18_20_65 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x12,x13,x15,x17,x21,x22,x24,x27,x32,x33,x52,x56] [895757886875653841862002745704486] sub18_20 (by decide +kernel)
  theorem end18_20_66 : Remainder graph18_20.1 s18_20_66 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x12,x13,x21] [] sub18_20 (by decide +kernel)
  theorem end18_20_67 : Remainder graph18_20.1 s18_20_67 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x12,x13,x15,x21] [] sub18_20 (by decide +kernel)
  theorem end18_20_68 : Remainder graph18_20.1 s18_20_68 18 reps18_20 :=
    close reps18_20 [x9,x0,x1,x2,x3,x11,x12,x13,x21] [] sub18_20 (by decide +kernel)
  theorem end18_20_69 : Remainder graph18_20.1 s18_20_69 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x12,x13,x15,x21] [] sub18_20 (by decide +kernel)
  theorem end18_20_70 : Remainder graph18_20.1 s18_20_70 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x11,x12,x13,x24,x27,x32,x33,x40,x51,x52,x56,x60] [941278179159941671888708639408192, 895757886875653841862002745704476] sub18_20 (by decide +kernel)
  theorem end18_20_71 : Remainder graph18_20.1 s18_20_71 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x11,x12,x13,x15,x21,x32,x33,x40,x51,x52,x57,x60] [895757886875653841862002745704478, 900393895242019714103548806955052] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_72 : Remainder graph18_20.1 s18_20_72 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x11,x12,x13,x15,x21,x22] [] sub18_20 (by decide +kernel)
  theorem end18_20_73 : Remainder graph18_20.1 s18_20_73 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x11,x12,x13,x15,x21,x22] [] sub18_20 (by decide +kernel)
  theorem end18_20_74 : Remainder graph18_20.1 s18_20_74 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x11,x12,x13,x21,x24,x30,x41,x51,x57] [943299426092122401220214053552258] sub18_20 (by decide +kernel)
  theorem end18_20_75 : Remainder graph18_20.1 s18_20_75 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x11,x12,x13,x15,x21] [] sub18_20 (by decide +kernel)
  theorem end18_20_76 : Remainder graph18_20.1 s18_20_76 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x11,x12,x13,x15,x22,x24] [] sub18_20 (by decide +kernel)
  theorem end18_20_77 : Remainder graph18_20.1 s18_20_77 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x12,x13,x17,x21,x24,x32,x33,x40,x51,x52,x53,x57] [941278179159941671888708639408196, 895757886875653841862002745704483] sub18_20 (by decide +kernel)
  theorem end18_20_78 : Remainder graph18_20.1 s18_20_78 18 reps18_20 :=
    close reps18_20 [x9,x0,x1,x2,x3,x11,x12,x13,x24,x32,x40,x52,x57] [946033029762995543343406896119813] sub18_20 (by decide +kernel)
  theorem end18_20_79 : Remainder graph18_20.1 s18_20_79 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x11,x12,x13,x17,x22,x24,x30,x32,x40,x51,x52,x57] [941278179159941671888708639408195, 943180583855434554015915765547105] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_80 : Remainder graph18_20.1 s18_20_80 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x11,x12,x13,x24,x32,x40,x52,x56] [941278179159941671888708639408190] sub18_20 (by decide +kernel)
  theorem end18_20_81 : Remainder graph18_20.1 s18_20_81 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x12,x15,x17,x21,x22,x24,x30,x33,x40,x41,x51,x53,x57] [941278179159941671888708639408207, 895757886875653841862002745704482] sub18_20 (by decide +kernel)
  theorem end18_20_82 : Remainder graph18_20.1 s18_20_82 18 reps18_20 :=
    close reps18_20 [x9,x0,x1,x2,x3,x11,x12,x15,x17,x21,x22,x32,x40,x52,x53,x56,x57] [938544575489068377756661889384548, 946033029762995543343406896119812] sub18_20 (by decide +kernel)
  theorem end18_20_83 : Remainder graph18_20.1 s18_20_83 18 reps18_20 :=
    close reps18_20 [x12,x0,x1,x2,x3,x7,x11,x15,x17,x22,x24] [] sub18_20 (by decide +kernel)
  theorem end18_20_84 : Remainder graph18_20.1 s18_20_84 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x11,x12,x15,x17,x22,x24,x30,x32,x41,x51,x57] [938544575489068377756661889384546, 938425733252380530552363601379456, 943180583855434554015915765547111] sub18_20 (by decide +kernel)
  theorem end18_20_85 : Remainder graph18_20.1 s18_20_85 18 reps18_20 :=
    close reps18_20 [x12,x0,x1,x2,x3,x7,x11,x15,x17,x22,x24,x27,x30,x32,x33,x40,x41,x51,x56] [938425733252380530552363601379461, 946151871999683390547705184125084, 938425733252380530552363601379457, 938544575489068377756661889384547] sub18_20 (by decide +kernel)
  theorem end18_20_86 : Remainder graph18_20.1 s18_20_86 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x13,x15,x17,x21,x22,x33,x40,x51,x60] [895757886875653841862002745704477] sub18_20 (by decide +kernel)
  theorem end18_20_87 : Remainder graph18_20.1 s18_20_87 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x13,x15,x21] [] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_88 : Remainder graph18_20.1 s18_20_88 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x13,x15,x21,x22] [] sub18_20 (by decide +kernel)
  theorem end18_20_89 : Remainder graph18_20.1 s18_20_89 18 reps18_20 :=
    close reps18_20 [x30,x0,x1,x2,x3,x7,x11,x13,x15,x17,x21,x24,x27,x32,x33,x40,x51,x56,x57] [895639044638965994657704457699412, 895639044638965994657704457699409, 946151871999683390547705184125082, 897660291571146571980355964387393] sub18_20 (by decide +kernel)
  theorem end18_20_90 : Remainder graph18_20.1 s18_20_90 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x13,x15,x21,x27,x30,x51,x56] [892905440968092700525657707675654] sub18_20 (by decide +kernel)
  theorem end18_20_91 : Remainder graph18_20.1 s18_20_91 18 reps18_20 :=
    close reps18_20 [x15,x0,x1,x2,x3,x7,x11,x13,x17,x21,x24,x27] [] sub18_20 (by decide +kernel)
  theorem end18_20_92 : Remainder graph18_20.1 s18_20_92 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x12,x13,x15,x21] [] sub18_20 (by decide +kernel)
  theorem end18_20_93 : Remainder graph18_20.1 s18_20_93 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x12,x13,x15,x21,x24,x30,x51,x56] [895639044638965994657704457699415] sub18_20 (by decide +kernel)
  theorem end18_20_94 : Remainder graph18_20.1 s18_20_94 18 reps18_20 :=
    close reps18_20 [x12,x0,x1,x2,x3,x7,x13,x15,x17,x21,x22,x24,x27,x32,x33,x40,x51,x57] [895639044638965994657704457699413, 895639044638965994657704457699410, 900393895242019714103548806955051] sub18_20 (by decide +kernel)
  theorem end18_20_95 : Remainder graph18_20.1 s18_20_95 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x12,x13,x15,x21,x22] [] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_96 : Remainder graph18_20.1 s18_20_96 18 reps18_20 :=
    close reps18_20 [x12,x0,x1,x2,x3,x7,x13,x15,x17,x21,x22,x24,x27,x33,x40,x51] [895639044638965994657704457699411] sub18_20 (by decide +kernel)
  theorem end18_20_97 : Remainder graph18_20.1 s18_20_97 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x11,x12,x13,x15,x21,x27,x30,x40,x51,x52] [892905440968092700525657707675648] sub18_20 (by decide +kernel)
  theorem end18_20_98 : Remainder graph18_20.1 s18_20_98 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x6,x7,x11,x12,x13,x15,x22,x24,x30,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_99 : Remainder graph18_20.1 s18_20_99 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x6,x7,x11,x12,x13,x15,x22,x24,x30,x32,x40,x51,x60] [897541449334458724776057676382314, 897541449334458724776057676382312, 900512737478707561307847094960216] sub18_20 (by decide +kernel)
  theorem end18_20_100 : Remainder graph18_20.1 s18_20_100 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x6,x7,x11,x12,x13,x15,x22,x24,x30,x32,x40,x41,x52,x57] [941397021396629519093006927413362, 895757886875653841862002745704494, 895757886875653841862002745704493, 900512737478707561307847094960222] sub18_20 (by decide +kernel)
  theorem end18_20_101 : Remainder graph18_20.1 s18_20_101 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x11,x12,x13,x15,x21,x22,x24,x30,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_102 : Remainder graph18_20.1 s18_20_102 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x7,x11,x12,x13,x15,x21,x22,x33] [] sub18_20 (by decide +kernel)
  theorem end18_20_103 : Remainder graph18_20.1 s18_20_103 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x11,x12,x13,x15,x21,x27] [] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_104 : Remainder graph18_20.1 s18_20_104 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x7,x11,x12,x13,x15,x22,x24] [] sub18_20 (by decide +kernel)
  theorem end18_20_105 : Remainder graph18_20.1 s18_20_105 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x7,x11,x12,x13,x15,x22] [] sub18_20 (by decide +kernel)
  theorem end18_20_106 : Remainder graph18_20.1 s18_20_106 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x7,x11,x12,x13,x15,x22,x24,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_107 : Remainder graph18_20.1 s18_20_107 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x11,x12,x17,x21,x22,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_108 : Remainder graph18_20.1 s18_20_108 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x6,x7,x11,x12,x13,x17,x22] [] sub18_20 (by decide +kernel)
  theorem end18_20_109 : Remainder graph18_20.1 s18_20_109 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x6,x7,x11,x12,x13,x17,x22,x24,x30,x32,x40,x41] [] sub18_20 (by decide +kernel)
  theorem end18_20_110 : Remainder graph18_20.1 s18_20_110 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x6,x7,x11,x12,x17,x22,x24,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_111 : Remainder graph18_20.1 s18_20_111 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x7,x11,x13,x15,x21,x22,x24,x30,x32,x40,x51,x60] [892786598731404853321359419670690, 900512737478707561307847094960217] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_112 : Remainder graph18_20.1 s18_20_112 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x7,x11,x13,x15,x21,x22,x24,x30,x32,x40,x52,x57] [900512737478707561307847094960223] sub18_20 (by decide +kernel)
  theorem end18_20_113 : Remainder graph18_20.1 s18_20_113 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x7,x11,x13,x15,x21,x22,x27,x30,x32,x40,x51,x52] [900393895242019714103548806955039, 900393895242019714103548806955040, 892905440968092700525657707675649] sub18_20 (by decide +kernel)
  theorem end18_20_114 : Remainder graph18_20.1 s18_20_114 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x7,x11,x13,x15,x21,x27,x30,x32,x40,x41,x51] [941278179159941671888708639408208] sub18_20 (by decide +kernel)
  theorem end18_20_115 : Remainder graph18_20.1 s18_20_115 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x7,x11,x13,x15,x21,x22,x27,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_116 : Remainder graph18_20.1 s18_20_116 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x12,x13,x15,x21,x22,x24,x30,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_117 : Remainder graph18_20.1 s18_20_117 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x12,x13,x15,x21,x22,x24] [] sub18_20 (by decide +kernel)
  theorem end18_20_118 : Remainder graph18_20.1 s18_20_118 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x12,x13,x15,x21,x22,x24,x30,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_119 : Remainder graph18_20.1 s18_20_119 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x12,x13,x15,x21,x24,x33] [] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_120 : Remainder graph18_20.1 s18_20_120 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x12,x13,x15,x21,x22,x24,x33,x40] [] sub18_20 (by decide +kernel)
  theorem end18_20_121 : Remainder graph18_20.1 s18_20_121 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x6,x12,x15,x21,x22,x24,x33] [] sub18_20 (by decide +kernel)
  theorem end18_20_122 : Remainder graph18_20.1 s18_20_122 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x3,x7,x11,x12,x13,x15,x21,x22,x30,x32,x51,x53,x56,x60] [941397021396629519093006927413357, 897541449334458724776057676382317] sub18_20 (by decide +kernel)
  theorem end18_20_123 : Remainder graph18_20.1 s18_20_123 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x3,x11,x12,x13,x15,x21,x22,x30,x32,x53,x56] [941397021396629519093006927413358] sub18_20 (by decide +kernel)
  theorem end18_20_124 : Remainder graph18_20.1 s18_20_124 18 reps18_20 :=
    close reps18_20 [x1,x0,x3,x6,x7,x11,x12,x13,x15,x21,x24,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_125 : Remainder graph18_20.1 s18_20_125 18 reps18_20 :=
    close reps18_20 [x1,x0,x3,x6,x7,x11,x12,x13,x15,x21,x24,x27,x30,x32,x33,x41,x57] [900512737478707561307847094960221] sub18_20 (by decide +kernel)
  theorem end18_20_126 : Remainder graph18_20.1 s18_20_126 18 reps18_20 :=
    close reps18_20 [x0,x1,x3,x6,x7,x11,x12,x13,x15,x21,x22,x33] [] sub18_20 (by decide +kernel)
  theorem end18_20_127 : Remainder graph18_20.1 s18_20_127 18 reps18_20 :=
    close reps18_20 [x0,x1,x3,x6,x11,x12,x13,x15,x21,x22,x27,x30,x32,x33,x41,x51,x52,x56] [941397021396629519093006927413356, 895757886875653841862002745704490] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_128 : Remainder graph18_20.1 s18_20_128 18 reps18_20 :=
    close reps18_20 [x0,x1,x3,x6,x7,x11,x12,x13,x15,x21,x24] [] sub18_20 (by decide +kernel)
  theorem end18_20_129 : Remainder graph18_20.1 s18_20_129 18 reps18_20 :=
    close reps18_20 [x0,x1,x3,x6,x7,x11,x12,x13,x15,x21,x24,x27,x30,x52,x56] [946151871999683390547705184125089] sub18_20 (by decide +kernel)
  theorem end18_20_130 : Remainder graph18_20.1 s18_20_130 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x3,x11,x12,x13,x17,x21,x22,x24,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_131 : Remainder graph18_20.1 s18_20_131 18 reps18_20 :=
    close reps18_20 [x1,x0,x3,x6,x7,x11,x12,x13,x17,x21,x24,x30,x33] [] sub18_20 (by decide +kernel)
  theorem end18_20_132 : Remainder graph18_20.1 s18_20_132 18 reps18_20 :=
    close reps18_20 [x1,x0,x3,x6,x7,x11,x12,x13,x17,x21,x24,x27,x30,x32,x33,x40,x41,x51,x53] [941278179159941671888708639408199] sub18_20 (by decide +kernel)
  theorem end18_20_133 : Remainder graph18_20.1 s18_20_133 18 reps18_20 :=
    close reps18_20 [x1,x0,x3,x6,x7,x11,x12,x13,x17,x21,x24,x27,x30,x32,x33,x40,x41,x51,x52] [941397021396629519093006927413353, 941278179159941671888708639408198] sub18_20 (by decide +kernel)
  theorem end18_20_134 : Remainder graph18_20.1 s18_20_134 18 reps18_20 :=
    close reps18_20 [x0,x1,x3,x6,x7,x11,x12,x15,x17,x21,x22,x24,x30,x32,x33] [] sub18_20 (by decide +kernel)
  theorem end18_20_135 : Remainder graph18_20.1 s18_20_135 18 reps18_20 :=
    close reps18_20 [x0,x1,x3,x6,x7,x11,x12,x15,x17,x21,x22,x30,x33] [] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_136 : Remainder graph18_20.1 s18_20_136 18 reps18_20 :=
    close reps18_20 [x0,x1,x3,x6,x7,x11,x12,x15,x17,x21,x22,x27,x30,x32,x33,x41,x51,x53] [941397021396629519093006927413361, 941278179159941671888708639408206, 941278179159941671888708639408205, 895757886875653841862002745704484] sub18_20 (by decide +kernel)
  theorem end18_20_137 : Remainder graph18_20.1 s18_20_137 18 reps18_20 :=
    close reps18_20 [x0,x1,x3,x6,x7,x11,x12,x15,x17,x21,x22,x27,x30,x33,x41,x51,x52] [941397021396629519093006927413360, 941278179159941671888708639408204, 895757886875653841862002745704489] sub18_20 (by decide +kernel)
  theorem end18_20_138 : Remainder graph18_20.1 s18_20_138 18 reps18_20 :=
    close reps18_20 [x0,x1,x3,x6,x12,x13,x15,x17,x21,x22,x24,x27,x33,x40] [] sub18_20 (by decide +kernel)
  theorem end18_20_139 : Remainder graph18_20.1 s18_20_139 18 reps18_20 :=
    close reps18_20 [x0,x1,x3,x6,x12,x13,x15,x17,x21,x22,x24,x27,x30,x33,x40,x52,x56] [895757886875653841862002745704487, 946033029762995543343406896119810, 941278179159941671888708639408188, 895757886875653841862002745704485] sub18_20 (by decide +kernel)
  theorem end18_20_140 : Remainder graph18_20.1 s18_20_140 18 reps18_20 :=
    close reps18_20 [x0,x1,x3,x6,x12,x13,x15,x17,x21,x24] [] sub18_20 (by decide +kernel)
  theorem end18_20_141 : Remainder graph18_20.1 s18_20_141 18 reps18_20 :=
    close reps18_20 [x0,x1,x3,x6,x12,x13,x15,x17,x21,x24,x27,x30,x33,x41] [] sub18_20 (by decide +kernel)
  theorem end18_20_142 : Remainder graph18_20.1 s18_20_142 18 reps18_20 :=
    close reps18_20 [x9,x0,x2,x3,x6,x11,x12,x13,x15,x21,x22,x24,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_143 : Remainder graph18_20.1 s18_20_143 18 reps18_20 :=
    close reps18_20 [x9,x0,x2,x3,x6,x11,x12,x13,x15,x21,x22,x24,x27,x32,x33] [] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_144 : Remainder graph18_20.1 s18_20_144 18 reps18_20 :=
    close reps18_20 [x0,x2,x3,x6,x7,x11,x12,x13,x15,x21,x22,x24,x27,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_145 : Remainder graph18_20.1 s18_20_145 18 reps18_20 :=
    close reps18_20 [x0,x2,x3,x6,x7,x11,x12,x13,x15,x21,x22,x24,x27,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_146 : Remainder graph18_20.1 s18_20_146 18 reps18_20 :=
    close reps18_20 [x9,x0,x2,x3,x6,x11,x12,x13,x17,x21,x22,x24,x27,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_147 : Remainder graph18_20.1 s18_20_147 18 reps18_20 :=
    close reps18_20 [x17,x0,x2,x3,x6,x7,x11,x12,x13,x21,x22,x24,x27,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_148 : Remainder graph18_20.1 s18_20_148 18 reps18_20 :=
    close reps18_20 [x9,x0,x2,x3,x6,x11,x12,x13,x17,x21,x22,x24,x27,x32,x33,x40] [] sub18_20 (by decide +kernel)
  theorem end18_20_149 : Remainder graph18_20.1 s18_20_149 18 reps18_20 :=
    close reps18_20 [x12,x0,x2,x3,x6,x7,x11,x13,x17,x21,x22,x24,x27,x32,x40,x41,x52] [938425733252380530552363601379455] sub18_20 (by decide +kernel)
  theorem end18_20_150 : Remainder graph18_20.1 s18_20_150 18 reps18_20 :=
    close reps18_20 [x0,x2,x3,x6,x7,x11,x12,x15,x17,x21,x22,x24,x27,x30,x32,x40,x41,x51,x57] [897660291571146571980355964387403, 941278179159941671888708639408203] sub18_20 (by decide +kernel)
  theorem end18_20_151 : Remainder graph18_20.1 s18_20_151 18 reps18_20 :=
    close reps18_20 [x0,x2,x3,x6,x7,x11,x12,x15,x17,x21,x22,x24,x27,x30,x32,x41,x51,x56] [941278179159941671888708639408202] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_152 : Remainder graph18_20.1 s18_20_152 18 reps18_20 :=
    close reps18_20 [x0,x2,x3,x6,x7,x11,x12,x15,x17,x21,x22,x24,x27,x30,x33,x51,x53] [938425733252380530552363601379460] sub18_20 (by decide +kernel)
  theorem end18_20_153 : Remainder graph18_20.1 s18_20_153 18 reps18_20 :=
    close reps18_20 [x0,x2,x3,x6,x7,x11,x12,x15,x17,x21,x22,x24,x27,x30,x33,x41,x51,x52] [895639044638965994657704457699424, 938425733252380530552363601379459] sub18_20 (by decide +kernel)
  theorem end18_20_154 : Remainder graph18_20.1 s18_20_154 18 reps18_20 :=
    close reps18_20 [x0,x2,x3,x6,x7,x11,x13,x15,x17,x21,x22,x24,x27,x30,x32] [] sub18_20 (by decide +kernel)
  theorem end18_20_155 : Remainder graph18_20.1 s18_20_155 18 reps18_20 :=
    close reps18_20 [x0,x2,x3,x6,x7,x11,x13,x15,x17,x21,x22,x24,x27,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_156 : Remainder graph18_20.1 s18_20_156 18 reps18_20 :=
    close reps18_20 [x7,x1,x2,x3,x11,x12,x13,x15,x17,x21,x22,x27] [] sub18_20 (by decide +kernel)
  theorem end18_20_157 : Remainder graph18_20.1 s18_20_157 18 reps18_20 :=
    close reps18_20 [x7,x1,x2,x3,x6,x11,x12,x13,x15,x17,x21,x22,x27,x40,x51,x52] [900393895242019714103548806955048] sub18_20 (by decide +kernel)
  theorem end18_20_158 : Remainder graph18_20.1 s18_20_158 18 reps18_20 :=
    close reps18_20 [x1,x2,x3,x6,x7,x11,x12,x13,x15,x17,x21,x24,x27,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_159 : Remainder graph18_20.1 s18_20_159 18 reps18_20 :=
    close reps18_20 [x1,x2,x3,x6,x7,x11,x12,x13,x15,x17,x21,x24,x27,x30,x33,x41,x51] [895639044638965994657704457699420] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_160 : Remainder graph18_20.1 s18_20_160 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x13,x27,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_161 : Remainder graph18_20.1 s18_20_161 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x13,x27,x34,x40,x51,x52] [892905440968092700525657707675672] sub18_20 (by decide +kernel)
  theorem end18_20_162 : Remainder graph18_20.1 s18_20_162 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x13,x15,x21,x24,x27,x30,x34,x39,x40,x51,x56,x60] [892786598731404853321359419670651, 941278179159941671888708639408153] sub18_20 (by decide +kernel)
  theorem end18_20_163 : Remainder graph18_20.1 s18_20_163 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x13,x22,x24,x27,x33,x34,x39,x51,x56,x60] [946151871999683390547705184125069, 892905440968092700525657707675674] sub18_20 (by decide +kernel)
  theorem end18_20_164 : Remainder graph18_20.1 s18_20_164 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x11,x12,x13,x15,x21,x22,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_165 : Remainder graph18_20.1 s18_20_165 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x12,x13,x21,x33] [] sub18_20 (by decide +kernel)
  theorem end18_20_166 : Remainder graph18_20.1 s18_20_166 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x11,x12,x13,x15,x21,x22,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_167 : Remainder graph18_20.1 s18_20_167 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x12,x13,x21,x33] [] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_168 : Remainder graph18_20.1 s18_20_168 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x15] [] sub18_20 (by decide +kernel)
  theorem end18_20_169 : Remainder graph18_20.1 s18_20_169 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x13,x15,x22,x24,x27,x30,x33,x34,x52,x56,x57] [941397021396629519093006927413369, 938544575489068377756661889384566] sub18_20 (by decide +kernel)
  theorem end18_20_170 : Remainder graph18_20.1 s18_20_170 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x13,x24,x27,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_171 : Remainder graph18_20.1 s18_20_171 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x13,x15,x22,x24,x27,x30,x33,x34,x51,x52,x60] [941397021396629519093006927413370, 892905440968092700525657707675671] sub18_20 (by decide +kernel)
  theorem end18_20_172 : Remainder graph18_20.1 s18_20_172 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x13,x24,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_173 : Remainder graph18_20.1 s18_20_173 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x13,x24,x34,x39,x52,x57] [946033029762995543343406896119855] sub18_20 (by decide +kernel)
  theorem end18_20_174 : Remainder graph18_20.1 s18_20_174 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x24,x33,x39,x51,x60] [943299426092122401220214053552262] sub18_20 (by decide +kernel)
  theorem end18_20_175 : Remainder graph18_20.1 s18_20_175 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x13,x17,x21,x24,x30,x34,x39,x51,x52,x57] [946151871999683390547705184125075, 941278179159941671888708639408139] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_176 : Remainder graph18_20.1 s18_20_176 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x17,x22,x24,x27,x33,x34,x39,x51,x52,x57] [941397021396629519093006927413368, 941278179159941671888708639408141] sub18_20 (by decide +kernel)
  theorem end18_20_177 : Remainder graph18_20.1 s18_20_177 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x13,x22,x24,x27,x33,x34,x39,x51,x52,x57] [897660291571146571980355964387379, 941278179159941671888708639408140] sub18_20 (by decide +kernel)
  theorem end18_20_178 : Remainder graph18_20.1 s18_20_178 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x12,x15,x17,x21,x24,x30,x39,x52,x57] [943180583855434554015915765547062] sub18_20 (by decide +kernel)
  theorem end18_20_179 : Remainder graph18_20.1 s18_20_179 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x11,x12,x15,x17,x21,x22,x30,x40,x51,x60] [892786598731404853321359419670653] sub18_20 (by decide +kernel)
  theorem end18_20_180 : Remainder graph18_20.1 s18_20_180 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x12,x15,x21,x27,x30,x39,x51,x60] [943299426092122401220214053552266] sub18_20 (by decide +kernel)
  theorem end18_20_181 : Remainder graph18_20.1 s18_20_181 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x11,x12,x15,x21,x22,x30,x39,x52,x57] [946151871999683390547705184125074] sub18_20 (by decide +kernel)
  theorem end18_20_182 : Remainder graph18_20.1 s18_20_182 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12] [] sub18_20 (by decide +kernel)
  theorem end18_20_183 : Remainder graph18_20.1 s18_20_183 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x15,x17,x22,x24,x27,x30,x33,x34,x39,x40,x51,x60] [946151871999683390547705184125068, 943180583855434554015915765547064] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_184 : Remainder graph18_20.1 s18_20_184 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x12,x15,x17,x22,x24,x27,x30,x33,x34,x39,x40,x52,x57] [946151871999683390547705184125067, 943299426092122401220214053552270] sub18_20 (by decide +kernel)
  theorem end18_20_185 : Remainder graph18_20.1 s18_20_185 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x13,x15,x17,x21,x22,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_186 : Remainder graph18_20.1 s18_20_186 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x13,x15,x21,x22,x24,x30,x33,x51,x60] [897541449334458724776057676382353] sub18_20 (by decide +kernel)
  theorem end18_20_187 : Remainder graph18_20.1 s18_20_187 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x13,x15,x17,x21,x22,x27,x30,x33,x51,x52] [938425733252380530552363601379336] sub18_20 (by decide +kernel)
  theorem end18_20_188 : Remainder graph18_20.1 s18_20_188 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x13,x15,x17,x21,x22,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_189 : Remainder graph18_20.1 s18_20_189 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x13,x15,x17,x21,x24,x27,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_190 : Remainder graph18_20.1 s18_20_190 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x13,x15,x17,x21,x24,x27,x30,x33,x34,x39,x51] [943180583855434554015915765547065] sub18_20 (by decide +kernel)
  theorem end18_20_191 : Remainder graph18_20.1 s18_20_191 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x11,x13,x15,x17,x21,x24,x27,x30,x33,x34,x39,x57] [943299426092122401220214053552271] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_192 : Remainder graph18_20.1 s18_20_192 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x12,x13,x15,x17,x21,x22,x24,x27,x30,x33,x52,x56,x57] [941278179159941671888708639408149, 938425733252380530552363601379344] sub18_20 (by decide +kernel)
  theorem end18_20_193 : Remainder graph18_20.1 s18_20_193 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x12,x13,x15,x17,x21,x24] [] sub18_20 (by decide +kernel)
  theorem end18_20_194 : Remainder graph18_20.1 s18_20_194 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x12,x13,x15,x21,x22,x24,x30,x33,x51,x60] [941278179159941671888708639408147, 892786598731404853321359419670647] sub18_20 (by decide +kernel)
  theorem end18_20_195 : Remainder graph18_20.1 s18_20_195 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x12,x13,x15,x17,x21,x22,x24,x27,x30,x34,x51,x56] [941278179159941671888708639408150] sub18_20 (by decide +kernel)
  theorem end18_20_196 : Remainder graph18_20.1 s18_20_196 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x12,x13,x15,x21,x22,x24,x30,x34,x51,x57] [941278179159941671888708639408148] sub18_20 (by decide +kernel)
  theorem end18_20_197 : Remainder graph18_20.1 s18_20_197 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x12] [] sub18_20 (by decide +kernel)
  theorem end18_20_198 : Remainder graph18_20.1 s18_20_198 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x12,x13,x15,x17,x21,x22,x24,x27,x33,x39,x40,x60] [892786598731404853321359419670654] sub18_20 (by decide +kernel)
  theorem end18_20_199 : Remainder graph18_20.1 s18_20_199 18 reps18_20 :=
    close reps18_20 [x1,x0,x2,x3,x6,x12,x13,x15,x17,x21,x22,x24,x27,x33,x39,x40,x52] [892905440968092700525657707675675] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_200 : Remainder graph18_20.1 s18_20_200 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x11,x12,x13,x17,x21,x22,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_201 : Remainder graph18_20.1 s18_20_201 18 reps18_20 :=
    close reps18_20 [x9,x0,x1,x2,x3,x11,x12,x13,x21,x22,x33] [] sub18_20 (by decide +kernel)
  theorem end18_20_202 : Remainder graph18_20.1 s18_20_202 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x13,x17,x21,x22,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_203 : Remainder graph18_20.1 s18_20_203 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x13,x17,x21,x22,x34,x40,x51,x53] [900512737478707561307847094960183] sub18_20 (by decide +kernel)
  theorem end18_20_204 : Remainder graph18_20.1 s18_20_204 18 reps18_20 :=
    close reps18_20 [x9,x0,x1,x2,x3,x11,x12,x13,x17,x21,x24,x30,x39,x51,x60] [943299426092122401220214053552263] sub18_20 (by decide +kernel)
  theorem end18_20_205 : Remainder graph18_20.1 s18_20_205 18 reps18_20 :=
    close reps18_20 [x6,x0,x1,x2,x3,x11,x12,x13,x17,x22,x24,x27,x30,x33,x51,x52] [941397021396629519093006927413372] sub18_20 (by decide +kernel)
  theorem end18_20_206 : Remainder graph18_20.1 s18_20_206 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x12,x15,x17,x21] [] sub18_20 (by decide +kernel)
  theorem end18_20_207 : Remainder graph18_20.1 s18_20_207 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x12,x15,x17,x21,x22,x24,x30,x34,x39,x40,x51,x57,x60] [946151871999683390547705184125072, 943180583855434554015915765547060] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_208 : Remainder graph18_20.1 s18_20_208 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x12,x15,x21,x33,x39,x51,x60] [892786598731404853321359419670643] sub18_20 (by decide +kernel)
  theorem end18_20_209 : Remainder graph18_20.1 s18_20_209 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x12,x15,x17,x22,x24,x27,x30,x33,x34,x39,x51] [943180583855434554015915765547066] sub18_20 (by decide +kernel)
  theorem end18_20_210 : Remainder graph18_20.1 s18_20_210 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x12,x15,x17,x22,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_211 : Remainder graph18_20.1 s18_20_211 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x13,x15,x17,x21,x22,x24,x30,x33,x34,x52,x53,x56,x57] [938425733252380530552363601379338, 943299426092122401220214053552278] sub18_20 (by decide +kernel)
  theorem end18_20_212 : Remainder graph18_20.1 s18_20_212 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x13,x15,x17,x21,x22,x30] [] sub18_20 (by decide +kernel)
  theorem end18_20_213 : Remainder graph18_20.1 s18_20_213 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x13,x15,x17,x21,x22,x24,x30,x33,x34,x51,x53,x60] [892786598731404853321359419670645, 943180583855434554015915765547056] sub18_20 (by decide +kernel)
  theorem end18_20_214 : Remainder graph18_20.1 s18_20_214 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x13,x15,x17,x21,x22,x33,x34,x39,x51,x57,x60] [946151871999683390547705184125065, 900512737478707561307847094960181] sub18_20 (by decide +kernel)
  theorem end18_20_215 : Remainder graph18_20.1 s18_20_215 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x13,x15,x17,x21,x27,x33,x34,x39,x51,x52,x53,x56] [938425733252380530552363601379337, 900512737478707561307847094960178] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_216 : Remainder graph18_20.1 s18_20_216 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x13,x15,x17,x21,x24,x27,x30,x33,x34,x39,x40,x51,x60] [946151871999683390547705184125064, 943180583855434554015915765547067] sub18_20 (by decide +kernel)
  theorem end18_20_217 : Remainder graph18_20.1 s18_20_217 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x11,x13,x15,x17,x21] [] sub18_20 (by decide +kernel)
  theorem end18_20_218 : Remainder graph18_20.1 s18_20_218 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x12,x13,x15,x17,x21,x22,x24,x27,x30,x33,x52,x56,x57] [938425733252380530552363601379346, 897660291571146571980355964387377] sub18_20 (by decide +kernel)
  theorem end18_20_219 : Remainder graph18_20.1 s18_20_219 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x12,x13,x15,x17,x21] [] sub18_20 (by decide +kernel)
  theorem end18_20_220 : Remainder graph18_20.1 s18_20_220 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x12,x13,x15,x21,x22,x24,x30,x33,x51,x60] [892786598731404853321359419670644, 897541449334458724776057676382357] sub18_20 (by decide +kernel)
  theorem end18_20_221 : Remainder graph18_20.1 s18_20_221 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x12,x13,x15,x17,x21,x22,x24,x27,x30,x34,x51,x57] [938425733252380530552363601379345] sub18_20 (by decide +kernel)
  theorem end18_20_222 : Remainder graph18_20.1 s18_20_222 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x12,x13,x15,x17,x21,x22,x24,x27,x33,x39,x40,x60] [897541449334458724776057676382356] sub18_20 (by decide +kernel)
  theorem end18_20_223 : Remainder graph18_20.1 s18_20_223 18 reps18_20 :=
    close reps18_20 [x0,x1,x2,x3,x6,x12,x13,x15,x17,x21] [] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_224 : Remainder graph18_20.1 s18_20_224 18 reps18_20 :=
    close reps18_20 [x3,x0,x1,x7,x11,x12,x13,x21] [] sub18_20 (by decide +kernel)
  theorem end18_20_225 : Remainder graph18_20.1 s18_20_225 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x12,x13,x15,x21,x22] [] sub18_20 (by decide +kernel)
  theorem end18_20_226 : Remainder graph18_20.1 s18_20_226 18 reps18_20 :=
    close reps18_20 [x3,x0,x1,x2,x7,x11,x12,x15] [] sub18_20 (by decide +kernel)
  theorem end18_20_227 : Remainder graph18_20.1 s18_20_227 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x12,x13,x24] [] sub18_20 (by decide +kernel)
  theorem end18_20_228 : Remainder graph18_20.1 s18_20_228 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x12,x24,x33,x39,x52,x57] [941278179159941671888708639408142] sub18_20 (by decide +kernel)
  theorem end18_20_229 : Remainder graph18_20.1 s18_20_229 18 reps18_20 :=
    close reps18_20 [x3,x0,x1,x2,x7,x11,x12,x15,x17,x21] [] sub18_20 (by decide +kernel)
  theorem end18_20_230 : Remainder graph18_20.1 s18_20_230 18 reps18_20 :=
    close reps18_20 [x3,x0,x1,x2,x7,x11,x12] [] sub18_20 (by decide +kernel)
  theorem end18_20_231 : Remainder graph18_20.1 s18_20_231 18 reps18_20 :=
    close reps18_20 [x7,x0,x1,x2,x3,x11,x13,x15,x21,x33,x39,x53,x56] [895757886875653841862002745704463] sub18_20 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_20_232 : Remainder graph18_20.1 s18_20_232 18 reps18_20 :=
    close reps18_20 [x3,x0,x1,x2,x7,x11,x13,x15,x17,x21] [] sub18_20 (by decide +kernel)
  theorem end18_20_233 : Remainder graph18_20.1 s18_20_233 18 reps18_20 :=
    close reps18_20 [x3,x0,x1,x2,x7,x12] [] sub18_20 (by decide +kernel)
  theorem end18_20_234 : Remainder graph18_20.1 s18_20_234 18 reps18_20 :=
    close reps18_20 [x0,x1,x3] [] sub18_20 (by decide +kernel)
  theorem end18_20_235 : Remainder graph18_20.1 s18_20_235 18 reps18_20 :=
    close reps18_20 [x0,x1,x3,x6,x7,x11,x12,x15] [] sub18_20 (by decide +kernel)
  theorem end18_20_236 : Remainder graph18_20.1 s18_20_236 18 reps18_20 :=
    close reps18_20 [x0,x1,x3,x6,x12,x15] [] sub18_20 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_20_0 : Remainder graph18_20.1 s18_20_237 18 reps18_20 := by
    apply branch18_20_0
    unfold kids18_20_0
    exact List.forall_mem_cons.mpr ⟨end18_20_0,List.forall_mem_cons.mpr ⟨end18_20_1,List.forall_mem_cons.mpr ⟨end18_20_2,List.forall_mem_cons.mpr ⟨end18_20_3,List.forall_mem_cons.mpr ⟨end18_20_4,List.forall_mem_cons.mpr ⟨end18_20_5,List.forall_mem_cons.mpr ⟨end18_20_6,List.forall_mem_cons.mpr ⟨end18_20_7,List.forall_mem_cons.mpr ⟨end18_20_8,List.forall_mem_cons.mpr ⟨end18_20_9,List.forall_mem_cons.mpr ⟨end18_20_10,List.forall_mem_cons.mpr ⟨end18_20_11,List.forall_mem_cons.mpr ⟨end18_20_12,List.forall_mem_cons.mpr ⟨end18_20_13,List.forall_mem_cons.mpr ⟨end18_20_14,List.forall_mem_cons.mpr ⟨end18_20_15,List.forall_mem_cons.mpr ⟨end18_20_16,List.forall_mem_cons.mpr ⟨end18_20_17,List.forall_mem_cons.mpr ⟨end18_20_18,List.forall_mem_cons.mpr ⟨end18_20_19,List.forall_mem_cons.mpr ⟨end18_20_20,List.forall_mem_cons.mpr ⟨end18_20_21,List.forall_mem_cons.mpr ⟨end18_20_22,List.forall_mem_cons.mpr ⟨end18_20_23,List.forall_mem_cons.mpr ⟨end18_20_24,List.forall_mem_cons.mpr ⟨end18_20_25,List.forall_mem_cons.mpr ⟨end18_20_26,List.forall_mem_cons.mpr ⟨end18_20_27,List.forall_mem_cons.mpr ⟨end18_20_28,List.forall_mem_cons.mpr ⟨end18_20_29,List.forall_mem_cons.mpr ⟨end18_20_30,List.forall_mem_cons.mpr ⟨end18_20_31,List.forall_mem_cons.mpr ⟨end18_20_32,List.forall_mem_cons.mpr ⟨end18_20_33,List.forall_mem_cons.mpr ⟨end18_20_34,List.forall_mem_cons.mpr ⟨end18_20_35,List.forall_mem_cons.mpr ⟨end18_20_36,List.forall_mem_cons.mpr ⟨end18_20_37,List.forall_mem_cons.mpr ⟨end18_20_38,List.forall_mem_cons.mpr ⟨end18_20_39,List.forall_mem_cons.mpr ⟨end18_20_40,List.forall_mem_cons.mpr ⟨end18_20_41,List.forall_mem_cons.mpr ⟨end18_20_42,List.forall_mem_cons.mpr ⟨end18_20_43,List.forall_mem_cons.mpr ⟨end18_20_44,List.forall_mem_cons.mpr ⟨end18_20_45,List.forall_mem_cons.mpr ⟨end18_20_46,List.forall_mem_cons.mpr ⟨end18_20_47,List.forall_mem_cons.mpr ⟨end18_20_48,List.forall_mem_cons.mpr ⟨end18_20_49,List.forall_mem_cons.mpr ⟨end18_20_50,List.forall_mem_cons.mpr ⟨end18_20_51,List.forall_mem_cons.mpr ⟨end18_20_52,List.forall_mem_cons.mpr ⟨end18_20_53,List.forall_mem_cons.mpr ⟨end18_20_54,List.forall_mem_cons.mpr ⟨end18_20_55,List.forall_mem_cons.mpr ⟨end18_20_56,List.forall_mem_cons.mpr ⟨end18_20_57,List.forall_mem_cons.mpr ⟨end18_20_58,List.forall_mem_cons.mpr ⟨end18_20_59,List.forall_mem_cons.mpr ⟨end18_20_60,List.forall_mem_cons.mpr ⟨end18_20_61,List.forall_mem_cons.mpr ⟨end18_20_62,List.forall_mem_cons.mpr ⟨end18_20_63,List.forall_mem_cons.mpr ⟨end18_20_64,List.forall_mem_cons.mpr ⟨end18_20_65,List.forall_mem_cons.mpr ⟨end18_20_66,List.forall_mem_cons.mpr ⟨end18_20_67,List.forall_mem_cons.mpr ⟨end18_20_68,List.forall_mem_cons.mpr ⟨end18_20_69,List.forall_mem_cons.mpr ⟨end18_20_70,List.forall_mem_cons.mpr ⟨end18_20_71,List.forall_mem_cons.mpr ⟨end18_20_72,List.forall_mem_cons.mpr ⟨end18_20_73,List.forall_mem_cons.mpr ⟨end18_20_74,List.forall_mem_cons.mpr ⟨end18_20_75,List.forall_mem_cons.mpr ⟨end18_20_76,List.forall_mem_cons.mpr ⟨end18_20_77,List.forall_mem_cons.mpr ⟨end18_20_78,List.forall_mem_cons.mpr ⟨end18_20_79,List.forall_mem_cons.mpr ⟨end18_20_80,List.forall_mem_cons.mpr ⟨end18_20_81,List.forall_mem_cons.mpr ⟨end18_20_82,List.forall_mem_cons.mpr ⟨end18_20_83,List.forall_mem_cons.mpr ⟨end18_20_84,List.forall_mem_cons.mpr ⟨end18_20_85,List.forall_mem_cons.mpr ⟨end18_20_86,List.forall_mem_cons.mpr ⟨end18_20_87,List.forall_mem_cons.mpr ⟨end18_20_88,List.forall_mem_cons.mpr ⟨end18_20_89,List.forall_mem_cons.mpr ⟨end18_20_90,List.forall_mem_cons.mpr ⟨end18_20_91,List.forall_mem_cons.mpr ⟨end18_20_92,List.forall_mem_cons.mpr ⟨end18_20_93,List.forall_mem_cons.mpr ⟨end18_20_94,List.forall_mem_cons.mpr ⟨end18_20_95,List.forall_mem_cons.mpr ⟨end18_20_96,List.forall_mem_cons.mpr ⟨end18_20_97,List.forall_mem_cons.mpr ⟨end18_20_98,List.forall_mem_cons.mpr ⟨end18_20_99,List.forall_mem_cons.mpr ⟨end18_20_100,List.forall_mem_cons.mpr ⟨end18_20_101,List.forall_mem_cons.mpr ⟨end18_20_102,List.forall_mem_cons.mpr ⟨end18_20_103,List.forall_mem_cons.mpr ⟨end18_20_104,List.forall_mem_cons.mpr ⟨end18_20_105,List.forall_mem_cons.mpr ⟨end18_20_106,List.forall_mem_cons.mpr ⟨end18_20_107,List.forall_mem_cons.mpr ⟨end18_20_108,List.forall_mem_cons.mpr ⟨end18_20_109,List.forall_mem_cons.mpr ⟨end18_20_110,List.forall_mem_cons.mpr ⟨end18_20_111,List.forall_mem_cons.mpr ⟨end18_20_112,List.forall_mem_cons.mpr ⟨end18_20_113,List.forall_mem_cons.mpr ⟨end18_20_114,List.forall_mem_cons.mpr ⟨end18_20_115,List.forall_mem_cons.mpr ⟨end18_20_116,List.forall_mem_cons.mpr ⟨end18_20_117,List.forall_mem_cons.mpr ⟨end18_20_118,List.forall_mem_cons.mpr ⟨end18_20_119,List.forall_mem_cons.mpr ⟨end18_20_120,List.forall_mem_cons.mpr ⟨end18_20_121,List.forall_mem_cons.mpr ⟨end18_20_122,List.forall_mem_cons.mpr ⟨end18_20_123,List.forall_mem_cons.mpr ⟨end18_20_124,List.forall_mem_cons.mpr ⟨end18_20_125,List.forall_mem_cons.mpr ⟨end18_20_126,List.forall_mem_cons.mpr ⟨end18_20_127,List.forall_mem_cons.mpr ⟨end18_20_128,List.forall_mem_cons.mpr ⟨end18_20_129,List.forall_mem_cons.mpr ⟨end18_20_130,List.forall_mem_cons.mpr ⟨end18_20_131,List.forall_mem_cons.mpr ⟨end18_20_132,List.forall_mem_cons.mpr ⟨end18_20_133,List.forall_mem_cons.mpr ⟨end18_20_134,List.forall_mem_cons.mpr ⟨end18_20_135,List.forall_mem_cons.mpr ⟨end18_20_136,List.forall_mem_cons.mpr ⟨end18_20_137,List.forall_mem_cons.mpr ⟨end18_20_138,List.forall_mem_cons.mpr ⟨end18_20_139,List.forall_mem_cons.mpr ⟨end18_20_140,List.forall_mem_cons.mpr ⟨end18_20_141,List.forall_mem_cons.mpr ⟨end18_20_142,List.forall_mem_cons.mpr ⟨end18_20_143,List.forall_mem_cons.mpr ⟨end18_20_144,List.forall_mem_cons.mpr ⟨end18_20_145,List.forall_mem_cons.mpr ⟨end18_20_146,List.forall_mem_cons.mpr ⟨end18_20_147,List.forall_mem_cons.mpr ⟨end18_20_148,List.forall_mem_cons.mpr ⟨end18_20_149,List.forall_mem_cons.mpr ⟨end18_20_150,List.forall_mem_cons.mpr ⟨end18_20_151,List.forall_mem_cons.mpr ⟨end18_20_152,List.forall_mem_cons.mpr ⟨end18_20_153,List.forall_mem_cons.mpr ⟨end18_20_154,List.forall_mem_cons.mpr ⟨end18_20_155,List.forall_mem_cons.mpr ⟨end18_20_156,List.forall_mem_cons.mpr ⟨end18_20_157,List.forall_mem_cons.mpr ⟨end18_20_158,List.forall_mem_cons.mpr ⟨end18_20_159,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_20_1 : Remainder graph18_20.1 s18_20_238 18 reps18_20 := by
    apply branch18_20_1
    unfold kids18_20_1
    exact List.forall_mem_cons.mpr ⟨end18_20_160,List.forall_mem_cons.mpr ⟨end18_20_161,List.forall_mem_cons.mpr ⟨end18_20_162,List.forall_mem_cons.mpr ⟨end18_20_163,List.forall_mem_cons.mpr ⟨end18_20_164,List.forall_mem_cons.mpr ⟨end18_20_165,List.forall_mem_cons.mpr ⟨end18_20_166,List.forall_mem_cons.mpr ⟨end18_20_167,List.forall_mem_cons.mpr ⟨end18_20_168,List.forall_mem_cons.mpr ⟨end18_20_169,List.forall_mem_cons.mpr ⟨end18_20_170,List.forall_mem_cons.mpr ⟨end18_20_171,List.forall_mem_cons.mpr ⟨end18_20_172,List.forall_mem_cons.mpr ⟨end18_20_173,List.forall_mem_cons.mpr ⟨end18_20_174,List.forall_mem_cons.mpr ⟨end18_20_175,List.forall_mem_cons.mpr ⟨end18_20_176,List.forall_mem_cons.mpr ⟨end18_20_177,List.forall_mem_cons.mpr ⟨end18_20_178,List.forall_mem_cons.mpr ⟨end18_20_179,List.forall_mem_cons.mpr ⟨end18_20_180,List.forall_mem_cons.mpr ⟨end18_20_181,List.forall_mem_cons.mpr ⟨end18_20_182,List.forall_mem_cons.mpr ⟨end18_20_183,List.forall_mem_cons.mpr ⟨end18_20_184,List.forall_mem_cons.mpr ⟨end18_20_185,List.forall_mem_cons.mpr ⟨end18_20_186,List.forall_mem_cons.mpr ⟨end18_20_187,List.forall_mem_cons.mpr ⟨end18_20_188,List.forall_mem_cons.mpr ⟨end18_20_189,List.forall_mem_cons.mpr ⟨end18_20_190,List.forall_mem_cons.mpr ⟨end18_20_191,List.forall_mem_cons.mpr ⟨end18_20_192,List.forall_mem_cons.mpr ⟨end18_20_193,List.forall_mem_cons.mpr ⟨end18_20_194,List.forall_mem_cons.mpr ⟨end18_20_195,List.forall_mem_cons.mpr ⟨end18_20_196,List.forall_mem_cons.mpr ⟨end18_20_197,List.forall_mem_cons.mpr ⟨end18_20_198,List.forall_mem_cons.mpr ⟨end18_20_199,List.forall_mem_cons.mpr ⟨end18_20_200,List.forall_mem_cons.mpr ⟨end18_20_201,List.forall_mem_cons.mpr ⟨end18_20_202,List.forall_mem_cons.mpr ⟨end18_20_203,List.forall_mem_cons.mpr ⟨end18_20_204,List.forall_mem_cons.mpr ⟨end18_20_205,List.forall_mem_cons.mpr ⟨end18_20_206,List.forall_mem_cons.mpr ⟨end18_20_207,List.forall_mem_cons.mpr ⟨end18_20_208,List.forall_mem_cons.mpr ⟨end18_20_209,List.forall_mem_cons.mpr ⟨end18_20_210,List.forall_mem_cons.mpr ⟨end18_20_211,List.forall_mem_cons.mpr ⟨end18_20_212,List.forall_mem_cons.mpr ⟨end18_20_213,List.forall_mem_cons.mpr ⟨end18_20_214,List.forall_mem_cons.mpr ⟨end18_20_215,List.forall_mem_cons.mpr ⟨end18_20_216,List.forall_mem_cons.mpr ⟨end18_20_217,List.forall_mem_cons.mpr ⟨end18_20_218,List.forall_mem_cons.mpr ⟨end18_20_219,List.forall_mem_cons.mpr ⟨end18_20_220,List.forall_mem_cons.mpr ⟨end18_20_221,List.forall_mem_cons.mpr ⟨end18_20_222,List.forall_mem_cons.mpr ⟨end18_20_223,List.forall_mem_cons.mpr ⟨end18_20_224,List.forall_mem_cons.mpr ⟨end18_20_225,List.forall_mem_cons.mpr ⟨end18_20_226,List.forall_mem_cons.mpr ⟨end18_20_227,List.forall_mem_cons.mpr ⟨end18_20_228,List.forall_mem_cons.mpr ⟨end18_20_229,List.forall_mem_cons.mpr ⟨end18_20_230,List.forall_mem_cons.mpr ⟨end18_20_231,List.forall_mem_cons.mpr ⟨end18_20_232,List.forall_mem_cons.mpr ⟨end18_20_233,List.forall_mem_cons.mpr ⟨end18_20_234,List.forall_mem_cons.mpr ⟨end18_20_235,List.forall_mem_cons.mpr ⟨end18_20_236,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_20_2 : Remainder graph18_20.1 s18_20_239 18 reps18_20 := by
    apply branch18_20_2
    unfold kids18_20_2
    exact List.forall_mem_cons.mpr ⟨joined18_20_0,List.forall_mem_cons.mpr ⟨joined18_20_1,(by simp)⟩⟩
end
theorem checked18_20 : Pack.Checked graph18_20.1 18 reps18_20 :=
  Orchard.Stage.finish joined18_20_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_20LLL : passes 18 (((reps18_20.take 81).take 40).take 20) = true := by decide +kernel
  private theorem good18_20LLR : passes 18 (((reps18_20.take 81).take 40).drop 20) = true := by decide +kernel
  private theorem good18_20LL : passes 18 ((reps18_20.take 81).take 40) = true := divide 20 good18_20LLL good18_20LLR
  private theorem good18_20LRL : passes 18 (((reps18_20.take 81).drop 40).take 20) = true := by decide +kernel
  private theorem good18_20LRR : passes 18 (((reps18_20.take 81).drop 40).drop 20) = true := by decide +kernel
  private theorem good18_20LR : passes 18 ((reps18_20.take 81).drop 40) = true := divide 20 good18_20LRL good18_20LRR
  private theorem good18_20L : passes 18 (reps18_20.take 81) = true := divide 40 good18_20LL good18_20LR
  private theorem good18_20RLL : passes 18 (((reps18_20.drop 81).take 41).take 20) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_20RLR : passes 18 (((reps18_20.drop 81).take 41).drop 20) = true := by decide +kernel
  private theorem good18_20RL : passes 18 ((reps18_20.drop 81).take 41) = true := divide 20 good18_20RLL good18_20RLR
  private theorem good18_20RRL : passes 18 (((reps18_20.drop 81).drop 41).take 20) = true := by decide +kernel
  private theorem good18_20RRR : passes 18 (((reps18_20.drop 81).drop 41).drop 20) = true := by decide +kernel
  private theorem good18_20RR : passes 18 ((reps18_20.drop 81).drop 41) = true := divide 20 good18_20RRL good18_20RRR
  private theorem good18_20R : passes 18 (reps18_20.drop 81) = true := divide 41 good18_20RL good18_20RR
  private theorem good18_20 : passes 18 reps18_20 = true := divide 81 good18_20L good18_20R
end
theorem valid18_20 : ∀ k ∈ reps18_20, Packing (Keys.row 18 k) := sound good18_20
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_20 : List Nat := []
def set18_20_0 : List Pair := (Classify.Pack.Term.reps18_20.drop 0).zip [.s 0x9010401530000000101420400040600120000001609040576065a010201000126,.s 0x600120103004100060104015208100056001a1212094600140300034601400108024a,.s 0x30012002000000207014009140936007c000001000012017003060342001c0e0a,.s 0x60006010101000006014701430212015200061212014a0010184003560040014c0620,.s 0x60100000300020209000802000004001c101200040004100a001203080184002d,.s 0x200000009000000480202040100040100006a00000402090c00480402006a03100346,.s 0x40002010000000202020800080204000e0000000200000822001a00280110006d,.s 0x1000030081090002060451002a0008000001001202000203b60304004000900064]
def set18_20_8 : List Pair := (Classify.Pack.Term.reps18_20.drop 8).zip [.s 0x210000000012030001100000100200000000000012000008900002000a005201160008,.s 0x2000600010002000002110000021200100010080a00020002002c0008017801880065,.s 0x600030002000202000023001601220004080a000200020170030a0010018e023f,.a 0xb2347a0825915248143570526f5640f61300123412340 0x20830000 1 [0x80000137a,0xc0000168b],.s 0x605000006000201410049012b021007000014080a034400241846040a0008019a000a,.s 0x60006000600020240002b040a002a00560018080a000000001800050803020388005a,.s 0x2000300060002004300020510022401140172080a0042000c0802050a0370028e0319,.s 0x2010300000a000302420200030304480112051c00220010019a01180048016001120225]
def set18_20_16 : List Pair := (Classify.Pack.Term.reps18_20.drop 16).zip [.s 0x1030001080003004a020005000520040405000022005600980020004000520506054c,.s 0x2001400890a02020002110013002801320400081200000002014c03020970018e024b,.s 0x24000a0503000a008a0221203307160112000c000a2112080a09600318001201160202,.s 0x400090107001000000009003201040402006601000340080005d20058001201982248,.s 0x2010800030002004200080003011207000910010a0046000600b8005a021201880727,.s 0x90003001003110008001005100010000c01000016080600b60302020000980864,.s 0x9000a00080088000800100008004809080100000408060092030202000098016d,.s 0x200000902000001020102030028010c05000030000604000078009a0122001e0300]
def set18_20_24 : List Pair := (Classify.Pack.Term.reps18_20.drop 24).zip [.s 0x2001200870a0000030002081101240022090c00180014000200060320002200000900,.s 0x222000910000041000b0013050200020900002800060002006a12920602000a054e,.s 0x1240005100000110002002900020602000409000304082a088a149200020004026f,.s 0x40004010011008008000041082300000200000201000800020021f40048002412960007,.s 0x20000410000012105110a3202020044002200000424010005140a4a0060090c0140,.s 0x2000000000000010000010001000401040064000000020102006a000201620006036f,.s 0x400030508030000110333001200040002001800280692052011100008006000000166,.s 0x300030303000201210500000100040124007a010a0522013200f800020020089a134f]
def set18_20_32 : List Pair := (Classify.Pack.Term.reps18_20.drop 32).zip [.a 0xb2348a08269182583756f613070524f51400123412340 0xc1010000 1 [0x2d8010300190084ac1040435a,0x120008300090082ac10004469,0x3f0010300190084ac1040467b],.a 0xb2348a0826914258153770524f5640f61300123412340 0xa103012b 1 [0xb1035431340c36420cd0c2e021050820c304408108300308040408b0853411140450c10c20420c1041235a,0xa0851c21140820c20420804420ca0461c11540430c1082041441100c67b,0xb04340108b0044000c0479a],.s 0x2000500080302000203130003002401220500082202940500015200000168019a0200,.s 0x10000000b0000001200110312000c000e0444000006440522013a03080460000a014b,.s 0x22000312000142110a000004080342100e00280024013a0804054002000106034c,.s 0x1100000000300000203010001000008083400000000014601180024002a0968000a116a,.a 0xb2348a0526914258071572435f5640f61300123412340 0x2081012b 1 [0xc0000138a],.s 0x1000000000400000203010801000008011400000000004201280420002a034a000a0348]
def set18_20_40 : List Pair := (Classify.Pack.Term.reps18_20.drop 40).zip [.s 0x140086090003030208094a0210001411160900001400000482000a001a01000143,.s 0x1000220003120002210008090200000320100e00280400013a040414320a0a0106030e,.a 0xb2348a05299164780713f725062435f51400123412340 0x200830000 50736 [0xc30104289608100c3860803ac3003254100cbbd04121a28201f5841080837a,0x30c0411b894108792e082227e08100c3860803ac3002b041018fa30010b360204e5c40080a589,0x30c430a5a801024c9b0c10186080807504005f2e18043440807d600413eb001040967b,0x30c8611e950209093c102258b0c100c3080803a84002eae180b43a0410b360400fac01080a68a],.a 0xb234891425807137243550461f4630f6a200123a123a0 0x6087012b 1 [0x820cc2114110c10cc012820a0109400d82058104c0080b58a,0xc1094104c1000367b,0x8208810902050104820081000679a],.s 0x2040006030000060007002b03240022001a0a0a0004030a0a340102020209280501,.s 0x203030206000600040024010f0230001600640a180302010a0220000200ba0510034f,.s 0x2022300220003110600041102103400100270030a00460104008e0106033000380165,.s 0xa000800080005014500040320000801241200001001081204040400081808039c0066]
def set18_20_48 : List Pair := (Classify.Pack.Term.reps18_20.drop 48).zip [.s 0xa02030006000400060022000a0328120002920006020c050a0002102805000208,.a 0xb2436914268041361574f453070523f5a200123a123a0 0x40810486 1 [0x184040814082810004589,0x80040168a,0x20212081a08142090016001800081040878b,0x6102c1040279a],.s 0xa000900070100005100020240030a0002100004d600460028012a050a002001942007,.a 0xa0729915488051372345f5620b2436f61400123412340 0xa083012b 28 [0x80410811420841810c30830810880821c2040835a,0xa800a70017400020834001090050c11430820c10a9003081108081801047080641000f679,0x811030041001430433800c80421400870411c0040968a,0x14205204274104a0840c11030462811450855c20d8043902080b78b],.s 0x1000a000200120111000200030002010c1000009405060122016a0008006a0086074f,.a 0xb2436a0726914256158480513f5740f72300123412340 0x3c0010126 110768686 [0xacc5cb8c3042993fdb8600f29e32c0811b579ffc100a1637b4810459d355d020379e63be042010b7bce18c1b3aac5c314212edad843125da64708507109b3008c37d3f178116413fc02021a68a0b1f08425431612106c63b3830110ef32a2886234edc42b0c30059294620a0919b4f44104b347868818bed5d8308254d9cc2e184358e80f44084a3f12988089024ca9100599e13780041ed81918004f455fb80018059294508700c4c50008e04e667e001c554ecda0031a83df0a0042fc2b28000a15b294c40002535a,0xd35ebc0801733faf411643190e082181eeff9508459fcaf9e088346c04f420e3cb91c48210b39c19d08286c55c02082319e40f42043708ffc8401d3cbb3300107bbfe5200d6a0a416c0111d0d58c802ebf12035003d821715200400b0985400012679,0xb019a2986085e347570c035797232102281d6730201be85bdd0208598cb44040010b7bce18c1391208431418d2fc78430cdeb0eb0850316f05408c0c29adec1156ad7bf48420c7cfc9e0443a53457c0863c1c952c310ee5b46a861a58cccc50830059294620a06506ad44101e43b62881963f23c40422ff16ca2184a01de9342081efeeba881034c2f4b101039a8512200a913e5e8008016130a0008059294508700c4c50008e0381c2d001c29d827f00305faf21a0055887d3a8008f4ea41b800c2478b,0x9d88fb40800216f79c11443dd946821802c94a3084091f76f6088059e184c20c02976428210260f0b30820da4ec9208205fbb30c2040e6a1448400d7b43b600100b2528a00c18e2c3840101aa650580287c5704e00304fdc43000438f003800001289a],.s 0x60008000402120140000a02a1032c022200120410051000021000051a002801100c62,.s 0x20006000400000201000a008300160120001204200004002011060002016a0110026e]
def set18_20_56 : List Pair := (Classify.Pack.Term.reps18_20.drop 56).zip [.s 0x300001000430300010102010003013000100022001e0912010a01f60802016a000a0d4e,.a 0xb2436a08269142770546f615081345f52300123412340 0x20850128 1 [0x80000159a],.a 0xb2436a08269162581356f674070523f51400123412340 0x121030000 2 [0x370c21b03042b08180c20ccd0824cc30cd108424431045042114104810431041100c35a,0x480209320433681087f081240110040022041044000310001009489,0x16b1019b8308450c1620208630835c84082e0c31fc50490103244310d1084240508050420f4104700811041101078b,0x7e080244204800401041040479a],.s 0x803000003004b0002000301030522010c002201160540110c01d80100056200100518,.s 0x10002200500333040100000c1409100000000204060100006005020062110a054e,.a 0xb2437a07299154672645f613080514f52300123412340 0x81030000 7 [0x608430815020a02022002a0003001641000838a,0x60828040a800180040456a,0x4840d01040268b,0x40849041a0009c00804789],.s 0xc00030208010800100312021000020800016c01400004080400080548009a0267,.s 0x900110088000a09610a020001000200040112084000020180006e000205020194006d]
def set18_20_64 : List Pair := (Classify.Pack.Term.reps18_20.drop 64).zip [.s 0x1020a01000141010a0202040104000000083a0002040a0012006400b0003a0486000b,.s 0x208000001010209011802030000014200120000012a0542100001720050016001162426,.a 0xb2437a05299164780714f725062345f51300123412340 0x440030126 614619852 [0xe4aef81c0c00e3d3d7fa08020c55c4d820076303c15821102d661ed081270cc68ac082190c5c184514d7cb4a450628a218a5291050ee33484220c114c6be1031864e8efbd06216a4dcf00086610d423e010a76e475110411ceb92842842074647a3114402c697b02308335091bf8115351512988220aa8799340467eeaaabda186398f81e5440c1fd25d638419801a20b014304a7499823069380f345810da2a59049061041888358102167a934cc10453fb13d8450820fb82e00c12a4bf3b050c106a1861582023b9cd62c0504143f25408c0854b7f791100094aabd8228008002db006002738a,0x37368578a0806427ef310000a345bce88008219337e00c5058ad3ed210a01d167700218e5fdcba302204a2c7c4104711fe6eaba08c56c2a198811408ddb12e04208086dd110c402c697b002082c36c20c8014eb2400060020e761ed6300608b59790a00e0c3fb7b6010ccb010a9a04199992dbf10c304a74998020699816748c00cf0b381038211ffee6e990824c47724c0184107dc1704408fbd5a9b200110582c23004128c0604481026059bcdc4304143f25400808c1448181080214b34e8018008002db0440022589,0xafb6376286092a5f4178080271d8e57a082db8b4e07c20471b039ee02030f450c1f043a4c695b90104b2eb0b4d81083218b8300a32778b3a051053aacdf81618c2886294a041839ca24b586287719a42010708a635f0a18e4e36b460421d63b4ef4c84344a8ae9a0085529526164109655e3aa503103a323d180a2847e9acb410402c697b0030a6b20e6ec4511a3ec783202283300fe13046491c6b28e0881f051c37411f0545ebd7841cf155a53b0c34757b6510206094e9330061082bbdaf00a1b54c0f5940c2507d074da204107dc170460c3542a6988a11f19d3b70101050fc950030401a9cd90450424b6e570860094aabd81100040016d8230210005b6005002c67a,0x1699b4db040067df1b9b8600177585ab0800cab2a77e082355c46cc0100028ed780060809886c1008144a5bc66e0862c8e3431010826fe59708c28367d45681450e7b1666620a30ccc413c318882eff82062812e833c11462bcc7f19820c114c6be1431c3b8cd210083a2a406e5908627cf63a6810a46401d61c410fea3427506228f60bc0408411a7bea882880e3d5bfc46100b1a5ec08e20c1c12d6004635b61e0f808a9a4bf80ac11060e096b0843867c97f2010341f5498d21865200ef6cc20cc30d5f928a19635d67b018304a74998238629e4e884c4088da5a6580610e28ea5e20822d1cd16902845a5942a8460820fb82e00e1019bb8e511011d119518a2823dbc3b1c0604143f25408e08559f8b701400d4ac2b0230008002db007003168b],.a 0xb2437a0827914258134570546f5610f62300123412340 0x40830128 1 [0x1840b080608101040435a,0x610301040268b,0x80000169a],.s 0x2000900000203004200000023042802100000000200400a080004002600160030002c,.s 0x40003010a000400030003002001060100080000f000420318158a0024089e11140b0b,.s 0x300090a04011103600003032101020030000a05400626201000fa00080032010a0860,.a 0xb2437a0823918258354770526f6130f51400123412340 0x121810000 82 [0x40400a400c39002154004a400004001006469,0xab04100810085003014010d000229c0045200010420d20082080111010438a0108080053842040e56a,0x81000d0030a400852000040108080040e41040768b,0x410023800040279a]]
def set18_20_72 : List Pair := (Classify.Pack.Term.reps18_20.drop 72).zip [.s 0x2000900030003002100010103042c000a080001280504081400d80122002200900229,.s 0x2000a0000010900220002010205200502080a0020001608040022002000200198066f,.s 0x900090009004500050902000400000a0001200046050400da01020a0002020174,.a 0xb2437a0823914258153470426f4560f61300123512350 0xc0810000 17 [0x3e0050c00450211604108080540000657a,0xb042280022820818208208104080240000768b,0x70002780080269a,0xb041060802800003789],.s 0x2600221041000100000108080808080000080c0004000800061812023a011c0024,.s 0x2000000010002000100000108020a0010000000140004000800060006026a015c0026,.s 0x20106030300100004000302ab0a100028020a003003000002099c090600e8004c0405,.s 0xa0005000600090141000603a803180010000a0810014a1208080405021402000c066a]
def set18_20_80 : List Pair := (Classify.Pack.Term.reps18_20.drop 80).zip [.s 0x101000100010000010000000100000001000006001200740006006600140202,.s 0x1200030303004109000002040000020822010000fe000205980030050000400990003f,.s 0xa00030048001900020403000801220800019a05020002017a0500014009960639,.s 0x200280001004b012a110004000402000409001070050600900036101800580804054e,.s 0x20005010b00090100001002220002002801000864000204980130031805620084013f,.a 0xb2438a08259142681647f645070523f51300123412340 0x21030000 1 [0xc206040c1040336a,0x2041800402589,0x81000167b],.s 0x20005000b010b004303120600002c0428002209060396050201280000057204140524,.s 0x200060000020a00060000023300240026000008180200070003020000062e03500106]
def set18_20_88 : List Pair := (Classify.Pack.Term.reps18_20.drop 88).zip [.s 0x300000063015009330003060105040910000a00180c26040a00ee0c020112091a0c6e,.s 0x220003010202101221000300021000002a000a017205040002009e0012001200101026,.s 0x300000000000103000000030000080036000001080002011a007200020102001a016a,.s 0x2000210009004211010542030204020100010206440082118a1410000a0388216d,.s 0x20018038b0309086b090006020430003009001152000604940030012a0522091a0100,.s 0x10000090003020200050803000800020a000004004400040298000402480004006e,.s 0xa0003004800080002060000020012080a0070054000040100040000020996022b,.a 0xb2438a0826914258154770523f5640f61300123412340 0x80850125 1 [0x1e105108148609c10d208430411840243000835a,0x408230c210410c20c808640421860902040867b,0x1021c010600848081100220009000620011020202000a689,0x408420031001081040479a]]
def set18_20_96 : List Pair := (Classify.Pack.Term.reps18_20.drop 96).zip [.s 0xa0303000800080002000200120002080a003005000006012000000002019e0245,.s 0x42000a211200120101020112000006012a002c03d409101102004e2116014001100768,.s 0x202000601030000000102010012000a009e000600500006002210220044034a0110000b,.s 0x400000210000020005120200000000000a01000024000600000b2a2106007202440111,.s 0x110012010308040101000000040000046602040842000202740016004200160069,.s 0xa00050002000301030042110a0206030001560296001003a409080042110200520420,.s 0x901020000000200010000000400000056000201000908004c0004094001440369,.s 0x43000a211200120101020112000006002a012c02d40916010c0160211611720002046b]
def set18_20_104 : List Pair := (Classify.Pack.Term.reps18_20.drop 104).zip [.s 0x300030000000100020000000200000002003e0004013a010600020002000e016b,.a 0xb2637a08279162481356f6740f7051514230123412340 0x4083057b 1 [0x2040a082c0000336a,0x101040148b],.s 0x101000093081009530202060104100c12000000120012150e01660caa0032058a0140,.s 0x20100060200000008008000240000000c01000000010200440012030a10920102,.s 0x100020204030201000001012300240000000e0448031001040092005a001a01960521,.s 0x200030306021200900400003100240206001c011802020002057406a0001208180023,.s 0x2010401030010001200080181060002120014091000060124086805200038009a014a,.s 0x100201011102500100000402820300100e020e015000c4010801400950002c00d60520]
def set18_20_112 : List Pair := (Classify.Pack.Term.reps18_20.drop 112).zip [.s 0x20002040202010200060006002800060018032a08540304000602080054005001500561,.s 0x140303002200060006002b00060802032c0024030201200b2009000002001a0439,.s 0x6001100220104020203a10810031200060808088402020134000200a002880460,.s 0x130003000909c106120221032205080004000800020498007606100c081004066b,.a 0xb2638a08259162481467f645070523f51300123412340 0x20810000 1 [0x80000136a],.s 0x2000c00020008008b0010000006000020002408040000090201120008016200880148,.s 0x4020f01080002014100020033000601060508082803460808012c00420058009a0723,.s 0x60000000a000800810010003306000516051c10100304040001080300000200980763]
def set18_20_120 : List Pair := (Classify.Pack.Term.reps18_20.drop 120).zip [.s 0x100180085001100410900090005000c00002400000154009600060000083000002200,.s 0x1001800a02000000010800000009060814018200000102058c00180908019a0503,.s 0x18000406020311000808a20614001400300400030609040022000a0b0208880302,.s 0x10010402030300010008100010001400020004000200900036029a090801080069,.a 0xb2638a08299145681546f613070523f52400123412340 0x40870000 1 [0x103010405040a000c1040535a,0xc3040147b,0x82000167a,0x4181020002789],.s 0x10030002120190040008100010001400060004020200020436069809081104006a,.s 0x2000006020000030204010202b100300312001e082802820200010c000603ee02900401,.s 0x2020102090002010400050a0100240016001a01440002080201f800560342009e0026]
def set18_20_128 : List Pair := (Classify.Pack.Term.reps18_20.drop 128).zip [.s 0x3060313002203030805000900240024018400240006000209bc0900030a05080110,.s 0x403030311002000010a2101110230030000081020000000a20196090403e00454045a,.s 0x7000a05000103020301210a0000140024000621240052013002420014087008040100,.s 0x401040005010100030123030a0006000400000900004403a818480056005000400106,.a 0xb2734a0723914258041373645f4620f61500123512350 0x40830354 1 [0xe1028305820a0434106c1080658a,0x2040600280080368b,0x3043c08541040369a,0x3081c083410803789],.s 0x1202050313003200000001010a002200240036003421000282091a0902018a00540249,.s 0x2000201810a01020002010902002200141028000c0000019005180018013a009e0103,.s 0x200100003001000000000060200120910000201140c0000080040000a006005900427]
def set18_20_136 : List Pair := (Classify.Pack.Term.reps18_20.drop 136).zip [.s 0x30011001009800110001006000004042a011006100002016c09020010019e006e,.s 0x110008000808d20511001006000900010400100212000a00200508000a089e034c,.s 0x3000000c30a02034004030a0200360c020010041200101106015608080042099c0165,.s 0x1000201810100030002020a03012208060082043800500008018a0098005a0110202a,.s 0x20111020000020b42060000020006043000280006091405240000003a002809940504,.s 0x11000201010841061203130212021000020074090404ac0180008a05080984026b,.s 0x3000b03000312014106030301002e0192001600580054012e009e05100108050e036f,.a 0xb2736a07239142673546f615080513f52400123412340 0xa0030000 5 [0x6040341040248b,0x10040101040259a,0x1c040302045080141089082701040668a,0x4c10040018400003789]]
def set18_20_144 : List Pair := (Classify.Pack.Term.reps18_20.drop 144).zip [.s 0x20020020000302000000010000002401040128000021040122008e0018087200960621,.s 0x20000322020003000303000000001421000032000c010000a8000a0000096001000601,.s 0x6000301000000000900820200031000040808000401260886008000020012036f,.s 0x20100010000100110060201010012001001000110000e0002007c0432003204920165,.a 0xb2736914257a03468124f4501a2358f51300123812380 0x20830000 1 [0xc00001567,0x800001789],.a 0xb2736914258071373546615a2f5041f42300123a123a0 0x21030456 1 [0x80080179a],.s 0x204030000120092000a008306000020002201940202000209340402000609280025,.s 0x2000101a309500a110122040304040e000c4200d40c120090007c029a01580900004a]
def set18_20_152 : List Pair := (Classify.Pack.Term.reps18_20.drop 152).zip [.s 0x1000602010008008b0010058206000012000609480012001201720048011205840002,.s 0x2060009000b018901020413040600060500082800060490013a029a0022049c0108,.s 0x200100003001000000000060200000910000201140c0000080040000a006005180427,.s 0x2030100130013001200120a8206060030001e01340706001204740902016a0118044a,.s 0x3001201e000130a300c22002306120100002a10680902041a007e0a120100111a1425,.s 0x20000300001001031200090181060c018c000800100002011a00ae1110021a0012036d,.s 0x9000b0003004b01220401020601020900005600060496006e0288051a0912054a,.s 0x1090104031203020001030000140514000805000012081004f40018001000940403]
def set18_20_160 : List Pair := (Classify.Pack.Term.reps18_20.drop 160).zip [.s 0x1100020311031301010b0104140510011c01040016018004e8008a09020096046c,.a 0xb2738a07239142673456f613080415f45200123512350 0x20850000 1 [0x204180040246b,0x820300081000359a,0xc206080800700081000568a,0x810001789],.s 0x2200110012210200060006000300062824003a012401020000025c0000030200540201]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_20_0 : good 18 openCases18_20 set18_20_0 = true := by decide +kernel
  private theorem pass18_20_8 : good 18 openCases18_20 set18_20_8 = true := by decide +kernel
  private theorem pass18_20_16 : good 18 openCases18_20 set18_20_16 = true := by decide +kernel
  private theorem pass18_20_24 : good 18 openCases18_20 set18_20_24 = true := by decide +kernel
  private theorem pass18_20_32 : good 18 openCases18_20 set18_20_32 = true := by decide +kernel
  private theorem pass18_20_40 : good 18 openCases18_20 set18_20_40 = true := by decide +kernel
  private theorem pass18_20_48 : good 18 openCases18_20 set18_20_48 = true := by decide +kernel
  private theorem pass18_20_56 : good 18 openCases18_20 set18_20_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_20_64 : good 18 openCases18_20 set18_20_64 = true := by decide +kernel
  private theorem pass18_20_72 : good 18 openCases18_20 set18_20_72 = true := by decide +kernel
  private theorem pass18_20_80 : good 18 openCases18_20 set18_20_80 = true := by decide +kernel
  private theorem pass18_20_88 : good 18 openCases18_20 set18_20_88 = true := by decide +kernel
  private theorem pass18_20_96 : good 18 openCases18_20 set18_20_96 = true := by decide +kernel
  private theorem pass18_20_104 : good 18 openCases18_20 set18_20_104 = true := by decide +kernel
  private theorem pass18_20_112 : good 18 openCases18_20 set18_20_112 = true := by decide +kernel
  private theorem pass18_20_120 : good 18 openCases18_20 set18_20_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_20_128 : good 18 openCases18_20 set18_20_128 = true := by decide +kernel
  private theorem pass18_20_136 : good 18 openCases18_20 set18_20_136 = true := by decide +kernel
  private theorem pass18_20_144 : good 18 openCases18_20 set18_20_144 = true := by decide +kernel
  private theorem pass18_20_152 : good 18 openCases18_20 set18_20_152 = true := by decide +kernel
  private theorem pass18_20_160 : good 18 openCases18_20 set18_20_160 = true := by decide +kernel
end
def table18_20 := set18_20_0 ++ set18_20_8 ++ set18_20_16 ++ set18_20_24 ++ set18_20_32 ++ set18_20_40 ++ set18_20_48 ++ set18_20_56 ++ set18_20_64 ++ set18_20_72 ++ set18_20_80 ++ set18_20_88 ++ set18_20_96 ++ set18_20_104 ++ set18_20_112 ++ set18_20_120 ++ set18_20_128 ++ set18_20_136 ++ set18_20_144 ++ set18_20_152 ++ set18_20_160
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_20 : Eliminate 18 Classify.Pack.Term.reps18_20 openCases18_20 := by
  exact Audit.Short.finish table18_20 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_20_0 pass18_20_8) pass18_20_16) pass18_20_24) pass18_20_32) pass18_20_40) pass18_20_48) pass18_20_56) pass18_20_64) pass18_20_72) pass18_20_80) pass18_20_88) pass18_20_96) pass18_20_104) pass18_20_112) pass18_20_120) pass18_20_128) pass18_20_136) pass18_20_144) pass18_20_152) pass18_20_160) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_20 : List Nat := []
theorem final18_20 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_20 retained18_20 :=
  finish18 _ _ _ screened18_20 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_21 : Certificate := ([(0,6),(0,9),(0,11),(1,7),(2,8),(3,9),(3,10),(3,11),(4,10),(5,11),(9,11),(10,11)],[5,11,0,3,4,6,9,10,1,7,2,8],3629220,16)
end Orchard.Orbit
namespace Orchard.Stage
def s18_21_0 : List Triple := Classify.Keys.row 8 0x18b27b46b05a159256358457
def s18_21_1 : List Triple := Classify.Keys.row 8 0x18b27b46b05a159256357458
def s18_21_2 : List Triple := Classify.Keys.row 8 0x18b27b46b05a159256345578
def s18_21_3 : List Triple := Classify.Keys.row 8 0x18b27b46b05a159245358567
def s18_21_4 : List Triple := Classify.Keys.row 8 0x18b27b46b05a159245357568
def s18_21_5 : List Triple := Classify.Keys.row 8 0x18b27b46b05a159245356578
def s18_21_6 : List Triple := Classify.Keys.row 8 0x18b27b46b05a159235458567
def s18_21_7 : List Triple := Classify.Keys.row 8 0x18b27b46b05a159235457568
def s18_21_8 : List Triple := Classify.Keys.row 8 0x18b27b46b05a125356459578
def s18_21_9 : List Triple := Classify.Keys.row 8 0x18b27b46b05a125345569578
def s18_21_10 : List Triple := Classify.Keys.row 8 0x18b27b46b05815a259356457
def s18_21_11 : List Triple := Classify.Keys.row 8 0x18b27b46b05815a259345567
def s18_21_12 : List Triple := Classify.Keys.row 8 0x18b27b46b05815a256345579
def s18_21_13 : List Triple := Classify.Keys.row 8 0x18b27b46b05815a245356579
def s18_21_14 : List Triple := Classify.Keys.row 8 0x18b27b46b05815925a356457
def s18_21_15 : List Triple := Classify.Keys.row 8 0x18b27b46b05815925a345567
def s18_21_16 : List Triple := Classify.Keys.row 8 0x18b27b46b05815925634557a
def s18_21_17 : List Triple := Classify.Keys.row 8 0x18b27b46b05815924535756a
def s18_21_18 : List Triple := Classify.Keys.row 8 0x18b27b46b05815924535657a
def s18_21_19 : List Triple := Classify.Keys.row 8 0x18b27b46b05815923545756a
def s18_21_20 : List Triple := Classify.Keys.row 8 0x18b27b46b05815625a345579
def s18_21_21 : List Triple := Classify.Keys.row 8 0x18b27b46b05815625934557a
def s18_21_22 : List Triple := Classify.Keys.row 8 0x18b27b46b05815624535759a
def s18_21_23 : List Triple := Classify.Keys.row 8 0x18b27b46b05815623545759a
def s18_21_24 : List Triple := Classify.Keys.row 8 0x18b27b46b05814525a356579
def s18_21_25 : List Triple := Classify.Keys.row 8 0x18b27b46b05814525935756a
def s18_21_26 : List Triple := Classify.Keys.row 8 0x18b27b46b05814525935657a
def s18_21_27 : List Triple := Classify.Keys.row 8 0x18b27b46b05814525635759a
def s18_21_28 : List Triple := Classify.Keys.row 8 0x18b27b46b05814523556a579
def s18_21_29 : List Triple := Classify.Keys.row 8 0x18b27b46b05814523556759a
def s18_21_30 : List Triple := Classify.Keys.row 8 0x18b27b46b05813525945756a
def s18_21_31 : List Triple := Classify.Keys.row 8 0x18b27b46b05813525645759a
def s18_21_32 : List Triple := Classify.Keys.row 8 0x18b27b46b05813524556a579
def s18_21_33 : List Triple := Classify.Keys.row 8 0x18b27b46b05813524556759a
def s18_21_34 : List Triple := Classify.Keys.row 8 0x18b27b46b05812535745956a
def s18_21_35 : List Triple := Classify.Keys.row 8 0x18b27b46b05812535645957a
def s18_21_36 : List Triple := Classify.Keys.row 8 0x18b27b46b05812535645759a
def s18_21_37 : List Triple := Classify.Keys.row 8 0x18b27b46b05812534556a579
def s18_21_38 : List Triple := Classify.Keys.row 8 0x18b27b46b05812534556957a
def s18_21_39 : List Triple := Classify.Keys.row 8 0x18b27b46b05812534556759a
def s18_21_40 : List Triple := Classify.Keys.row 8 0x18b27b46b04515923556a578
def s18_21_41 : List Triple := Classify.Keys.row 8 0x18b27b46b04515623557859a
def s18_21_42 : List Triple := Classify.Keys.row 8 0x18b27b46b04512535657859a
def s18_21_43 : List Triple := Classify.Keys.row 8 0x18b27b46b03515624557859a
def s18_21_44 : List Triple := Classify.Keys.row 8 0x18b26b47b05a159257358456
def s18_21_45 : List Triple := Classify.Keys.row 8 0x18b26b47b05a159257356458
def s18_21_46 : List Triple := Classify.Keys.row 8 0x18b26b47b05a159257345568
def s18_21_47 : List Triple := Classify.Keys.row 8 0x18b26b47b05a159245358567
def s18_21_48 : List Triple := Classify.Keys.row 8 0x18b26b47b05a159245357568
def s18_21_49 : List Triple := Classify.Keys.row 8 0x18b26b47b05a159245356578
def s18_21_50 : List Triple := Classify.Keys.row 8 0x18b26b47b05a159235458567
def s18_21_51 : List Triple := Classify.Keys.row 8 0x18b26b47b05a159235456578
def s18_21_52 : List Triple := Classify.Keys.row 8 0x18b26b47b05a156259357458
def s18_21_53 : List Triple := Classify.Keys.row 8 0x18b26b47b05a156259345578
def s18_21_54 : List Triple := Classify.Keys.row 8 0x18b26b47b05a156257345589
def s18_21_55 : List Triple := Classify.Keys.row 8 0x18b26b47b05a156245357589
def s18_21_56 : List Triple := Classify.Keys.row 8 0x18b26b47b05a156235459578
def s18_21_57 : List Triple := Classify.Keys.row 8 0x18b26b47b05a156235458579
def s18_21_58 : List Triple := Classify.Keys.row 8 0x18b26b47b05a145259357568
def s18_21_59 : List Triple := Classify.Keys.row 8 0x18b26b47b05a145259356578
def s18_21_60 : List Triple := Classify.Keys.row 8 0x18b26b47b05a145257356589
def s18_21_61 : List Triple := Classify.Keys.row 8 0x18b26b47b05a145235569578
def s18_21_62 : List Triple := Classify.Keys.row 8 0x18b26b47b05a145235568579
def s18_21_63 : List Triple := Classify.Keys.row 8 0x18b26b47b05a145235567589
def s18_21_64 : List Triple := Classify.Keys.row 8 0x18b26b47b05a135259456578
def s18_21_65 : List Triple := Classify.Keys.row 8 0x18b26b47b05a135257456589
def s18_21_66 : List Triple := Classify.Keys.row 8 0x18b26b47b05a135245569578
def s18_21_67 : List Triple := Classify.Keys.row 8 0x18b26b47b05a135245567589
def s18_21_68 : List Triple := Classify.Keys.row 8 0x18b26b47b05a125356459578
def s18_21_69 : List Triple := Classify.Keys.row 8 0x18b26b47b05a125345569578
def s18_21_70 : List Triple := Classify.Keys.row 8 0x18b26b47b05815a259357456
def s18_21_71 : List Triple := Classify.Keys.row 8 0x18b26b47b05815a259345567
def s18_21_72 : List Triple := Classify.Keys.row 8 0x18b26b47b05815a257356459
def s18_21_73 : List Triple := Classify.Keys.row 8 0x18b26b47b05815a257345569
def s18_21_74 : List Triple := Classify.Keys.row 8 0x18b26b47b05815a245356579
def s18_21_75 : List Triple := Classify.Keys.row 8 0x18b26b47b05815a235456579
def s18_21_76 : List Triple := Classify.Keys.row 8 0x18b26b47b05815925a357456
def s18_21_77 : List Triple := Classify.Keys.row 8 0x18b26b47b05815925a345567
def s18_21_78 : List Triple := Classify.Keys.row 8 0x18b26b47b05815925734556a
def s18_21_79 : List Triple := Classify.Keys.row 8 0x18b26b47b05815924535756a
def s18_21_80 : List Triple := Classify.Keys.row 8 0x18b26b47b05815924535657a
def s18_21_81 : List Triple := Classify.Keys.row 8 0x18b26b47b05815923545657a
def s18_21_82 : List Triple := Classify.Keys.row 8 0x18b26b47b05815625a357459
def s18_21_83 : List Triple := Classify.Keys.row 8 0x18b26b47b05815625a345579
def s18_21_84 : List Triple := Classify.Keys.row 8 0x18b26b47b05815625934557a
def s18_21_85 : List Triple := Classify.Keys.row 8 0x18b26b47b05815625734559a
def s18_21_86 : List Triple := Classify.Keys.row 8 0x18b26b47b05815624535759a
def s18_21_87 : List Triple := Classify.Keys.row 8 0x18b26b47b05815623545957a
def s18_21_88 : List Triple := Classify.Keys.row 8 0x18b26b47b05814525a357569
def s18_21_89 : List Triple := Classify.Keys.row 8 0x18b26b47b05814525a356579
def s18_21_90 : List Triple := Classify.Keys.row 8 0x18b26b47b05814525935756a
def s18_21_91 : List Triple := Classify.Keys.row 8 0x18b26b47b05814525935657a
def s18_21_92 : List Triple := Classify.Keys.row 8 0x18b26b47b05814525735659a
def s18_21_93 : List Triple := Classify.Keys.row 8 0x18b26b47b05814523556a579
def s18_21_94 : List Triple := Classify.Keys.row 8 0x18b26b47b05814523556957a
def s18_21_95 : List Triple := Classify.Keys.row 8 0x18b26b47b05814523556759a
def s18_21_96 : List Triple := Classify.Keys.row 8 0x18b26b47b05813525a459567
def s18_21_97 : List Triple := Classify.Keys.row 8 0x18b26b47b05813525a456579
def s18_21_98 : List Triple := Classify.Keys.row 8 0x18b26b47b05813525945657a
def s18_21_99 : List Triple := Classify.Keys.row 8 0x18b26b47b05813525745956a
def s18_21_100 : List Triple := Classify.Keys.row 8 0x18b26b47b05813525745659a
def s18_21_101 : List Triple := Classify.Keys.row 8 0x18b26b47b05813524556a579
def s18_21_102 : List Triple := Classify.Keys.row 8 0x18b26b47b05813524556957a
def s18_21_103 : List Triple := Classify.Keys.row 8 0x18b26b47b05813524556759a
def s18_21_104 : List Triple := Classify.Keys.row 8 0x18b26b47b05812535745956a
def s18_21_105 : List Triple := Classify.Keys.row 8 0x18b26b47b05812535745659a
def s18_21_106 : List Triple := Classify.Keys.row 8 0x18b26b47b05812535645957a
def s18_21_107 : List Triple := Classify.Keys.row 8 0x18b26b47b05812534556a579
def s18_21_108 : List Triple := Classify.Keys.row 8 0x18b26b47b05812534556957a
def s18_21_109 : List Triple := Classify.Keys.row 8 0x18b26b47b05812534556759a
def s18_21_110 : List Triple := Classify.Keys.row 8 0x18b26b47b05715925a358456
def s18_21_111 : List Triple := Classify.Keys.row 8 0x18b26b47b05715925a356458
def s18_21_112 : List Triple := Classify.Keys.row 8 0x18b26b47b05715925a345568
def s18_21_113 : List Triple := Classify.Keys.row 8 0x18b26b47b05715924535856a
def s18_21_114 : List Triple := Classify.Keys.row 8 0x18b26b47b05715924535658a
def s18_21_115 : List Triple := Classify.Keys.row 8 0x18b26b47b05715923545856a
def s18_21_116 : List Triple := Classify.Keys.row 8 0x18b26b47b05715923545658a
def s18_21_117 : List Triple := Classify.Keys.row 8 0x18b26b47b05715625a345589
def s18_21_118 : List Triple := Classify.Keys.row 8 0x18b26b47b05715625934558a
def s18_21_119 : List Triple := Classify.Keys.row 8 0x18b26b47b05715624535859a
def s18_21_120 : List Triple := Classify.Keys.row 8 0x18b26b47b05715623545958a
def s18_21_121 : List Triple := Classify.Keys.row 8 0x18b26b47b05715623545859a
def s18_21_122 : List Triple := Classify.Keys.row 8 0x18b26b47b05714525a356589
def s18_21_123 : List Triple := Classify.Keys.row 8 0x18b26b47b05714525935856a
def s18_21_124 : List Triple := Classify.Keys.row 8 0x18b26b47b05714525935658a
def s18_21_125 : List Triple := Classify.Keys.row 8 0x18b26b47b05714523556a589
def s18_21_126 : List Triple := Classify.Keys.row 8 0x18b26b47b05714523556958a
def s18_21_127 : List Triple := Classify.Keys.row 8 0x18b26b47b05714523556859a
def s18_21_128 : List Triple := Classify.Keys.row 8 0x18b26b47b05713525a456589
def s18_21_129 : List Triple := Classify.Keys.row 8 0x18b26b47b05713525945856a
def s18_21_130 : List Triple := Classify.Keys.row 8 0x18b26b47b05713525945658a
def s18_21_131 : List Triple := Classify.Keys.row 8 0x18b26b47b05713524556a589
def s18_21_132 : List Triple := Classify.Keys.row 8 0x18b26b47b05713524556958a
def s18_21_133 : List Triple := Classify.Keys.row 8 0x18b26b47b05713524556859a
def s18_21_134 : List Triple := Classify.Keys.row 8 0x18b26b47b05712535845956a
def s18_21_135 : List Triple := Classify.Keys.row 8 0x18b26b47b05712535845659a
def s18_21_136 : List Triple := Classify.Keys.row 8 0x18b26b47b05712535645958a
def s18_21_137 : List Triple := Classify.Keys.row 8 0x18b26b47b05712535645859a
def s18_21_138 : List Triple := Classify.Keys.row 8 0x18b26b47b05712534556a589
def s18_21_139 : List Triple := Classify.Keys.row 8 0x18b26b47b05712534556958a
def s18_21_140 : List Triple := Classify.Keys.row 8 0x18b26b47b05712534556859a
def s18_21_141 : List Triple := Classify.Keys.row 8 0x18b26b47b04515925735856a
def s18_21_142 : List Triple := Classify.Keys.row 8 0x18b26b47b04515925735658a
def s18_21_143 : List Triple := Classify.Keys.row 8 0x18b26b47b04515923556a578
def s18_21_144 : List Triple := Classify.Keys.row 8 0x18b26b47b04515923556857a
def s18_21_145 : List Triple := Classify.Keys.row 8 0x18b26b47b04515923556758a
def s18_21_146 : List Triple := Classify.Keys.row 8 0x18b26b47b04515625935857a
def s18_21_147 : List Triple := Classify.Keys.row 8 0x18b26b47b04515625935758a
def s18_21_148 : List Triple := Classify.Keys.row 8 0x18b26b47b04515625735859a
def s18_21_149 : List Triple := Classify.Keys.row 8 0x18b26b47b04515623557a589
def s18_21_150 : List Triple := Classify.Keys.row 8 0x18b26b47b04515623557958a
def s18_21_151 : List Triple := Classify.Keys.row 8 0x18b26b47b04515623557859a
def s18_21_152 : List Triple := Classify.Keys.row 8 0x18b26b47b04513525956a578
def s18_21_153 : List Triple := Classify.Keys.row 8 0x18b26b47b04513525956857a
def s18_21_154 : List Triple := Classify.Keys.row 8 0x18b26b47b04513525956758a
def s18_21_155 : List Triple := Classify.Keys.row 8 0x18b26b47b04513525756a589
def s18_21_156 : List Triple := Classify.Keys.row 8 0x18b26b47b04513525756958a
def s18_21_157 : List Triple := Classify.Keys.row 8 0x18b26b47b04513525756859a
def s18_21_158 : List Triple := Classify.Keys.row 8 0x18b26b47b04512535856957a
def s18_21_159 : List Triple := Classify.Keys.row 8 0x18b26b47b04512535856759a
def s18_21_160 : List Triple := Classify.Keys.row 8 0x18b26b47b04512535756958a
def s18_21_161 : List Triple := Classify.Keys.row 8 0x18b26b47b04512535756859a
def s18_21_162 : List Triple := Classify.Keys.row 8 0x18b26b47b04512535657a589
def s18_21_163 : List Triple := Classify.Keys.row 8 0x18b26b47b04512535657958a
def s18_21_164 : List Triple := Classify.Keys.row 8 0x18b26b47b04512535657859a
def s18_21_165 : List Triple := Classify.Keys.row 8 0x18b26b47b03515925745658a
def s18_21_166 : List Triple := Classify.Keys.row 8 0x18b26b47b03515924556857a
def s18_21_167 : List Triple := Classify.Keys.row 8 0x18b26b47b03515924556758a
def s18_21_168 : List Triple := Classify.Keys.row 8 0x18b26b47b03515625945857a
def s18_21_169 : List Triple := Classify.Keys.row 8 0x18b26b47b03515625745958a
def s18_21_170 : List Triple := Classify.Keys.row 8 0x18b26b47b03515625745859a
def s18_21_171 : List Triple := Classify.Keys.row 8 0x18b26b47b03515624557a589
def s18_21_172 : List Triple := Classify.Keys.row 8 0x18b26b47b03515624557958a
def s18_21_173 : List Triple := Classify.Keys.row 8 0x18b26b47b03515624557859a
def s18_21_174 : List Triple := Classify.Keys.row 8 0x18b26b47b03514525956857a
def s18_21_175 : List Triple := Classify.Keys.row 8 0x18b26b47b03514525956758a
def s18_21_176 : List Triple := Classify.Keys.row 8 0x18b26b47b03514525756958a
def s18_21_177 : List Triple := Classify.Keys.row 8 0x18b26b47b03514525756859a
def s18_21_178 : List Triple := Classify.Keys.row 8 0x18b26b47b03512545956857a
def s18_21_179 : List Triple := Classify.Keys.row 8 0x18b26b47b03512545956758a
def s18_21_180 : List Triple := Classify.Keys.row 8 0x18b26b47b03512545856957a
def s18_21_181 : List Triple := Classify.Keys.row 8 0x18b26b47b03512545657a589
def s18_21_182 : List Triple := Classify.Keys.row 8 0x18b26b47b03512545657958a
def s18_21_183 : List Triple := Classify.Keys.row 8 0x18b26b47b03512545657859a
def s18_21_184 : List Triple := Classify.Keys.row 8 0x18b26b47b02515935845657a
def s18_21_185 : List Triple := Classify.Keys.row 8 0x18b26b47b02515935745658a
def s18_21_186 : List Triple := Classify.Keys.row 8 0x18b26b47b02515935645857a
def s18_21_187 : List Triple := Classify.Keys.row 8 0x18b26b47b02515934556857a
def s18_21_188 : List Triple := Classify.Keys.row 8 0x18b26b47b02515934556758a
def s18_21_189 : List Triple := Classify.Keys.row 8 0x18b26b47b02515635745958a
def s18_21_190 : List Triple := Classify.Keys.row 8 0x18b26b47b02515634557a589
def s18_21_191 : List Triple := Classify.Keys.row 8 0x18b26b47b02515634557958a
def s18_21_192 : List Triple := Classify.Keys.row 8 0x18b26b47b02514535756958a
def s18_21_193 : List Triple := Classify.Keys.row 8 0x18b26b47b02514535657a589
def s18_21_194 : List Triple := Classify.Keys.row 8 0x18b26b47b02514535657958a
def s18_21_195 : List Triple := Classify.Keys.row 8 0x18b26b47b02513545956758a
def s18_21_196 : List Triple := Classify.Keys.row 8 0x18b26b47b02513545657a589
def s18_21_197 : List Triple := Classify.Keys.row 8 0x18b26b47b02513545657958a
def s18_21_198 : List Triple := Classify.Keys.row 8 0x18b26b47b01525935745658a
def s18_21_199 : List Triple := Classify.Keys.row 8 0x18b26b47b01525934556758a
def s18_21_200 : List Triple := Classify.Keys.row 8 0x18b26b47b01525735645958a
def s18_21_201 : List Triple := Classify.Keys.row 8 0x18b26b47b01525734556958a
def s18_21_202 : List Triple := Classify.Keys.row 8 0x18b26b47b01524535657958a
def s18_21_203 : List Triple := Classify.Keys.row 8 0x18b26b47b01523545657958a
def s18_21_204 : List Triple := Classify.Keys.row 3 0x18b27b46b
def s18_21_205 : List Triple := Classify.Keys.row 3 0x18b26b47b
def s18_21_206 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_21_0 : List (List Triple) := [s18_21_0,s18_21_1,s18_21_2,s18_21_3,s18_21_4,s18_21_5,s18_21_6,s18_21_7,s18_21_8,s18_21_9,s18_21_10,s18_21_11,s18_21_12,s18_21_13,s18_21_14,s18_21_15,s18_21_16,s18_21_17,s18_21_18,s18_21_19,s18_21_20,s18_21_21,s18_21_22,s18_21_23,s18_21_24,s18_21_25,s18_21_26,s18_21_27,s18_21_28,s18_21_29,s18_21_30,s18_21_31,s18_21_32,s18_21_33,s18_21_34,s18_21_35,s18_21_36,s18_21_37,s18_21_38,s18_21_39,s18_21_40,s18_21_41,s18_21_42,s18_21_43]
private def sub18_21_0b1 : List Triple := Classify.Keys.row 4 0x18b27b46b015
private def maps18_21_0b1 : List Nat := [946007033021506467478621491560470,893544218065552595069496243683339,946007033021506467478621491560465,946007033021506467478621491560475,893525648963856509654979482124303,946007033021506467478621491560473,893544218065552595069496243683338,893525648963856509654979482124302,946007033021506467478621491560482,946007033021506467478621491560484,946007033021506467478621491560458,946007033021506467478621491560462,946007033021506467478621491560471,893544218065552595069496243683340,946007033021506467478621491560467,946007033021506467478621491560479,893525648963856509654979482124308,946007033021506467478621491560478,946007033021506467478621491560487,946007033021506467478621491560459,946007033021506467478621491560463,946007033021506467478621491560477,893544218065552595069496243683341,946007033021506467478621491560481,893525648963856509654979482124312,946007033021506467478621491560460,946007033021506467478621491560468,946007033021506467478621491560485,946007033021506467478621491560461,946007033021506467478621491560472,946007033021506467478621491560476,946007033021506467478621491560480,946007033021506467478621491560464,946007033021506467478621491560469,946007033021506467478621491560486,946007033021506467478621491560466,946007033021506467478621491560474,946007033021506467478621491560483,893417948189071757414929312677904,893417948189071757414929312677906,893417948189071757414929312677909,893417948189071757414929312677914]
private def sub18_21_0b2 : List Triple := Classify.Keys.row 4 0x18b27b46b025
private def maps18_21_0b2 : List Nat := [946025602123202552893138253119515,893544218065552595069496243683343,946025602123202552893138253119513,946025602123202552893138253119510,893525648963856509654979482124299,946025602123202552893138253119505,893544218065552595069496243683342,893525648963856509654979482124298,946025602123202552893138253119522,946025602123202552893138253119524,946025602123202552893138253119502,946025602123202552893138253119498,946025602123202552893138253119519,893544218065552595069496243683348,946025602123202552893138253119518,946025602123202552893138253119511,893525648963856509654979482124300,946025602123202552893138253119507,946025602123202552893138253119527,946025602123202552893138253119503,946025602123202552893138253119499,946025602123202552893138253119521,893544218065552595069496243683352,946025602123202552893138253119517,893525648963856509654979482124301,946025602123202552893138253119508,946025602123202552893138253119500,946025602123202552893138253119525,946025602123202552893138253119512,946025602123202552893138253119501,946025602123202552893138253119520,946025602123202552893138253119516,946025602123202552893138253119509,946025602123202552893138253119504,946025602123202552893138253119526,946025602123202552893138253119514,946025602123202552893138253119506,946025602123202552893138253119523,893399379087375672000412551118869,893399379087375672000412551118874,893399379087375672000412551118864,893399379087375672000412551118866]
private def sub18_21_0b3 : List Triple := Classify.Keys.row 4 0x18b27b46b035
private def maps18_21_0b3 : List Nat := [946007033021506467478621491560491,893544218065552595069496243683367,893417948189071757414929312677929,946025602123202552893138253119531,893525648963856509654979482124327,893399379087375672000412551118889,893544218065552595069496243683364,893525648963856509654979482124324,893544218065552595069496243683370,946133302897987305133188422565931,893544218065552595069496243683350,893525648963856509654979482124315,893544218065552595069496243683351,893525648963856509654979482124319,893544218065552595069496243683369,893417948189071757414929312677917,893417948189071757414929312677921,893417948189071757414929312677927,893525648963856509654979482124331,893544218065552595069496243683355,893525648963856509654979482124310,893544218065552595069496243683357,893525648963856509654979482124321,893417948189071757414929312677911,893417948189071757414929312677919,893417948189071757414929312677924,893544218065552595069496243683359,893525648963856509654979482124311,893525648963856509654979482124329,893544218065552595069496243683361,893525648963856509654979482124317,893417948189071757414929312677910,893417948189071757414929312677915,893399379087375672000412551118881,893399379087375672000412551118877,893399379087375672000412551118887,893399379087375672000412551118879,893399379087375672000412551118871,893399379087375672000412551118884,893399379087375672000412551118875,893399379087375672000412551118870]
private def sub18_21_0b4 : List Triple := Classify.Keys.row 4 0x18b27b46b045
private def maps18_21_0b4 : List Nat := [946007033021506467478621491560490,893544218065552595069496243683362,893525648963856509654979482124322,946007033021506467478621491560489,893544218065552595069496243683365,946007033021506467478621491560488,946025602123202552893138253119529,893525648963856509654979482124325,946025602123202552893138253119528,946133302897987305133188422565929,893544218065552595069496243683345,893525648963856509654979482124313,893544218065552595069496243683347,893525648963856509654979482124318,946133302897987305133188422565928,893417948189071757414929312677916,893417948189071757414929312677920,893417948189071757414929312677925,946151871999683390547705184124969,893544218065552595069496243683353,893525648963856509654979482124305,893544218065552595069496243683356,893525648963856509654979482124320,893417948189071757414929312677907,893417948189071757414929312677918,893544218065552595069496243683358,893525648963856509654979482124307,893525648963856509654979482124328,893544218065552595069496243683360,893525648963856509654979482124316,893417948189071757414929312677922,893417948189071757414929312677905,893417948189071757414929312677913,893399379087375672000412551118880,893399379087375672000412551118876,893399379087375672000412551118885,893399379087375672000412551118878,893399379087375672000412551118867,893399379087375672000412551118882,893399379087375672000412551118873,893399379087375672000412551118865]
private def sub18_21_0b7 : List Triple := Classify.Keys.row 4 0x18b27b46b057
private def maps18_21_0b7 : List Nat := [946133302897987305133188422565927,946133302897987305133188422565926,946133302897987305133188422565925,946133302897987305133188422565924,946133302897987305133188422565923,946133302897987305133188422565922,946133302897987305133188422565917,893544218065552595069496243683344,946133302897987305133188422565916,946133302897987305133188422565911,893544218065552595069496243683346,946133302897987305133188422565907,893417948189071757414929312677900,893417948189071757414929312677901,946133302897987305133188422565921,893544218065552595069496243683349,946133302897987305133188422565920,946133302897987305133188422565910,946133302897987305133188422565906,946133302897987305133188422565905,946133302897987305133188422565901,893417948189071757414929312677899,946133302897987305133188422565919,893544218065552595069496243683354,946133302897987305133188422565915,946133302897987305133188422565904,946133302897987305133188422565900,893417948189071757414929312677898,946133302897987305133188422565918,946133302897987305133188422565914,946133302897987305133188422565913,946133302897987305133188422565909,946133302897987305133188422565899,946133302897987305133188422565898,893399379087375672000412551118868,893399379087375672000412551118872,946133302897987305133188422565912,893399379087375672000412551118863,946133302897987305133188422565908,893399379087375672000412551118862,946133302897987305133188422565903,946133302897987305133188422565902]
private def sub18_21_0b8 : List Triple := Classify.Keys.row 4 0x18b27b46b058
private def maps18_21_0b8 : List Nat := [946151871999683390547705184124967,893525648963856509654979482124326,946151871999683390547705184124965,946151871999683390547705184124964,893525648963856509654979482124323,946151871999683390547705184124962,946151871999683390547705184124961,893525648963856509654979482124309,946151871999683390547705184124960,946151871999683390547705184124959,893525648963856509654979482124314,946151871999683390547705184124958,893417948189071757414929312677908,893417948189071757414929312677912,946151871999683390547705184124957,893525648963856509654979482124304,946151871999683390547705184124956,946151871999683390547705184124955,946151871999683390547705184124954,946151871999683390547705184124953,946151871999683390547705184124952,893417948189071757414929312677903,946151871999683390547705184124951,893525648963856509654979482124306,946151871999683390547705184124950,946151871999683390547705184124949,946151871999683390547705184124948,893417948189071757414929312677902,946151871999683390547705184124947,946151871999683390547705184124946,946151871999683390547705184124945,946151871999683390547705184124944,946151871999683390547705184124943,946151871999683390547705184124942,893399379087375672000412551118860,893399379087375672000412551118861,946151871999683390547705184124941,893399379087375672000412551118859,946151871999683390547705184124940,893399379087375672000412551118858,946151871999683390547705184124939,946151871999683390547705184124938]
private def sub18_21_0b10 : List Triple := Classify.Keys.row 4 0x18b27b46b05a
private def maps18_21_0b10 : List Nat := [946007033021506467478621491560450,946025602123202552893138253119490,893399379087375672000412551118857,946007033021506467478621491560453,946025602123202552893138253119493,893399379087375672000412551118856,893417948189071757414929312677890,893417948189071757414929312677893,893399379087375672000412551118850,893399379087375672000412551118853,946007033021506467478621491560448,946025602123202552893138253119489,893544218065552595069496243683330,946007033021506467478621491560451,946025602123202552893138253119492,893544218065552595069496243683333,946133302897987305133188422565894,946133302897987305133188422565895,946007033021506467478621491560449,946025602123202552893138253119488,893525648963856509654979482124290,946007033021506467478621491560454,946025602123202552893138253119495,946133302897987305133188422565893,946133302897987305133188422565891,946133302897987305133188422565892,946007033021506467478621491560452,946025602123202552893138253119491,893525648963856509654979482124293,946007033021506467478621491560455,946025602123202552893138253119494,946133302897987305133188422565890,946133302897987305133188422565888,946133302897987305133188422565889,893525648963856509654979482124295,893525648963856509654979482124294,946151871999683390547705184124933,893417948189071757414929312677892,893399379087375672000412551118851,946151871999683390547705184124930,893417948189071757414929312677889,893399379087375672000412551118848]
private def first18_21_0 : List (List Triple) := [sub18_21_0b1,sub18_21_0b2,sub18_21_0b3,sub18_21_0b4,sub18_21_0b7,sub18_21_0b8,sub18_21_0b10]
private def id18_21_0 : List Nat := [946151871999683390547705184124928,946151871999683390547705184124929,946151871999683390547705184124930,946151871999683390547705184124931,946151871999683390547705184124932,946151871999683390547705184124933,946151871999683390547705184124934]
def kids18_21_1 : List (List Triple) := [s18_21_44,s18_21_45,s18_21_46,s18_21_47,s18_21_48,s18_21_49,s18_21_50,s18_21_51,s18_21_52,s18_21_53,s18_21_54,s18_21_55,s18_21_56,s18_21_57,s18_21_58,s18_21_59,s18_21_60,s18_21_61,s18_21_62,s18_21_63,s18_21_64,s18_21_65,s18_21_66,s18_21_67,s18_21_68,s18_21_69,s18_21_70,s18_21_71,s18_21_72,s18_21_73,s18_21_74,s18_21_75,s18_21_76,s18_21_77,s18_21_78,s18_21_79,s18_21_80,s18_21_81,s18_21_82,s18_21_83,s18_21_84,s18_21_85,s18_21_86,s18_21_87,s18_21_88,s18_21_89,s18_21_90,s18_21_91,s18_21_92,s18_21_93,s18_21_94,s18_21_95,s18_21_96,s18_21_97,s18_21_98,s18_21_99,s18_21_100,s18_21_101,s18_21_102,s18_21_103,s18_21_104,s18_21_105,s18_21_106,s18_21_107,s18_21_108,s18_21_109,s18_21_110,s18_21_111,s18_21_112,s18_21_113,s18_21_114,s18_21_115,s18_21_116,s18_21_117,s18_21_118,s18_21_119,s18_21_120,s18_21_121,s18_21_122,s18_21_123,s18_21_124,s18_21_125,s18_21_126,s18_21_127,s18_21_128,s18_21_129,s18_21_130,s18_21_131,s18_21_132,s18_21_133,s18_21_134,s18_21_135,s18_21_136,s18_21_137,s18_21_138,s18_21_139,s18_21_140,s18_21_141,s18_21_142,s18_21_143,s18_21_144,s18_21_145,s18_21_146,s18_21_147,s18_21_148,s18_21_149,s18_21_150,s18_21_151,s18_21_152,s18_21_153,s18_21_154,s18_21_155,s18_21_156,s18_21_157,s18_21_158,s18_21_159,s18_21_160,s18_21_161,s18_21_162,s18_21_163,s18_21_164,s18_21_165,s18_21_166,s18_21_167,s18_21_168,s18_21_169,s18_21_170,s18_21_171,s18_21_172,s18_21_173,s18_21_174,s18_21_175,s18_21_176,s18_21_177,s18_21_178,s18_21_179,s18_21_180,s18_21_181,s18_21_182,s18_21_183,s18_21_184,s18_21_185,s18_21_186,s18_21_187,s18_21_188,s18_21_189,s18_21_190,s18_21_191,s18_21_192,s18_21_193,s18_21_194,s18_21_195,s18_21_196,s18_21_197,s18_21_198,s18_21_199,s18_21_200,s18_21_201,s18_21_202,s18_21_203]
private def sub18_21_1b1 : List Triple := Classify.Keys.row 4 0x18b26b47b015
private def maps18_21_1b1 : List Nat := [893399379087375672000412551118986,893399379087375672000412551119007,893399379087375672000412551119001,893399379087375672000412551118976,893399379087375672000412551118995,893399379087375672000412551118954,893399379087375672000412551119006,893399379087375672000412551118998,893399379087375672000412551118967,893399379087375672000412551118983,946151871999683390547705184125086,893399379087375672000412551118999,893399379087375672000412551118979,893399379087375672000412551119003,893399379087375672000412551118958,893399379087375672000412551118971,893399379087375672000412551118992,893399379087375672000412551118949,893399379087375672000412551118980,893399379087375672000412551119005,893399379087375672000412551118960,893399379087375672000412551118973,893399379087375672000412551119004,893399379087375672000412551118969,893399379087375672000412551118946,946151871999683390547705184125083,893399379087375672000412551118996,893399379087375672000412551118964,893399379087375672000412551118993,893399379087375672000412551119002,893399379087375672000412551118951,893399379087375672000412551118989,893399379087375672000412551118936,893399379087375672000412551118930,893399379087375672000412551118943,893399379087375672000412551118924,893399379087375672000412551118940,893399379087375672000412551118934,893399379087375672000412551118922,893399379087375672000412551118928,893399379087375672000412551118920,893399379087375672000412551118918]
private def sub18_21_1b2 : List Triple := Classify.Keys.row 4 0x18b26b47b025
private def maps18_21_1b2 : List Nat := [893399379087375672000412551118985,946151871999683390547705184125081,893399379087375672000412551119000,893399379087375672000412551118975,893399379087375672000412551118994,893399379087375672000412551118953,946151871999683390547705184125079,893399379087375672000412551118997,893399379087375672000412551118966,893399379087375672000412551118982,946151871999683390547705184125078,946151871999683390547705184125077,893399379087375672000412551118978,946151871999683390547705184125076,893399379087375672000412551118957,893399379087375672000412551118970,893399379087375672000412551118991,893399379087375672000412551118948,893399379087375672000412551118984,946151871999683390547705184125075,946151871999683390547705184125074,893399379087375672000412551118972,946151871999683390547705184125073,893399379087375672000412551118990,946151871999683390547705184125072,946151871999683390547705184125071,893399379087375672000412551118962,946151871999683390547705184125070,946151871999683390547705184125069,893399379087375672000412551118950,893399379087375672000412551118988,893399379087375672000412551118906,893399379087375672000412551118898,893399379087375672000412551118912,893399379087375672000412551118891,893399379087375672000412551118910,893399379087375672000412551118902,893399379087375672000412551118888,893399379087375672000412551118895,893399379087375672000412551118885,893399379087375672000412551118884]
private def sub18_21_1b3 : List Triple := Classify.Keys.row 4 0x18b26b47b035
private def maps18_21_1b3 : List Nat := [893399379087375672000412551118987,946151871999683390547705184125066,946151871999683390547705184125065,893399379087375672000412551118977,946151871999683390547705184125064,893399379087375672000412551118955,946151871999683390547705184125063,946151871999683390547705184125062,893399379087375672000412551118968,893399379087375672000412551118981,946151871999683390547705184125060,893399379087375672000412551118961,946151871999683390547705184125059,946151871999683390547705184125058,893399379087375672000412551118965,893399379087375672000412551118937,893399379087375672000412551118931,893399379087375672000412551118944,946151871999683390547705184125057,946151871999683390547705184125056,946151871999683390547705184125055,893399379087375672000412551118974,946151871999683390547705184125053,946151871999683390547705184125052,893399379087375672000412551118925,893399379087375672000412551118941,946151871999683390547705184125051,946151871999683390547705184125050,893399379087375672000412551118963,946151871999683390547705184125049,893399379087375672000412551118952,893399379087375672000412551118939,893399379087375672000412551118923,893399379087375672000412551118907,893399379087375672000412551118899,893399379087375672000412551118913,893399379087375672000412551118904,893399379087375672000412551118889,893399379087375672000412551118896,893399379087375672000412551118909,893399379087375672000412551118890]
private def sub18_21_1b4 : List Triple := Classify.Keys.row 4 0x18b26b47b045
private def maps18_21_1b4 : List Nat := [946151871999683390547705184125048,946151871999683390547705184125047,946151871999683390547705184125046,946151871999683390547705184125045,946151871999683390547705184125044,893399379087375672000412551118956,946151871999683390547705184125043,946151871999683390547705184125042,893399379087375672000412551118947,946151871999683390547705184125041,946151871999683390547705184125040,893399379087375672000412551118959,946151871999683390547705184125038,946151871999683390547705184125037,946151871999683390547705184125036,893399379087375672000412551118935,893399379087375672000412551118929,893399379087375672000412551118942,946151871999683390547705184125035,946151871999683390547705184125034,946151871999683390547705184125033,946151871999683390547705184125032,946151871999683390547705184125031,946151871999683390547705184125030,893399379087375672000412551118933,893399379087375672000412551118919,946151871999683390547705184125029,946151871999683390547705184125028,946151871999683390547705184125027,946151871999683390547705184125026,893399379087375672000412551118945,893399379087375672000412551118938,893399379087375672000412551118927,893399379087375672000412551118917,893399379087375672000412551118905,893399379087375672000412551118897,893399379087375672000412551118911,893399379087375672000412551118903,893399379087375672000412551118882,893399379087375672000412551118908,893399379087375672000412551118894,893399379087375672000412551118883]
private def sub18_21_1b7 : List Triple := Classify.Keys.row 4 0x18b26b47b057
private def maps18_21_1b7 : List Nat := [946151871999683390547705184125024,946151871999683390547705184125023,946151871999683390547705184125022,946151871999683390547705184125021,946151871999683390547705184125020,946151871999683390547705184125019,946151871999683390547705184125018,946151871999683390547705184125017,946151871999683390547705184125016,946151871999683390547705184125015,946151871999683390547705184125014,946151871999683390547705184125013,893399379087375672000412551118932,893399379087375672000412551118921,893399379087375672000412551118926,946151871999683390547705184125011,946151871999683390547705184125010,946151871999683390547705184125009,946151871999683390547705184125008,946151871999683390547705184125007,946151871999683390547705184125006,893399379087375672000412551118916,946151871999683390547705184125005,946151871999683390547705184125004,946151871999683390547705184125003,946151871999683390547705184125002,946151871999683390547705184125001,893399379087375672000412551118915,946151871999683390547705184125000,946151871999683390547705184124999,946151871999683390547705184124998,946151871999683390547705184124997,946151871999683390547705184124996,946151871999683390547705184124995,893399379087375672000412551118914,893399379087375672000412551118901,893399379087375672000412551118887,893399379087375672000412551118893,893399379087375672000412551118900,893399379087375672000412551118881,893399379087375672000412551118892,893399379087375672000412551118886,893399379087375672000412551118880]
private def sub18_21_1b8 : List Triple := Classify.Keys.row 4 0x18b26b47b058
private def maps18_21_1b8 : List Nat := [946151871999683390547705184124993,946151871999683390547705184124992,946151871999683390547705184124991,946151871999683390547705184124990,946151871999683390547705184124989,946151871999683390547705184124988,946151871999683390547705184124987,946151871999683390547705184124986,946151871999683390547705184124985,946151871999683390547705184124984,946151871999683390547705184124983,946151871999683390547705184124982,946151871999683390547705184124981,946151871999683390547705184124980,946151871999683390547705184124979,946151871999683390547705184124978,946151871999683390547705184124977,946151871999683390547705184124976,946151871999683390547705184124975,946151871999683390547705184124974,946151871999683390547705184124973,946151871999683390547705184124972,946151871999683390547705184124971,946151871999683390547705184124970,946151871999683390547705184124969,946151871999683390547705184124968,946151871999683390547705184124967,946151871999683390547705184124966,946151871999683390547705184124965,946151871999683390547705184124964,946151871999683390547705184124963,946151871999683390547705184124962,946151871999683390547705184124961,946151871999683390547705184124960,893399379087375672000412551118879,893399379087375672000412551118878,946151871999683390547705184124958,893399379087375672000412551118875,893399379087375672000412551118877,893399379087375672000412551118876,946151871999683390547705184124955,893399379087375672000412551118874]
private def sub18_21_1b10 : List Triple := Classify.Keys.row 4 0x18b26b47b05a
private def maps18_21_1b10 : List Nat := [893399379087375672000412551118870,893399379087375672000412551118865,893399379087375672000412551118873,893399379087375672000412551118860,893399379087375672000412551118872,893399379087375672000412551118868,893399379087375672000412551118857,893399379087375672000412551118863,893399379087375672000412551118855,893399379087375672000412551118853,893399379087375672000412551118871,893399379087375672000412551118867,946151871999683390547705184124950,893399379087375672000412551118869,893399379087375672000412551118858,893399379087375672000412551118864,946151871999683390547705184124948,893399379087375672000412551118859,946151871999683390547705184124947,893399379087375672000412551118866,946151871999683390547705184124945,946151871999683390547705184124944,893399379087375672000412551118850,946151871999683390547705184124943,893399379087375672000412551118862,893399379087375672000412551118852,893399379087375672000412551118861,946151871999683390547705184124940,946151871999683390547705184124939,893399379087375672000412551118854,946151871999683390547705184124938,893399379087375672000412551118849,946151871999683390547705184124937,893399379087375672000412551118856,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,893399379087375672000412551118851,946151871999683390547705184124930,946151871999683390547705184124929,893399379087375672000412551118848]
private def first18_21_1 : List (List Triple) := [sub18_21_1b1,sub18_21_1b2,sub18_21_1b3,sub18_21_1b4,sub18_21_1b7,sub18_21_1b8,sub18_21_1b10]
private def id18_21_1 : List Nat := [946151871999683390547705184124928,946151871999683390547705184124929,946151871999683390547705184124930,946151871999683390547705184124931,946151871999683390547705184124932,946151871999683390547705184124933,946151871999683390547705184124934]
def kids18_21_2 : List (List Triple) := [s18_21_204,s18_21_205]
private def maps18_21_2 : List Nat := [946033029762995543343406896119808,946033029762995543343406896119809,946125875258194314287095617159169,946144444359890400097436541124609,946025602123202552893138253119489,946014460661299458324714296967169,946133302897987305133188422565889,946007033021506467478621491560449,893399379087375672000412551118849,893399379087375672000412551118848]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_21_0b1LL : allSteps graph18_21.1 kids18_21_0 (List.take 10 (List.take 21 (starPaths graph18_21.1 sub18_21_0b1 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_21_0b1)) = true := by decide +kernel
  private theorem pass18_21_0b1LR : allSteps graph18_21.1 kids18_21_0 (List.drop 10 (List.take 21 (starPaths graph18_21.1 sub18_21_0b1 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_21_0b1)) = true := by decide +kernel
  private theorem pass18_21_0b1L : allSteps graph18_21.1 kids18_21_0 (List.take 21 (starPaths graph18_21.1 sub18_21_0b1 0xba9876432105 10)) (List.take 21 maps18_21_0b1) = true := divide 10 pass18_21_0b1LL pass18_21_0b1LR
  private theorem pass18_21_0b1RL : allSteps graph18_21.1 kids18_21_0 (List.take 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_0b1 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_21_0b1)) = true := by decide +kernel
  private theorem pass18_21_0b1RR : allSteps graph18_21.1 kids18_21_0 (List.drop 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_0b1 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_21_0b1)) = true := by decide +kernel
  private theorem pass18_21_0b1R : allSteps graph18_21.1 kids18_21_0 (List.drop 21 (starPaths graph18_21.1 sub18_21_0b1 0xba9876432105 10)) (List.drop 21 maps18_21_0b1) = true := divide 10 pass18_21_0b1RL pass18_21_0b1RR
  private theorem pass18_21_0b1 : allSteps graph18_21.1 kids18_21_0 (starPaths graph18_21.1 sub18_21_0b1 0xba9876432105 10) maps18_21_0b1 = true := divide 21 pass18_21_0b1L pass18_21_0b1R
  private theorem pass18_21_0b2LL : allSteps graph18_21.1 kids18_21_0 (List.take 10 (List.take 21 (starPaths graph18_21.1 sub18_21_0b2 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_21_0b2)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_21_0b2LR : allSteps graph18_21.1 kids18_21_0 (List.drop 10 (List.take 21 (starPaths graph18_21.1 sub18_21_0b2 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_21_0b2)) = true := by decide +kernel
  private theorem pass18_21_0b2L : allSteps graph18_21.1 kids18_21_0 (List.take 21 (starPaths graph18_21.1 sub18_21_0b2 0xba9876432105 10)) (List.take 21 maps18_21_0b2) = true := divide 10 pass18_21_0b2LL pass18_21_0b2LR
  private theorem pass18_21_0b2RL : allSteps graph18_21.1 kids18_21_0 (List.take 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_0b2 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_21_0b2)) = true := by decide +kernel
  private theorem pass18_21_0b2RR : allSteps graph18_21.1 kids18_21_0 (List.drop 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_0b2 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_21_0b2)) = true := by decide +kernel
  private theorem pass18_21_0b2R : allSteps graph18_21.1 kids18_21_0 (List.drop 21 (starPaths graph18_21.1 sub18_21_0b2 0xba9876432105 10)) (List.drop 21 maps18_21_0b2) = true := divide 10 pass18_21_0b2RL pass18_21_0b2RR
  private theorem pass18_21_0b2 : allSteps graph18_21.1 kids18_21_0 (starPaths graph18_21.1 sub18_21_0b2 0xba9876432105 10) maps18_21_0b2 = true := divide 21 pass18_21_0b2L pass18_21_0b2R
  private theorem pass18_21_0b3LL : allSteps graph18_21.1 kids18_21_0 (List.take 10 (List.take 20 (starPaths graph18_21.1 sub18_21_0b3 0xba9876432105 10))) (List.take 10 (List.take 20 maps18_21_0b3)) = true := by decide +kernel
  private theorem pass18_21_0b3LR : allSteps graph18_21.1 kids18_21_0 (List.drop 10 (List.take 20 (starPaths graph18_21.1 sub18_21_0b3 0xba9876432105 10))) (List.drop 10 (List.take 20 maps18_21_0b3)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_21_0b3L : allSteps graph18_21.1 kids18_21_0 (List.take 20 (starPaths graph18_21.1 sub18_21_0b3 0xba9876432105 10)) (List.take 20 maps18_21_0b3) = true := divide 10 pass18_21_0b3LL pass18_21_0b3LR
  private theorem pass18_21_0b3RL : allSteps graph18_21.1 kids18_21_0 (List.take 10 (List.drop 20 (starPaths graph18_21.1 sub18_21_0b3 0xba9876432105 10))) (List.take 10 (List.drop 20 maps18_21_0b3)) = true := by decide +kernel
  private theorem pass18_21_0b3RR : allSteps graph18_21.1 kids18_21_0 (List.drop 10 (List.drop 20 (starPaths graph18_21.1 sub18_21_0b3 0xba9876432105 10))) (List.drop 10 (List.drop 20 maps18_21_0b3)) = true := by decide +kernel
  private theorem pass18_21_0b3R : allSteps graph18_21.1 kids18_21_0 (List.drop 20 (starPaths graph18_21.1 sub18_21_0b3 0xba9876432105 10)) (List.drop 20 maps18_21_0b3) = true := divide 10 pass18_21_0b3RL pass18_21_0b3RR
  private theorem pass18_21_0b3 : allSteps graph18_21.1 kids18_21_0 (starPaths graph18_21.1 sub18_21_0b3 0xba9876432105 10) maps18_21_0b3 = true := divide 20 pass18_21_0b3L pass18_21_0b3R
  private theorem pass18_21_0b4LL : allSteps graph18_21.1 kids18_21_0 (List.take 10 (List.take 20 (starPaths graph18_21.1 sub18_21_0b4 0xba9876432105 10))) (List.take 10 (List.take 20 maps18_21_0b4)) = true := by decide +kernel
  private theorem pass18_21_0b4LR : allSteps graph18_21.1 kids18_21_0 (List.drop 10 (List.take 20 (starPaths graph18_21.1 sub18_21_0b4 0xba9876432105 10))) (List.drop 10 (List.take 20 maps18_21_0b4)) = true := by decide +kernel
  private theorem pass18_21_0b4L : allSteps graph18_21.1 kids18_21_0 (List.take 20 (starPaths graph18_21.1 sub18_21_0b4 0xba9876432105 10)) (List.take 20 maps18_21_0b4) = true := divide 10 pass18_21_0b4LL pass18_21_0b4LR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_21_0b4RL : allSteps graph18_21.1 kids18_21_0 (List.take 10 (List.drop 20 (starPaths graph18_21.1 sub18_21_0b4 0xba9876432105 10))) (List.take 10 (List.drop 20 maps18_21_0b4)) = true := by decide +kernel
  private theorem pass18_21_0b4RR : allSteps graph18_21.1 kids18_21_0 (List.drop 10 (List.drop 20 (starPaths graph18_21.1 sub18_21_0b4 0xba9876432105 10))) (List.drop 10 (List.drop 20 maps18_21_0b4)) = true := by decide +kernel
  private theorem pass18_21_0b4R : allSteps graph18_21.1 kids18_21_0 (List.drop 20 (starPaths graph18_21.1 sub18_21_0b4 0xba9876432105 10)) (List.drop 20 maps18_21_0b4) = true := divide 10 pass18_21_0b4RL pass18_21_0b4RR
  private theorem pass18_21_0b4 : allSteps graph18_21.1 kids18_21_0 (starPaths graph18_21.1 sub18_21_0b4 0xba9876432105 10) maps18_21_0b4 = true := divide 20 pass18_21_0b4L pass18_21_0b4R
  private theorem pass18_21_0b7LL : allSteps graph18_21.1 kids18_21_0 (List.take 10 (List.take 21 (starPaths graph18_21.1 sub18_21_0b7 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_21_0b7)) = true := by decide +kernel
  private theorem pass18_21_0b7LR : allSteps graph18_21.1 kids18_21_0 (List.drop 10 (List.take 21 (starPaths graph18_21.1 sub18_21_0b7 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_21_0b7)) = true := by decide +kernel
  private theorem pass18_21_0b7L : allSteps graph18_21.1 kids18_21_0 (List.take 21 (starPaths graph18_21.1 sub18_21_0b7 0xba9876432105 10)) (List.take 21 maps18_21_0b7) = true := divide 10 pass18_21_0b7LL pass18_21_0b7LR
  private theorem pass18_21_0b7RL : allSteps graph18_21.1 kids18_21_0 (List.take 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_0b7 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_21_0b7)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_21_0b7RR : allSteps graph18_21.1 kids18_21_0 (List.drop 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_0b7 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_21_0b7)) = true := by decide +kernel
  private theorem pass18_21_0b7R : allSteps graph18_21.1 kids18_21_0 (List.drop 21 (starPaths graph18_21.1 sub18_21_0b7 0xba9876432105 10)) (List.drop 21 maps18_21_0b7) = true := divide 10 pass18_21_0b7RL pass18_21_0b7RR
  private theorem pass18_21_0b7 : allSteps graph18_21.1 kids18_21_0 (starPaths graph18_21.1 sub18_21_0b7 0xba9876432105 10) maps18_21_0b7 = true := divide 21 pass18_21_0b7L pass18_21_0b7R
  private theorem pass18_21_0b8LL : allSteps graph18_21.1 kids18_21_0 (List.take 10 (List.take 21 (starPaths graph18_21.1 sub18_21_0b8 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_21_0b8)) = true := by decide +kernel
  private theorem pass18_21_0b8LR : allSteps graph18_21.1 kids18_21_0 (List.drop 10 (List.take 21 (starPaths graph18_21.1 sub18_21_0b8 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_21_0b8)) = true := by decide +kernel
  private theorem pass18_21_0b8L : allSteps graph18_21.1 kids18_21_0 (List.take 21 (starPaths graph18_21.1 sub18_21_0b8 0xba9876432105 10)) (List.take 21 maps18_21_0b8) = true := divide 10 pass18_21_0b8LL pass18_21_0b8LR
  private theorem pass18_21_0b8RL : allSteps graph18_21.1 kids18_21_0 (List.take 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_0b8 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_21_0b8)) = true := by decide +kernel
  private theorem pass18_21_0b8RR : allSteps graph18_21.1 kids18_21_0 (List.drop 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_0b8 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_21_0b8)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_21_0b8R : allSteps graph18_21.1 kids18_21_0 (List.drop 21 (starPaths graph18_21.1 sub18_21_0b8 0xba9876432105 10)) (List.drop 21 maps18_21_0b8) = true := divide 10 pass18_21_0b8RL pass18_21_0b8RR
  private theorem pass18_21_0b8 : allSteps graph18_21.1 kids18_21_0 (starPaths graph18_21.1 sub18_21_0b8 0xba9876432105 10) maps18_21_0b8 = true := divide 21 pass18_21_0b8L pass18_21_0b8R
  private theorem pass18_21_0b10LL : allSteps graph18_21.1 kids18_21_0 (List.take 10 (List.take 21 (starPaths graph18_21.1 sub18_21_0b10 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_21_0b10)) = true := by decide +kernel
  private theorem pass18_21_0b10LR : allSteps graph18_21.1 kids18_21_0 (List.drop 10 (List.take 21 (starPaths graph18_21.1 sub18_21_0b10 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_21_0b10)) = true := by decide +kernel
  private theorem pass18_21_0b10L : allSteps graph18_21.1 kids18_21_0 (List.take 21 (starPaths graph18_21.1 sub18_21_0b10 0xba9876432105 10)) (List.take 21 maps18_21_0b10) = true := divide 10 pass18_21_0b10LL pass18_21_0b10LR
  private theorem pass18_21_0b10RL : allSteps graph18_21.1 kids18_21_0 (List.take 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_0b10 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_21_0b10)) = true := by decide +kernel
  private theorem pass18_21_0b10RR : allSteps graph18_21.1 kids18_21_0 (List.drop 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_0b10 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_21_0b10)) = true := by decide +kernel
  private theorem pass18_21_0b10R : allSteps graph18_21.1 kids18_21_0 (List.drop 21 (starPaths graph18_21.1 sub18_21_0b10 0xba9876432105 10)) (List.drop 21 maps18_21_0b10) = true := divide 10 pass18_21_0b10RL pass18_21_0b10RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_21_0b10 : allSteps graph18_21.1 kids18_21_0 (starPaths graph18_21.1 sub18_21_0b10 0xba9876432105 10) maps18_21_0b10 = true := divide 21 pass18_21_0b10L pass18_21_0b10R
  private theorem front18_21_0 : allSteps graph18_21.1 first18_21_0 (starPaths graph18_21.1 s18_21_204 0xba9876432105 1) id18_21_0 = true := by decide +kernel
  theorem branch18_21_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_21_0, Remainder graph18_21.1 B m keys) :
      Remainder graph18_21.1 s18_21_204 m keys :=
    by apply reduce 0xba9876432105 1 id18_21_0 front18_21_0
       unfold first18_21_0
       exact List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_21_0b1 pass18_21_0b1 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_21_0b2 pass18_21_0b2 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_21_0b3 pass18_21_0b3 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_21_0b4 pass18_21_0b4 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_21_0b7 pass18_21_0b7 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_21_0b8 pass18_21_0b8 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_21_0b10 pass18_21_0b10 h,(by simp)⟩⟩⟩⟩⟩⟩⟩
  private theorem pass18_21_1b1LL : allSteps graph18_21.1 kids18_21_1 (List.take 10 (List.take 21 (starPaths graph18_21.1 sub18_21_1b1 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_21_1b1)) = true := by decide +kernel
  private theorem pass18_21_1b1LR : allSteps graph18_21.1 kids18_21_1 (List.drop 10 (List.take 21 (starPaths graph18_21.1 sub18_21_1b1 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_21_1b1)) = true := by decide +kernel
  private theorem pass18_21_1b1L : allSteps graph18_21.1 kids18_21_1 (List.take 21 (starPaths graph18_21.1 sub18_21_1b1 0xba9876432105 10)) (List.take 21 maps18_21_1b1) = true := divide 10 pass18_21_1b1LL pass18_21_1b1LR
  private theorem pass18_21_1b1RL : allSteps graph18_21.1 kids18_21_1 (List.take 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_1b1 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_21_1b1)) = true := by decide +kernel
  private theorem pass18_21_1b1RR : allSteps graph18_21.1 kids18_21_1 (List.drop 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_1b1 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_21_1b1)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_21_1b1R : allSteps graph18_21.1 kids18_21_1 (List.drop 21 (starPaths graph18_21.1 sub18_21_1b1 0xba9876432105 10)) (List.drop 21 maps18_21_1b1) = true := divide 10 pass18_21_1b1RL pass18_21_1b1RR
  private theorem pass18_21_1b1 : allSteps graph18_21.1 kids18_21_1 (starPaths graph18_21.1 sub18_21_1b1 0xba9876432105 10) maps18_21_1b1 = true := divide 21 pass18_21_1b1L pass18_21_1b1R
  private theorem pass18_21_1b2LL : allSteps graph18_21.1 kids18_21_1 (List.take 10 (List.take 20 (starPaths graph18_21.1 sub18_21_1b2 0xba9876432105 10))) (List.take 10 (List.take 20 maps18_21_1b2)) = true := by decide +kernel
  private theorem pass18_21_1b2LR : allSteps graph18_21.1 kids18_21_1 (List.drop 10 (List.take 20 (starPaths graph18_21.1 sub18_21_1b2 0xba9876432105 10))) (List.drop 10 (List.take 20 maps18_21_1b2)) = true := by decide +kernel
  private theorem pass18_21_1b2L : allSteps graph18_21.1 kids18_21_1 (List.take 20 (starPaths graph18_21.1 sub18_21_1b2 0xba9876432105 10)) (List.take 20 maps18_21_1b2) = true := divide 10 pass18_21_1b2LL pass18_21_1b2LR
  private theorem pass18_21_1b2RL : allSteps graph18_21.1 kids18_21_1 (List.take 10 (List.drop 20 (starPaths graph18_21.1 sub18_21_1b2 0xba9876432105 10))) (List.take 10 (List.drop 20 maps18_21_1b2)) = true := by decide +kernel
  private theorem pass18_21_1b2RR : allSteps graph18_21.1 kids18_21_1 (List.drop 10 (List.drop 20 (starPaths graph18_21.1 sub18_21_1b2 0xba9876432105 10))) (List.drop 10 (List.drop 20 maps18_21_1b2)) = true := by decide +kernel
  private theorem pass18_21_1b2R : allSteps graph18_21.1 kids18_21_1 (List.drop 20 (starPaths graph18_21.1 sub18_21_1b2 0xba9876432105 10)) (List.drop 20 maps18_21_1b2) = true := divide 10 pass18_21_1b2RL pass18_21_1b2RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_21_1b2 : allSteps graph18_21.1 kids18_21_1 (starPaths graph18_21.1 sub18_21_1b2 0xba9876432105 10) maps18_21_1b2 = true := divide 20 pass18_21_1b2L pass18_21_1b2R
  private theorem pass18_21_1b3LL : allSteps graph18_21.1 kids18_21_1 (List.take 10 (List.take 20 (starPaths graph18_21.1 sub18_21_1b3 0xba9876432105 10))) (List.take 10 (List.take 20 maps18_21_1b3)) = true := by decide +kernel
  private theorem pass18_21_1b3LR : allSteps graph18_21.1 kids18_21_1 (List.drop 10 (List.take 20 (starPaths graph18_21.1 sub18_21_1b3 0xba9876432105 10))) (List.drop 10 (List.take 20 maps18_21_1b3)) = true := by decide +kernel
  private theorem pass18_21_1b3L : allSteps graph18_21.1 kids18_21_1 (List.take 20 (starPaths graph18_21.1 sub18_21_1b3 0xba9876432105 10)) (List.take 20 maps18_21_1b3) = true := divide 10 pass18_21_1b3LL pass18_21_1b3LR
  private theorem pass18_21_1b3RL : allSteps graph18_21.1 kids18_21_1 (List.take 10 (List.drop 20 (starPaths graph18_21.1 sub18_21_1b3 0xba9876432105 10))) (List.take 10 (List.drop 20 maps18_21_1b3)) = true := by decide +kernel
  private theorem pass18_21_1b3RR : allSteps graph18_21.1 kids18_21_1 (List.drop 10 (List.drop 20 (starPaths graph18_21.1 sub18_21_1b3 0xba9876432105 10))) (List.drop 10 (List.drop 20 maps18_21_1b3)) = true := by decide +kernel
  private theorem pass18_21_1b3R : allSteps graph18_21.1 kids18_21_1 (List.drop 20 (starPaths graph18_21.1 sub18_21_1b3 0xba9876432105 10)) (List.drop 20 maps18_21_1b3) = true := divide 10 pass18_21_1b3RL pass18_21_1b3RR
  private theorem pass18_21_1b3 : allSteps graph18_21.1 kids18_21_1 (starPaths graph18_21.1 sub18_21_1b3 0xba9876432105 10) maps18_21_1b3 = true := divide 20 pass18_21_1b3L pass18_21_1b3R
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_21_1b4LL : allSteps graph18_21.1 kids18_21_1 (List.take 10 (List.take 21 (starPaths graph18_21.1 sub18_21_1b4 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_21_1b4)) = true := by decide +kernel
  private theorem pass18_21_1b4LR : allSteps graph18_21.1 kids18_21_1 (List.drop 10 (List.take 21 (starPaths graph18_21.1 sub18_21_1b4 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_21_1b4)) = true := by decide +kernel
  private theorem pass18_21_1b4L : allSteps graph18_21.1 kids18_21_1 (List.take 21 (starPaths graph18_21.1 sub18_21_1b4 0xba9876432105 10)) (List.take 21 maps18_21_1b4) = true := divide 10 pass18_21_1b4LL pass18_21_1b4LR
  private theorem pass18_21_1b4RL : allSteps graph18_21.1 kids18_21_1 (List.take 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_1b4 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_21_1b4)) = true := by decide +kernel
  private theorem pass18_21_1b4RR : allSteps graph18_21.1 kids18_21_1 (List.drop 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_1b4 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_21_1b4)) = true := by decide +kernel
  private theorem pass18_21_1b4R : allSteps graph18_21.1 kids18_21_1 (List.drop 21 (starPaths graph18_21.1 sub18_21_1b4 0xba9876432105 10)) (List.drop 21 maps18_21_1b4) = true := divide 10 pass18_21_1b4RL pass18_21_1b4RR
  private theorem pass18_21_1b4 : allSteps graph18_21.1 kids18_21_1 (starPaths graph18_21.1 sub18_21_1b4 0xba9876432105 10) maps18_21_1b4 = true := divide 21 pass18_21_1b4L pass18_21_1b4R
  private theorem pass18_21_1b7LL : allSteps graph18_21.1 kids18_21_1 (List.take 10 (List.take 21 (starPaths graph18_21.1 sub18_21_1b7 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_21_1b7)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_21_1b7LR : allSteps graph18_21.1 kids18_21_1 (List.drop 10 (List.take 21 (starPaths graph18_21.1 sub18_21_1b7 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_21_1b7)) = true := by decide +kernel
  private theorem pass18_21_1b7L : allSteps graph18_21.1 kids18_21_1 (List.take 21 (starPaths graph18_21.1 sub18_21_1b7 0xba9876432105 10)) (List.take 21 maps18_21_1b7) = true := divide 10 pass18_21_1b7LL pass18_21_1b7LR
  private theorem pass18_21_1b7RL : allSteps graph18_21.1 kids18_21_1 (List.take 11 (List.drop 21 (starPaths graph18_21.1 sub18_21_1b7 0xba9876432105 10))) (List.take 11 (List.drop 21 maps18_21_1b7)) = true := by decide +kernel
  private theorem pass18_21_1b7RR : allSteps graph18_21.1 kids18_21_1 (List.drop 11 (List.drop 21 (starPaths graph18_21.1 sub18_21_1b7 0xba9876432105 10))) (List.drop 11 (List.drop 21 maps18_21_1b7)) = true := by decide +kernel
  private theorem pass18_21_1b7R : allSteps graph18_21.1 kids18_21_1 (List.drop 21 (starPaths graph18_21.1 sub18_21_1b7 0xba9876432105 10)) (List.drop 21 maps18_21_1b7) = true := divide 11 pass18_21_1b7RL pass18_21_1b7RR
  private theorem pass18_21_1b7 : allSteps graph18_21.1 kids18_21_1 (starPaths graph18_21.1 sub18_21_1b7 0xba9876432105 10) maps18_21_1b7 = true := divide 21 pass18_21_1b7L pass18_21_1b7R
  private theorem pass18_21_1b8LL : allSteps graph18_21.1 kids18_21_1 (List.take 10 (List.take 21 (starPaths graph18_21.1 sub18_21_1b8 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_21_1b8)) = true := by decide +kernel
  private theorem pass18_21_1b8LR : allSteps graph18_21.1 kids18_21_1 (List.drop 10 (List.take 21 (starPaths graph18_21.1 sub18_21_1b8 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_21_1b8)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_21_1b8L : allSteps graph18_21.1 kids18_21_1 (List.take 21 (starPaths graph18_21.1 sub18_21_1b8 0xba9876432105 10)) (List.take 21 maps18_21_1b8) = true := divide 10 pass18_21_1b8LL pass18_21_1b8LR
  private theorem pass18_21_1b8RL : allSteps graph18_21.1 kids18_21_1 (List.take 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_1b8 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_21_1b8)) = true := by decide +kernel
  private theorem pass18_21_1b8RR : allSteps graph18_21.1 kids18_21_1 (List.drop 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_1b8 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_21_1b8)) = true := by decide +kernel
  private theorem pass18_21_1b8R : allSteps graph18_21.1 kids18_21_1 (List.drop 21 (starPaths graph18_21.1 sub18_21_1b8 0xba9876432105 10)) (List.drop 21 maps18_21_1b8) = true := divide 10 pass18_21_1b8RL pass18_21_1b8RR
  private theorem pass18_21_1b8 : allSteps graph18_21.1 kids18_21_1 (starPaths graph18_21.1 sub18_21_1b8 0xba9876432105 10) maps18_21_1b8 = true := divide 21 pass18_21_1b8L pass18_21_1b8R
  private theorem pass18_21_1b10LL : allSteps graph18_21.1 kids18_21_1 (List.take 10 (List.take 21 (starPaths graph18_21.1 sub18_21_1b10 0xba9876432105 10))) (List.take 10 (List.take 21 maps18_21_1b10)) = true := by decide +kernel
  private theorem pass18_21_1b10LR : allSteps graph18_21.1 kids18_21_1 (List.drop 10 (List.take 21 (starPaths graph18_21.1 sub18_21_1b10 0xba9876432105 10))) (List.drop 10 (List.take 21 maps18_21_1b10)) = true := by decide +kernel
  private theorem pass18_21_1b10L : allSteps graph18_21.1 kids18_21_1 (List.take 21 (starPaths graph18_21.1 sub18_21_1b10 0xba9876432105 10)) (List.take 21 maps18_21_1b10) = true := divide 10 pass18_21_1b10LL pass18_21_1b10LR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_21_1b10RL : allSteps graph18_21.1 kids18_21_1 (List.take 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_1b10 0xba9876432105 10))) (List.take 10 (List.drop 21 maps18_21_1b10)) = true := by decide +kernel
  private theorem pass18_21_1b10RR : allSteps graph18_21.1 kids18_21_1 (List.drop 10 (List.drop 21 (starPaths graph18_21.1 sub18_21_1b10 0xba9876432105 10))) (List.drop 10 (List.drop 21 maps18_21_1b10)) = true := by decide +kernel
  private theorem pass18_21_1b10R : allSteps graph18_21.1 kids18_21_1 (List.drop 21 (starPaths graph18_21.1 sub18_21_1b10 0xba9876432105 10)) (List.drop 21 maps18_21_1b10) = true := divide 10 pass18_21_1b10RL pass18_21_1b10RR
  private theorem pass18_21_1b10 : allSteps graph18_21.1 kids18_21_1 (starPaths graph18_21.1 sub18_21_1b10 0xba9876432105 10) maps18_21_1b10 = true := divide 21 pass18_21_1b10L pass18_21_1b10R
  private theorem front18_21_1 : allSteps graph18_21.1 first18_21_1 (starPaths graph18_21.1 s18_21_205 0xba9876432105 1) id18_21_1 = true := by decide +kernel
  theorem branch18_21_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_21_1, Remainder graph18_21.1 B m keys) :
      Remainder graph18_21.1 s18_21_205 m keys :=
    by apply reduce 0xba9876432105 1 id18_21_1 front18_21_1
       unfold first18_21_1
       exact List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_21_1b1 pass18_21_1b1 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_21_1b2 pass18_21_1b2 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_21_1b3 pass18_21_1b3 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_21_1b4 pass18_21_1b4 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_21_1b7 pass18_21_1b7 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_21_1b8 pass18_21_1b8 h,List.forall_mem_cons.mpr ⟨reduce 0xba9876432105 10 maps18_21_1b10 pass18_21_1b10 h,(by simp)⟩⟩⟩⟩⟩⟩⟩
  private theorem pass18_21_2 : allSteps graph18_21.1 kids18_21_2 (starPaths graph18_21.1 s18_21_206 0xa9876543210b 6) maps18_21_2 = true := by decide +kernel
  theorem branch18_21_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_21_2, Remainder graph18_21.1 B m keys) :
      Remainder graph18_21.1 s18_21_206 m keys :=
    reduce 0xa9876543210b 6 maps18_21_2 pass18_21_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_21 : List Nat := [0x89a78b56946b45736734827926a23516815a14912b07a058024013,0x89a78b67946b45735634826a25923716815a14912b07a058024013,0x89a78b56746b45936834727926a23516915a14812b07a058024013,0x89a78b56747946b36834526a25923716915a14812b07a058024013,0x78b67a56948946b35834727925a23619a16814512b08a057024013,0x78b68967a46b45935834727925a23619a15614812b08a057024013,0x78b67a58947946b35634826925a23719a16814512b08a057024013,0x78b67a58947946b36834526925a23719a15614812b08a057024013,0x78b67a58947946b36834529a25623716915a14812b08a057024013,0x68b67a56948947b37834527925a23619a15814612b08a057024013,0x68b67a58947b46937834527925a23619a15614812b08a057024013,0x78968b67a47b45935834626925a23719a15614812b08a057024013,0x78968b67a47b45935834629a25623716915a14812b08a057024013,0x78968b67a47b45935634826925a23719a15814612b08a057024013,0x89a68b56747b45937834627926a23516915a14812b07a058024013,0x89a67b56948b45737834627926a23516815a14912b07a058024013,0x68a67b56948b47937834529a25723618915a14612b07a058024013,0x78b67a56947946835829a26b24523718915a14b13608a057034012,0x78b67a58947946835629a26b24523716915a14b13808a057034012,0x79a78b56946745836826b25a24923718916a14b13508a057034012,0x79a78b68946745835626b25a24923716a15914b13808a057034012,0x78b68967a57945634826b25a24923719a15814b13608a047035012,0x78b67a57956846934829a26b24523718915a14b13608a047035012,0x78b67957a56848934629a26b24523716a15914b13808a047035012,0x78b67a57956848934629a26b24523716915a14b13808a047035012,0x78b68967a57945834626b25a24923719a15614b13808a047035012,0x79a78b68956745834626b25a24923716a15914b13808a047035012,0x78b67a56947946835829a26b25723418915a14b13608a045037012,0x78b67a58947946835629a26b25723416915a14b13808a045037012,0x78b67a57956846934829a26b24723518915a14b13608a045037012,0x78b67957a56848934629a26b24723516a15914b13808a045037012,0x78b67a57956848934629a26b24723516915a14b13808a045037012,0x79a78b56948946736834526b25a23716a15814b12908a057024013,0x79a78b68946745935634826b25a23716a15814b12908a057024013,0x78968b67a46945735829a27b25623418a15914b13605a048037012,0x68b67a56947945837829a27b24623518915a14b13608a057034012,0x79a68b56946745837827b26a24923518915a14b13608a057034012,0x79a68b58947845636727b26a24923516915a14b13808a057034012,0x79a68b56946745837827b25a24923618916a14b13508a057034012,0x68b67957a48945637827b26a25923419a15814b13608a047035012,0x68b67a57948945637827b26925a23419a15814b13608a047035012,0x68b67a57946945837829a27b25623418915a14b13608a047035012,0x79a68b56746945837827b26a25923418915a14b13608a047035012,0x79a68b57848945636727b26925a23416a15914b13808a047035012,0x79a68b57848945636727b26a25923416915a14b13808a047035012,0x78968b57a46945836727b26a25923419a15614b13808a047035012,0x78968b57a46945836729a27b25623416a15914b13808a047035012,0x79a68b57856946734827b25a24923618916a14b13508a045037012,0x78968b57a56946734827b26a24923519a15814b13608a045037012,0x68b67a57947846935829a27b25623418915a14b13608a045037012,0x79a68b56747846935827b26a25923418915a14b13608a045037012,0x68b67a57856947934829a27b24623518915a14b13608a045037012,0x79a68b57856946734827b26a24923518915a14b13608a045037012,0x79a68b57848946735627b26925a23416a15914b13808a045037012,0x79a68b57848946735627b26a25923416915a14b13808a045037012,0x68b67958957a47834627b26a24923519a15614b13808a045037012,0x79a68b58956747834627b26a24923516915a14b13808a045037012,0x68b67a56947945837834629a27b23518915a14b12608a057024013,0x79a68b56948946737834527b25a23616a15814b12908a057024013,0x78b67a57946945836829a25624b23718916b15a13408a047035012,0x79a78b56746945836826a25924b23718916b15a13408a047035012,0x78b67a56947946835829a25724b23618916b15a13408a045037012,0x79a78b68946745835626a25924b23716b15a14913808a057034012,0x78b68967a57945834629a25624b23716b15a14913808a047035012,0x79a78b68956745834626a25924b23716b15a14913808a047035012,0x78b67a58947945636826925a24b23719a16b14813508a057034012,0x78b58956a47946836727a26924b23519a16b14513808a057034012,0x78b67a58947946835626925a24b23719a16b14513808a057034012,0x78b67957a48945636826a25924b23719a16b15813408a047035012,0x78b67a57948945636826925a24b23719a16b15813408a047035012,0x78b67957a56848934626a25924b23719a16b14513808a047035012,0x78b67a57956848934626925a24b23719a16b14513808a047035012,0x78b57956a48946736827a26924b23519a16b15813408a045037012,0x78b57a56948946736827926a24b23519a16b15813408a045037012,0x78957a56948b46736827b26a24923519a16b15813408a045037012,0x67a57856948b47936829a27b24623518916b15a13408a045037012,0x79a57856948b46736827b26a24923518916b15a13408a045037012,0x79a68957848b46735627b26a25923416b15a14913808a045037012,0x68967a57948b45637827b25a24923619a16b15813408a047035012,0x67a57956848b46937829a27b24523618916b15a13408a047035012,0x78957a56848b46936727b26a25923419a16b14513808a047035012,0x79a68957848b45636727b26a25923416b15a14913808a047035012,0x89a67b57847945636827a26924b23518b16a15913405a048037012,0x78a68967b47945635829a25724b23618b16a15913405a048037012,0x78a67b58946945736827926a24b23519a18b15613405a048037012,0x78968a67b46945735827a25924b23619a18b15613405a048037012,0x68967b56a47945837827a25924b23619a18b14613508a057034012,0x79a67b58947845636826925a24b23718b16a14913508a057034012,0x67b58956a47946837827a26924b23519a18b14513608a057034012,0x79a68967b47845635826a25924b23718b15a14913608a057034012,0x79a67b57848945636826925a24b23718b16a15913408a047035012,0x79a67b57848945636826a25924b23718b16915a13408a047035012,0x78967b57a46945836826a25924b23719a18b15613408a047035012,0x78967b57a46945836829a25624b23718b16a15913408a047035012,0x78967b57a56846934826a25924b23719a18b14513608a047035012,0x79a68967b57845634826a25924b23718b15a14913608a047035012,0x67b58957a47846936827926a24b23519a18b15613408a045037012,0x68967b57856a47934827a25924b23619a18b14613508a045037012,0x78967a56947b45836826b25a24923719a18b14613508a057034012,0x67958956a47b46837827a26b24923519a18b14513608a057034012,0x78967a56947b46835826b25a24923719a18b14513608a057034012,0x78967a56947b46835829a26b24523718b15a14913608a057034012,0x67a57856948947b36827926b25a23419a18b14613508a045037012,0x78967a56947b46835829a26b25723418b15a14913608a045037012,0x89a67957847b45636827a26b24923518b16a15913405a048037012,0x78a67958947b45636829a26b25723418b16a14913505a048037012,0x89a67957847b45636827a26b25923418b16a14913505a048037012,0x78968a56747b46935827a26b25923419a18b14513605a048037012,0x79a67856948947b35834626b25a23718b16a14512908a057024013,0x79a67858947b46935634826b25a23718b16a14512908a057024013,0x78a68956747946b35829a27b24523618b16a15913405a048037012,0x78a67958946b45736829a27b25623418b16a14913505a048037012,0x78a67958946b45736827b26a24923519a18b15613405a048037012,0x78a68956747946b35827b26a25923419a18b14513605a048037012,0x67957a56848946b37829a27b24523618b16a15913408a047035012,0x67a57956848946b37829a27b24523618b16915a13408a047035012,0x68967a57946b45837827b25a24923619a18b15613408a047035012,0x79a68956746b45837827b25a24923618b16a15913408a047035012,0x67957a56848946b37827b26a25923419a18b14513608a047035012,0x67a57956848946b37827b26925a23419a18b14513608a047035012,0x68967a57946b45837829a27b25623418b15a14913608a047035012,0x79a68956746b45837827b26a25923418b15a14913608a047035012,0x67958957a47846b36827b26a24923519a18b15613408a045037012,0x79a58956747846b36827b26a24923518b16915a13408a045037012,0x68967a57947846b35827b25a24923619a18b15613408a045037012,0x79a68956747846b35827b25a24923618b16a15913408a045037012,0x67958957a47846b36829a27b25623418b16a14913508a045037012,0x79a58956747846b36827b26925a23418b16a14913508a045037012,0x68967a57947846b35829a27b25623418b15a14913608a045037012,0x79a68956747846b35827b26a25923418b15a14913608a045037012,0x79a67856948946b35834727b25a23618b16a14512908a057024013,0x78967a56946b45836834729a27b23518b15a14912608a057024013,0x78968a56946b45736734829a27b23518b15a14912607a058024013]
theorem sub18_21 : reps18_21 ⊆ reps18_21 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_0 : Remainder graph18_21.1 s18_21_0 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x15,x21,x22,x30] [] sub18_21 (by decide +kernel)
  theorem end18_21_1 : Remainder graph18_21.1 s18_21_1 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x11,x12,x13,x15,x21,x22,x30] [] sub18_21 (by decide +kernel)
  theorem end18_21_2 : Remainder graph18_21.1 s18_21_2 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x12,x13] [] sub18_21 (by decide +kernel)
  theorem end18_21_3 : Remainder graph18_21.1 s18_21_3 18 reps18_21 :=
    close reps18_21 [x1,x0,x2,x3,x6,x11,x12,x13,x15,x21,x24,x27,x30,x40,x41,x52,x56,x57] [946151871999683390547705184125038, 946007033021506467478621491560559] sub18_21 (by decide +kernel)
  theorem end18_21_4 : Remainder graph18_21.1 s18_21_4 18 reps18_21 :=
    close reps18_21 [x1,x0,x2,x3,x6,x11,x12,x13,x15,x21,x24,x27,x30,x40,x41,x51,x56,x60] [946133302897987305133188422566001, 946007033021506467478621491560560] sub18_21 (by decide +kernel)
  theorem end18_21_5 : Remainder graph18_21.1 s18_21_5 18 reps18_21 :=
    close reps18_21 [x1,x0,x2,x3,x6,x12,x15,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_6 : Remainder graph18_21.1 s18_21_6 18 reps18_21 :=
    close reps18_21 [x1,x0,x2,x3,x6,x11,x12,x13,x15,x22,x24] [] sub18_21 (by decide +kernel)
  theorem end18_21_7 : Remainder graph18_21.1 s18_21_7 18 reps18_21 :=
    close reps18_21 [x1,x0,x2,x3,x6,x11,x12,x13,x15,x22,x24] [] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_8 : Remainder graph18_21.1 s18_21_8 18 reps18_21 :=
    close reps18_21 [x0,x1,x6] [] sub18_21 (by decide +kernel)
  theorem end18_21_9 : Remainder graph18_21.1 s18_21_9 18 reps18_21 :=
    close reps18_21 [x0,x1,x6] [] sub18_21 (by decide +kernel)
  theorem end18_21_10 : Remainder graph18_21.1 s18_21_10 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x15,x21,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_11 : Remainder graph18_21.1 s18_21_11 18 reps18_21 :=
    close reps18_21 [x9,x0,x1,x2,x3,x11,x12,x13,x15,x21,x22,x33,x41,x52,x57] [893417948189071757414929312678018] sub18_21 (by decide +kernel)
  theorem end18_21_12 : Remainder graph18_21.1 s18_21_12 18 reps18_21 :=
    close reps18_21 [x9,x0,x1,x2,x3,x11,x12,x13,x15,x21,x22,x32,x40,x51,x60] [893399379087375672000412551118980] sub18_21 (by decide +kernel)
  theorem end18_21_13 : Remainder graph18_21.1 s18_21_13 18 reps18_21 :=
    close reps18_21 [x9,x0,x1,x2,x3,x11,x12,x13,x15,x21,x24] [] sub18_21 (by decide +kernel)
  theorem end18_21_14 : Remainder graph18_21.1 s18_21_14 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_15 : Remainder graph18_21.1 s18_21_15 18 reps18_21 :=
    close reps18_21 [x9,x0,x1,x2,x3,x11,x12,x13,x24,x33,x41,x52,x57] [946125875258194314287095617159176] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_16 : Remainder graph18_21.1 s18_21_16 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x15,x21,x22,x27,x32,x33,x40,x41,x51,x52,x60] [893406806727168662846505356525568, 946125875258194314287095617159175] sub18_21 (by decide +kernel)
  theorem end18_21_17 : Remainder graph18_21.1 s18_21_17 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x11,x12,x13,x24,x27,x30,x32,x40,x41,x51,x56,x60] [893399379087375672000412551118977, 893525648963856509654979482124410] sub18_21 (by decide +kernel)
  theorem end18_21_18 : Remainder graph18_21.1 s18_21_18 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x15,x24,x27,x30,x33,x40,x41,x51,x52,x60] [893406806727168662846505356525570, 946125875258194314287095617159174] sub18_21 (by decide +kernel)
  theorem end18_21_19 : Remainder graph18_21.1 s18_21_19 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x27,x32,x41,x51,x56] [893399379087375672000412551118976] sub18_21 (by decide +kernel)
  theorem end18_21_20 : Remainder graph18_21.1 s18_21_20 18 reps18_21 :=
    close reps18_21 [x9,x0,x1,x2,x3,x11,x12,x13,x24,x32,x40,x51,x60] [893399379087375672000412551118979] sub18_21 (by decide +kernel)
  theorem end18_21_21 : Remainder graph18_21.1 s18_21_21 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x18,x21,x22,x24,x32,x33,x40,x41,x51,x52,x60] [946144444359890400097436541124611, 893425375828864747865197955678212] sub18_21 (by decide +kernel)
  theorem end18_21_22 : Remainder graph18_21.1 s18_21_22 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x11,x12,x13,x24,x32,x41,x51,x56] [893399379087375672000412551118969] sub18_21 (by decide +kernel)
  theorem end18_21_23 : Remainder graph18_21.1 s18_21_23 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x24,x30,x32,x41,x51,x52,x56] [893399379087375672000412551118968, 893525648963856509654979482124402] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_24 : Remainder graph18_21.1 s18_21_24 18 reps18_21 :=
    close reps18_21 [x9,x0,x1,x2,x3,x11,x12,x15,x18,x21,x24] [] sub18_21 (by decide +kernel)
  theorem end18_21_25 : Remainder graph18_21.1 s18_21_25 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x11,x12,x15,x18,x21,x30,x32,x40,x41,x51,x56,x60] [893417948189071757414929312678013, 893525648963856509654979482124414] sub18_21 (by decide +kernel)
  theorem end18_21_26 : Remainder graph18_21.1 s18_21_26 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x15,x18,x21,x24,x30,x33,x40,x41,x51,x52,x60] [946144444359890400097436541124609, 893425375828864747865197955678213] sub18_21 (by decide +kernel)
  theorem end18_21_27 : Remainder graph18_21.1 s18_21_27 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x11,x12,x15,x18,x21,x22,x32,x41,x51,x56] [893417948189071757414929312678005] sub18_21 (by decide +kernel)
  theorem end18_21_28 : Remainder graph18_21.1 s18_21_28 18 reps18_21 :=
    close reps18_21 [x12,x0,x1,x2,x3,x6,x11,x15,x18,x22,x24,x27,x30,x32,x52,x56] [893417948189071757414929312678015] sub18_21 (by decide +kernel)
  theorem end18_21_29 : Remainder graph18_21.1 s18_21_29 18 reps18_21 :=
    close reps18_21 [x12,x0,x1,x2,x3,x6,x11,x15,x18,x22,x24,x30,x40,x52,x56] [893399379087375672000412551118963] sub18_21 (by decide +kernel)
  theorem end18_21_30 : Remainder graph18_21.1 s18_21_30 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x13,x15,x18,x21,x22,x32,x41,x51,x56] [893417948189071757414929312678012] sub18_21 (by decide +kernel)
  theorem end18_21_31 : Remainder graph18_21.1 s18_21_31 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x13,x15,x21,x22,x30,x32,x41,x51,x52,x56] [893417948189071757414929312678004, 893525648963856509654979482124406] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_32 : Remainder graph18_21.1 s18_21_32 18 reps18_21 :=
    close reps18_21 [x13,x0,x1,x2,x3,x6,x11,x15,x18,x21,x24,x27,x30,x32,x52,x56] [893399379087375672000412551118971] sub18_21 (by decide +kernel)
  theorem end18_21_33 : Remainder graph18_21.1 s18_21_33 18 reps18_21 :=
    close reps18_21 [x13,x0,x1,x2,x3,x6,x11,x15,x18,x21,x24,x27,x30,x40,x52,x56] [893417948189071757414929312678007] sub18_21 (by decide +kernel)
  theorem end18_21_34 : Remainder graph18_21.1 s18_21_34 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x12,x13,x15,x18,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_35 : Remainder graph18_21.1 s18_21_35 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x12,x13,x15,x21,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_36 : Remainder graph18_21.1 s18_21_36 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x12,x13,x15,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_37 : Remainder graph18_21.1 s18_21_37 18 reps18_21 :=
    close reps18_21 [x12,x0,x1,x2,x3,x6,x13,x15,x18,x21,x22,x24] [] sub18_21 (by decide +kernel)
  theorem end18_21_38 : Remainder graph18_21.1 s18_21_38 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x12,x13,x15,x18,x21,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_39 : Remainder graph18_21.1 s18_21_39 18 reps18_21 :=
    close reps18_21 [x12,x0,x1,x2,x3,x6,x13,x15,x18,x21,x22,x27] [] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_40 : Remainder graph18_21.1 s18_21_40 18 reps18_21 :=
    close reps18_21 [x1,x0,x2,x6,x7,x12,x13,x15] [] sub18_21 (by decide +kernel)
  theorem end18_21_41 : Remainder graph18_21.1 s18_21_41 18 reps18_21 :=
    close reps18_21 [x1,x0,x2,x6,x7,x12,x18] [] sub18_21 (by decide +kernel)
  theorem end18_21_42 : Remainder graph18_21.1 s18_21_42 18 reps18_21 :=
    close reps18_21 [x0,x1,x6] [] sub18_21 (by decide +kernel)
  theorem end18_21_43 : Remainder graph18_21.1 s18_21_43 18 reps18_21 :=
    close reps18_21 [x1,x0,x3,x6,x7,x12,x18] [] sub18_21 (by decide +kernel)
  theorem end18_21_44 : Remainder graph18_21.1 s18_21_44 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x15,x21,x22,x30] [] sub18_21 (by decide +kernel)
  theorem end18_21_45 : Remainder graph18_21.1 s18_21_45 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_46 : Remainder graph18_21.1 s18_21_46 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x21,x22,x33] [] sub18_21 (by decide +kernel)
  theorem end18_21_47 : Remainder graph18_21.1 s18_21_47 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x11,x12,x13,x15,x21,x25,x30] [] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_48 : Remainder graph18_21.1 s18_21_48 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x15,x21,x25,x27,x30,x39,x41,x51,x56,x60] [893399379087375672000412551118955, 946007033021506467478621491560532] sub18_21 (by decide +kernel)
  theorem end18_21_49 : Remainder graph18_21.1 s18_21_49 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x15,x21,x27,x30] [] sub18_21 (by decide +kernel)
  theorem end18_21_50 : Remainder graph18_21.1 s18_21_50 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x3,x11,x12,x13,x22,x25,x30] [] sub18_21 (by decide +kernel)
  theorem end18_21_51 : Remainder graph18_21.1 s18_21_51 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x15,x22,x25,x27,x30,x32,x51,x60] [946151871999683390547705184125032] sub18_21 (by decide +kernel)
  theorem end18_21_52 : Remainder graph18_21.1 s18_21_52 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x18,x21,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_53 : Remainder graph18_21.1 s18_21_53 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x18,x21,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_54 : Remainder graph18_21.1 s18_21_54 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_55 : Remainder graph18_21.1 s18_21_55 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x18,x21,x27] [] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_56 : Remainder graph18_21.1 s18_21_56 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x18,x22,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_57 : Remainder graph18_21.1 s18_21_57 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x3,x11,x12,x13,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_58 : Remainder graph18_21.1 s18_21_58 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x3,x6,x11,x12,x15,x18,x21,x32] [] sub18_21 (by decide +kernel)
  theorem end18_21_59 : Remainder graph18_21.1 s18_21_59 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x3,x6,x11,x12,x15,x21,x33] [] sub18_21 (by decide +kernel)
  theorem end18_21_60 : Remainder graph18_21.1 s18_21_60 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x3,x6,x11,x12,x15,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_61 : Remainder graph18_21.1 s18_21_61 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x3,x6,x11,x12,x15,x18,x22,x25,x30] [] sub18_21 (by decide +kernel)
  theorem end18_21_62 : Remainder graph18_21.1 s18_21_62 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x3,x6,x11,x12,x15,x18,x22,x25,x30,x32,x33,x39,x51,x60] [946025602123202552893138253119522, 893525648963856509654979482124322] sub18_21 (by decide +kernel)
  theorem end18_21_63 : Remainder graph18_21.1 s18_21_63 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x3,x6,x11,x12,x15,x18,x22,x25,x30,x32,x33,x52,x57] [893544218065552595069496243683413] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_64 : Remainder graph18_21.1 s18_21_64 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x3,x6,x11,x13,x15,x21,x25,x32,x41,x51,x52,x57,x60] [946151871999683390547705184125034, 893544218065552595069496243683410] sub18_21 (by decide +kernel)
  theorem end18_21_65 : Remainder graph18_21.1 s18_21_65 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x3,x6,x11,x13,x15,x21,x22,x27,x30,x32,x51,x52,x56,x57] [946151871999683390547705184125033, 946007033021506467478621491560531] sub18_21 (by decide +kernel)
  theorem end18_21_66 : Remainder graph18_21.1 s18_21_66 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x3,x6,x11,x13,x15,x18,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_67 : Remainder graph18_21.1 s18_21_67 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x3,x6,x11,x13,x15,x18,x21,x25,x27,x30,x32,x33,x39] [] sub18_21 (by decide +kernel)
  theorem end18_21_68 : Remainder graph18_21.1 s18_21_68 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x3,x6,x12,x13,x18,x21,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_69 : Remainder graph18_21.1 s18_21_69 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x3,x6,x12,x13,x15,x18,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_70 : Remainder graph18_21.1 s18_21_70 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_71 : Remainder graph18_21.1 s18_21_71 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x15,x22] [] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_72 : Remainder graph18_21.1 s18_21_72 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x15,x21,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_73 : Remainder graph18_21.1 s18_21_73 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x12,x13,x15,x21,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_74 : Remainder graph18_21.1 s18_21_74 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x12,x15,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_75 : Remainder graph18_21.1 s18_21_75 18 reps18_21 :=
    close reps18_21 [x9,x0,x1,x2,x3,x11,x12,x13,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_76 : Remainder graph18_21.1 s18_21_76 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_77 : Remainder graph18_21.1 s18_21_77 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x13,x25,x32,x41,x53,x56] [893399379087375672000412551118949] sub18_21 (by decide +kernel)
  theorem end18_21_78 : Remainder graph18_21.1 s18_21_78 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x12,x13,x15,x21,x22,x27,x32,x33,x39,x41,x51,x56,x60] [893525648963856509654979482124336, 893399379087375672000412551118951] sub18_21 (by decide +kernel)
  theorem end18_21_79 : Remainder graph18_21.1 s18_21_79 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x12,x13,x25,x27,x30,x32,x39,x41,x51,x56,x60] [893525648963856509654979482124343, 946125875258194314287095617159234] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_80 : Remainder graph18_21.1 s18_21_80 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x13,x15,x25,x27,x30,x33,x39,x41,x51,x52,x60] [893406806727168662846505356525582, 946125875258194314287095617159235] sub18_21 (by decide +kernel)
  theorem end18_21_81 : Remainder graph18_21.1 s18_21_81 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x27,x33,x41,x51,x52] [946125875258194314287095617159233] sub18_21 (by decide +kernel)
  theorem end18_21_82 : Remainder graph18_21.1 s18_21_82 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x13] [] sub18_21 (by decide +kernel)
  theorem end18_21_83 : Remainder graph18_21.1 s18_21_83 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x12,x13,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_84 : Remainder graph18_21.1 s18_21_84 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x13,x18,x22,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_85 : Remainder graph18_21.1 s18_21_85 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x12,x13,x18,x21,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_86 : Remainder graph18_21.1 s18_21_86 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x12,x13,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_87 : Remainder graph18_21.1 s18_21_87 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x12,x25] [] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_88 : Remainder graph18_21.1 s18_21_88 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x12,x15,x18,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_89 : Remainder graph18_21.1 s18_21_89 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x12,x15,x21,x22,x25,x30,x33,x39,x51,x60] [893406806727168662846505356525580, 946125875258194314287095617159230] sub18_21 (by decide +kernel)
  theorem end18_21_90 : Remainder graph18_21.1 s18_21_90 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x12,x15,x18,x21,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_91 : Remainder graph18_21.1 s18_21_91 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x15,x22,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_92 : Remainder graph18_21.1 s18_21_92 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x12,x15,x21,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_93 : Remainder graph18_21.1 s18_21_93 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x12,x15,x18,x22,x25,x30,x39,x51,x60] [893518221324063518808886676717598] sub18_21 (by decide +kernel)
  theorem end18_21_94 : Remainder graph18_21.1 s18_21_94 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x12,x22,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_95 : Remainder graph18_21.1 s18_21_95 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x12,x15,x18,x22,x25,x30,x32,x33,x39,x41,x52,x56] [893525648963856509654979482124334, 893518221324063518808886676717591] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_96 : Remainder graph18_21.1 s18_21_96 18 reps18_21 :=
    close reps18_21 [x9,x0,x1,x2,x3,x11,x13,x15,x18,x21,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_97 : Remainder graph18_21.1 s18_21_97 18 reps18_21 :=
    close reps18_21 [x9,x0,x1,x2,x3,x11,x13,x15,x21,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_98 : Remainder graph18_21.1 s18_21_98 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x15,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_99 : Remainder graph18_21.1 s18_21_99 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x13,x15,x18,x21,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_100 : Remainder graph18_21.1 s18_21_100 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x11,x13,x15,x21,x22,x30,x32,x41,x51,x52,x56] [893417948189071757414929312677966, 893525648963856509654979482124327] sub18_21 (by decide +kernel)
  theorem end18_21_101 : Remainder graph18_21.1 s18_21_101 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x13,x15,x18,x21,x25,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_102 : Remainder graph18_21.1 s18_21_102 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x13,x15,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_103 : Remainder graph18_21.1 s18_21_103 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x11,x13,x15,x18,x21,x25,x27,x30,x32,x33,x41,x52] [893525648963856509654979482124333] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_104 : Remainder graph18_21.1 s18_21_104 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x12,x13,x18,x21,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_105 : Remainder graph18_21.1 s18_21_105 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x12,x13,x15,x18,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_106 : Remainder graph18_21.1 s18_21_106 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x2,x3,x12,x15,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_107 : Remainder graph18_21.1 s18_21_107 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x12,x13,x15,x18,x21,x22,x25,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_108 : Remainder graph18_21.1 s18_21_108 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x12,x13,x18,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_109 : Remainder graph18_21.1 s18_21_109 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x2,x6,x12,x13,x15,x18,x21,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_110 : Remainder graph18_21.1 s18_21_110 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x11,x12,x13,x25,x30] [] sub18_21 (by decide +kernel)
  theorem end18_21_111 : Remainder graph18_21.1 s18_21_111 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x3,x11,x12,x13,x25,x30] [] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_112 : Remainder graph18_21.1 s18_21_112 18 reps18_21 :=
    close reps18_21 [x9,x0,x1,x2,x3,x11,x12,x13,x25,x32,x33,x39,x41,x51,x53,x56,x60] [893399379087375672000412551118956, 893399379087375672000412551118948] sub18_21 (by decide +kernel)
  theorem end18_21_113 : Remainder graph18_21.1 s18_21_113 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x11,x12,x13,x25,x30] [] sub18_21 (by decide +kernel)
  theorem end18_21_114 : Remainder graph18_21.1 s18_21_114 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x3,x11,x15,x25,x30] [] sub18_21 (by decide +kernel)
  theorem end18_21_115 : Remainder graph18_21.1 s18_21_115 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x3,x11,x12,x13,x25,x30] [] sub18_21 (by decide +kernel)
  theorem end18_21_116 : Remainder graph18_21.1 s18_21_116 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x3,x11,x15,x25,x30] [] sub18_21 (by decide +kernel)
  theorem end18_21_117 : Remainder graph18_21.1 s18_21_117 18 reps18_21 :=
    close reps18_21 [x9,x0,x1,x2,x3,x11,x12,x13,x25,x32,x39,x53,x56] [893399379087375672000412551118946] sub18_21 (by decide +kernel)
  theorem end18_21_118 : Remainder graph18_21.1 s18_21_118 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x3,x11,x12,x13,x18,x21,x22,x25,x32,x39,x51,x53,x56] [893518221324063518808886676717587, 946033029762995543343406896119818] sub18_21 (by decide +kernel)
  theorem end18_21_119 : Remainder graph18_21.1 s18_21_119 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x11,x12,x13,x25,x32,x39,x52,x56] [893518221324063518808886676717593] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_120 : Remainder graph18_21.1 s18_21_120 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x3,x11,x12,x13,x18,x25,x30,x32,x33,x39,x51,x52,x53,x56] [893518221324063518808886676717588, 946033029762995543343406896119819] sub18_21 (by decide +kernel)
  theorem end18_21_121 : Remainder graph18_21.1 s18_21_121 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x3,x11,x12,x13,x25,x30,x32,x33,x39,x51,x52,x56] [893518221324063518808886676717594, 893544218065552595069496243683422] sub18_21 (by decide +kernel)
  theorem end18_21_122 : Remainder graph18_21.1 s18_21_122 18 reps18_21 :=
    close reps18_21 [x9,x0,x1,x2,x3,x11,x12,x15,x21,x25,x30,x39,x51,x57] [946151871999683390547705184125037] sub18_21 (by decide +kernel)
  theorem end18_21_123 : Remainder graph18_21.1 s18_21_123 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x11,x12,x15,x18,x21,x22,x30,x41,x51,x57] [893544218065552595069496243683424] sub18_21 (by decide +kernel)
  theorem end18_21_124 : Remainder graph18_21.1 s18_21_124 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x3,x11,x15,x25,x30] [] sub18_21 (by decide +kernel)
  theorem end18_21_125 : Remainder graph18_21.1 s18_21_125 18 reps18_21 :=
    close reps18_21 [x12,x0,x1,x2,x3,x7,x11,x15,x18,x22,x25,x30,x32,x33,x39,x41,x51] [946151871999683390547705184125027] sub18_21 (by decide +kernel)
  theorem end18_21_126 : Remainder graph18_21.1 s18_21_126 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x3,x11,x12,x15,x22,x25,x30] [] sub18_21 (by decide +kernel)
  theorem end18_21_127 : Remainder graph18_21.1 s18_21_127 18 reps18_21 :=
    close reps18_21 [x12,x0,x1,x2,x3,x7,x11,x15,x18,x22,x25,x30,x32,x33,x39,x41,x51,x56] [893536790425759604619227600683068, 893536790425759604619227600683072, 893544218065552595069496243683420] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_128 : Remainder graph18_21.1 s18_21_128 18 reps18_21 :=
    close reps18_21 [x9,x0,x1,x2,x3,x11,x13,x15,x21,x22,x25,x30] [] sub18_21 (by decide +kernel)
  theorem end18_21_129 : Remainder graph18_21.1 s18_21_129 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x3,x11,x13,x15,x18,x21,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_130 : Remainder graph18_21.1 s18_21_130 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x3,x11,x15,x25,x30] [] sub18_21 (by decide +kernel)
  theorem end18_21_131 : Remainder graph18_21.1 s18_21_131 18 reps18_21 :=
    close reps18_21 [x15,x0,x1,x2,x3,x7,x11,x13,x18,x21,x25,x27,x30,x32,x33,x39,x41] [] sub18_21 (by decide +kernel)
  theorem end18_21_132 : Remainder graph18_21.1 s18_21_132 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x3,x11,x13,x15,x21,x25,x30,x41,x51,x57] [946014460661299458324714296967183] sub18_21 (by decide +kernel)
  theorem end18_21_133 : Remainder graph18_21.1 s18_21_133 18 reps18_21 :=
    close reps18_21 [x21,x0,x1,x2,x3,x7,x11,x13,x15,x18,x25,x27,x30,x32,x33,x39,x41,x51,x56] [893536790425759604619227600683067, 893536790425759604619227600683071, 893544218065552595069496243683421, 893417948189071757414929312677967] sub18_21 (by decide +kernel)
  theorem end18_21_134 : Remainder graph18_21.1 s18_21_134 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x12,x13,x15,x18,x21,x22,x25,x27,x32,x52,x56] [893417948189071757414929312677965] sub18_21 (by decide +kernel)
  theorem end18_21_135 : Remainder graph18_21.1 s18_21_135 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x12,x13,x15,x18,x21,x22,x25,x27,x32,x52,x56] [893417948189071757414929312677969, 893518221324063518808886676717589] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_136 : Remainder graph18_21.1 s18_21_136 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x12,x13,x15,x18,x21,x22,x25,x27,x33,x39,x51,x52,x56] [893518221324063518808886676717601, 946033029762995543343406896119821] sub18_21 (by decide +kernel)
  theorem end18_21_137 : Remainder graph18_21.1 s18_21_137 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x12,x13,x15,x18,x21,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_138 : Remainder graph18_21.1 s18_21_138 18 reps18_21 :=
    close reps18_21 [x12,x0,x1,x2,x3,x7,x13,x15,x18,x21,x22,x25,x27,x32,x33,x39,x51,x56] [893417948189071757414929312677964, 893536790425759604619227600683069, 893417948189071757414929312677963, 893399379087375672000412551118950] sub18_21 (by decide +kernel)
  theorem end18_21_139 : Remainder graph18_21.1 s18_21_139 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x12,x13,x15,x18,x21,x22,x27,x32,x39,x51,x56] [946014460661299458324714296967184, 893518221324063518808886676717600, 946033029762995543343406896119817] sub18_21 (by decide +kernel)
  theorem end18_21_140 : Remainder graph18_21.1 s18_21_140 18 reps18_21 :=
    close reps18_21 [x12,x0,x1,x2,x3,x7,x13,x15,x18,x21,x22,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_141 : Remainder graph18_21.1 s18_21_141 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x11,x12,x13,x15,x27,x30] [] sub18_21 (by decide +kernel)
  theorem end18_21_142 : Remainder graph18_21.1 s18_21_142 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x6,x11,x12,x15,x21] [] sub18_21 (by decide +kernel)
  theorem end18_21_143 : Remainder graph18_21.1 s18_21_143 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x6,x11,x12,x13,x15,x22,x27,x30,x32,x52,x57] [893544218065552595069496243683425] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_144 : Remainder graph18_21.1 s18_21_144 18 reps18_21 :=
    close reps18_21 [x22,x0,x1,x2,x6,x7,x11,x12,x13,x15,x25,x27,x30,x32,x33,x39,x41,x51,x53,x56,x60] [946144444359890400097436541124639, 946144444359890400097436541124637, 946025602123202552893138253119537, 893544218065552595069496243683414] sub18_21 (by decide +kernel)
  theorem end18_21_145 : Remainder graph18_21.1 s18_21_145 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x6,x11,x12,x13,x15,x22,x25,x27,x30,x32,x33] [] sub18_21 (by decide +kernel)
  theorem end18_21_146 : Remainder graph18_21.1 s18_21_146 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x11,x12,x13,x18,x21,x30,x32,x39,x41,x51,x52,x53,x56] [946025602123202552893138253119544, 893544218065552595069496243683416] sub18_21 (by decide +kernel)
  theorem end18_21_147 : Remainder graph18_21.1 s18_21_147 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x6,x11,x12,x13,x18,x21,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_148 : Remainder graph18_21.1 s18_21_148 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x11,x12,x13,x18,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_149 : Remainder graph18_21.1 s18_21_149 18 reps18_21 :=
    close reps18_21 [x12,x0,x1,x2,x6,x7,x11,x13,x18,x22,x25,x27,x30,x32,x33,x39,x52] [946025602123202552893138253119538] sub18_21 (by decide +kernel)
  theorem end18_21_150 : Remainder graph18_21.1 s18_21_150 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x6,x11,x12,x13,x18,x22,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_151 : Remainder graph18_21.1 s18_21_151 18 reps18_21 :=
    close reps18_21 [x7,x0,x1,x2,x6,x11,x12,x13,x18,x22] [] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_152 : Remainder graph18_21.1 s18_21_152 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x6,x7,x11,x13,x15,x18,x21,x22,x25,x32,x41,x51] [893536790425759604619227600683080] sub18_21 (by decide +kernel)
  theorem end18_21_153 : Remainder graph18_21.1 s18_21_153 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x6,x7,x11,x13,x15,x18,x21,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_154 : Remainder graph18_21.1 s18_21_154 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x6,x7,x11,x13,x15,x18,x21,x22,x25,x30,x32,x33] [] sub18_21 (by decide +kernel)
  theorem end18_21_155 : Remainder graph18_21.1 s18_21_155 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x6,x7,x11,x13,x15,x18,x21,x22,x27,x30,x32,x33,x39] [] sub18_21 (by decide +kernel)
  theorem end18_21_156 : Remainder graph18_21.1 s18_21_156 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x6,x7,x11,x13,x15,x18,x21,x22,x27,x32,x39,x56] [946133302897987305133188422565962] sub18_21 (by decide +kernel)
  theorem end18_21_157 : Remainder graph18_21.1 s18_21_157 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x6,x7,x11,x13,x15,x18,x21,x22,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_158 : Remainder graph18_21.1 s18_21_158 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x6,x7,x12,x13,x15,x18,x21,x22,x25,x27,x30,x32,x39,x41,x52,x56,x60] [946144444359890400097436541124635, 946025602123202552893138253119540, 946025602123202552893138253119539] sub18_21 (by decide +kernel)
  theorem end18_21_159 : Remainder graph18_21.1 s18_21_159 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x6,x7,x12,x13,x15,x18,x21,x22,x25,x27,x32] [] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_160 : Remainder graph18_21.1 s18_21_160 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x6,x7,x12,x13,x15,x18,x21,x22,x25,x27,x32,x39,x41,x51,x56] [946025602123202552893138253119535, 946125875258194314287095617159241] sub18_21 (by decide +kernel)
  theorem end18_21_161 : Remainder graph18_21.1 s18_21_161 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x6,x7,x12,x13,x15,x18,x21,x22,x25,x27,x32] [] sub18_21 (by decide +kernel)
  theorem end18_21_162 : Remainder graph18_21.1 s18_21_162 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x6,x7,x12,x13,x15,x18,x21,x22,x25,x27,x30,x33,x39,x51,x52] [946144444359890400097436541124636, 946025602123202552893138253119542] sub18_21 (by decide +kernel)
  theorem end18_21_163 : Remainder graph18_21.1 s18_21_163 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x6,x7,x12,x13,x15,x18,x21,x22,x25,x30,x33,x51,x52] [946025602123202552893138253119541] sub18_21 (by decide +kernel)
  theorem end18_21_164 : Remainder graph18_21.1 s18_21_164 18 reps18_21 :=
    close reps18_21 [x0,x1,x2,x6,x7,x12,x13,x15,x18,x21,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_165 : Remainder graph18_21.1 s18_21_165 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x3,x11,x12,x13,x15,x21,x22,x30,x32,x52,x57] [946025602123202552893138253119528] sub18_21 (by decide +kernel)
  theorem end18_21_166 : Remainder graph18_21.1 s18_21_166 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x6,x7,x11,x12,x13,x15,x21,x25,x27,x30,x32,x33,x39,x41,x51,x56,x60] [946144444359890400097436541124632, 946144444359890400097436541124630, 946025602123202552893138253119529] sub18_21 (by decide +kernel)
  theorem end18_21_167 : Remainder graph18_21.1 s18_21_167 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x6,x7,x11,x12,x13,x15,x21,x25,x27,x30,x32,x33,x39,x56] [946133302897987305133188422565968] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_168 : Remainder graph18_21.1 s18_21_168 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x6,x7,x11,x12,x13,x18,x22,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_169 : Remainder graph18_21.1 s18_21_169 18 reps18_21 :=
    close reps18_21 [x6,x0,x1,x3,x11,x12,x13,x18,x21,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_170 : Remainder graph18_21.1 s18_21_170 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x6,x11,x12,x13,x18,x21,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_171 : Remainder graph18_21.1 s18_21_171 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x6,x7,x11,x12,x13,x18,x21,x25,x27,x30,x32,x33,x39,x51,x52] [946025602123202552893138253119530, 946125875258194314287095617159239] sub18_21 (by decide +kernel)
  theorem end18_21_172 : Remainder graph18_21.1 s18_21_172 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x6,x7,x11,x12,x13,x18,x21,x25,x27,x30,x33,x51,x52] [946125875258194314287095617159238] sub18_21 (by decide +kernel)
  theorem end18_21_173 : Remainder graph18_21.1 s18_21_173 18 reps18_21 :=
    close reps18_21 [x3,x0,x1,x6,x7,x11,x12,x13,x18,x21,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_174 : Remainder graph18_21.1 s18_21_174 18 reps18_21 :=
    close reps18_21 [x0,x1,x3,x6,x11,x15,x22,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_175 : Remainder graph18_21.1 s18_21_175 18 reps18_21 :=
    close reps18_21 [x0,x1,x3,x6,x11,x12,x15,x18,x21,x22,x25,x30,x32,x33] [] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_176 : Remainder graph18_21.1 s18_21_176 18 reps18_21 :=
    close reps18_21 [x0,x1,x3,x6,x11,x12,x15,x18,x21,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_177 : Remainder graph18_21.1 s18_21_177 18 reps18_21 :=
    close reps18_21 [x0,x1,x3,x6,x11,x12,x15,x18,x21,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_178 : Remainder graph18_21.1 s18_21_178 18 reps18_21 :=
    close reps18_21 [x0,x1,x3,x6,x7,x12,x13,x15,x18,x21,x22,x25,x27,x32,x33] [] sub18_21 (by decide +kernel)
  theorem end18_21_179 : Remainder graph18_21.1 s18_21_179 18 reps18_21 :=
    close reps18_21 [x0,x1,x3,x6,x7,x12,x13,x15,x18,x21,x22,x25,x27,x32,x33,x39] [] sub18_21 (by decide +kernel)
  theorem end18_21_180 : Remainder graph18_21.1 s18_21_180 18 reps18_21 :=
    close reps18_21 [x0,x1,x3,x6,x7,x12,x13,x15,x18,x21,x22,x25,x27,x30,x33] [] sub18_21 (by decide +kernel)
  theorem end18_21_181 : Remainder graph18_21.1 s18_21_181 18 reps18_21 :=
    close reps18_21 [x0,x1,x3,x6,x7,x12,x13,x15,x18,x21,x22,x25,x27,x30,x32,x33,x41,x51,x52] [946025602123202552893138253119532, 946007033021506467478621491560538, 946125875258194314287095617159237] sub18_21 (by decide +kernel)
  theorem end18_21_182 : Remainder graph18_21.1 s18_21_182 18 reps18_21 :=
    close reps18_21 [x0,x1,x3,x6,x7,x12,x13,x15,x18,x21,x22,x25,x27,x30,x32,x33,x41,x51,x52] [946025602123202552893138253119531, 946007033021506467478621491560543, 946007033021506467478621491560539, 946125875258194314287095617159236] sub18_21 (by decide +kernel)
  theorem end18_21_183 : Remainder graph18_21.1 s18_21_183 18 reps18_21 :=
    close reps18_21 [x0,x1,x3,x6,x7,x12,x13,x15,x18,x21,x27] [] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_184 : Remainder graph18_21.1 s18_21_184 18 reps18_21 :=
    close reps18_21 [x6,x0,x2,x3,x7,x11,x12,x13,x15,x21,x22,x25,x27,x41,x51,x52,x53] [893544218065552595069496243683415, 946007033021506467478621491560535] sub18_21 (by decide +kernel)
  theorem end18_21_185 : Remainder graph18_21.1 s18_21_185 18 reps18_21 :=
    close reps18_21 [x6,x0,x2,x3,x11,x12,x13,x15,x21,x22,x25,x41,x51,x53] [893525648963856509654979482124325] sub18_21 (by decide +kernel)
  theorem end18_21_186 : Remainder graph18_21.1 s18_21_186 18 reps18_21 :=
    close reps18_21 [x3,x0,x2,x6,x7,x11,x12,x13,x15,x22,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_187 : Remainder graph18_21.1 s18_21_187 18 reps18_21 :=
    close reps18_21 [x3,x0,x2,x6,x7,x11,x12,x13,x15,x21,x22,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_188 : Remainder graph18_21.1 s18_21_188 18 reps18_21 :=
    close reps18_21 [x3,x0,x2,x6,x7,x11,x12,x13,x15,x21,x22,x25,x27,x32,x39,x53,x56] [893525648963856509654979482124324, 893525648963856509654979482124345, 893525648963856509654979482124323, 893518221324063518808886676717585] sub18_21 (by decide +kernel)
  theorem end18_21_189 : Remainder graph18_21.1 s18_21_189 18 reps18_21 :=
    close reps18_21 [x6,x0,x2,x3,x11,x12,x13,x18,x21,x22] [] sub18_21 (by decide +kernel)
  theorem end18_21_190 : Remainder graph18_21.1 s18_21_190 18 reps18_21 :=
    close reps18_21 [x3,x0,x2,x6,x7,x11,x12,x13,x18,x22,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_191 : Remainder graph18_21.1 s18_21_191 18 reps18_21 :=
    close reps18_21 [x3,x0,x2,x6,x7,x11,x12,x13,x18,x21,x22,x25,x27] [] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_192 : Remainder graph18_21.1 s18_21_192 18 reps18_21 :=
    close reps18_21 [x0,x2,x3,x6,x11,x12,x15,x21,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_193 : Remainder graph18_21.1 s18_21_193 18 reps18_21 :=
    close reps18_21 [x0,x2,x3,x6,x11,x12,x15,x22,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_194 : Remainder graph18_21.1 s18_21_194 18 reps18_21 :=
    close reps18_21 [x0,x2,x3,x6,x11,x12,x15,x21,x22,x25,x30,x33] [] sub18_21 (by decide +kernel)
  theorem end18_21_195 : Remainder graph18_21.1 s18_21_195 18 reps18_21 :=
    close reps18_21 [x0,x2,x3,x6,x7,x11,x13,x15,x21,x22,x25,x27,x32,x39,x53,x56] [893518221324063518808886676717586] sub18_21 (by decide +kernel)
  theorem end18_21_196 : Remainder graph18_21.1 s18_21_196 18 reps18_21 :=
    close reps18_21 [x0,x2,x3,x6,x7,x11,x13,x15,x21,x25,x27,x32,x41] [] sub18_21 (by decide +kernel)
  theorem end18_21_197 : Remainder graph18_21.1 s18_21_197 18 reps18_21 :=
    close reps18_21 [x0,x2,x3,x6,x7,x11,x13,x15,x21,x22,x25,x27,x30,x32,x41,x51] [946007033021506467478621491560537] sub18_21 (by decide +kernel)
  theorem end18_21_198 : Remainder graph18_21.1 s18_21_198 18 reps18_21 :=
    close reps18_21 [x9,x1,x2,x3,x6,x11,x12,x13,x15,x18,x21,x22,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_199 : Remainder graph18_21.1 s18_21_199 18 reps18_21 :=
    close reps18_21 [x3,x1,x2,x6,x7,x11,x12,x13,x15,x18,x21,x22,x25,x39,x53,x56] [893525648963856509654979482124326] sub18_21 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_21_200 : Remainder graph18_21.1 s18_21_200 18 reps18_21 :=
    close reps18_21 [x9,x1,x2,x3,x6,x11,x12,x13,x15,x18,x21,x22,x27] [] sub18_21 (by decide +kernel)
  theorem end18_21_201 : Remainder graph18_21.1 s18_21_201 18 reps18_21 :=
    close reps18_21 [x3,x1,x2,x6,x7,x11,x12,x13,x15,x18,x21,x22,x27,x32,x39,x51,x56] [893525648963856509654979482124346, 946025602123202552893138253119546] sub18_21 (by decide +kernel)
  theorem end18_21_202 : Remainder graph18_21.1 s18_21_202 18 reps18_21 :=
    close reps18_21 [x3,x1,x2,x6,x7,x11,x12,x13,x15,x18,x21,x25] [] sub18_21 (by decide +kernel)
  theorem end18_21_203 : Remainder graph18_21.1 s18_21_203 18 reps18_21 :=
    close reps18_21 [x9,x1,x2,x3,x6,x11,x12,x13,x15,x18,x22,x25] [] sub18_21 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_21_0 : Remainder graph18_21.1 s18_21_204 18 reps18_21 := by
    apply branch18_21_0
    unfold kids18_21_0
    exact List.forall_mem_cons.mpr ⟨end18_21_0,List.forall_mem_cons.mpr ⟨end18_21_1,List.forall_mem_cons.mpr ⟨end18_21_2,List.forall_mem_cons.mpr ⟨end18_21_3,List.forall_mem_cons.mpr ⟨end18_21_4,List.forall_mem_cons.mpr ⟨end18_21_5,List.forall_mem_cons.mpr ⟨end18_21_6,List.forall_mem_cons.mpr ⟨end18_21_7,List.forall_mem_cons.mpr ⟨end18_21_8,List.forall_mem_cons.mpr ⟨end18_21_9,List.forall_mem_cons.mpr ⟨end18_21_10,List.forall_mem_cons.mpr ⟨end18_21_11,List.forall_mem_cons.mpr ⟨end18_21_12,List.forall_mem_cons.mpr ⟨end18_21_13,List.forall_mem_cons.mpr ⟨end18_21_14,List.forall_mem_cons.mpr ⟨end18_21_15,List.forall_mem_cons.mpr ⟨end18_21_16,List.forall_mem_cons.mpr ⟨end18_21_17,List.forall_mem_cons.mpr ⟨end18_21_18,List.forall_mem_cons.mpr ⟨end18_21_19,List.forall_mem_cons.mpr ⟨end18_21_20,List.forall_mem_cons.mpr ⟨end18_21_21,List.forall_mem_cons.mpr ⟨end18_21_22,List.forall_mem_cons.mpr ⟨end18_21_23,List.forall_mem_cons.mpr ⟨end18_21_24,List.forall_mem_cons.mpr ⟨end18_21_25,List.forall_mem_cons.mpr ⟨end18_21_26,List.forall_mem_cons.mpr ⟨end18_21_27,List.forall_mem_cons.mpr ⟨end18_21_28,List.forall_mem_cons.mpr ⟨end18_21_29,List.forall_mem_cons.mpr ⟨end18_21_30,List.forall_mem_cons.mpr ⟨end18_21_31,List.forall_mem_cons.mpr ⟨end18_21_32,List.forall_mem_cons.mpr ⟨end18_21_33,List.forall_mem_cons.mpr ⟨end18_21_34,List.forall_mem_cons.mpr ⟨end18_21_35,List.forall_mem_cons.mpr ⟨end18_21_36,List.forall_mem_cons.mpr ⟨end18_21_37,List.forall_mem_cons.mpr ⟨end18_21_38,List.forall_mem_cons.mpr ⟨end18_21_39,List.forall_mem_cons.mpr ⟨end18_21_40,List.forall_mem_cons.mpr ⟨end18_21_41,List.forall_mem_cons.mpr ⟨end18_21_42,List.forall_mem_cons.mpr ⟨end18_21_43,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_21_1 : Remainder graph18_21.1 s18_21_205 18 reps18_21 := by
    apply branch18_21_1
    unfold kids18_21_1
    exact List.forall_mem_cons.mpr ⟨end18_21_44,List.forall_mem_cons.mpr ⟨end18_21_45,List.forall_mem_cons.mpr ⟨end18_21_46,List.forall_mem_cons.mpr ⟨end18_21_47,List.forall_mem_cons.mpr ⟨end18_21_48,List.forall_mem_cons.mpr ⟨end18_21_49,List.forall_mem_cons.mpr ⟨end18_21_50,List.forall_mem_cons.mpr ⟨end18_21_51,List.forall_mem_cons.mpr ⟨end18_21_52,List.forall_mem_cons.mpr ⟨end18_21_53,List.forall_mem_cons.mpr ⟨end18_21_54,List.forall_mem_cons.mpr ⟨end18_21_55,List.forall_mem_cons.mpr ⟨end18_21_56,List.forall_mem_cons.mpr ⟨end18_21_57,List.forall_mem_cons.mpr ⟨end18_21_58,List.forall_mem_cons.mpr ⟨end18_21_59,List.forall_mem_cons.mpr ⟨end18_21_60,List.forall_mem_cons.mpr ⟨end18_21_61,List.forall_mem_cons.mpr ⟨end18_21_62,List.forall_mem_cons.mpr ⟨end18_21_63,List.forall_mem_cons.mpr ⟨end18_21_64,List.forall_mem_cons.mpr ⟨end18_21_65,List.forall_mem_cons.mpr ⟨end18_21_66,List.forall_mem_cons.mpr ⟨end18_21_67,List.forall_mem_cons.mpr ⟨end18_21_68,List.forall_mem_cons.mpr ⟨end18_21_69,List.forall_mem_cons.mpr ⟨end18_21_70,List.forall_mem_cons.mpr ⟨end18_21_71,List.forall_mem_cons.mpr ⟨end18_21_72,List.forall_mem_cons.mpr ⟨end18_21_73,List.forall_mem_cons.mpr ⟨end18_21_74,List.forall_mem_cons.mpr ⟨end18_21_75,List.forall_mem_cons.mpr ⟨end18_21_76,List.forall_mem_cons.mpr ⟨end18_21_77,List.forall_mem_cons.mpr ⟨end18_21_78,List.forall_mem_cons.mpr ⟨end18_21_79,List.forall_mem_cons.mpr ⟨end18_21_80,List.forall_mem_cons.mpr ⟨end18_21_81,List.forall_mem_cons.mpr ⟨end18_21_82,List.forall_mem_cons.mpr ⟨end18_21_83,List.forall_mem_cons.mpr ⟨end18_21_84,List.forall_mem_cons.mpr ⟨end18_21_85,List.forall_mem_cons.mpr ⟨end18_21_86,List.forall_mem_cons.mpr ⟨end18_21_87,List.forall_mem_cons.mpr ⟨end18_21_88,List.forall_mem_cons.mpr ⟨end18_21_89,List.forall_mem_cons.mpr ⟨end18_21_90,List.forall_mem_cons.mpr ⟨end18_21_91,List.forall_mem_cons.mpr ⟨end18_21_92,List.forall_mem_cons.mpr ⟨end18_21_93,List.forall_mem_cons.mpr ⟨end18_21_94,List.forall_mem_cons.mpr ⟨end18_21_95,List.forall_mem_cons.mpr ⟨end18_21_96,List.forall_mem_cons.mpr ⟨end18_21_97,List.forall_mem_cons.mpr ⟨end18_21_98,List.forall_mem_cons.mpr ⟨end18_21_99,List.forall_mem_cons.mpr ⟨end18_21_100,List.forall_mem_cons.mpr ⟨end18_21_101,List.forall_mem_cons.mpr ⟨end18_21_102,List.forall_mem_cons.mpr ⟨end18_21_103,List.forall_mem_cons.mpr ⟨end18_21_104,List.forall_mem_cons.mpr ⟨end18_21_105,List.forall_mem_cons.mpr ⟨end18_21_106,List.forall_mem_cons.mpr ⟨end18_21_107,List.forall_mem_cons.mpr ⟨end18_21_108,List.forall_mem_cons.mpr ⟨end18_21_109,List.forall_mem_cons.mpr ⟨end18_21_110,List.forall_mem_cons.mpr ⟨end18_21_111,List.forall_mem_cons.mpr ⟨end18_21_112,List.forall_mem_cons.mpr ⟨end18_21_113,List.forall_mem_cons.mpr ⟨end18_21_114,List.forall_mem_cons.mpr ⟨end18_21_115,List.forall_mem_cons.mpr ⟨end18_21_116,List.forall_mem_cons.mpr ⟨end18_21_117,List.forall_mem_cons.mpr ⟨end18_21_118,List.forall_mem_cons.mpr ⟨end18_21_119,List.forall_mem_cons.mpr ⟨end18_21_120,List.forall_mem_cons.mpr ⟨end18_21_121,List.forall_mem_cons.mpr ⟨end18_21_122,List.forall_mem_cons.mpr ⟨end18_21_123,List.forall_mem_cons.mpr ⟨end18_21_124,List.forall_mem_cons.mpr ⟨end18_21_125,List.forall_mem_cons.mpr ⟨end18_21_126,List.forall_mem_cons.mpr ⟨end18_21_127,List.forall_mem_cons.mpr ⟨end18_21_128,List.forall_mem_cons.mpr ⟨end18_21_129,List.forall_mem_cons.mpr ⟨end18_21_130,List.forall_mem_cons.mpr ⟨end18_21_131,List.forall_mem_cons.mpr ⟨end18_21_132,List.forall_mem_cons.mpr ⟨end18_21_133,List.forall_mem_cons.mpr ⟨end18_21_134,List.forall_mem_cons.mpr ⟨end18_21_135,List.forall_mem_cons.mpr ⟨end18_21_136,List.forall_mem_cons.mpr ⟨end18_21_137,List.forall_mem_cons.mpr ⟨end18_21_138,List.forall_mem_cons.mpr ⟨end18_21_139,List.forall_mem_cons.mpr ⟨end18_21_140,List.forall_mem_cons.mpr ⟨end18_21_141,List.forall_mem_cons.mpr ⟨end18_21_142,List.forall_mem_cons.mpr ⟨end18_21_143,List.forall_mem_cons.mpr ⟨end18_21_144,List.forall_mem_cons.mpr ⟨end18_21_145,List.forall_mem_cons.mpr ⟨end18_21_146,List.forall_mem_cons.mpr ⟨end18_21_147,List.forall_mem_cons.mpr ⟨end18_21_148,List.forall_mem_cons.mpr ⟨end18_21_149,List.forall_mem_cons.mpr ⟨end18_21_150,List.forall_mem_cons.mpr ⟨end18_21_151,List.forall_mem_cons.mpr ⟨end18_21_152,List.forall_mem_cons.mpr ⟨end18_21_153,List.forall_mem_cons.mpr ⟨end18_21_154,List.forall_mem_cons.mpr ⟨end18_21_155,List.forall_mem_cons.mpr ⟨end18_21_156,List.forall_mem_cons.mpr ⟨end18_21_157,List.forall_mem_cons.mpr ⟨end18_21_158,List.forall_mem_cons.mpr ⟨end18_21_159,List.forall_mem_cons.mpr ⟨end18_21_160,List.forall_mem_cons.mpr ⟨end18_21_161,List.forall_mem_cons.mpr ⟨end18_21_162,List.forall_mem_cons.mpr ⟨end18_21_163,List.forall_mem_cons.mpr ⟨end18_21_164,List.forall_mem_cons.mpr ⟨end18_21_165,List.forall_mem_cons.mpr ⟨end18_21_166,List.forall_mem_cons.mpr ⟨end18_21_167,List.forall_mem_cons.mpr ⟨end18_21_168,List.forall_mem_cons.mpr ⟨end18_21_169,List.forall_mem_cons.mpr ⟨end18_21_170,List.forall_mem_cons.mpr ⟨end18_21_171,List.forall_mem_cons.mpr ⟨end18_21_172,List.forall_mem_cons.mpr ⟨end18_21_173,List.forall_mem_cons.mpr ⟨end18_21_174,List.forall_mem_cons.mpr ⟨end18_21_175,List.forall_mem_cons.mpr ⟨end18_21_176,List.forall_mem_cons.mpr ⟨end18_21_177,List.forall_mem_cons.mpr ⟨end18_21_178,List.forall_mem_cons.mpr ⟨end18_21_179,List.forall_mem_cons.mpr ⟨end18_21_180,List.forall_mem_cons.mpr ⟨end18_21_181,List.forall_mem_cons.mpr ⟨end18_21_182,List.forall_mem_cons.mpr ⟨end18_21_183,List.forall_mem_cons.mpr ⟨end18_21_184,List.forall_mem_cons.mpr ⟨end18_21_185,List.forall_mem_cons.mpr ⟨end18_21_186,List.forall_mem_cons.mpr ⟨end18_21_187,List.forall_mem_cons.mpr ⟨end18_21_188,List.forall_mem_cons.mpr ⟨end18_21_189,List.forall_mem_cons.mpr ⟨end18_21_190,List.forall_mem_cons.mpr ⟨end18_21_191,List.forall_mem_cons.mpr ⟨end18_21_192,List.forall_mem_cons.mpr ⟨end18_21_193,List.forall_mem_cons.mpr ⟨end18_21_194,List.forall_mem_cons.mpr ⟨end18_21_195,List.forall_mem_cons.mpr ⟨end18_21_196,List.forall_mem_cons.mpr ⟨end18_21_197,List.forall_mem_cons.mpr ⟨end18_21_198,List.forall_mem_cons.mpr ⟨end18_21_199,List.forall_mem_cons.mpr ⟨end18_21_200,List.forall_mem_cons.mpr ⟨end18_21_201,List.forall_mem_cons.mpr ⟨end18_21_202,List.forall_mem_cons.mpr ⟨end18_21_203,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_21_2 : Remainder graph18_21.1 s18_21_206 18 reps18_21 := by
    apply branch18_21_2
    unfold kids18_21_2
    exact List.forall_mem_cons.mpr ⟨joined18_21_0,List.forall_mem_cons.mpr ⟨joined18_21_1,(by simp)⟩⟩
end
theorem checked18_21 : Pack.Checked graph18_21.1 18 reps18_21 :=
  Orchard.Stage.finish joined18_21_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_21LLL : passes 18 (((reps18_21.take 66).take 33).take 16) = true := by decide +kernel
  private theorem good18_21LLR : passes 18 (((reps18_21.take 66).take 33).drop 16) = true := by decide +kernel
  private theorem good18_21LL : passes 18 ((reps18_21.take 66).take 33) = true := divide 16 good18_21LLL good18_21LLR
  private theorem good18_21LRL : passes 18 (((reps18_21.take 66).drop 33).take 16) = true := by decide +kernel
  private theorem good18_21LRR : passes 18 (((reps18_21.take 66).drop 33).drop 16) = true := by decide +kernel
  private theorem good18_21LR : passes 18 ((reps18_21.take 66).drop 33) = true := divide 16 good18_21LRL good18_21LRR
  private theorem good18_21L : passes 18 (reps18_21.take 66) = true := divide 33 good18_21LL good18_21LR
  private theorem good18_21RLL : passes 18 (((reps18_21.drop 66).take 33).take 16) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_21RLR : passes 18 (((reps18_21.drop 66).take 33).drop 16) = true := by decide +kernel
  private theorem good18_21RL : passes 18 ((reps18_21.drop 66).take 33) = true := divide 16 good18_21RLL good18_21RLR
  private theorem good18_21RRL : passes 18 (((reps18_21.drop 66).drop 33).take 17) = true := by decide +kernel
  private theorem good18_21RRR : passes 18 (((reps18_21.drop 66).drop 33).drop 17) = true := by decide +kernel
  private theorem good18_21RR : passes 18 ((reps18_21.drop 66).drop 33) = true := divide 17 good18_21RRL good18_21RRR
  private theorem good18_21R : passes 18 (reps18_21.drop 66) = true := divide 33 good18_21RL good18_21RR
  private theorem good18_21 : passes 18 reps18_21 = true := divide 66 good18_21L good18_21R
end
theorem valid18_21 : ∀ k ∈ reps18_21, Packing (Keys.row 18 k) := sound good18_21
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_21 : List Nat := []
def set18_21_0 : List Pair := (Classify.Pack.Term.reps18_21.drop 0).zip [.a 0xb1246a07159142773645f681080534f52300132413240 0x60850000 3 [0xc308c2094205c106800501080626a,0x82000178b,0x820501040289a],.a 0xb1246a0715914256813580534f5740f72300132413240 0x60830135 14 [0x102054202c10201040426a,0x8200c10002679,0x1c20641040278b,0x101090106000a00040489a],.s 0x400140482090502080162009800020201043d060000010208000a001911690230011b,.s 0x30105030400010106002601030302067000180019021810120110000908bc0507,.s 0x3000103020245000101460024022a0200003104100110001410120658032810b40202,.s 0x3020a00400001000c01040122122201000029100804210a14101200580009018c0211,.s 0x300010003000100010204000a00080020001400000254023810120111010901ae0504,.a 0xb1246a08199264781436f615070523f53400132413240 0x60850139 1 [0x1420481040225a,0x2440a04074306030d43094205420d810408589,0x143050301c2010208c2054100c10900000867a,0x104014305c200c300820501000678b]]
def set18_21_8 : List Pair := (Classify.Pack.Term.reps18_21.drop 8).zip [.a 0xb1246a08159164781436f625070523f53400132413240 0x20810136 1 [0x820b042c0040367a,0xc30a0c1820b08181040578b],.s 0x300030006004400010002013200000063045c050503040058080a05000001019a031e,.s 0x9000002070011031403000030042200410220010100250a1c000a004000200d000904,.s 0x8000500000005011101400090000003000204000c0005124c000a0200053101000308,.s 0x24002011050004004008b600080223000103000300020000121211000901360706,.s 0x20005030006000400410344008e002106090a1804010201000508280040001102880000,.s 0x100110488090001010104050a0001010106010009000d027c00180019087100300810,.s 0x30309000100000100040000100002024500140100040c080a0009001101b4080b]
def set18_21_16 : List Pair := (Classify.Pack.Term.reps18_21.drop 16).zip [.s 0x300030305000100450002012a05030240047d000001450079080a0508000121b2011e,.s 0x20a03010212006302410056000000560060050a0320000000220708006a01181210,.a 0xb1426a08159164781346f635070523f52400123412340 0x20830128 1 [0x80040167a,0xc10700180000378b],.s 0x30903000008001906420024000800080010001003201130000602000002041e056b,.s 0x300000a0000010805000020010009080110000800040002019400080002021003af,.s 0x9014211090a0208010000002c0c40010811280140000003180104004a0012227b,.s 0x11b001100020a420200045000000414000a01080832000001440146094800561030,.s 0x1001101110043000300010000000401360102001a090c01100056080401d0010e028c]
def set18_21_24 : List Pair := (Classify.Pack.Term.reps18_21.drop 24).zip [.s 0x100120012000100410080051003000022010e090c0842021800560402019200542069,.s 0x21012011030044000100000400000400040020082800000208141600400344002b,.s 0x40000321141008004004220002050002040190000809020010093824040478020800a4,.s 0x900100006031101320022000000020822019c062408001110041600140042000c0186,.s 0x30002010700010102002301180008009a0014030601400010053800540062010a26a4,.s 0xa000200020346002204120000080a007c02020100000003220044007600060223,.a 0xb1426a08169154881356f634050423f47200123712370 0x100830126 45 [0x108104670802106091c204dc180a70412d8200d41080829a,0xa41095808266040218412c4204de101000012d0000680080957a,0x21030ca0106500436682002030484204050c2558413d4105b81006e1017a800bd40096a00032081138210d400c11679,0xb90824206194020c84102c008004860108408582026f1004486129c108ea0825a040060608d410c0f78b],.s 0x303030002014401a00412030400280174031a010a0308036204440056000003a4]
def set18_21_32 : List Pair := (Classify.Pack.Term.reps18_21.drop 32).zip [.s 0x420300000321000014064200000021002a025503080151002114242301011001000418,.a 0xb1426a0816912458153463574f5701f72300132413240 0x120830000 28 [0x4082049c082afc305590412ac1080525a,0xb60c02fc2052c0803a83047504039010406689,0xb70c08a82052d0803ac3044f0821d0100080410ec1080878b,0x474104eb042af8204380011c00080579a],.s 0x30009004b020a0200040000080092000c00020404000200da00400004010400ae,.s 0x200008010900511500000000000400000200240400000008001418003a090e0003,.s 0x40303030b02080002026000300000052a0028030e0020002200a00208057801181123,.s 0x800000308014b00000003000000021420005a000201020000017604000572011a0267,.s 0x30000030000005106030020050000040014000200220020016e04000402080002a9,.s 0x300030009004b0042010200100528054a0138050a0416000200f805000510011226ba]
def set18_21_40 : List Pair := (Classify.Pack.Term.reps18_21.drop 40).zip [.s 0x90000000a00610003000005020400013e000204020000006a0002090001520426,.a 0xb1427a08159184683745f7041f4230613250123512350 0x20810000 1 [0x800001579,0x80000168b],.s 0x20311028800020843020208220038001201be0000050001220180050405f80016035d,.s 0x10305030a030b0023018302220522012001aa001a001e010a08f0010605ea01400759,.s 0x50008000a0022008202020008000a00be050001000108090800020582005a07c5,.s 0x10003030a000200410103001000380002012c0020010e0008001a05000538010602fe,.s 0x1000a00090001024b02010000000a059a019a000a0014090001520400053a00100301,.s 0x30002030001000400020020002001000310000600200020003c01000026021601df]
def set18_21_48 : List Pair := (Classify.Pack.Term.reps18_21.drop 48).zip [.s 0xa0210004208060801001400340042012e09080042090001020106054203482155,.s 0x12300031010002100400048000000480100050c0232000000421316004200501010,.s 0x1100090802011303010002000200001008009e00261010090201b200040560001c01a8,.s 0x20101200200004002300000000010200180a0000200000010210100026031e0104,.s 0x3001003200a00002100100022020801460a020120000200b401040574000402bb,.s 0x1010003000402020302012100100322010000280010024800080408004600760546068a,.s 0x9080000020012002200020008020a00be030001000908010800040962001607cf,.s 0x30000020100040203000000100008010c0008012a000002000006004603420265]
def set18_21_56 : List Pair := (Classify.Pack.Term.reps18_21.drop 56).zip [.a 0xb1427a0815916248134763475f4501f52300123712370 0x21050000 1 [0xc0080126a,0x20808106040c00404589],.s 0x200008010900511500040a000000000200002404000000010014180039000e080b,.s 0x3090003000100100606001200200021001500090340082804060100000001bc0200,.s 0xa030000680501004004240000000605100000040005160502050001441073,.s 0x300010301000000010001000a000201000068002000120110009200020092014e032b,.s 0x40001000100610040000200000500030200000200003c030400660102107a,.a 0xb1624a0815914258134563574f5701f72300123412340 0x120030000 84 [0x31082064305380810b4302000804b4102030418601080826a,0x24082b2c200240c16dc204420c0214101a404164c10808689,0x6420d4c082090206e1080064308090c1108302060411b0102d704243010c0b78b,0xc0420302048f041058200e50402a40006000121c0080879a],.s 0x1240060000a0005002210000022000000060000000206020a6a1040050002020021]
def set18_21_64 : List Pair := (Classify.Pack.Term.reps18_21.drop 64).zip [.s 0x11000200120000080405000020180801020096000410120010034001020190015001f7,.s 0x10100020109032301000508002000000004003400000048010401180562000c047c,.s 0x2004301530001040205020c06000000700c2400000064010200080028041c084a,.s 0x30104000003000101004100020200000209b600200010000a011a00100140001000ad,.s 0x105030b040800430021050205400000084201380000040011040042052800582667,.a 0xb1624a08199264881536f645070423f41300123512350 0xa1830126 1 [0x90441820ca043142085041081080625a,0x40839011110455410d30c230210b082303044081101080a579,0x6010d10034c2093042302044041300080767a,0x120832011330434c3084082303049081701080878b],.s 0x200000001000302030000000800640102009201040004014e010600420192004a20ef,.s 0x201030103002008010102090000480102009c0130000410220100004400fa011e2580]
def set18_21_72 : List Pair := (Classify.Pack.Term.reps18_21.drop 72).zip [.s 0x3000001014100020200010300300944002000160910000801da010201100136000c2692,.s 0x30100004102530322054105340a40001000040d2000100018041406420002004428ef,.s 0x20000020003031101830442052002060062007c0108001a01c0058802540052011e2aaf,.s 0x20002000000010003000200000100007c000200000100002c0004007601060363,.s 0x100301001109820d400500020201080446001a0012012005b40214057400040b63,.s 0x302800a000100014309200328000800120010030a000801480100111400180ebb,.s 0x30109010903030041020300240420040200300038000a01ca018e01060d78005a0271,.s 0x20103020003120323030300420026002a01fc053a0520002001240110002a000c149b]
def set18_21_80 : List Pair := (Classify.Pack.Term.reps18_21.drop 80).zip [.s 0x10001000000030002000000000002002c00040000004c000400020100015c0022,.s 0x309018309020012000308020020002200b600020002090a01f601000090001001d5,.a 0xb1824a0516915266834580457f5230f41300123712370 0x520050123 82612674830 [0x10e7f9eee1c0c01e2471530942028c89351bde08113a9b91f7441046d297588e90400000d9e37c850c00b415085d1030001d2e7788410006838ded20c4080dbc4204c30d325aa20f090430008184c0581180379877ee70450c73d29e0a81100003678df20c500003e40ff421800bb50055808500001f207fc11c19d4d0651708442d97b9308820c00815f11ed1420179857a8ac409481b3cad3e0c27a1bdeb2e8010b4c8cf17dab08200fe7cb26985046c62f0bdec10199ff0c21524304025e00b24514010e2d3efd844001e27a,0x34428ee494300cb219ef29d0810bcfb18040010092a0c432e00411d0f46bd46020000007c81fe14300003e40ff041002c97b05bb0c30001278fad831000192b91351031006786db4010c01b0098b4b08400d884801341100abdf731e408300001f207f8314000bcb0634085000396928d011400127b4bb514205f59d73888308009d4b44651025da48cec4b410823016d4bea08200245af4ea850406002f0f140c103463ede610404005692629d140020cca940a44001b479,0x267832c21c04011e1715d644104357de8be6c0800bcfb18040400400784042760c30000bac2fd431000007c81fe1030283640e8f820c0020d6031e0843ece8497bd000c202538014100420980950e2410c1058fec0c00440000d9e37cc214006dc99afd04500363b2b20001404cc4167310c200049ed2ed440862fa6eaa3708220fd36aafe40086379845458042033d9cdb04830400916bd3aa10105a76c4f15420406824e631d0c00015a498a744001a67b,0x1f207fc110001fe4ae1804300a3c41ba0c1081000a84d680410254d19a6241000589a],.s 0x201030000000102020302000200520000007600000108002a0128010a00280152046c,.s 0x8000300030041014100030012044000080034050800080188001c040a1002015622c3,.s 0x30202030a000001490001052a0010083200c2002001200408001a050c01c2010618ed,.s 0x2000003010100090201000200080560000200980106000400c8006200580502011222cf,.s 0xc0303000a005b06810028050809200802030405020022006200000002050617cb]
def set18_21_88 : List Pair := (Classify.Pack.Term.reps18_21.drop 88).zip [.s 0x300100140011108100401011005400008000209220002052200ee0010007009182de7,.s 0x309000a0000005b0640052000240908000c000406020922016003000500020404d7,.s 0x6000000030100008000040100002808080300000800020032000200020046122e,.s 0x60008000a002200810008000c0028080a030005000100010400020500005a1645,.s 0x101060100000200030081000000040128080800200322000a0092000400f80008112b,.s 0x101060100000100030081000000040128080803220010001200b6000400f80008110f,.s 0x1011101100081004300800c0800440200000205200a22010a0086000601f80042214c,.s 0x30109010900410400052800080800000000220522000200f201000c9a020a0633]
def set18_21_96 : List Pair := (Classify.Pack.Term.reps18_21.drop 96).zip [.s 0x300600810005305420c060600000000380c000000001204060a00081000120002,.s 0x30000000000020042010204000046000000360500000001300002000601440040212b,.s 0x50009000900c100c103000500050008040006060004c80164060005020004070a,.s 0x3000300000001000200020000000200760004000001720106000000020016016b,.s 0x9030300110041004105000300000c010400060006016a00ea060001020012070a,.s 0x900190000030301530241000400060050018400240b021110015c0618090a00140362,.s 0x2001103310823002201820c1a0302014800b40102060401b2007a00541064010827ae,.s 0x3001303000300010202030018000808b8001c002009020012017a00100010010c0287]
def set18_21_104 : List Pair := (Classify.Pack.Term.reps18_21.drop 104).zip [.s 0x30000830a0802c20102010205100010005c0810041000100004050a008e00460ce7,.s 0xa00090008028b00820010060000080110020001000c020030000805800002046a,.s 0x880a0200410003001000120000019008000502000000520400058000020449,.s 0x300840a0103000002001009300008001e00020106090205f2000001820502156b,.s 0x1010006050103000064000600030208008400210120000904220219011109300002,.s 0x80006001105010160090405000320000400140224024c040a0111010904260613,.a 0xb1827a0516915478043562375f5240f41300123712370 0xc1030126 14 [0x32102d01045820140801e000740040629a,0x18184e4208f0408b0c118082b01080646b,0x12861920c2981047c20450608d04148106ec10808689,0x90308a8409f0c14a104381040578a],.a 0xb1827a05169145880436f625051374f42300123712370 0x2a0030000 657125 [0x62e6081250d3c2000a3990c117e66c30039b2c040072c681040629a,0x8d3d3041b1b0bc1001eac808147b3382006719600027f7680040646b,0x24daf0c226372c3040a269082616c24205536830c06b9f182000a3981021558084045f99b10015c0d8105141500401585381080c679,0x24daf0c213c9bc3040a2690826e3d84206f5bdc0800f8e0c3000a398102103b484051eccf1005037281003a51c0411585381080c78a]]
def set18_21_112 : List Pair := (Classify.Pack.Term.reps18_21.drop 112).zip [.s 0x103030000000a00820000050400020018014600280020052001020102000200500acc,.s 0x110205000303000800001001000842002e01060002014a01f6014800040508258c,.s 0x20002000300030000000400040058010600020000000201b400020002015c00eb,.s 0x10103010101400002010104000104002800020020003800280110045000ba001808a4,.s 0x1611100000a00c011800304040400400806112806200d60011a1416014201442ae8,.s 0x1b0008000908c90182030004000906013206220020090a00ae04020410005c0b06,.s 0x2130111000303000802001008180002003e00040002015a019200160152084601ae,.s 0x30003000200020002010000b6000400040142000200020002014203af]
def set18_21_120 : List Pair := (Classify.Pack.Term.reps18_21.drop 120).zip [.a 0xb1827a08159145783745f7041f4230613250123512350 0x20810000 1 [0xc0000129a,0x3041c0000246b,0x80000167a,0x2001800002689],.s 0x10000008b090000000101090000080002012000220110011000860006047001420b67,.s 0x221024208020303000300140012002000500800000a008200820042081200560021,.s 0x3000012091200110d43050002000020041e002200200020058c0210090201020824,.s 0x210020120300010303004000060200001401840000000a09b2009a12140142010a0203,.s 0x300008601030a030142090602000020059400220020002000960204045605160827,.s 0x210063000203000003090800080080001e001000260042017a08000112010220ef,.s 0x3010092081209110e020c00002201280432001401220122056201140d7600140712]
def set18_21_128 : List Pair := (Classify.Pack.Term.reps18_21.drop 128).zip [.s 0x300000002030000030000000800ca011c00020102000000ca0004004001020289,.s 0x11000a00800013091100430c0000281008011200061310081000820304056400060231,.s 0x1010006050100040064008203010202064500210120020104220219001100b60102,.s 0x1001100010005000500040180000003000209002408010014004a000809310108011e,.a 0xb1827a07159145673645f612080534f52300132413240 0x20830000 1 [0x80000129a]]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_21_0 : good 18 openCases18_21 set18_21_0 = true := by decide +kernel
  private theorem pass18_21_8 : good 18 openCases18_21 set18_21_8 = true := by decide +kernel
  private theorem pass18_21_16 : good 18 openCases18_21 set18_21_16 = true := by decide +kernel
  private theorem pass18_21_24 : good 18 openCases18_21 set18_21_24 = true := by decide +kernel
  private theorem pass18_21_32 : good 18 openCases18_21 set18_21_32 = true := by decide +kernel
  private theorem pass18_21_40 : good 18 openCases18_21 set18_21_40 = true := by decide +kernel
  private theorem pass18_21_48 : good 18 openCases18_21 set18_21_48 = true := by decide +kernel
  private theorem pass18_21_56 : good 18 openCases18_21 set18_21_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_21_64 : good 18 openCases18_21 set18_21_64 = true := by decide +kernel
  private theorem pass18_21_72 : good 18 openCases18_21 set18_21_72 = true := by decide +kernel
  private theorem pass18_21_80 : good 18 openCases18_21 set18_21_80 = true := by decide +kernel
  private theorem pass18_21_88 : good 18 openCases18_21 set18_21_88 = true := by decide +kernel
  private theorem pass18_21_96 : good 18 openCases18_21 set18_21_96 = true := by decide +kernel
  private theorem pass18_21_104 : good 18 openCases18_21 set18_21_104 = true := by decide +kernel
  private theorem pass18_21_112 : good 18 openCases18_21 set18_21_112 = true := by decide +kernel
  private theorem pass18_21_120 : good 18 openCases18_21 set18_21_120 = true := by decide +kernel
  private theorem pass18_21_128 : good 18 openCases18_21 set18_21_128 = true := by decide +kernel
end
def table18_21 := set18_21_0 ++ set18_21_8 ++ set18_21_16 ++ set18_21_24 ++ set18_21_32 ++ set18_21_40 ++ set18_21_48 ++ set18_21_56 ++ set18_21_64 ++ set18_21_72 ++ set18_21_80 ++ set18_21_88 ++ set18_21_96 ++ set18_21_104 ++ set18_21_112 ++ set18_21_120 ++ set18_21_128
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_21 : Eliminate 18 Classify.Pack.Term.reps18_21 openCases18_21 := by
  exact Audit.Short.finish table18_21 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_21_0 pass18_21_8) pass18_21_16) pass18_21_24) pass18_21_32) pass18_21_40) pass18_21_48) pass18_21_56) pass18_21_64) pass18_21_72) pass18_21_80) pass18_21_88) pass18_21_96) pass18_21_104) pass18_21_112) pass18_21_120) pass18_21_128) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_21 : List Nat := []
theorem final18_21 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_21 retained18_21 :=
  finish18 _ _ _ screened18_21 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_22 : Certificate := ([(0,6),(0,9),(0,11),(1,7),(2,8),(3,10),(4,10),(5,11),(6,9),(6,11),(9,11),(10,11)],[5,10,11,3,4,0,6,9,1,7,2,8],4154276,96)
end Orchard.Orbit
namespace Orchard.Stage
def s18_22_0 : List Triple := Classify.Keys.row 7 0x18b27b34b08a19a26a57a
def s18_22_1 : List Triple := Classify.Keys.row 7 0x18b27b34b08a12a59a67a
def s18_22_2 : List Triple := Classify.Keys.row 7 0x18b24b37b08a19a27a56a
def s18_22_3 : List Triple := Classify.Keys.row 7 0x18b24b37b08a19a26a57a
def s18_22_4 : List Triple := Classify.Keys.row 7 0x18b24b37b08a15a29a67a
def s18_22_5 : List Triple := Classify.Keys.row 7 0x18b24b37b08a12a59a67a
def s18_22_6 : List Triple := Classify.Keys.row 3 0x18b27b34b
def s18_22_7 : List Triple := Classify.Keys.row 3 0x18b24b37b
def s18_22_8 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_22_0 : List (List Triple) := [s18_22_0,s18_22_1]
private def maps18_22_0 : List Nat := [946007033021506467478621491560448,945056527185092658059425420935168,943299658149211369435404286967808,943281321161258821725383960444928,946007033021506467478621491560449,945056527185092658059425420935169,945200669822038981520870888275968,946132838670500243230046632378368,945075096286788743473942182494208,946025602123202552893138253119488,943299890262954907139900722003968,943281089047515284020887525408768,946025602123202552893138253119489,945075096286788743473942182494209,946151407772196328644563393937408,945182100720342896106354126716928,945182100720342896106354126716929,945200669822038981520870888275969,945055830843862058451787195711489,945074399945558143866303957270529,945182797061573495713992351940609,946133302897987305133188422565889,945074399945558143866303957270528,943173388272730531780837355962368,946006568794019405575479701372928,946133302897987305133188422565888,943155051284777984070817029439488,945182797061573495713992351940608,945201366163269581128509113499649,946132838387158254257866912923649,946025137895715490989996462931968,943173620386474069485333790998528,945055830843862058451787195711488,945201366163269581128509113499648,943154819171034446366320594403328,946151871716341401575525464670208]
def kids18_22_1 : List (List Triple) := [s18_22_2,s18_22_3,s18_22_4,s18_22_5]
private def maps18_22_1 : List Nat := [946007032738164478506441772105729,945056526901750669087245701480449,943299658149211369435404286967809,946007032738164478506441772105730,946007032738164478506441772105731,943299658149211369435404286967808,945200669822038981520870888275968,945056526901750669087245701480451,945200669822038981520870888275969,945056526901750669087245701480450,943299658149211369435404286967810,945200669822038981520870888275970,943299890262954907139900722003969,946006568510677416603299981918210,946006568510677416603299981918211,943155051001435995098637309984771,946151407772196328644563393937409,943155051001435995098637309984770,943299658149211369435404286967811,945200669822038981520870888275971,943299890262954907139900722003968,945055830560520069479607476256771,943154818887692457394140874948611,946151407772196328644563393937408,943299890262954907139900722003971,946151407772196328644563393937411,943299890262954907139900722003970,946151407772196328644563393937410,946006568510677416603299981918209,945055830560520069479607476256770,943155051001435995098637309984769,943154818887692457394140874948610,945201366163269581128509113499651,946151871999683390547705184124931,945201366163269581128509113499650,946151871999683390547705184124930,945055830560520069479607476256769,945201366163269581128509113499648,945201366163269581128509113499649,943154818887692457394140874948609,946151871999683390547705184124929,943154818887692457394140874948608]
def kids18_22_2 : List (List Triple) := [s18_22_6,s18_22_7]
private def maps18_22_2 : List Nat := [946033029762995543343406896119808,946033029762995543343406896119809,946125875258194314287095617159169,946144444359890400097436541124609,946025602123202552893138253119489,946014460661299458324714296967169,946133302897987305133188422565889,946007033021506467478621491560449,943154818887692457394140874948609,943154818887692457394140874948608]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_22_0LL : allSteps graph18_22.1 kids18_22_0 (List.take 9 (List.take 18 (starPaths graph18_22.1 s18_22_6 0xb9876543210a 8))) (List.take 9 (List.take 18 maps18_22_0)) = true := by decide +kernel
  private theorem pass18_22_0LR : allSteps graph18_22.1 kids18_22_0 (List.drop 9 (List.take 18 (starPaths graph18_22.1 s18_22_6 0xb9876543210a 8))) (List.drop 9 (List.take 18 maps18_22_0)) = true := by decide +kernel
  private theorem pass18_22_0L : allSteps graph18_22.1 kids18_22_0 (List.take 18 (starPaths graph18_22.1 s18_22_6 0xb9876543210a 8)) (List.take 18 maps18_22_0) = true := divide 9 pass18_22_0LL pass18_22_0LR
  private theorem pass18_22_0RL : allSteps graph18_22.1 kids18_22_0 (List.take 9 (List.drop 18 (starPaths graph18_22.1 s18_22_6 0xb9876543210a 8))) (List.take 9 (List.drop 18 maps18_22_0)) = true := by decide +kernel
  private theorem pass18_22_0RR : allSteps graph18_22.1 kids18_22_0 (List.drop 9 (List.drop 18 (starPaths graph18_22.1 s18_22_6 0xb9876543210a 8))) (List.drop 9 (List.drop 18 maps18_22_0)) = true := by decide +kernel
  private theorem pass18_22_0R : allSteps graph18_22.1 kids18_22_0 (List.drop 18 (starPaths graph18_22.1 s18_22_6 0xb9876543210a 8)) (List.drop 18 maps18_22_0) = true := divide 9 pass18_22_0RL pass18_22_0RR
  private theorem pass18_22_0 : allSteps graph18_22.1 kids18_22_0 (starPaths graph18_22.1 s18_22_6 0xb9876543210a 8) maps18_22_0 = true := divide 18 pass18_22_0L pass18_22_0R
  theorem branch18_22_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_22_0, Remainder graph18_22.1 B m keys) :
      Remainder graph18_22.1 s18_22_6 m keys :=
    reduce 0xb9876543210a 8 maps18_22_0 pass18_22_0 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_22_1LL : allSteps graph18_22.1 kids18_22_1 (List.take 10 (List.take 21 (starPaths graph18_22.1 s18_22_7 0xb9876543210a 8))) (List.take 10 (List.take 21 maps18_22_1)) = true := by decide +kernel
  private theorem pass18_22_1LR : allSteps graph18_22.1 kids18_22_1 (List.drop 10 (List.take 21 (starPaths graph18_22.1 s18_22_7 0xb9876543210a 8))) (List.drop 10 (List.take 21 maps18_22_1)) = true := by decide +kernel
  private theorem pass18_22_1L : allSteps graph18_22.1 kids18_22_1 (List.take 21 (starPaths graph18_22.1 s18_22_7 0xb9876543210a 8)) (List.take 21 maps18_22_1) = true := divide 10 pass18_22_1LL pass18_22_1LR
  private theorem pass18_22_1RL : allSteps graph18_22.1 kids18_22_1 (List.take 10 (List.drop 21 (starPaths graph18_22.1 s18_22_7 0xb9876543210a 8))) (List.take 10 (List.drop 21 maps18_22_1)) = true := by decide +kernel
  private theorem pass18_22_1RR : allSteps graph18_22.1 kids18_22_1 (List.drop 10 (List.drop 21 (starPaths graph18_22.1 s18_22_7 0xb9876543210a 8))) (List.drop 10 (List.drop 21 maps18_22_1)) = true := by decide +kernel
  private theorem pass18_22_1R : allSteps graph18_22.1 kids18_22_1 (List.drop 21 (starPaths graph18_22.1 s18_22_7 0xb9876543210a 8)) (List.drop 21 maps18_22_1) = true := divide 10 pass18_22_1RL pass18_22_1RR
  private theorem pass18_22_1 : allSteps graph18_22.1 kids18_22_1 (starPaths graph18_22.1 s18_22_7 0xb9876543210a 8) maps18_22_1 = true := divide 21 pass18_22_1L pass18_22_1R
  theorem branch18_22_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_22_1, Remainder graph18_22.1 B m keys) :
      Remainder graph18_22.1 s18_22_7 m keys :=
    reduce 0xb9876543210a 8 maps18_22_1 pass18_22_1 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_22_2 : allSteps graph18_22.1 kids18_22_2 (starPaths graph18_22.1 s18_22_8 0xa9876543210b 6) maps18_22_2 = true := by decide +kernel
  theorem branch18_22_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_22_2, Remainder graph18_22.1 B m keys) :
      Remainder graph18_22.1 s18_22_8 m keys :=
    reduce 0xa9876543210b 6 maps18_22_2 pass18_22_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_22 : List Nat := [0x78b68a56747938934527a25924b23619a15814613b05a048037012,0x78b68a56747938934527a25924623b19a15814b13605a048037012,0x78b68a57946738934527a25624923b19a15814b13605a048037012,0x78b56a47945838936727a25924623b19a16814b13508a057034012,0x78b67a46845937935829a25624723b18915a14b13608a057034012,0x78b67a56845937934829a25724623b18915a14b13608a047035012,0x67a58947845638b37927b25a24923619a16814b13508a057034012,0x67a56847845938b37929a27b24623518915a14b13608a057034012,0x67a57846845938b37929a27b25623418915a14b13608a047035012,0x68a57947b45838936727a25624923b19a18b14613507805a034012,0x67856a47945838937b27a25924b23619a18b14613508a057034012,0x67a56847845938937b27925a24b23619a18b14613508a057034012,0x68a56747945838937b27a25924b23619a18b14613507805a034012,0x67a57846845938937b27925a24b23619a18b15613408a047035012,0x79a67858945637b34826a25724b23918b15a14913608a047035012,0x67a57956848937834b27b25a24623919a18b14513608a047035012,0x79a58956746837834b27b26a24523918b15a14913608a047035012,0x78a58956747936834b27b26a24523919a18b14613505a048037012,0x78a57956846738934b27b26a24923519a18b14513605a048037012]
theorem sub18_22 : reps18_22 ⊆ reps18_22 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_22_0 : Remainder graph18_22.1 s18_22_0 18 reps18_22 :=
    close reps18_22 [x6,x0,x1,x2,x3,x11,x15,x12,x13,x27,x21,x22,x51,x52,x32,x39,x56,x57,x60,x34,x41,x35,x42] [943154819171034446366320594403343, 946025137895715490989996462931984, 943154818887692457394140874948623, 946025137612373502017816743477264] sub18_22 (by decide +kernel)
  theorem end18_22_1 : Remainder graph18_22.1 s18_22_1 18 reps18_22 :=
    close reps18_22 [x18,x0,x1,x6,x15,x24,x27,x52,x56,x57,x33,x40,x34,x41] [943173620386474069485333790998546, 943173620386474069485333790998545, 943154819171034446366320594403346, 943154819171034446366320594403345] sub18_22 (by decide +kernel)
  theorem end18_22_2 : Remainder graph18_22.1 s18_22_2 18 reps18_22 :=
    close reps18_22 [x6,x0,x1,x2,x11,x15,x12,x13,x24,x27,x51,x52,x32,x56,x57,x60,x34,x41,x35] [945055830843862058451787195711497, 946151871999683390547705184124938, 943154818887692457394140874948618, 946151407772196328644563393937420] sub18_22 (by decide +kernel)
  theorem end18_22_3 : Remainder graph18_22.1 s18_22_3 18 reps18_22 :=
    close reps18_22 [x6,x0,x1,x2,x3,x11,x15,x12,x13,x25,x27,x21,x51,x52,x32,x39,x56,x57,x60,x34,x41,x35,x42] [945193938240134601706060751044613, 943154818887692457394140874948619, 945074399662216154894124237815815, 943154818887692457394140874948621, 945074399662216154894124237815816, 945193938240134601706060751044612] sub18_22 (by decide +kernel)
  theorem end18_22_4 : Remainder graph18_22.1 s18_22_4 18 reps18_22 :=
    close reps18_22 [x18,x0,x1,x6,x2,x3,x11,x15,x24,x25,x21,x52,x32,x39,x56,x57,x40,x60,x34,x42] [945201366163269581128509113499662, 946132838670500243230046632378374] sub18_22 (by decide +kernel)
  theorem end18_22_5 : Remainder graph18_22.1 s18_22_5 18 reps18_22 :=
    close reps18_22 [x18,x0,x1,x6,x2,x3,x15,x24,x25,x27,x52,x56,x57,x40,x60,x34,x30] [943292462623161916689632079003648, 943292462339819927717452359548930, 943292462339819927717452359548929, 945193938240134601706060751044611] sub18_22 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_22_0 : Remainder graph18_22.1 s18_22_6 18 reps18_22 := by
    apply branch18_22_0
    unfold kids18_22_0
    exact List.forall_mem_cons.mpr ⟨end18_22_0,List.forall_mem_cons.mpr ⟨end18_22_1,(by simp)⟩⟩
  private theorem joined18_22_1 : Remainder graph18_22.1 s18_22_7 18 reps18_22 := by
    apply branch18_22_1
    unfold kids18_22_1
    exact List.forall_mem_cons.mpr ⟨end18_22_2,List.forall_mem_cons.mpr ⟨end18_22_3,List.forall_mem_cons.mpr ⟨end18_22_4,List.forall_mem_cons.mpr ⟨end18_22_5,(by simp)⟩⟩⟩⟩
  private theorem joined18_22_2 : Remainder graph18_22.1 s18_22_8 18 reps18_22 := by
    apply branch18_22_2
    unfold kids18_22_2
    exact List.forall_mem_cons.mpr ⟨joined18_22_0,List.forall_mem_cons.mpr ⟨joined18_22_1,(by simp)⟩⟩
end
theorem checked18_22 : Pack.Checked graph18_22.1 18 reps18_22 :=
  Orchard.Stage.finish joined18_22_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_22 : passes 18 reps18_22 = true := by decide +kernel
theorem valid18_22 : ∀ k ∈ reps18_22, Packing (Keys.row 18 k) := sound good18_22
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_22 : List Nat := []
def set18_22_0 : List Pair := (Classify.Pack.Term.reps18_22.drop 0).zip [.s 0x100030107014601020230050a020600020454042c0232005801100140022607bc0885,.s 0x202110004000000050022002002400112011001020800000205560944034e059421ea,.s 0x2020300000004010500120020004202000110000a0222000203500104006c039200cb,.a 0xa0819925388164570536f6240f5130b14230123412340 0x60830578 7 [0x8009000600000327a,0xc20fc205c20803479,0x800600000256a,0xc20fc205c2080378b],.a 0xa0815918378354670524f5620f6130b14230123412340 0xc0030578 21 [0x1010644208282106043101020c1040629a,0x10084521068020878218c044121020810407459,0x62085a0104f000a500272080180000667a,0x243148061890862410a58212a841c608232184781085022a2044420861c11840621308110182941041178b],.s 0x200000002004700000121040000120006001202040400010001000042009003540120,.s 0x10000090101011200020301000600000410001200200516010000360008005a01b20520,.s 0x30100001000220523004203020002015c03220120001000040108051209281a9f]
def set18_22_8 : List Pair := (Classify.Pack.Term.reps18_22.drop 8).zip [.s 0x8000900410021002204000202040200aa020404000102010200420582005e01a5,.s 0x20200010000030002000c000600460030010201000100015200880140010e3123,.a 0xb1824a08199253884567f7051f5130614230123412340 0xa0010128 21 [0x110c028500d100342027040580000637b,0x5040060c00820070405c00005479,0xb0c0302019040500000456a],.a 0xb1824a08199273884756f7051f5130614230123412340 0x100830000 28 [0x2c08417041718008700080425a,0x11841a68205f41042d10332861a14408c01851c0415582107010c0a37b,0xb841964209081023a0412b02107410c06459,0x5a10285080720200e41040467a],.s 0x1490030040102220500004000120000052202000000004006a2010011282820,.s 0x200030001006000220208006000220002030003000002003603000022001a3034,.s 0x8200010005100300810028000a020201001202012000060a120102008203700290,.s 0x1103330a410802011102000122001000600504000610780010050202920942221f]
def set18_22_16 : List Pair := (Classify.Pack.Term.reps18_22.drop 16).zip [.s 0x200100807080401120202010004120104000400020002024200100090083e04a5,.s 0x300000200010300010201012401140044010200260122004200400108008200aa1c2e,.s 0x301010000020400040023012200140340000001200322002002000040000203aa3929]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_22_0 : good 18 openCases18_22 set18_22_0 = true := by decide +kernel
  private theorem pass18_22_8 : good 18 openCases18_22 set18_22_8 = true := by decide +kernel
  private theorem pass18_22_16 : good 18 openCases18_22 set18_22_16 = true := by decide +kernel
end
def table18_22 := set18_22_0 ++ set18_22_8 ++ set18_22_16
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_22 : Eliminate 18 Classify.Pack.Term.reps18_22 openCases18_22 := by
  exact Audit.Short.finish table18_22 (Audit.Short.merge (Audit.Short.merge pass18_22_0 pass18_22_8) pass18_22_16) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_22 : List Nat := []
theorem final18_22 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_22 retained18_22 :=
  finish18 _ _ _ screened18_22 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_23 : Certificate := ([(0,6),(0,10),(0,11),(1,7),(1,10),(1,11),(2,8),(2,10),(2,11),(3,9),(4,9),(5,9)],[9,10,11,0,6,1,2,7,8,3,4,5],1203972,72)
end Orchard.Orbit
namespace Orchard.Stage
def s18_23_0 : List Triple := Classify.Keys.row 7 0x891692799ab38a47a56a
def s18_23_1 : List Triple := Classify.Keys.row 7 0x891692799ab38a45a67a
def s18_23_2 : List Triple := Classify.Keys.row 7 0x8912969b79a015027034
def s18_23_3 : List Triple := Classify.Keys.row 7 0x8912969b79a015024037
def s18_23_4 : List Triple := Classify.Keys.row 7 0x891296799ab015027034
def s18_23_5 : List Triple := Classify.Keys.row 7 0x891296799ab015024037
def s18_23_6 : List Triple := Classify.Keys.row 4 0x891692799ab
def s18_23_7 : List Triple := Classify.Keys.row 4 0x8912969b79a
def s18_23_8 : List Triple := Classify.Keys.row 4 0x891296799ab
def s18_23_9 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_23_0 : List (List Triple) := [s18_23_0,s18_23_1]
private def maps18_23_0 : List Nat := [946130972409989658312610652110849,946113563877149578360196253646849,946151862649397754465789541613569,946130981476933305422346575167489,946113572944093225469932176703489,946151871716341401575525464670209,946130981760275294394526294622209,946151862366055765493594722664448,946151866899527589048455134445568,946113573227435214442111896158209,946151862649397754465789541613568,946151871716341401575525464670208,946151867466211566992829672849409,946151867466211566992829672849408,946113568127279412942861846478848]
def kids18_23_1 : List (List Triple) := [s18_23_2,s18_23_3]
private def maps18_23_1 : List Nat := [946151862366055765493594722664449,946151866899527589048455134445569,946151866899527589048455134445568,946151862649397754465789541613569,946151867466211566992829672849409,946151867466211566992829672849408,946151871716341401575525464670209,946151871999683390547705184124929,946151871716341401575525464670208]
def kids18_23_2 : List (List Triple) := [s18_23_4,s18_23_5]
private def maps18_23_2 : List Nat := [946151862366055765493594722664449,946151866899527589048455134445569,946151866899527589048455134445568,946151862649397754465789541613569,946151867466211566992829672849409,946151867466211566992829672849408,946151871716341401575525464670209,870092835985989356241925349572609,870092835702647367269745630117888]
def kids18_23_3 : List (List Triple) := [s18_23_6,s18_23_7,s18_23_8]
private def maps18_23_3 : List Nat := [946112412658579209041857065811970,946112412658579209041857065811969,870053376644885174736077231259649,946113573227435214442111896158210,946113573227435214442111896158209,870054537213741180136332061605889,946130981760275294394526294622210,870071945746581260088746460069889,946130981760275294394526294622209,946150711430827385209297886527490,946150711430827385209297886527489,870091675417133350903518051975169,946133302897987305133188422565890,870074266884293270827408588013569,946133302897987305133188422565889,946133302897987305133188422565888,870092826352361731187814888112130,870092835985989356241925349572609,946151862366055765493594722664449,870054527580113555082221600145408]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_23_0 : allSteps graph18_23.1 kids18_23_0 (starPaths graph18_23.1 s18_23_6 0xb9876543210a 8) maps18_23_0 = true := by decide +kernel
  theorem branch18_23_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_23_0, Remainder graph18_23.1 B m keys) :
      Remainder graph18_23.1 s18_23_6 m keys :=
    reduce 0xb9876543210a 8 maps18_23_0 pass18_23_0 h
  private theorem pass18_23_1 : allSteps graph18_23.1 kids18_23_1 (starPaths graph18_23.1 s18_23_7 0xba9876543210 8) maps18_23_1 = true := by decide +kernel
  theorem branch18_23_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_23_1, Remainder graph18_23.1 B m keys) :
      Remainder graph18_23.1 s18_23_7 m keys :=
    reduce 0xba9876543210 8 maps18_23_1 pass18_23_1 h
  private theorem pass18_23_2 : allSteps graph18_23.1 kids18_23_2 (starPaths graph18_23.1 s18_23_8 0xba9876543210 8) maps18_23_2 = true := by decide +kernel
  theorem branch18_23_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_23_2, Remainder graph18_23.1 B m keys) :
      Remainder graph18_23.1 s18_23_8 m keys :=
    reduce 0xba9876543210 8 maps18_23_2 pass18_23_2 h
  private theorem pass18_23_3L : allSteps graph18_23.1 kids18_23_3 (List.take 10 (starPaths graph18_23.1 s18_23_9 0xba8765432109 8)) (List.take 10 maps18_23_3) = true := by decide +kernel
  private theorem pass18_23_3R : allSteps graph18_23.1 kids18_23_3 (List.drop 10 (starPaths graph18_23.1 s18_23_9 0xba8765432109 8)) (List.drop 10 maps18_23_3) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_23_3 : allSteps graph18_23.1 kids18_23_3 (starPaths graph18_23.1 s18_23_9 0xba8765432109 8) maps18_23_3 = true := divide 10 pass18_23_3L pass18_23_3R
  theorem branch18_23_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_23_3, Remainder graph18_23.1 B m keys) :
      Remainder graph18_23.1 s18_23_9 m keys :=
    reduce 0xba8765432109 8 maps18_23_3 pass18_23_3 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_23 : List Nat := [0x79b69a58a56b48b47a3ab378346267235168145129089057024013,0x79b69a58a56b4ab47838b37a346267235168145129089057024013,0x79b78a69a56b48b45a3ab368347267235158146129089057024013,0x79b78a69a58b46b45a3ab368347267235156148129089057024013,0x8ab79a69b56a47845b37b36834a267235158146129089057024013,0x79a69b68a58b47b45a3ab378346267235156148129089057024013,0x79b78a69a5ab48b46736b35834a256237168145129089057024013,0x79b78a69a58b4ab46736b35a348256237168145129089057024013,0x9ab78a67958b47b46a36b35a348256237168145129089057024013,0x79a69b6785ab48a47b38b36a345256237158146129089057024013,0x8ab79b69a67847a45b36b35a348256237158146129089057024013,0x9ab78b68a67947a45b36b35a348256237158146129089057024013,0x79a69b6785ab48a47b38b36a357256234158146129089045027013,0x79a69b68a57b4ab47838b36735a256234158146129089045027013,0x9ab68a67957b48b47a37836b35a256234158146129089045027013,0x9ab67858a56b47b46a38b37a279245236169148135089057034012,0x9ab67858a56b47b46a38b37a345279236169148125089057024013,0x9ab78a67b56846a45b38b35a347279236169148125089057024013]
theorem sub18_23 : reps18_23 ⊆ reps18_23 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_23_0 : Remainder graph18_23.1 s18_23_0 18 reps18_23 :=
    close reps18_23 [x6,x0,x1,x2,x3,x11,x17,x12,x24,x21,x22,x51,x52,x55,x59,x62,x30] [946151866899527589048455134445583, 946151866899527589048455134445584, 870092835985989356241925349572623, 870092835985989356241925349572624] sub18_23 (by decide +kernel)
  theorem end18_23_1 : Remainder graph18_23.1 s18_23_1 18 reps18_23 :=
    close reps18_23 [x17,x0,x1,x6,x2,x3,x11,x12,x24,x21,x22,x52,x55,x32,x39,x56,x59,x33,x37] [870092835985989356241925349572625, 946113572944093225469932176703505, 870092831452517532687049838297105, 946113563877149578360196253646865] sub18_23 (by decide +kernel)
  theorem end18_23_2 : Remainder graph18_23.1 s18_23_2 18 reps18_23 :=
    close reps18_23 [x12,x13,x21,x22,x59,x33,x40,x46,x51,x65,x36,x43,x49,x54,x50] [946151862649397754465789541613580, 946151862649397754465789541613581, 946151862366055765493594722664461, 946151862366055765493594722664460] sub18_23 (by decide +kernel)
  theorem end18_23_3 : Remainder graph18_23.1 s18_23_3 18 reps18_23 :=
    close reps18_23 [x25,x12,x13,x15,x21,x59,x40,x46,x51,x65,x36,x43,x49,x54,x37,x44,x50,x30,x31,x38,x45] [870092826352361731187814888112134, 870092826352361731187814888112135, 946151862366055765493594722664457, 870092826352361731187814888112138, 870092826352361731187814888112128, 870092826352361731187814888112129, 946151862366055765493594722664453, 870092826352361731187814888112131, 946151862366055765493594722664452, 870092826352361731187814888112130] sub18_23 (by decide +kernel)
  theorem end18_23_4 : Remainder graph18_23.1 s18_23_4 18 reps18_23 :=
    close reps18_23 [x12,x13,x21,x22,x58,x59,x33,x40,x46,x36,x43,x49,x54,x37,x44,x50,x55] [946151862649397754465789541613582, 870092826635703720160009707061262, 870092826352361731187814888112142, 946151862366055765493594722664462] sub18_23 (by decide +kernel)
  theorem end18_23_5 : Remainder graph18_23.1 s18_23_5 18 reps18_23 :=
    close reps18_23 [x25,x12,x13,x15,x21,x58,x59,x36,x43,x49,x54,x37,x44,x50,x55,x38] [870092826352361731187814888112136, 946151862366055765493594722664456, 946151862366055765493594722664459, 870092826352361731187814888112139] sub18_23 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_23_0 : Remainder graph18_23.1 s18_23_6 18 reps18_23 := by
    apply branch18_23_0
    unfold kids18_23_0
    exact List.forall_mem_cons.mpr ⟨end18_23_0,List.forall_mem_cons.mpr ⟨end18_23_1,(by simp)⟩⟩
  private theorem joined18_23_1 : Remainder graph18_23.1 s18_23_7 18 reps18_23 := by
    apply branch18_23_1
    unfold kids18_23_1
    exact List.forall_mem_cons.mpr ⟨end18_23_2,List.forall_mem_cons.mpr ⟨end18_23_3,(by simp)⟩⟩
  private theorem joined18_23_2 : Remainder graph18_23.1 s18_23_8 18 reps18_23 := by
    apply branch18_23_2
    unfold kids18_23_2
    exact List.forall_mem_cons.mpr ⟨end18_23_4,List.forall_mem_cons.mpr ⟨end18_23_5,(by simp)⟩⟩
  private theorem joined18_23_3 : Remainder graph18_23.1 s18_23_9 18 reps18_23 := by
    apply branch18_23_3
    unfold kids18_23_3
    exact List.forall_mem_cons.mpr ⟨joined18_23_0,List.forall_mem_cons.mpr ⟨joined18_23_1,List.forall_mem_cons.mpr ⟨joined18_23_2,(by simp)⟩⟩⟩
end
theorem checked18_23 : Pack.Checked graph18_23.1 18 reps18_23 :=
  Orchard.Stage.finish joined18_23_3
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_23 : passes 18 reps18_23 = true := by decide +kernel
theorem valid18_23 : ∀ k ∈ reps18_23, Packing (Keys.row 18 k) := sound good18_23
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_23 : List Nat := []
def set18_23_0 : List Pair := (Classify.Pack.Term.reps18_23.drop 0).zip [.s 0x40000000300230c050005000601a60112010000dd0a1510d90020020801b801060d19,.s 0xa000305010303000504a105060224010000c1108800c500c81828040001510004110b,.s 0x40000000a000c0200000600000052000200c40400040000000000005103060009,.s 0x20086000621020609028424120326001000d302dd0500008d1820020811f10702040f,.s 0xa000603000025001406140024110003c1020c0004024d180006000500010e0012,.s 0x200030082110b0205028414060306004200d102d4118106941808000800e00a0a0902,.a 0xb3648a346990812816356257470523f51400132413240 0x220000576 67 [0x146520c09c0a82025d640402e580000045ab,0x4b4f0c0310b4200df630400f67c0000478a,0x1f6080c0d5ff0202fc040403de100000479b],.s 0x8000a000a0007000500e4060c0306100e03d20050030400d50800000900a001100610]
def set18_23_8 : List Pair := (Classify.Pack.Term.reps18_23.drop 8).zip [.a 0x9081224037013577b48ab3658a3546f34801456845681 0x200a0000 1 [0xc20001256,0x8000019ab],.a 0xb3847a364890812815677052361425f53400132413240 0x200a0000 2 [0x8000015ab],.s 0x2200220003100000051106020000040053088903040a981800000000400008071b,.s 0x8000301000009021103000600110401d20201030000dc0010000800b903020719,.s 0x400020002000a000a0002020000d5020001000000000000d50302020a,.a 0xb384aa356890812815475046261473f42300132713270 0x400a0000 3 [0x10603080a080c0000457b,0xc3000179a],.s 0x801000801000701430040010a030a01000281009202d50898002804d101d505360c0a,.s 0x300030002000200010001000000da01060000010000dc0000010000dc0101]
def set18_23_16 : List Pair := (Classify.Pack.Term.reps18_23.drop 16).zip [.a 0xb3847a37469081681467f7051f6230512340132413240 0x20010138 2 [0xc00704080000356b,0xc007040c0000358a],.s 0x101040011000403090c05010c040601500100044000d000d0000a00c8086004081117]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_23_0 : good 18 openCases18_23 set18_23_0 = true := by decide +kernel
  private theorem pass18_23_8 : good 18 openCases18_23 set18_23_8 = true := by decide +kernel
  private theorem pass18_23_16 : good 18 openCases18_23 set18_23_16 = true := by decide +kernel
end
def table18_23 := set18_23_0 ++ set18_23_8 ++ set18_23_16
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_23 : Eliminate 18 Classify.Pack.Term.reps18_23 openCases18_23 := by
  exact Audit.Short.finish table18_23 (Audit.Short.merge (Audit.Short.merge pass18_23_0 pass18_23_8) pass18_23_16) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_23 : List Nat := []
theorem final18_23 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_23 retained18_23 :=
  finish18 _ _ _ screened18_23 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_62 : Certificate := ([(0,8),(1,8),(2,9),(2,10),(2,11),(3,9),(4,10),(5,11),(6,11),(7,11),(8,10),(9,11)],[2,3,4,8,9,10,11,0,1,5,6,7],1830932,12)
end Orchard.Orbit
namespace Orchard.Stage
def s18_62_0 : List Triple := Classify.Keys.row 6 0xab14b38b278489568
def s18_62_1 : List Triple := Classify.Keys.row 6 0xab14b38b278468589
def s18_62_2 : List Triple := Classify.Keys.row 6 0xab14b38b248589678
def s18_62_3 : List Triple := Classify.Keys.row 6 0xab13b48b278368589
def s18_62_4 : List Triple := Classify.Keys.row 6 0xab13b48b238589678
def s18_62_5 : List Triple := Classify.Keys.row 6 0x1b3ab48b278368589
def s18_62_6 : List Triple := Classify.Keys.row 6 0x1b3ab48b238589678
def s18_62_7 : List Triple := Classify.Keys.row 3 0xab14b38b
def s18_62_8 : List Triple := Classify.Keys.row 3 0xab13b48b
def s18_62_9 : List Triple := Classify.Keys.row 3 0x1b3ab48b
def s18_62_10 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_62_0 : List (List Triple) := [s18_62_0,s18_62_1,s18_62_2]
private def maps18_62_0 : List Nat := [946149478326560553577300701216770,946151799464134213669697003716610,946150711430896560499574297591810,946149405791011376695427050242049,946150566359798206739692466208769,946150566359798206739692466208768,946149478326560553577300701216769,946150711430896560499574297591809,946150711430896560499574297591808,946151799464134213669697003716609,946151871999683390547705184124929,946151799464134213669697003716608]
def kids18_62_1 : List (List Triple) := [s18_62_3,s18_62_4]
private def maps18_62_1 : List Nat := [946149478326560553577300701216769,946151799464134213669697003716609,946150711430896560499574297591809,946149405791011376695427050242048,946150566359798206739692466208768,946149478326560553577300701216768,946150711430896560499574297591808,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_62_2 : List (List Triple) := [s18_62_5,s18_62_6]
private def maps18_62_2 : List Nat := [946149478326560553577300701216769,946151799464134213669697003716609,946150711430827385209297886527489,946149405791011376695427050242048,946150566359798206739692466208768,946149478326560553577300701216768,946150711430896560499574297591808,946151799464134213669697003716608,946151871999614215257428773060608]
def kids18_62_3 : List (List Triple) := [s18_62_7,s18_62_8,s18_62_9]
private def maps18_62_3 : List Nat := [946149405790942201405150639177730,946151871999614215257428773060609,946151871999614215257428773060608,946149405791011376695427050242049,946149405791011376695427050242048]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_62_0 : allSteps graph18_62.1 kids18_62_0 (starPaths graph18_62.1 s18_62_7 0xba9765432108 8) maps18_62_0 = true := by decide +kernel
  theorem branch18_62_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_62_0, Remainder graph18_62.1 B m keys) :
      Remainder graph18_62.1 s18_62_7 m keys :=
    reduce 0xba9765432108 8 maps18_62_0 pass18_62_0 h
  private theorem pass18_62_1 : allSteps graph18_62.1 kids18_62_1 (starPaths graph18_62.1 s18_62_8 0xba9765432108 8) maps18_62_1 = true := by decide +kernel
  theorem branch18_62_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_62_1, Remainder graph18_62.1 B m keys) :
      Remainder graph18_62.1 s18_62_8 m keys :=
    reduce 0xba9765432108 8 maps18_62_1 pass18_62_1 h
  private theorem pass18_62_2 : allSteps graph18_62.1 kids18_62_2 (starPaths graph18_62.1 s18_62_9 0xba9765432108 8) maps18_62_2 = true := by decide +kernel
  theorem branch18_62_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_62_2, Remainder graph18_62.1 B m keys) :
      Remainder graph18_62.1 s18_62_9 m keys :=
    reduce 0xba9765432108 8 maps18_62_2 pass18_62_2 h
  private theorem pass18_62_3 : allSteps graph18_62.1 kids18_62_3 (starPaths graph18_62.1 s18_62_10 0xa9876543210b 6) maps18_62_3 = true := by decide +kernel
  theorem branch18_62_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_62_3, Remainder graph18_62.1 B m keys) :
      Remainder graph18_62.1 s18_62_10 m keys :=
    reduce 0xa9876543210b 6 maps18_62_3 pass18_62_3 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_62 : List Nat := [0x78959a56846738b36a3452572481ab14913712607a06904b023015,0x68959a57847938b36a3452672481ab14613712507a05604b023019,0x78957a56946838b36a3452582471ab14913712609a06704b023015,0x78959a56746838b36a3452582471ab14913712607a06904b023015,0x67859a48945638b36a3572582471ab17913412607a06904b023015,0x78959a46945838b36a3472682571ab16713512407a05604b023019,0x78959a46945838b36a3572682471ab16713412507a05604b023019,0x58956a47846938b37a3452682571ab17913612409a06704b023015,0x67959a57848938b36a3452682471ab14613712507a05604b023019,0x67959a57848938b36a3472682451ab14613512707a05604b023019,0x68959a47945838b36a3572782461ab16713412507a05604b023019,0x59a56848946738b36a3572782451ab17913412607a06904b023015,0x78969a56845738b35a34624823717a15914b1260ab067049025013,0x78967a59a56845738b34624823516914b13a1270ab049037026015,0x78959a56846945738b36a24823717a14b1351260ab067034025019,0x78959a56846938b36a34725724817a14b1351260ab067045023019,0x78967a59a56846938b34524823715714b13a1260ab047036025019,0x68957856a46745938b37a24823519a14b1361270ab079034026015,0x68967a57845938b35a34724823619a15614b1270ab079046025013,0x68967a57845938b35a34725624819a14b1361270ab079046023015,0x68959a57847945638b36a24823717a14b1351260ab067034025019,0x79a67858956a45738b34624823516914b13a1270ab049037026015,0x79a67858956a46938b34524823715714b13a1260ab047036025019,0x67858956a46945738b37a24823519a14b1361270ab079034026015,0x78967a56946845738b35a25823419a14b1361270ab049037026015,0x78967a59a46845738b35625823416914b13a1270ab049037026015,0x78957a56946838b36a34525824719a14b1371260ab067049023015,0x68967a57947845638b35a25823419a14b1361270ab049037026015,0x79a68956a47845938b34625823715714b13a1260ab067035024019,0x68957a47845938b36a25824623719a16714b1350ab079056034012,0x68956a47845938b37a26725823419a15714b1360ab079046035012,0x68957a47845938b36a26725823419a15614b1370ab079046035012,0x67859a48945738b36a25824623717a16914b1350ab079056034012,0x67857a56948938b36a34525824719a14b1371260ab079046023015,0x78959a56746945838b37a26823416a14b1351270ab047036025019,0x78967a59a46945838b35726823415614b13a1270ab047036025019,0x69a58947845638b37a26825723417915a14b1360ab067049035012,0x69a58957a47838b34626824523717915614b13a0ab067049035012,0x58957a47846938b36a34526823719a16714b1250ab079056024013,0x58957a47846938b36a26824523719a16714b1350ab079056034012,0x67959a57848945638b37a26823416a14b1351270ab047036025019,0x67a59a57848938b35634726824516914b13a1270ab079046023015,0x67a59a57848945638b34726823516914b13a1270ab079036024015,0x59a57848946738b36a26824523717a16914b1350ab079056034012,0x59a57848946738b36a34526823717a16914b1250ab079056024013,0x67a57856948938b35a34726824519a14b1361270ab079046023015,0x69a58946845738b37a27825623417915a14b1360ab067049035012,0x69a58946845738b37a35627823417915a14b1260ab067049025013,0x69a58957a46838b34727824523617915614b13a0ab067049035012,0x69a58957a46838b35634727824517914b13a1260ab067049023015,0x69a57956848938b35a34727824617a14b1361250ab067045023019,0x69a57a56848938b34727824523616715914b13a0ab079046035012,0x69a56848945738b36735a27823417a15914b1260ab079046025013,0x67a59a56848938b34727824523616915714b13a0ab079046035012,0x67858956a48b4793ab34625723819a14513712607a06903502401b,0x67858956a48b4793ab35724623819a14513612707a06903402501b,0x58956a48b4793ab37834626825717a16913512409a06704502301b,0x58956a48b4793ab37834626825719a16713512407a06904502301b,0x67958957a48b4563ab37826823416a14913512709a04703602501b,0x58956a48b4793ab36835727824617a16913412509a06704502301b,0x58956a48b4793ab36835727824619a16713412507a06904502301b,0x68959a48b4573ab37834626725817916a13512407a05604902301b,0x68957956a48b3ab37834625824717a14913512609a06704502301b,0x68959a48b4573ab36735827824617916a13412507a05604902301b,0x68957956a48b3ab35834727824617a14913612509a06704502301b,0x68967a57948b4563ab35827823415a14913712609a04703602501b,0x78959a56848b4573ab34626723816a14913712507a06903502401b,0x78959a56848b4573ab36724623816a14913512707a06903402501b,0x78956a48b4693ab36835725824717a15913412609a06704502301b,0x78959a56748b3ab36834725824616a14913512707a06904502301b,0x78956a48b4694573ab36825823717a15913412609a06703502401b,0x78956a48b4674593ab36825823719a15713412607a06903502401b,0x78956a48b4693ab35834726825717a15913612409a06704502301b,0x78959a56748b3ab35834626824716a14913712507a06904502301b,0x68959a57848b47936a3452672381ab14613712507a05603b024019,0x78959a56848b46736a3452572381ab14913712607a06903b024015,0x78959a48b46945736a3582682371ab16713412507a05603b024019,0x58956a48b46945737a3682782351ab17913412609a06703b024015,0x79a58956748b46937835a26823416a14513b1270ab047036025019,0x69a58948b47937835a34626825717a15613b1240ab067045023019,0x69a58956748b36835a34727824517a14913b1260ab079046023015,0x69a67858948b45635a34725723817a14913b1260ab079036024015,0x68967a57848b45935a34724623819a15613b1270ab079036025014,0x68967a57848b45935a34725623819a14613b1270ab079036024015,0x78967a56948b45736835a25823419a14613b1270ab049037026015,0x67a58948b46945737835a26823419a15613b1270ab079036025014,0x68959a48b45737836a26725823417a15614913b0ab079046035012,0x68959a57848b36a34726724523817a15614913b0ab079046035012,0x68959a56748b36a35834727824517a14913b1260ab079046023015,0x68959a56748b37836a34525824717a14913b1260ab079046023015,0x78959a56848b46936a35724723817a14513b1260ab067034025019,0x78959a56848b36a34725724623817a16914513b0ab067049035012,0x78959a56848b46936a34725723817a14513b1260ab067035024019,0x78959a48b45636a35834726825717a16913b1240ab067049023015,0x78959a48b46936a35834726825717a15613b1240ab067045023019,0x68957a48b45936a35834727824619a16713b1250ab079056023014,0x68957a48b45936a35834727825619a16713b1240ab079046023015,0x68957a48b45937836a26725823419a15614713b0ab079046035012,0x58957a48b46937836a34526824719a16713b1250ab079056023014,0x58957a48b46937836a26824723519a16714513b0ab079056034012,0x69a58948b45737a36827825623416715a14913b0ab079046035012,0x69a58948b45737a36827825623417915a14613b0ab067049035012,0x78969a56848b45937a34625723815a14713b1260ab067035024019,0x78969a56748b45937a35826823415a14613b1270ab047036025019,0x68959a57848b46737a35624523816a14913b1270ab079034026015,0x68959a57848b46737a34525623816a14913b1270ab079036024015,0x68959a48b46737a35827824523616a15714913b0ab079056034012,0x78959a56748b46937a35826823416a14513b1270ab047036025019,0x67858956a48b46937a34524723819a15713b1260ab079036025014,0x67858956a48b46937a34525723819a14713b1260ab079036024015,0x68957956a48b37a35834627824519a14713b1260ab067049023015,0x68956a48b46745937a35827823419a15713b1260ab079036025014]
theorem sub18_62 : reps18_62 ⊆ reps18_62 := fun _ h => h
private def u18_62_0x0 := Classify.Keys.row 7 0x0ab14b38b278489568024
private def u18_62_0x1 := Classify.Keys.row 7 0x0ab14b38b278489568234
private def u18_62_0x2 := Classify.Keys.row 7 0x0ab14b38b278489568245
private def u18_62_0x3 := Classify.Keys.row 7 0x0ab14b38b278489568246
private def u18_62_1x0 := Classify.Keys.row 7 0x0ab14b38b278468589049
private def u18_62_1x1 := Classify.Keys.row 7 0x0ab14b38b278468589479
private def u18_62_2x0 := Classify.Keys.row 7 0x0ab14b38b248589678049
private def u18_62_2x1 := Classify.Keys.row 7 0x0ab14b38b248589678469
private def u18_62_2x2 := Classify.Keys.row 7 0x0ab14b38b248589678479
private def u18_62_3x0 := Classify.Keys.row 7 0x0ab13b48b27836858935a
private def u18_62_3x1 := Classify.Keys.row 7 0x0ab13b48b27836858937a
private def u18_62_4x0 := Classify.Keys.row 7 0x0ab13b48b23858967835a
private def u18_62_4x1 := Classify.Keys.row 7 0x0ab13b48b23858967836a
private def u18_62_4x2 := Classify.Keys.row 7 0x0ab13b48b23858967837a
private def u18_62_5x0 := Classify.Keys.row 7 0x01b3ab48b278368589023
private def u18_62_5x1 := Classify.Keys.row 7 0x01b3ab48b278368589123
private def u18_62_5x2 := Classify.Keys.row 7 0x01b3ab48b278368589234
private def u18_62_5x3 := Classify.Keys.row 7 0x01b3ab48b278368589235
private def u18_62_6x0 := Classify.Keys.row 7 0x01b3ab48b238589678024
private def u18_62_6x1 := Classify.Keys.row 7 0x01b3ab48b238589678025
private def u18_62_6x2 := Classify.Keys.row 7 0x01b3ab48b238589678026
private def u18_62_6x3 := Classify.Keys.row 7 0x01b3ab48b238589678027
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_62_0x0 : Remainder graph18_62.1 u18_62_0x0 18 reps18_62 :=
    close reps18_62 [x23,x11,x21,x30,x38,x39,x8,x0,x2,x4,x5,x63,x18,x48,x53,x19,x36,x49,x54] [946150566359798206739692466208810, 946150711430896560499574297591852, 946150566359798206739692466208812, 946150711430896560499574297591850] sub18_62 (by decide +kernel)
  private theorem end18_62_0x1 : Remainder graph18_62.1 u18_62_0x1 18 reps18_62 :=
    close reps18_62 [x23,x1,x11,x3,x38,x39,x36,x2,x12,x31,x32,x63,x8,x18,x48,x53,x19] [946151871999683390547705184124980, 946150711430896560499574297591848, 946150566359798206739692466208808, 946151799464134213669697003716660] sub18_62 (by decide +kernel)
  private theorem end18_62_0x2 : Remainder graph18_62.1 u18_62_0x2 18 reps18_62 :=
    close reps18_62 [x1,x11,x21,x3,x30,x39,x48,x49,x4,x14,x31,x63,x8,x18,x53,x19,x36,x54,x0,x12,x15] [946149478326560553577300701216800, 946150711430896560499574297591851, 946151871999683390547705184124979, 946151871999683390547705184124981, 946149405791011376695427050242081, 946151799464134213669697003716658, 946150711430896560499574297591853, 946150711430896560499574297591849, 946149405790942201405150639177732, 946151871999614215257428773060619, 946150566359729031449416055144456, 946150711430827385209297886527497] sub18_62 (by decide +kernel)
  private theorem end18_62_0x3 : Remainder graph18_62.1 u18_62_0x3 18 reps18_62 :=
    close reps18_62 [x1,x11,x21,x3,x30,x38,x53,x54,x5,x15,x32,x63,x8,x18,x48,x19,x36,x49,x0,x12,x14] [946149405791011376695427050242080, 946150566359798206739692466208811, 946151799464134213669697003716659, 946151799464134213669697003716661, 946149478326560553577300701216801, 946151871999683390547705184124978, 946150566359798206739692466208813, 946150566359798206739692466208809, 946149478326491378287024290152452, 946151799464065038379420592652299, 946150711430827385209297886527496, 946150566359729031449416055144457] sub18_62 (by decide +kernel)
  theorem end18_62_0 : Remainder graph18_62.1 s18_62_0 18 reps18_62 := by
    apply split_at [x22]
    have h : ends graph18_62.1 s18_62_0 [x22] = [u18_62_0x0,u18_62_0x1,u18_62_0x2,u18_62_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_62_0x0,List.forall_mem_cons.mpr ⟨end18_62_0x1,List.forall_mem_cons.mpr ⟨end18_62_0x2,List.forall_mem_cons.mpr ⟨end18_62_0x3,(by simp)⟩⟩⟩⟩
  private theorem end18_62_1x0 : Remainder graph18_62.1 u18_62_1x0 18 reps18_62 :=
    close reps18_62 [x22,x30,x38,x63,x18,x53,x1,x0,x2,x4,x5,x11,x21,x23,x19,x36,x49,x54,x12,x14,x31,x32,x45] [946149478326560553577300701216795, 946149405791011376695427050242072, 946151871999683390547705184124974, 946151871999683390547705184124975, 946150711430896560499574297591844, 946149405791011376695427050242073, 946149405791011376695427050242074, 946149405790942201405150639177730, 946151871999683390547705184124976, 946151871999683390547705184124977, 946150711430896560499574297591845, 946149405790942201405150639177731] sub18_62 (by decide +kernel)
  private theorem end18_62_1x1 : Remainder graph18_62.1 u18_62_1x1 18 reps18_62 :=
    close reps18_62 [x63,x22,x3,x30,x8,x1,x11,x21,x23,x58,x6,x16,x33,x46,x19,x36,x49,x0,x2,x4,x12,x14,x31] [946150711430827385209297886527495, 946150711430896560499574297591846, 946149478326560553577300701216798, 946149478326560553577300701216799, 946150711430896560499574297591847, 946149478326560553577300701216797, 946150566359729031449416055144453, 946149478326560553577300701216796, 946150566359798206739692466208802, 946150566359798206739692466208803, 946151799464065038379420592652298, 946150566359729031449416055144454] sub18_62 (by decide +kernel)
  theorem end18_62_1 : Remainder graph18_62.1 s18_62_1 18 reps18_62 := by
    apply split_at [x42]
    have h : ends graph18_62.1 s18_62_1 [x42] = [u18_62_1x0,u18_62_1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_62_1x0,List.forall_mem_cons.mpr ⟨end18_62_1x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_62_2x0 : Remainder graph18_62.1 u18_62_2x0 18 reps18_62 :=
    close reps18_62 [x39,x30,x38,x63,x18,x53,x1,x0,x2,x4,x5,x11,x21,x23,x24,x19,x36,x49] [946149405791011376695427050242060, 946150566359729031449416055144448, 946151871999683390547705184124949, 946149405791011376695427050242061, 946150711430896560499574297591829, 946150566359798206739692466208781, 946150566359798206739692466208780, 946149405790942201405150639177728] sub18_62 (by decide +kernel)
  private theorem end18_62_2x1 : Remainder graph18_62.1 u18_62_2x1 18 reps18_62 :=
    close reps18_62 [x63,x3,x30,x38,x8,x24,x1,x11,x21,x23,x54,x5,x15,x32,x19,x36,x49,x0,x12,x14] [946151871999683390547705184124951, 946151799464134213669697003716625, 946151799464134213669697003716626, 946151799464134213669697003716627, 946149405791011376695427050242062, 946149478326560553577300701216788, 946149405791011376695427050242064, 946149478326491378287024290152449, 946149405791011376695427050242063, 946151871999683390547705184124950] sub18_62 (by decide +kernel)
  private theorem end18_62_2x2 : Remainder graph18_62.1 u18_62_2x2 18 reps18_62 :=
    close reps18_62 [x63,x3,x30,x38,x8,x25,x1,x11,x21,x23,x58,x6,x16,x33,x19,x36,x49,x0,x12,x14] [946150711430896560499574297591831, 946149478326560553577300701216785, 946149478326560553577300701216786, 946149478326560553577300701216787, 946150566359798206739692466208782, 946151799464134213669697003716628, 946150566359798206739692466208784, 946151799464065038379420592652289, 946150566359798206739692466208783, 946150711430896560499574297591830] sub18_62 (by decide +kernel)
  theorem end18_62_2 : Remainder graph18_62.1 s18_62_2 18 reps18_62 := by
    apply split_at [x42]
    have h : ends graph18_62.1 s18_62_2 [x42] = [u18_62_2x0,u18_62_2x1,u18_62_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_62_2x0,List.forall_mem_cons.mpr ⟨end18_62_2x1,List.forall_mem_cons.mpr ⟨end18_62_2x2,(by simp)⟩⟩⟩
  private theorem end18_62_3x0 : Remainder graph18_62.1 u18_62_3x0 18 reps18_62 :=
    close reps18_62 [x21,x2,x30,x63,x19,x54,x23,x1,x11,x22,x4,x14,x38,x45,x8,x18,x42,x53,x0,x3,x5,x13,x39] [946151799464134213669697003716703, 946151799464134213669697003716704, 946151799464134213669697003716696, 946151871999683390547705184125008, 946149478326560553577300701216857, 946150711430896560499574297591887, 946150711430896560499574297591893, 946149478326560553577300701216865, 946150711430896560499574297591886, 946150566359798206739692466208875, 946150566359798206739692466208871, 946149478326560553577300701216854] sub18_62 (by decide +kernel)
  private theorem end18_62_3x1 : Remainder graph18_62.1 u18_62_3x1 18 reps18_62 :=
    close reps18_62 [x63,x21,x2,x30,x19,x49,x1,x11,x22,x23,x57,x6,x16,x40,x46,x8,x18,x42,x0,x3,x4,x13,x38] [946150711430896560499574297591906, 946151799464134213669697003716718, 946151799464134213669697003716719, 946149405791011376695427050242132, 946150711430896560499574297591907, 946151871999614215257428773060685, 946150566359798206739692466208861, 946150566359798206739692466208862, 946151871999683390547705184125028, 946151871999683390547705184125029, 946151799464134213669697003716714, 946150566359729031449416055144524] sub18_62 (by decide +kernel)
  theorem end18_62_3 : Remainder graph18_62.1 s18_62_3 18 reps18_62 := by
    apply split_at [x36]
    have h : ends graph18_62.1 s18_62_3 [x36] = [u18_62_3x0,u18_62_3x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_62_3x0,List.forall_mem_cons.mpr ⟨end18_62_3x1,(by simp)⟩⟩
  private theorem end18_62_4x0 : Remainder graph18_62.1 u18_62_4x0 18 reps18_62 :=
    close reps18_62 [x32,x2,x30,x63,x19,x54,x23,x1,x11,x22,x24,x4,x14,x38,x45,x8,x18,x42] [946151799464134213669697003716695, 946151871999683390547705184125009, 946150566359798206739692466208870, 946149478326491378287024290152522, 946149405791011376695427050242150, 946151799464065038379420592652362, 946149478326560553577300701216855, 946150711430896560499574297591889] sub18_62 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_62_4x1 : Remainder graph18_62.1 u18_62_4x1 18 reps18_62 :=
    close reps18_62 [x63,x2,x30,x31,x19,x49,x24,x1,x11,x22,x23,x53,x5,x15,x39,x8,x18,x42,x0,x13] [946151799464134213669697003716690, 946151799464134213669697003716691, 946150711430896560499574297591916, 946150711430896560499574297591917, 946149478326560553577300701216872, 946149405791011376695427050242138, 946149405790942201405150639177803, 946149478326560553577300701216873, 946149405791011376695427050242140, 946149405791011376695427050242139] sub18_62 (by decide +kernel)
  private theorem end18_62_4x2 : Remainder graph18_62.1 u18_62_4x2 18 reps18_62 :=
    close reps18_62 [x63,x2,x30,x31,x19,x49,x25,x1,x11,x22,x23,x57,x6,x16,x40,x8,x18,x42,x0,x13] [946149478326560553577300701216850, 946149478326560553577300701216851, 946151871999683390547705184125036, 946151871999683390547705184125037, 946151799464134213669697003716712, 946150566359798206739692466208858, 946150566359729031449416055144523, 946151799464134213669697003716713, 946150566359798206739692466208860, 946150566359798206739692466208859] sub18_62 (by decide +kernel)
  theorem end18_62_4 : Remainder graph18_62.1 s18_62_4 18 reps18_62 := by
    apply split_at [x36]
    have h : ends graph18_62.1 s18_62_4 [x36] = [u18_62_4x0,u18_62_4x1,u18_62_4x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_62_4x0,List.forall_mem_cons.mpr ⟨end18_62_4x1,List.forall_mem_cons.mpr ⟨end18_62_4x2,(by simp)⟩⟩⟩
  private theorem end18_62_5x0 : Remainder graph18_62.1 u18_62_5x0 18 reps18_62 :=
    close reps18_62 [x11,x22,x23,x12,x30,x31,x8,x9,x3,x4,x5,x63,x18,x42,x53,x19,x49,x54,x15,x39,x45] [946150711430896560499574297591865, 946150711430896560499574297591864, 946149478326560553577300701216829, 946150566359798206739692466208840, 946151871999683390547705184124988, 946151871999683390547705184124987, 946149405791011376695427050242117, 946149478326560553577300701216830, 946151799464134213669697003716671, 946149405791011376695427050242116, 946150566359798206739692466208841, 946151799464134213669697003716672] sub18_62 (by decide +kernel)
  private theorem end18_62_5x1 : Remainder graph18_62.1 u18_62_5x1 18 reps18_62 :=
    close reps18_62 [x1,x22,x23,x2,x30,x31,x18,x19,x13,x14,x15,x63,x8,x42,x53,x9,x49,x54,x5,x39,x45] [946150711430827385209297886527545, 946150711430827385209297886527544, 946149478326491378287024290152509, 946150566359729031449416055144520, 946151871999614215257428773060668, 946151871999614215257428773060667, 946149405790942201405150639177797, 946149478326491378287024290152510, 946151799464065038379420592652351, 946149405790942201405150639177796, 946150566359729031449416055144521, 946151799464065038379420592652352] sub18_62 (by decide +kernel)
  private theorem end18_62_5x2 : Remainder graph18_62.1 u18_62_5x2 18 reps18_62 :=
    close reps18_62 [x1,x11,x2,x12,x42,x3,x13,x38,x63,x8,x18,x53,x9,x19,x49] [946151799464065038379420592652353, 946150711430896560499574297591866, 946150711430827385209297886527546, 946151799464134213669697003716673] sub18_62 (by decide +kernel)
  private theorem end18_62_5x3 : Remainder graph18_62.1 u18_62_5x3 18 reps18_62 :=
    close reps18_62 [x1,x11,x2,x12,x49,x4,x14,x38,x63,x8,x18,x42,x54] [946149405791011376695427050242119, 946149405791011376695427050242118, 946149405790942201405150639177798, 946149405790942201405150639177799] sub18_62 (by decide +kernel)
  theorem end18_62_5 : Remainder graph18_62.1 s18_62_5 18 reps18_62 := by
    apply split_at [x21]
    have h : ends graph18_62.1 s18_62_5 [x21] = [u18_62_5x0,u18_62_5x1,u18_62_5x2,u18_62_5x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_62_5x0,List.forall_mem_cons.mpr ⟨end18_62_5x1,List.forall_mem_cons.mpr ⟨end18_62_5x2,List.forall_mem_cons.mpr ⟨end18_62_5x3,(by simp)⟩⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_62_6x0 : Remainder graph18_62.1 u18_62_6x0 18 reps18_62 :=
    close reps18_62 [x24,x11,x23,x2,x8,x9,x4,x5,x30,x12,x31,x32,x42,x13,x38,x39,x63,x19,x49] [946151871999683390547705184124982, 946150566359798206739692466208834, 946150711430896560499574297591862, 946149405791011376695427050242114] sub18_62 (by decide +kernel)
  private theorem end18_62_6x1 : Remainder graph18_62.1 u18_62_6x1 18 reps18_62 :=
    close reps18_62 [x24,x11,x22,x2,x8,x9,x3,x5,x31,x12,x30,x32,x49,x14,x38,x45,x63,x18,x42] [946150711430896560499574297591863, 946150566359729031449416055144515, 946151871999683390547705184124983, 946149405790942201405150639177795] sub18_62 (by decide +kernel)
  private theorem end18_62_6x2 : Remainder graph18_62.1 u18_62_6x2 18 reps18_62 :=
    close reps18_62 [x11,x22,x23,x2,x8,x9,x3,x4,x32,x12,x30,x31,x53,x54,x15,x39,x63,x18,x42,x19,x49] [946150566359729031449416055144514, 946151871999614215257428773060662, 946150566359798206739692466208835, 946150711430827385209297886527543] sub18_62 (by decide +kernel)
  private theorem end18_62_6x3 : Remainder graph18_62.1 u18_62_6x3 18 reps18_62 :=
    close reps18_62 [x11,x22,x23,x2,x8,x9,x3,x4,x33,x12,x30,x31,x57,x58,x16,x40,x63,x18,x42,x19,x49] [946149405790942201405150639177794, 946150711430827385209297886527542, 946149405791011376695427050242115, 946151871999614215257428773060663] sub18_62 (by decide +kernel)
  theorem end18_62_6 : Remainder graph18_62.1 s18_62_6 18 reps18_62 := by
    apply split_at [x1]
    have h : ends graph18_62.1 s18_62_6 [x1] = [u18_62_6x0,u18_62_6x1,u18_62_6x2,u18_62_6x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_62_6x0,List.forall_mem_cons.mpr ⟨end18_62_6x1,List.forall_mem_cons.mpr ⟨end18_62_6x2,List.forall_mem_cons.mpr ⟨end18_62_6x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_62_0 : Remainder graph18_62.1 s18_62_7 18 reps18_62 := by
    apply branch18_62_0
    unfold kids18_62_0
    exact List.forall_mem_cons.mpr ⟨end18_62_0,List.forall_mem_cons.mpr ⟨end18_62_1,List.forall_mem_cons.mpr ⟨end18_62_2,(by simp)⟩⟩⟩
  private theorem joined18_62_1 : Remainder graph18_62.1 s18_62_8 18 reps18_62 := by
    apply branch18_62_1
    unfold kids18_62_1
    exact List.forall_mem_cons.mpr ⟨end18_62_3,List.forall_mem_cons.mpr ⟨end18_62_4,(by simp)⟩⟩
  private theorem joined18_62_2 : Remainder graph18_62.1 s18_62_9 18 reps18_62 := by
    apply branch18_62_2
    unfold kids18_62_2
    exact List.forall_mem_cons.mpr ⟨end18_62_5,List.forall_mem_cons.mpr ⟨end18_62_6,(by simp)⟩⟩
  private theorem joined18_62_3 : Remainder graph18_62.1 s18_62_10 18 reps18_62 := by
    apply branch18_62_3
    unfold kids18_62_3
    exact List.forall_mem_cons.mpr ⟨joined18_62_0,List.forall_mem_cons.mpr ⟨joined18_62_1,List.forall_mem_cons.mpr ⟨joined18_62_2,(by simp)⟩⟩⟩
end
theorem checked18_62 : Pack.Checked graph18_62.1 18 reps18_62 :=
  Orchard.Stage.finish joined18_62_3
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_62LLL : passes 18 (((reps18_62.take 56).take 28).take 14) = true := by decide +kernel
  private theorem good18_62LLR : passes 18 (((reps18_62.take 56).take 28).drop 14) = true := by decide +kernel
  private theorem good18_62LL : passes 18 ((reps18_62.take 56).take 28) = true := divide 14 good18_62LLL good18_62LLR
  private theorem good18_62LRL : passes 18 (((reps18_62.take 56).drop 28).take 14) = true := by decide +kernel
  private theorem good18_62LRR : passes 18 (((reps18_62.take 56).drop 28).drop 14) = true := by decide +kernel
  private theorem good18_62LR : passes 18 ((reps18_62.take 56).drop 28) = true := divide 14 good18_62LRL good18_62LRR
  private theorem good18_62L : passes 18 (reps18_62.take 56) = true := divide 28 good18_62LL good18_62LR
  private theorem good18_62RLL : passes 18 (((reps18_62.drop 56).take 28).take 14) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_62RLR : passes 18 (((reps18_62.drop 56).take 28).drop 14) = true := by decide +kernel
  private theorem good18_62RL : passes 18 ((reps18_62.drop 56).take 28) = true := divide 14 good18_62RLL good18_62RLR
  private theorem good18_62RRL : passes 18 (((reps18_62.drop 56).drop 28).take 14) = true := by decide +kernel
  private theorem good18_62RRR : passes 18 (((reps18_62.drop 56).drop 28).drop 14) = true := by decide +kernel
  private theorem good18_62RR : passes 18 ((reps18_62.drop 56).drop 28) = true := divide 14 good18_62RRL good18_62RRR
  private theorem good18_62R : passes 18 (reps18_62.drop 56) = true := divide 28 good18_62RL good18_62RR
  private theorem good18_62 : passes 18 reps18_62 = true := divide 56 good18_62L good18_62R
end
theorem valid18_62 : ∀ k ∈ reps18_62, Packing (Keys.row 18 k) := sound good18_62
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_62 : List Nat := []
def set18_62_0 : List Pair := (Classify.Pack.Term.reps18_62.drop 0).zip [.s 0x40500000200100085026500040001020002000000021100050004008101d50562,.s 0x2400050804000401050871000100010004024104400018080800440201009c0012,.s 0x200100144010600040000002400010131000403410002023a08000835020100910468,.s 0x301040042050600150885026500010134020603420072061308050040028101d0214a,.s 0x80003006100010401020100040024000201030431002200110410000102d9036a,.s 0x40104000009001000c0010806010001020002002044041b000c040c0081049a0548,.s 0x4040400000a001000c90008060401010200020304090204000c040c0081049b0048,.s 0x6001100110001020500480501024900020401041804340010016100010a9c0108]
def set18_62_8 : List Pair := (Classify.Pack.Term.reps18_62.drop 8).zip [.s 0x100040001000500040104006401010001000400510008001c00010258020100d00a0c,.a 0xb041a8269446152230717a096a3659f35100195619560 0x120060000 1 [0x4a4200680403940000338b,0x2503031908038810003578],.a 0xb041a8274541362230513576aa0759f71600195619560 0x80020000 1 [0x140000138b,0x18080c0200800003689],.s 0x4220801006000110488004000001011020204020439040106140c34008000050003,.s 0x800040108000200000006056014010041010000000000001600000054121801120101,.s 0x900110010000a080300000022140300100a0100000008003a0000120000020500066a,.s 0x8001101080809002a0000080314010040010000000441011e00000453000800130618,.s 0x40005000401001000c0010901010001000400802409001f02010201000800d5034e]
def set18_62_16 : List Pair := (Classify.Pack.Term.reps18_62.drop 16).zip [.s 0x100010005000500040000003202000001001000000405004c00000013064a01001412,.a 0xb0a14a1937907458245771246f4031361520152615260 0x40020000 2 [0x80000138b,0x186050806080c0000456a],.s 0x401000c0040000c058404460600080004040041028000080204004400400202034c,.s 0x401000c0040000c0485044400050600040402800842000902040044014101050142,.a 0xb0a14a173690147824577062361245f13500253425340 0x20020000 1 [0x800001689],.s 0x10101010100000000020004000102010003002202000041025000060060005300111012,.s 0x200019001010001800000404030a010100000302000000021900060040025801160014,.s 0x409020800080003006b002104c10c220011020600820813020a02000660090000090266]
def set18_62_24 : List Pair := (Classify.Pack.Term.reps18_62.drop 24).zip [.s 0x101000000010000010001000000010001000100020013007a000200020073001a0202,.s 0x808000108000a005a0002000300000092000201000040020000061442007203082142,.s 0x100000000010000010001000100010001000200020031001300010015001000d50101,.a 0xb0a14a193590457825477031242356f36100152615260 0xc0000000 2 [0x3008096081600000338b,0x300605c080c6081740000467a],.s 0x100010100010800000000000205010004051600000011015400000051010403111818,.s 0x5000903020050001000c0000601040010060600360080014c0202040001020014010e,.s 0x100010508001100210081010205000806000e00340082003e02000404013a01440609,.s 0x10001000201000002010000020100009c0000007601000004000600060172007a030f]
def set18_62_32 : List Pair := (Classify.Pack.Term.reps18_62.drop 32).zip [.s 0x60008000200620010018200000036084a051401100080000402020402016200320c0a,.s 0x140014000600040804026100040021000002000401000200050900024001d9000b,.s 0x40400000000010102002100c100020010000600822013000102000012010302110356,.s 0x10808000048000a0002000104000094000301000001004b00060842015302010044,.s 0x10002040a001300200181040a05280918010200140080016a02020152001a00320a00,.a 0xb0a14a135790417826477062361534f45200123512350 0x20040000 1 [0xc0000138b],.s 0x20004509000041000004040842010006000c0100150000006800000008005100020041,.s 0x3000000020002000100010000003400020002000000020034000200020100013c0009]
def set18_62_40 : List Pair := (Classify.Pack.Term.reps18_62.drop 40).zip [.s 0x2002801210a0800430003080100210095040201020813081000040052014a020b000a,.a 0xb0a14a135990716826577123460435f45200152315230 0x40040000 6 [0x81000138b,0x1000001489],.a 0xb0a14a135990716826577123460345f35200152415240 0xc0060000 38 [0x1c080600000238b,0x2a1408a2006830003489,0x56180682000267a],.s 0x1000600010058206000006004005140010008001040202040201020538080a,.s 0x20002509010045000004001012010106000c00002400000010000000090051003e0005,.s 0x100120010000400040001002108040014000002000041040900050a04005800d8012d,.a 0xb0a14a1537904178274670645f4230613250123512350 0x60040000 14 [0x8102c0000238b,0xc1000169a],.s 0x10101000800120000010004020500020000290011000001600000004000290224080d]
def set18_62_48 : List Pair := (Classify.Pack.Term.reps18_62.drop 48).zip [.s 0x1002201000006000002300a00003a020a0a08002a0000001800000146030801080005,.a 0xb0a14a1357904178274670634f4520612350152315230 0x60020000 18 [0x2c0000138b,0xc10001589,0x8203810280000369a],.a 0xb0a148279445062230515a379f3610a17690196719670 0x80000198 1 [0x30e040601828100c050802020006347,0x3040181000238b,0x28801430002568],.a 0xb0a14a135790715827567163460423f45200123512350 0x80040000 10 [0x60200c0000238b,0x1208060200c00003489,0x481000169a],.s 0x1010c00080062000a0008059000030288060d00110180007602040400047103040a4d,.a 0xb0a14a135990716827567153460423f45200123512350 0xa0020000 46 [0xc040ec0000238b,0x70c05020240408800004489],.s 0x1000000010000000200020000000400430102010400020001014501290000,.s 0x1000000010000000200020000000400430104010200010002012901450000]
def set18_62_56 : List Pair := (Classify.Pack.Term.reps18_62.drop 56).zip [.a 0xb013aa0917916478263770625f6340124350234523450 0x80000678 1 [0x5040441000248b,0xa0404810002589],.s 0x204000004020000040004004900080128000003030409080100110014003c005f0003,.s 0x1000901090000005000000001040000050403040a0072004b000604410179000a0000,.a 0xb013aa0917916478273670635f6240125340234523450 0xc0020000 4 [0x1a08086080980000348b,0xd86042040841007c00004589],.a 0xb013aa0719906478273671635f6240125340234523450 0x80000000 16 [0xd0805020280000348b,0x480000156a,0x60201400002589],.s 0x200010005000400050005014000210109010202000274001400000151001c00060300,.s 0x500100040000000000004003900010100000402410001003108040a010049001c0000,.a 0xb013aa071690417827357364541362f12500235623560 0xc0000000 7 [0x100802e080500000348b,0x4008092080680000359a,0x1806043080380805400004689]]
def set18_62_64 : List Pair := (Classify.Pack.Term.reps18_62.drop 64).zip [.s 0x300100040000000000001010000040039000401420031000108040901004900130000,.s 0x100481008000008430000000200030009040404410001023210010920001003650000,.s 0x180000000000440000002200420000090006000300000705000a00020401090000,.s 0x1800000000004200000042002200000a0005000007030006000900010902040000,.s 0x400050000000100000108017100010000020802020021001700100074002800120000,.s 0x500100040000000000004013000010221000103010001007208040904006101150000,.a 0xb013aa0917915468253667012f1340723450243524350 0xc0040000 22 [0x380000148b,0x1042000156a,0x20100601801c20003789],.a 0xb013aa071990645825366127471523f13400243524350 0x60060000 8 [0x80000148b,0x28101430202000356a,0x10303420002789]]
def set18_62_72 : List Pair := (Classify.Pack.Term.reps18_62.drop 72).zip [.s 0x200030000000100000001000001080171010801010014002400100074002800120000,.s 0x1000040004000401040065000100000a0002000400001400050a000078005c0003,.s 0x100000001000100010100000200010001000400530002011800080053000101990a0a,.s 0x100006000400450c00000200030604000200010343042204000800020100940065,.s 0x9000000010009003800010403010201080002051202900100000200120001009b1200,.s 0x20001000000010003000300020040000200000098050100000000000100980246,.s 0x40601001500010201082a0011082200050002001700020104000400500411141d061e,.a 0xb0a13a173582637302466701572594f24100194519450 0x20060196 1 [0xc0000169a]]
def set18_62_80 : List Pair := (Classify.Pack.Term.reps18_62.drop 80).zip [.s 0x100000002000401040001020100010008000300010200047300050004027101d9010d,.a 0xb0a13a1735907148236772534f3601612450152415240 0x60000000 8 [0xc10080000248b,0x8101c00002589,0xc200c10200000369a],.a 0xb0a13a1935907458235771234f3601615240142514250 0x60020000 2 [0x1c0000148b,0xc102c0000267a,0x1010001689],.a 0xb0a13a1935907458235771234f3601614250152415240 0x60020000 4 [0x820101000248b,0xc30201000267a,0xc00001689],.s 0x2210105100e000108031102004900220002020700520002127200040461005105290329,.a 0xb0a13a1935907468263760315f3420712450142514250 0x20020000 2 [0xc0000148b,0x2080810002589,0x2080c1000267a],.s 0x102000800030052040000110220050a099c060201160430010200020122012a01660001,.s 0x10000000100040101000b020200000200000a00500008020000060004027800180008]
def set18_62_88 : List Pair := (Classify.Pack.Term.reps18_62.drop 88).zip [.s 0x100000002000401010004020100010209000300010200047000050004007100d8000f,.s 0x404100020000400140851002400000220020203000200000300050944027001c10044,.s 0x200000105000100020001000b00210411000200120002021900020212009400050012,.s 0x20002020000000004004100620206001803000000010200000000001400120166090b,.s 0x200020101000500000005004a00600211030200100202001900020212005000010014,.s 0x6000a0000004004000004013c00080278010000000000000900000344060002100009,.s 0x600020004000400040108007503080271030003110200000200050005025806dc0006,.a 0xb0a13a193690745827357163460524f51200142314230 0x60040000 16 [0xc100c0000248b,0x1810380000257a,0x10203010002689]]
def set18_62_96 : List Pair := (Classify.Pack.Term.reps18_62.drop 96).zip [.s 0x200060004020002080004000d00080271000002020200020400050004027906d80027,.a 0xb0a13a193690745825377142660415f42300123512350 0x100040000 42 [0x69080920201a40000348b,0x278200c80000257a,0xd02018000002689],.a 0xb0a13a1936907468263771624f6051512340142314230 0xa0040000 4 [0x6040200000248b,0x1f080801000257a,0x19080a010002589],.s 0x1000200010003001001020200012a0048001003240030000200020108005001980504,.a 0xb0a13a153790714827367164560425f42300123512350 0x60060000 14 [0x81000148b,0x28101800002589,0x301000169a],.s 0x200020000004104000002000a00680804000005000108000000000142000a00300303,.s 0x100010102000500000101000201000205000700540202055400020052011900011818,.s 0x4041000090001080001490010010000000a0300130002004600040450205100010055]
def set18_62_104 : List Pair := (Classify.Pack.Term.reps18_62.drop 104).zip [.a 0xb0a13a163790714823577124640352f35600152615260 0xe0040000 196 [0x78102540000248b,0x1c300682000259a,0x3c300184011c20003689],.s 0x10100240106000500050904006300030605000102290202047300020823032000210900,.s 0x801000000001201000100050001020006000c00520844000000000042013000220900,.s 0x1000000010001000101000100000100010001001700020055000400530002001d1212,.a 0xb0a13a1937907468236760312f3450715240142514250 0x60020000 2 [0x1c0000148b,0x1420281000256a,0x810001589],.s 0x1090802000600050020024510400063000502020a130202041300020361040800240022,.s 0x1100120104000501080a1400010305023900050053020200790001084101000bc50446,.a 0xb0a13a193790745827357154660312f34200142514250 0x60060000 12 [0x1010280000248b,0x1030182000256a,0x2430001689]]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_62_0 : good 18 openCases18_62 set18_62_0 = true := by decide +kernel
  private theorem pass18_62_8 : good 18 openCases18_62 set18_62_8 = true := by decide +kernel
  private theorem pass18_62_16 : good 18 openCases18_62 set18_62_16 = true := by decide +kernel
  private theorem pass18_62_24 : good 18 openCases18_62 set18_62_24 = true := by decide +kernel
  private theorem pass18_62_32 : good 18 openCases18_62 set18_62_32 = true := by decide +kernel
  private theorem pass18_62_40 : good 18 openCases18_62 set18_62_40 = true := by decide +kernel
  private theorem pass18_62_48 : good 18 openCases18_62 set18_62_48 = true := by decide +kernel
  private theorem pass18_62_56 : good 18 openCases18_62 set18_62_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_62_64 : good 18 openCases18_62 set18_62_64 = true := by decide +kernel
  private theorem pass18_62_72 : good 18 openCases18_62 set18_62_72 = true := by decide +kernel
  private theorem pass18_62_80 : good 18 openCases18_62 set18_62_80 = true := by decide +kernel
  private theorem pass18_62_88 : good 18 openCases18_62 set18_62_88 = true := by decide +kernel
  private theorem pass18_62_96 : good 18 openCases18_62 set18_62_96 = true := by decide +kernel
  private theorem pass18_62_104 : good 18 openCases18_62 set18_62_104 = true := by decide +kernel
end
def table18_62 := set18_62_0 ++ set18_62_8 ++ set18_62_16 ++ set18_62_24 ++ set18_62_32 ++ set18_62_40 ++ set18_62_48 ++ set18_62_56 ++ set18_62_64 ++ set18_62_72 ++ set18_62_80 ++ set18_62_88 ++ set18_62_96 ++ set18_62_104
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_62 : Eliminate 18 Classify.Pack.Term.reps18_62 openCases18_62 := by
  exact Audit.Short.finish table18_62 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_62_0 pass18_62_8) pass18_62_16) pass18_62_24) pass18_62_32) pass18_62_40) pass18_62_48) pass18_62_56) pass18_62_64) pass18_62_72) pass18_62_80) pass18_62_88) pass18_62_96) pass18_62_104) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_62 : List Nat := []
theorem final18_62 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_62 retained18_62 :=
  finish18 _ _ _ screened18_62 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_63 : Certificate := ([(0,8),(0,9),(0,10),(1,9),(1,10),(1,11),(2,9),(3,10),(4,11),(5,11),(6,11),(7,11)],[0,1,8,11,2,3,9,10,4,5,6,7],1407372,48)
end Orchard.Orbit
namespace Orchard.Stage
def s18_63_0 : List Triple := Classify.Keys.row 6 0x3b2ab89b017026045
def s18_63_1 : List Triple := Classify.Keys.row 6 0x3b2ab89b012047056
def s18_63_2 : List Triple := Classify.Keys.row 6 0x3b28b9ab017026045
def s18_63_3 : List Triple := Classify.Keys.row 6 0x3b28b9ab012047056
def s18_63_4 : List Triple := Classify.Keys.row 3 0x3b2ab89b
def s18_63_5 : List Triple := Classify.Keys.row 3 0x3b28b9ab
def s18_63_6 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_63_0 : List (List Triple) := [s18_63_0,s18_63_1]
private def maps18_63_0 : List Nat := [946150566359798206739692466208769,946150711430896560499574297591809,946148086550710722226653269065729,946149247119497552270677093122048,946149392190595906026451862028288,946150552759382736070717277995008,946149251652969375829659666874368,946149405791011376695427050242048,946150566359798206739692466208768,946149469259616906467308086755328,946149478326560553577300701216768,946150711430896560499574297591808,946151790397190566559704389255168,946151799464134213669697003716608,946151867466211566992829672849408]
def kids18_63_1 : List (List Triple) := [s18_63_2,s18_63_3]
private def maps18_63_1 : List Nat := [946150566359798206739692466208769,946150711430896560499574297591809,946148086550710722226653269065729,946149247119497552270677093122048,946149392190595906026451862028288,946150552759382736070717277995008,946149251652969375829659666874368,946149405791011376695427050242048,946150566359798206739692466208768,946149469259616906467308086755328,946149478326560553577300701216768,946150711430896560499574297591808,946151790397190566559704389255168,946151799464134213669697003716608,946151867466211566992829672849408]
def kids18_63_2 : List (List Triple) := [s18_63_4,s18_63_5]
private def maps18_63_2 : List Nat := [941398182231118639092832711999489,941398182231118639092832711999488,946148086550710722226653269065729,946148086550710722226653269065728]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_63_0 : allSteps graph18_63.1 kids18_63_0 (starPaths graph18_63.1 s18_63_4 0xba9876543210 8) maps18_63_0 = true := by decide +kernel
  theorem branch18_63_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_63_0, Remainder graph18_63.1 B m keys) :
      Remainder graph18_63.1 s18_63_4 m keys :=
    reduce 0xba9876543210 8 maps18_63_0 pass18_63_0 h
  private theorem pass18_63_1 : allSteps graph18_63.1 kids18_63_1 (starPaths graph18_63.1 s18_63_5 0xba9876543210 8) maps18_63_1 = true := by decide +kernel
  theorem branch18_63_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_63_1, Remainder graph18_63.1 B m keys) :
      Remainder graph18_63.1 s18_63_5 m keys :=
    reduce 0xba9876543210 8 maps18_63_1 pass18_63_1 h
  private theorem pass18_63_2 : allSteps graph18_63.1 kids18_63_2 (starPaths graph18_63.1 s18_63_6 0xa9876543210b 6) maps18_63_2 = true := by decide +kernel
  theorem branch18_63_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_63_2, Remainder graph18_63.1 B m keys) :
      Remainder graph18_63.1 s18_63_6 m keys :=
    reduce 0xa9876543210b 6 maps18_63_2 pass18_63_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_63 : List Nat := [0x9ab78a58956a47946836934528b24a23715713812606703b025014,0x9ab78a68956a47945835934628b24a23715713812606703b025014,0x9ab68a57a56947945838934628b24a23717813512606703b025014,0x9ab68a58957a47945636934828b24a23717813512606703b025014,0x9ab68a57948947a36935828b25a24623717815613406704503b012,0x9ab58957a48a46937936828b26a24723517815613406704503b012,0x9ab58957a48a46937936834528b26a24717815612306703b025014,0x9ab68957a48a45937935834628b26a24717815612306703b025014,0x9ab68a57948945a36935834728b27a24617815612306703b025014,0x9ab68a58947945a36935734828b27a24617815612306703b025014,0x9ab68a57947846945a38935628b27a23415813712606703b025014,0x9ab68a58947846945a37935628b27a23415713812606703b025014,0x9ab58a56948946a45737936828b27a23417813512606703b025014,0x9ab68958a47846a45937935628b27a23415713812606703b025014,0x9ab58956a48a46945737936828b27a23417813512606703b025014,0x9ab78956a48a46945736835928b27a23415813712606703b025014,0x89b79a68a56947845a3583492ab24623715713612806703b025014,0x89b79a58a56946a4573683492ab24823717813512606703b025014,0x89b78a69a57946845a3563492ab24723815813712606703b025014,0x89b69a58a57947a4563683492ab24823717813512606703b025014,0x89b79a56a48a4694573683592ab27823415813712606703b025014,0x89b78a69a56847945a3593462ab24823715713812606703b025014,0x89b78a69a56847945a3593482ab24623715713612806703b025014,0x89b69a57a48a4793683592ab25824623717815613406704503b012,0x89b69a57a48a4794563683592ab27823415813712606703b025014,0x89b79a58a46a4593693573482ab26824717815612306703b025014,0x89b78a59a56847946a3693452ab24823715713812606703b025014,0x89b78a57956a49a4683693452ab24723815813712606703b025014,0x89b69a58a47a4684593793562ab27823415713812606703b025014,0x89b69a57a48a4593793583462ab26824717815612306703b025014,0x89b69a57a56848a4593793462ab24723817813512606703b025014,0x89b68a59a47a4694583793562ab27823415713812606703b025014,0x89b68a59a47a4693793582ab25724823617815613406704503b012,0x89b68a57a56949a4583793462ab24723817813512606703b025014]
theorem sub18_63 : reps18_63 ⊆ reps18_63 := fun _ h => h
private def u18_63_0x0 := Classify.Keys.row 7 0x03b2ab89b017026045123
private def u18_63_0x1 := Classify.Keys.row 7 0x03b2ab89b017026045124
private def u18_63_0x2 := Classify.Keys.row 7 0x03b2ab89b017026045125
private def u18_63_0x3 := Classify.Keys.row 7 0x03b2ab89b017026045128
private def u18_63_1x0 := Classify.Keys.row 7 0x03b2ab89b012047056134
private def u18_63_1x1 := Classify.Keys.row 7 0x03b2ab89b012047056145
private def u18_63_1x2 := Classify.Keys.row 7 0x03b2ab89b012047056146
private def u18_63_1x3 := Classify.Keys.row 7 0x03b2ab89b012047056148
private def u18_63_2x0 := Classify.Keys.row 7 0x03b28b9ab017026045123
private def u18_63_2x1 := Classify.Keys.row 7 0x03b28b9ab017026045124
private def u18_63_2x2 := Classify.Keys.row 7 0x03b28b9ab017026045125
private def u18_63_3x0 := Classify.Keys.row 7 0x03b28b9ab012047056134
private def u18_63_3x1 := Classify.Keys.row 7 0x03b28b9ab012047056145
private def u18_63_3x2 := Classify.Keys.row 7 0x03b28b9ab012047056146
private def u18_63_3x3 := Classify.Keys.row 7 0x03b28b9ab012047056148
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_63_0x0 : Remainder graph18_63.1 u18_63_0x0 18 reps18_63 :=
    close reps18_63 [x13,x14,x22,x23,x35,x30,x31,x32,x33,x63,x42,x48,x53,x43,x49,x54,x58] [946148091084182545785635842818073, 946148091084182545785635842818077, 946148086550710722226653269065757, 946148086550710722226653269065753] sub18_63 (by decide +kernel)
  private theorem end18_63_0x1 : Remainder graph18_63.1 u18_63_0x1 18 reps18_63 :=
    close reps18_63 [x12,x14,x15,x21,x23,x25,x42,x43,x30,x39,x40,x63,x35,x48,x53,x49,x54,x58,x32,x45,x51] [946148091084182545785635842818068, 946148091084182545785635842818072, 946148091084182545785635842818075, 946148091084182545785635842818066, 946148091084182545785635842818065, 946148091084182545785635842818067, 946148091084182545785635842818081, 946148091084182545785635842818078, 946148091084182545785635842818074, 946148091084182545785635842818069, 946148091084182545785635842818079, 946148091084182545785635842818076] sub18_63 (by decide +kernel)
  private theorem end18_63_0x2 : Remainder graph18_63.1 u18_63_0x2 18 reps18_63 :=
    close reps18_63 [x12,x13,x15,x21,x22,x25,x48,x49,x31,x45,x46,x63,x35,x42,x53,x43,x54,x58,x32,x39,x51] [946148086550710722226653269065748, 946148086550710722226653269065752, 946148086550710722226653269065755, 946148086550710722226653269065746, 946148086550710722226653269065745, 946148086550710722226653269065747, 946148086550710722226653269065761, 946148086550710722226653269065758, 946148086550710722226653269065754, 946148086550710722226653269065749, 946148086550710722226653269065759, 946148086550710722226653269065756] sub18_63 (by decide +kernel)
  private theorem end18_63_0x3 : Remainder graph18_63.1 u18_63_0x3 18 reps18_63 :=
    close reps18_63 [x13,x12,x14,x21,x22,x23,x61,x34,x41,x47,x63,x35,x42,x48,x54] [946148091084182545785635842818064, 946148091084182545785635842818070, 946148086550710722226653269065750, 946148086550710722226653269065744] sub18_63 (by decide +kernel)
  theorem end18_63_0 : Remainder graph18_63.1 s18_63_0 18 reps18_63 := by
    apply split_at [x11]
    have h : ends graph18_63.1 s18_63_0 [x11] = [u18_63_0x0,u18_63_0x1,u18_63_0x2,u18_63_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_63_0x0,List.forall_mem_cons.mpr ⟨end18_63_0x1,List.forall_mem_cons.mpr ⟨end18_63_0x2,List.forall_mem_cons.mpr ⟨end18_63_0x3,(by simp)⟩⟩⟩⟩
  private theorem end18_63_1x0 : Remainder graph18_63.1 u18_63_1x0 18 reps18_63 :=
    close reps18_63 [x14,x15,x21,x22,x23,x24,x25,x35,x31,x32,x33,x42,x43,x38,x39,x63,x49,x54] [946149478326560553577300701216800, 946149478326560553577300701216791, 946149405791011376695427050242071, 946149405791011376695427050242080] sub18_63 (by decide +kernel)
  private theorem end18_63_1x1 : Remainder graph18_63.1 u18_63_1x1 18 reps18_63 :=
    close reps18_63 [x12,x15,x16,x22,x23,x21,x24,x25,x42,x43,x30,x39,x48,x49,x31,x46,x63,x35,x53,x54,x58] [946151717861641389681937800757280, 946151717861641389681937800757271, 946148240688752723100634777387040, 946148240688752723100634777387031] sub18_63 (by decide +kernel)
  private theorem end18_63_1x2 : Remainder graph18_63.1 u18_63_1x2 18 reps18_63 :=
    close reps18_63 [x12,x14,x16,x22,x24,x21,x23,x25,x42,x43,x30,x38,x53,x54,x32,x51,x63,x35,x48,x49,x58] [946151790397190566559704389255200, 946151790397190566559704389255191, 946148168153203546218761126412320, 946148168153203546218761126412311] sub18_63 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_63_1x3 : Remainder graph18_63.1 u18_63_1x3 18 reps18_63 :=
    close reps18_63 [x14,x12,x15,x22,x26,x21,x23,x24,x42,x43,x30,x38,x61,x34,x47,x52,x63,x35,x48,x53] [946150552759382736070717277995031, 946150552759382736070717277995040, 946150480223833559192950689497111, 946150480223833559192950689497120] sub18_63 (by decide +kernel)
  theorem end18_63_1 : Remainder graph18_63.1 s18_63_1 18 reps18_63 := by
    apply split_at [x13]
    have h : ends graph18_63.1 s18_63_1 [x13] = [u18_63_1x0,u18_63_1x1,u18_63_1x2,u18_63_1x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_63_1x0,List.forall_mem_cons.mpr ⟨end18_63_1x1,List.forall_mem_cons.mpr ⟨end18_63_1x2,List.forall_mem_cons.mpr ⟨end18_63_1x3,(by simp)⟩⟩⟩⟩
  private theorem end18_63_2x0 : Remainder graph18_63.1 u18_63_2x0 18 reps18_63 :=
    close reps18_63 [x13,x14,x28,x22,x23,x35,x30,x31,x32,x33,x42,x48,x53,x57,x43,x49,x54,x58] [946148091084182545785635842818055, 946148091084182545785635842818054, 946148091084182545785635842818057, 946148091084182545785635842818056, 946148086550710722226653269065737, 946148086550710722226653269065736, 946148086550710722226653269065735, 946148086550710722226653269065734] sub18_63 (by decide +kernel)
  private theorem end18_63_2x1 : Remainder graph18_63.1 u18_63_2x1 18 reps18_63 :=
    close reps18_63 [x28,x12,x14,x15,x21,x42,x43,x30,x39,x40,x35,x48,x53,x57,x49,x54,x58,x32,x33,x45,x46,x51] [946148091084182545785635842818063, 946148091084182545785635842818058, 946148091084182545785635842818060, 946148091084182545785635842818062, 946148091084182545785635842818059, 946148091084182545785635842818061, 946148091084182545785635842818051, 946148091084182545785635842818050, 946148091084182545785635842818048, 946148091084182545785635842818049] sub18_63 (by decide +kernel)
  private theorem end18_63_2x2 : Remainder graph18_63.1 u18_63_2x2 18 reps18_63 :=
    close reps18_63 [x28,x12,x13,x15,x21,x48,x49,x31,x45,x46,x35,x42,x53,x57,x43,x54,x58,x32,x33,x39,x40,x51] [946148086550710722226653269065743, 946148086550710722226653269065738, 946148086550710722226653269065740, 946148086550710722226653269065742, 946148086550710722226653269065739, 946148086550710722226653269065741, 946148086550710722226653269065731, 946148086550710722226653269065730, 946148086550710722226653269065728, 946148086550710722226653269065729] sub18_63 (by decide +kernel)
  theorem end18_63_2 : Remainder graph18_63.1 s18_63_2 18 reps18_63 := by
    apply split_at [x11]
    have h : ends graph18_63.1 s18_63_2 [x11] = [u18_63_2x0,u18_63_2x1,u18_63_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_63_2x0,List.forall_mem_cons.mpr ⟨end18_63_2x1,List.forall_mem_cons.mpr ⟨end18_63_2x2,(by simp)⟩⟩⟩
  private theorem end18_63_3x0 : Remainder graph18_63.1 u18_63_3x0 18 reps18_63 :=
    close reps18_63 [x14,x15,x21,x22,x28,x23,x24,x35,x31,x32,x33,x42,x43,x38,x39,x48,x53,x57,x49,x54] [946149478326560553577300701216772, 946149478326560553577300701216773, 946149405791011376695427050242052, 946149405791011376695427050242053] sub18_63 (by decide +kernel)
  private theorem end18_63_3x1 : Remainder graph18_63.1 u18_63_3x1 18 reps18_63 :=
    close reps18_63 [x12,x15,x16,x22,x23,x28,x21,x24,x42,x43,x30,x39,x48,x49,x31,x46,x35,x53,x57,x54,x58] [946151717861641389681937800757252, 946151717861641389681937800757253, 946148240688752723100634777387013, 946148240688752723100634777387012] sub18_63 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_63_3x2 : Remainder graph18_63.1 u18_63_3x2 18 reps18_63 :=
    close reps18_63 [x12,x14,x16,x22,x24,x28,x21,x23,x42,x43,x30,x38,x53,x54,x32,x51,x35,x48,x57,x49,x58] [946151790397190566559704389255172, 946151790397190566559704389255173, 946148168153203546218761126412293, 946148168153203546218761126412292] sub18_63 (by decide +kernel)
  private theorem end18_63_3x3 : Remainder graph18_63.1 u18_63_3x3 18 reps18_63 :=
    close reps18_63 [x14,x12,x15,x22,x28,x21,x23,x24,x42,x43,x30,x38,x60,x61,x34,x47,x35,x48,x53] [946150552759382736070717277995012, 946150552759382736070717277995013, 946150480223833559192950689497092, 946150480223833559192950689497093] sub18_63 (by decide +kernel)
  theorem end18_63_3 : Remainder graph18_63.1 s18_63_3 18 reps18_63 := by
    apply split_at [x13]
    have h : ends graph18_63.1 s18_63_3 [x13] = [u18_63_3x0,u18_63_3x1,u18_63_3x2,u18_63_3x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_63_3x0,List.forall_mem_cons.mpr ⟨end18_63_3x1,List.forall_mem_cons.mpr ⟨end18_63_3x2,List.forall_mem_cons.mpr ⟨end18_63_3x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_63_0 : Remainder graph18_63.1 s18_63_4 18 reps18_63 := by
    apply branch18_63_0
    unfold kids18_63_0
    exact List.forall_mem_cons.mpr ⟨end18_63_0,List.forall_mem_cons.mpr ⟨end18_63_1,(by simp)⟩⟩
  private theorem joined18_63_1 : Remainder graph18_63.1 s18_63_5 18 reps18_63 := by
    apply branch18_63_1
    unfold kids18_63_1
    exact List.forall_mem_cons.mpr ⟨end18_63_2,List.forall_mem_cons.mpr ⟨end18_63_3,(by simp)⟩⟩
  private theorem joined18_63_2 : Remainder graph18_63.1 s18_63_6 18 reps18_63 := by
    apply branch18_63_2
    unfold kids18_63_2
    exact List.forall_mem_cons.mpr ⟨joined18_63_0,List.forall_mem_cons.mpr ⟨joined18_63_1,(by simp)⟩⟩
end
theorem checked18_63 : Pack.Checked graph18_63.1 18 reps18_63 :=
  Orchard.Stage.finish joined18_63_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_63L : passes 18 (reps18_63.take 17) = true := by decide +kernel
  private theorem good18_63R : passes 18 (reps18_63.drop 17) = true := by decide +kernel
  private theorem good18_63 : passes 18 reps18_63 = true := divide 17 good18_63L good18_63R
end
theorem valid18_63 : ∀ k ∈ reps18_63, Packing (Keys.row 18 k) := sound good18_63
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_63 : List Nat := []
def set18_63_0 : List Pair := (Classify.Pack.Term.reps18_63.drop 0).zip [.a 0xb0328a245693647813466701271523f34500142514250 0x100020000 19 [0x8818104080800200d80000478a,0x2208030020190000039ab],.a 0xb0328a245693547813453724670615f61200142514250 0x20020143 3 [0xc00001689,0x820204080000378a],.s 0x1002100009000c09140005000100000002024104000230000d0853000008450a01,.s 0x800210208080c002c0405080000000c020241080202380209047300000a41011b,.s 0x201000503020002090022000000060074015a0122030a11200172000800000a04,.s 0x200220a00000100030212000000220010007c0b00010a00260210103400000a0b,.s 0x240001001200060a000414003c0000050402390b000241090a03110000004c0008,.a 0xb0328a264893745817357062461534f31200142514250 0xc0020256 46 [0xc0c02e100841000357a,0x300812c00002689,0xc0803c000029ab]]
def set18_63_8 : List Pair := (Classify.Pack.Term.reps18_63.drop 8).zip [.s 0x60004020006060006024c002d0058004102440028020000010c9a037340000a080001,.a 0xb0328a2745936478173470635f3120615240142514250 0x60000000 4 [0x850184024200c100c0000568a,0xc200c1018000039ab],.s 0x10005011800220012050a00010000040310690621041402590453000002010a0d,.s 0x50005000000120400050a0042000000010a2102220c0503590400000000480006,.s 0x180028090008000160050000000000040008080020000800000040000000081207,.s 0x60300000500000412001206430043004207420c680442052412190442410003090200,.s 0x110408050a080a013a040308410000010218780440003902090473000002481a02,.s 0x104090500040000480142000900000400140900430131001d0473000000041000]
def set18_63_16 : List Pair := (Classify.Pack.Term.reps18_63.drop 16).zip [.s 0x200000003000000000003000b0003000903010101000001000018,.s 0x400030000000000030301000302000101000100000001010a,.s 0x20000000200000000000300030001010103000002000001010014,.s 0x4000600000000020300010001020001000001000000010116,.s 0x1000030000000005020009040000110101000100000010020a,.s 0x100000000000000010000000101010003000500050003000000140101,.s 0x100000000000000030000000300090003000d01050100000000140100,.s 0xa00000000030200040008000803080002010001000000001a]
def set18_63_24 : List Pair := (Classify.Pack.Term.reps18_63.drop 24).zip [.s 0x10040300000000010204010400011100010012000000100207,.s 0x8001100000005021803000201011a0302000000050108,.s 0x100000000000000010000000100010001000500040001000000150101,.s 0x2000000020000000100030001000102000001000001010015,.s 0x120000000000030000050300190003001103090400000001000004,.s 0x5001c0000020502190100020005100311000000040009,.s 0x11000000000000000300000003001109030019010d0800000000040100,.s 0x12000000030000050300190402001101010001000003080200]
def set18_63_32 : List Pair := (Classify.Pack.Term.reps18_63.drop 32).zip [.s 0x1100000204001000040302010000020004010c00000a1c,.s 0x2000000030000000100030001000101010001000002000112]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_63_0 : good 18 openCases18_63 set18_63_0 = true := by decide +kernel
  private theorem pass18_63_8 : good 18 openCases18_63 set18_63_8 = true := by decide +kernel
  private theorem pass18_63_16 : good 18 openCases18_63 set18_63_16 = true := by decide +kernel
  private theorem pass18_63_24 : good 18 openCases18_63 set18_63_24 = true := by decide +kernel
  private theorem pass18_63_32 : good 18 openCases18_63 set18_63_32 = true := by decide +kernel
end
def table18_63 := set18_63_0 ++ set18_63_8 ++ set18_63_16 ++ set18_63_24 ++ set18_63_32
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_63 : Eliminate 18 Classify.Pack.Term.reps18_63 openCases18_63 := by
  exact Audit.Short.finish table18_63 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_63_0 pass18_63_8) pass18_63_16) pass18_63_24) pass18_63_32) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_63 : List Nat := []
theorem final18_63 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_63 retained18_63 :=
  finish18 _ _ _ screened18_63 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_64 : Certificate := ([(0,8),(0,9),(0,11),(1,9),(2,9),(3,10),(4,10),(5,11),(6,11),(7,11),(8,10),(8,11)],[11,0,8,9,10,1,2,3,4,5,6,7],1923628,48)
end Orchard.Orbit
namespace Orchard.Stage
def s18_64_0 : List Triple := Classify.Keys.row 6 0x1ab24b39b48959a679
def s18_64_1 : List Triple := Classify.Keys.row 6 0x1ab24b39b47959a689
def s18_64_2 : List Triple := Classify.Keys.row 6 0x14b23b9ab389479569
def s18_64_3 : List Triple := Classify.Keys.row 6 0x14b23b9ab379469589
def s18_64_4 : List Triple := Classify.Keys.row 6 0x14b23b9ab349589679
def s18_64_5 : List Triple := Classify.Keys.row 6 0x12b34b9ab389479569
def s18_64_6 : List Triple := Classify.Keys.row 6 0x12b34b9ab379469589
def s18_64_7 : List Triple := Classify.Keys.row 3 0x1ab24b39b
def s18_64_8 : List Triple := Classify.Keys.row 3 0x14b23b9ab
def s18_64_9 : List Triple := Classify.Keys.row 3 0x12b34b9ab
def s18_64_10 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_64_0 : List (List Triple) := [s18_64_0,s18_64_1]
private def maps18_64_0 : List Nat := [946149405791011376695427050242049,946150566359798206739692466208769,946149478326560553577300701216769,946150711430896560499574297591809,946151799464134213669697003716609,946151871999683390547705184124929,946149478326560553577300701216768,946151799464134213669697003716608,946150711430896560499574297591808]
def kids18_64_1 : List (List Triple) := [s18_64_2,s18_64_3,s18_64_4]
private def maps18_64_1 : List Nat := [946149478326560553577300701216770,946151799464134213669697003716610,946150711146447766882972001107970,946149478042111759960698404732929,946151799179685420053094707232769,946150566075349413123090169724928,946149478326560553577300701216769,946151871715234596931102887641089,946150711146447766882972001107968,946151799464134213669697003716609,946150711146447766882972001107969,946151871715234596931102887641088,946150566359798206739692466208768,946150711430896560499574297591808,946151799464134213669697003716608]
def kids18_64_2 : List (List Triple) := [s18_64_5,s18_64_6]
private def maps18_64_2 : List Nat := [946149478043218564605120981762049,946151799180792224697517284261889,946150566076456217767512746754048,946149478326560553577300701216769,946151871716341401575525464670209,946150711147554571527394578137088,946151799464134213669697003716609,946150711146447766882972001107969,946151871716341401575525464670208,946150566359798206739692466208768,946150711430896560499574297591808,946151799463027409025274426687488]
def kids18_64_3 : List (List Triple) := [s18_64_7,s18_64_8,s18_64_9]
private def maps18_64_3 : List Nat := [941237258790981985708474369179650,946151871716341401575525464670209,946151871715234596931102887641088,941237258790981985708474369179649,946151871998576585903282607095808,946151871716341401575525464670208,941237259075430779325076665663488]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_64_0 : allSteps graph18_64.1 kids18_64_0 (starPaths graph18_64.1 s18_64_7 0xba8765432109 8) maps18_64_0 = true := by decide +kernel
  theorem branch18_64_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_64_0, Remainder graph18_64.1 B m keys) :
      Remainder graph18_64.1 s18_64_7 m keys :=
    reduce 0xba8765432109 8 maps18_64_0 pass18_64_0 h
  private theorem pass18_64_1 : allSteps graph18_64.1 kids18_64_1 (starPaths graph18_64.1 s18_64_8 0xba8765432109 8) maps18_64_1 = true := by decide +kernel
  theorem branch18_64_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_64_1, Remainder graph18_64.1 B m keys) :
      Remainder graph18_64.1 s18_64_8 m keys :=
    reduce 0xba8765432109 8 maps18_64_1 pass18_64_1 h
  private theorem pass18_64_2 : allSteps graph18_64.1 kids18_64_2 (starPaths graph18_64.1 s18_64_9 0xba8765432109 8) maps18_64_2 = true := by decide +kernel
  theorem branch18_64_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_64_2, Remainder graph18_64.1 B m keys) :
      Remainder graph18_64.1 s18_64_9 m keys :=
    reduce 0xba8765432109 8 maps18_64_2 pass18_64_2 h
  private theorem pass18_64_3 : allSteps graph18_64.1 kids18_64_3 (starPaths graph18_64.1 s18_64_10 0xa9876543210b 6) maps18_64_3 = true := by decide +kernel
  theorem branch18_64_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_64_3, Remainder graph18_64.1 B m keys) :
      Remainder graph18_64.1 s18_64_10 m keys :=
    reduce 0xa9876543210b 6 maps18_64_3 pass18_64_3 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_64 : List Nat := [0x67959a48945739b3783562ab26823416a15814b12707a046025013,0x68959a47945839b3783562ab26723416a15714b12807a046025013,0x67959a56848939b3783452ab24723616a15714b12807a046025013,0x69a58956747939b3683452ab24823717815a14b12607a046025013,0x69a57956848939b3673452ab24723817815a14b12607a046025013,0x69a58956747939b3783452ab24823616815a14b12707a046025013,0x78969a56745939b3583472ab24823616815a14b12707a046025013,0x69a57956848939b3783452ab24723616715a14b12807a046025013,0x67959a48945739b36826a25824b2371ab17814613507a056034012,0x78959a46945739b36826a25824b2371ab16714813507a056034012,0x68959a47945839b36726a25724b2381ab17814613507a056034012,0x78959a46945839b36726a25724b2381ab16814713507a056034012,0x67959a48945739b36826a25824b2371ab17815613407a046035012,0x68959a56747939b34826a25824b2371ab17814513607a046035012,0x68959a47945839b36726a25724b2381ab17815613407a046035012,0x67959a56848939b34726a25724b2381ab17814513607a046035012,0x67959a57848939b35634726a24b2381ab16814512707a046025013,0x67959a57848939b36834526a24b2371ab15614712807a046025013,0x69a58956747939b34826825a24b2371ab17814513607a046035012,0x78969a56745939b34826825a24b2371ab15814713607a046035012,0x69a57956848939b34726725a24b2381ab17814513607a046035012,0x78969a56845939b34726725a24b2381ab15714813607a046035012,0x69a57948945639b36735827825a24b1ab16814712307a034026015,0x69a67857948945639b35825a24b2371ab14713612807a034026015,0x78969a56746845939b35825a24b2371ab14713612807a034026015,0x67959a56849b38934727826a24523b1ab15714813607a046035012,0x67959a49b45838935734627826a23b1ab16814712507a056024013,0x68959a49b45737935834627826a23b1ab16714812507a056024013,0x67959a49b47838935734626a25823b1ab16814512707a056024013,0x68959a49b47837935834626a25723b1ab16714512807a056024013,0x78959a49b46836935834726a25723b1ab16714512807a056024013,0x67959a49b45838935634727826a23b1ab16815712407a046025013,0x67959a57849b38935634726a24823b1ab16814512707a046025013,0x78959a56749b36935834726a24823b1ab16814512707a046025013,0x69a57949b45838936727825a24623b1ab16814713507a056034012,0x69a58949b45737936827825a24623b1ab16714813507a056034012,0x9ab67957845938935634b26a24823716815a14712b07a046025013,0x9ab78956745936935834b26a24823716815a14712b07a046025013,0x9ab57948946736935834b26825a23717816a14512b07a056024013,0x9ab58947946836935734b26725a23817816a14512b07a056024013,0x9ab78946845936935734b26725a23816a15814712b07a056024013,0x9ab57956a48937836934b26824723517a15814612b06704502a013,0x9ab57947846938936734526825a23b16a15814b12707a056024013,0x9ab57948946737836934526825a23b16a15814b12707a056024013,0x9ab58947846937936834526725a23b16a15714b12807a056024013,0x9ab58947946837836934526725a23b16a15714b12807a056024013,0x9ab78946845936935834726725a23b16a15714b12807a056024013,0x9ab78946945836835934726725a23b16a15714b12807a056024013,0x9ab57956a48936935834727824623b17a16814b12506704502a013,0x9ab57856948937936834526a24723b16715a14b12807a046025013,0x9ab57956848937836934526a24723b16715a14b12807a046025013,0x9ab68957945837835634926a24723b16715a14b12807a046025013,0x9ab78956945836835734926a24723b16715a14b12807a046025013,0x9ab57956a48937836934526824723b16715814b12a07a046025013,0x9ab57856947938936734526a24823b16815a14b12707a046025013,0x9ab58956747937836934526a24823b16815a14b12707a046025013,0x9ab67957845938935634726a24823b16815a14b12707a046025013,0x9ab78956745936935834726a24823b16815a14b12707a046025013,0x9ab67958945737835634926a24823b16815a14b12707a046025013,0x9ab78956945736735834926a24823b16815a14b12707a046025013,0x9ab57946945838936726825a24723b17816a14b13507a056034012,0x9ab58946945737936826725a24823b17816a14b13507a056034012,0x9ab67956a46845938935725824723b17814b13612a07a034026015,0x9ab67857946945838935625a24723b16a14b13712807a034026015,0x9ab67957846845938935625a24723b16a14b13712807a034026015,0x9ab78956746845936935825a24723b16a14b13712807a034026015,0x9ab78956746945836835925a24723b16a14b13712807a034026015,0x9ab78946945736835926725a24823b16a15814b13707a056034012,0x9ab68956745937934826a25824723b17815a14b13607a046035012,0x9ab67956845938934726a25724823b17815a14b13607a046035012,0x9ab78956745936934826a25824723b16815a14b13707a046035012,0x9ab78956845936934726a25724823b16715a14b13807a046035012,0x9ab78956745936934826825a24723b16a15814b13707a046035012,0x9ab78956945736834926725a24823b16a15814b13707a046035012,0x9ab78956845936934726725a24823b16a15714b13807a046035012]
theorem sub18_64 : reps18_64 ⊆ reps18_64 := fun _ h => h
private def u18_64_0x0 := Classify.Keys.row 7 0x1ab24b39b48959a67906a
private def u18_64_0x1 := Classify.Keys.row 7 0x1ab24b39b48959a67926a
private def u18_64_0x1x0 := Classify.Keys.row 8 0x1ab24b39b48959a67926a07a
private def u18_64_1x0 := Classify.Keys.row 7 0x1ab24b39b47959a68902a
private def u18_64_1x0x0 := Classify.Keys.row 8 0x1ab24b39b47959a68902a67a
private def u18_64_1x0x0x0 := Classify.Keys.row 9 0x1ab24b39b47959a68902a67a017
private def u18_64_1x0x0x1 := Classify.Keys.row 9 0x1ab24b39b47959a68902a67a037
private def u18_64_1x0x0x2 := Classify.Keys.row 9 0x1ab24b39b47959a68902a67a057
private def u18_64_1x1 := Classify.Keys.row 7 0x1ab24b39b47959a68906a
private def u18_64_1x2 := Classify.Keys.row 7 0x1ab24b39b47959a68907a
private def u18_64_1x2x0 := Classify.Keys.row 8 0x1ab24b39b47959a68907a26a
private def u18_64_2x0 := Classify.Keys.row 7 0x14b23b9ab389479569034
private def u18_64_2x1 := Classify.Keys.row 7 0x14b23b9ab389479569345
private def u18_64_2x2 := Classify.Keys.row 7 0x14b23b9ab389479569346
private def u18_64_3x0 := Classify.Keys.row 7 0x14b23b9ab379469589034
private def u18_64_3x0x0 := Classify.Keys.row 8 0x14b23b9ab379469589034138
private def u18_64_3x0x1 := Classify.Keys.row 8 0x14b23b9ab379469589034368
private def u18_64_3x1 := Classify.Keys.row 7 0x14b23b9ab379469589345
private def u18_64_3x1x0 := Classify.Keys.row 8 0x14b23b9ab379469589345138
private def u18_64_3x1x1 := Classify.Keys.row 8 0x14b23b9ab379469589345368
private def u18_64_3x2 := Classify.Keys.row 7 0x14b23b9ab379469589348
private def u18_64_3x2x0 := Classify.Keys.row 8 0x14b23b9ab379469589348013
private def u18_64_3x2x1 := Classify.Keys.row 8 0x14b23b9ab379469589348035
private def u18_64_3x2x2 := Classify.Keys.row 8 0x14b23b9ab379469589348036
private def u18_64_4x0 := Classify.Keys.row 7 0x14b23b9ab349589679138
private def u18_64_4x1 := Classify.Keys.row 7 0x14b23b9ab349589679368
private def u18_64_4x2 := Classify.Keys.row 7 0x14b23b9ab349589679378
private def u18_64_5x0 := Classify.Keys.row 7 0x12b34b9ab389479569013
private def u18_64_5x1 := Classify.Keys.row 7 0x12b34b9ab389479569135
private def u18_64_5x2 := Classify.Keys.row 7 0x12b34b9ab389479569136
private def u18_64_5x3 := Classify.Keys.row 7 0x12b34b9ab389479569137
private def u18_64_6x0 := Classify.Keys.row 7 0x12b34b9ab379469589138
private def u18_64_6x1 := Classify.Keys.row 7 0x12b34b9ab379469589238
private def u18_64_6x2 := Classify.Keys.row 7 0x12b34b9ab379469589368
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_64_0x0 : Remainder graph18_64.1 u18_64_0x0 18 reps18_64 :=
    close reps18_64 [x28,x3,x0,x1,x2,x4,x39,x13,x30,x38,x52,x15,x24,x32,x17,x26,x34,x47,x11,x12,x14,x21,x31] [946150711147554571527394578137114, 946150711147554571527394578137116, 946150711147554571527394578137119, 946150711147554571527394578137120, 946150711430896560499574297591816, 946149478043218564605120981762082, 946149478326560553577300701216790, 946149478326560553577300701216791, 946149478326560553577300701216788, 946150711147554571527394578137113, 946149478325453748932878124187652, 946149478325453748932878124187655, 946150711430896560499574297591823, 946150711430896560499574297591820, 946150711430896560499574297591825, 946150711430896560499574297591824, 946150711429789755855151720562690, 946150711429789755855151720562688] sub18_64 (by decide +kernel)
  private theorem end18_64_0x1x0 : Remainder graph18_64.1 u18_64_0x1x0 18 reps18_64 :=
    close reps18_64 [x1,x3,x5,x0,x2,x25,x26,x11,x21,x39,x40,x13,x30,x52,x15,x32,x56,x16,x33,x17,x34,x12] [946151871999683390547705184124936, 946151799180792224697517284261922, 946151799464134213669697003716628, 946151871716341401575525464670233, 946151871999683390547705184124940, 946151871999683390547705184124943, 946151871716341401575525464670236, 946151871716341401575525464670234, 946151799463027409025274426687495, 946151799463027409025274426687492, 946151871998576585903282607095808, 946151871998576585903282607095810, 946151871716341401575525464670240, 946151871716341401575525464670239, 946151799464134213669697003716631, 946151799464134213669697003716630, 946151871999683390547705184124944, 946151871999683390547705184124945] sub18_64 (by decide +kernel)
  private theorem end18_64_0x1 : Remainder graph18_64.1 u18_64_0x1 18 reps18_64 := by
    apply split_at [x9]
    have h : ends graph18_64.1 u18_64_0x1 [x9] = [u18_64_0x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_64_0x1x0,(by simp)⟩
  theorem end18_64_0 : Remainder graph18_64.1 s18_64_0 18 reps18_64 := by
    apply split_at [x54]
    have h : ends graph18_64.1 s18_64_0 [x54] = [u18_64_0x0,u18_64_0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_64_0x0,List.forall_mem_cons.mpr ⟨end18_64_0x1,(by simp)⟩⟩
  private theorem end18_64_1x0x0x0 : Remainder graph18_64.1 u18_64_1x0x0x0 18 reps18_64 :=
    close reps18_64 [x3,x5,x2,x25,x56,x33,x11,x13,x15,x17,x12,x24,x26,x21,x41] [941237331610979956206950316638231, 941238564715315963129223913013265, 941238564715315963129223913013256, 941238564715315963129223913013260, 941237331609873151562526736908322, 941237331610979956206950316638230] sub18_64 (by decide +kernel)
  private theorem end18_64_1x0x0x1 : Remainder graph18_64.1 u18_64_1x0x0x1 18 reps18_64 :=
    close reps18_64 [x3,x5,x0,x25,x56,x16,x21,x24,x26,x11,x30,x32,x34,x12,x41] [941238564714209158484800333283360, 941238564715315963129223913013264, 941238564714209158484800333283356, 941238564431973974157045196259328, 941238564714209158484800333283354, 941238564714209158484800333283359] sub18_64 (by decide +kernel)
  private theorem end18_64_1x0x0x2 : Remainder graph18_64.1 u18_64_1x0x0x2 18 reps18_64 :=
    close reps18_64 [x3,x5,x0,x25,x56,x16,x23,x24,x26,x11,x38,x39,x41,x45,x47,x14] [941237331610979956206950316638228, 941238564715315963129223913013263, 941237331327637967234771599884295, 941238564431973974157045196259330, 941237331327637967234771599884292, 941238564714209158484800333283353] sub18_64 (by decide +kernel)
  private theorem end18_64_1x0x0 : Remainder graph18_64.1 u18_64_1x0x0 18 reps18_64 := by
    apply split_at [x6]
    have h : ends graph18_64.1 u18_64_1x0x0 [x6] = [u18_64_1x0x0x0,u18_64_1x0x0x1,u18_64_1x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_64_1x0x0x0,List.forall_mem_cons.mpr ⟨end18_64_1x0x0x1,List.forall_mem_cons.mpr ⟨end18_64_1x0x0x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_64_1x0 : Remainder graph18_64.1 u18_64_1x0 18 reps18_64 := by
    apply split_at [x54]
    have h : ends graph18_64.1 u18_64_1x0 [x54] = [u18_64_1x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_64_1x0x0,(by simp)⟩
  private theorem end18_64_1x1 : Remainder graph18_64.1 u18_64_1x1 18 reps18_64 :=
    close reps18_64 [x28,x3,x0,x1,x2,x4,x39,x41,x15,x24,x32,x45,x17,x26,x34,x47,x12] [946150711147554571527394578137118, 941237331610979956206950316638229, 946150711147554571527394578137121, 941238564715315963129223913013259, 946150711430896560499574297591819, 946150711430896560499574297591817, 946149478326560553577300701216792, 941238564714209158484800333283358, 946149478326560553577300701216787, 946149478326560553577300701216789, 941238564715315963129223913013257, 946149478325453748932878124187654] sub18_64 (by decide +kernel)
  private theorem end18_64_1x2x0 : Remainder graph18_64.1 u18_64_1x2x0 18 reps18_64 :=
    close reps18_64 [x1,x3,x5,x0,x2,x25,x26,x11,x21,x39,x41,x13,x30,x51,x15,x32,x56,x16,x33,x17,x34,x12] [946151871999683390547705184124938, 946151799180792224697517284261923, 946151799464134213669697003716626, 941238564715315963129223913013261, 946151871999683390547705184124941, 946151871999683390547705184124942, 946151871716341401575525464670237, 946151871716341401575525464670235, 946151799463027409025274426687493, 946151799463027409025274426687491, 941237331327637967234771599884291, 946151871998576585903282607095809, 941238564715315963129223913013258, 941238564715315963129223913013262, 941238564714209158484800333283357, 941238564431973974157045196259329, 941238564714209158484800333283355, 941237331609873151562526736908323] sub18_64 (by decide +kernel)
  private theorem end18_64_1x2 : Remainder graph18_64.1 u18_64_1x2 18 reps18_64 := by
    apply split_at [x28]
    have h : ends graph18_64.1 u18_64_1x2 [x28] = [u18_64_1x2x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_64_1x2x0,(by simp)⟩
  theorem end18_64_1 : Remainder graph18_64.1 s18_64_1 18 reps18_64 := by
    apply split_at [x9]
    have h : ends graph18_64.1 s18_64_1 [x9] = [u18_64_1x0,u18_64_1x1,u18_64_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_64_1x0,List.forall_mem_cons.mpr ⟨end18_64_1x1,List.forall_mem_cons.mpr ⟨end18_64_1x2,(by simp)⟩⟩⟩
  private theorem end18_64_2x0 : Remainder graph18_64.1 u18_64_2x0 18 reps18_64 :=
    close reps18_64 [x31,x12,x32,x41,x22,x38,x9,x0,x1,x4,x5,x17,x26,x47,x52,x19,x28,x49,x54] [946150711430896560499574297591868, 946149478326560553577300701216830, 946150566359798206739692466208831, 946149405791011376695427050242112, 946150711430896560499574297591871, 946149478326560553577300701216832, 946150566359798206739692466208828, 946149405791011376695427050242110] sub18_64 (by decide +kernel)
  private theorem end18_64_2x1 : Remainder graph18_64.1 u18_64_2x1 18 reps18_64 :=
    close reps18_64 [x41,x2,x12,x32,x3,x47,x49,x4,x14,x23,x17,x26,x52,x9,x19,x28,x54,x0,x1,x11,x24] [946149405791011376695427050242104, 946151871999683390547705184124982, 946149405791011376695427050242117, 941239724999653999560752503062576, 946150711430896560499574297591850, 946150711146447766882972001108011, 946150566075349413123090169724976, 946151871715234596931102887641137, 946150711146447766882972001108021, 946150711146447766882972001108018] sub18_64 (by decide +kernel)
  private theorem end18_64_2x2 : Remainder graph18_64.1 u18_64_2x2 18 reps18_64 :=
    close reps18_64 [x41,x2,x12,x31,x3,x52,x54,x5,x15,x24,x17,x26,x47,x9,x19,x28,x49,x0,x1,x11,x23] [946149478326560553577300701216824, 946151799464134213669697003716662, 946149478326560553577300701216837, 941239652464104822682744322654256, 946150566359798206739692466208810, 946150566075349413123090169724971, 946150711146447766882972001108016, 946151799179685420053094707232817, 946150566075349413123090169724981, 946150566075349413123090169724978] sub18_64 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_64_2 : Remainder graph18_64.1 s18_64_2 18 reps18_64 := by
    apply split_at [x30]
    have h : ends graph18_64.1 s18_64_2 [x30] = [u18_64_2x0,u18_64_2x1,u18_64_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_64_2x0,List.forall_mem_cons.mpr ⟨end18_64_2x1,List.forall_mem_cons.mpr ⟨end18_64_2x2,(by simp)⟩⟩⟩
  private theorem end18_64_3x0x0 : Remainder graph18_64.1 u18_64_3x0x0 18 reps18_64 :=
    close reps18_64 [x31,x41,x22,x38,x26,x52,x0,x9,x1,x4,x5,x19,x11,x14,x15,x28,x49,x54] [941238419644217609369342081630253, 941237258790981985708474369179692, 941238419644217609369342081630254, 941237258790981985708474369179693, 941238419644217609369342081630255, 941238419644217609369342081630252, 946150566075349413123090169724995, 946150711146447766882972001108029, 941237259075430779325076665663538, 941237259075430779325076665663539, 941237259075430779325076665663537, 941237259075430779325076665663540] sub18_64 (by decide +kernel)
  private theorem end18_64_3x0x1 : Remainder graph18_64.1 u18_64_3x0x1 18 reps18_64 :=
    close reps18_64 [x12,x41,x22,x38,x17,x5,x9,x0,x1,x4,x54,x15,x24,x45,x19,x28,x49] [941238419359768815752739785146420, 941238419359768815752739785146419, 941238419359768815752739785146417, 946151871999683390547705184124989, 941238419359768815752739785146418, 946149405791011376695427050242115, 941237258790981985708474369179712, 946150566359798206739692466208833, 941238419644217609369342081630271, 946150566075349413123090169724994, 941238419644217609369342081630272, 941237258790981985708474369179711] sub18_64 (by decide +kernel)
  private theorem end18_64_3x0 : Remainder graph18_64.1 u18_64_3x0 18 reps18_64 := by
    apply split_at [x34]
    have h : ends graph18_64.1 u18_64_3x0 [x34] = [u18_64_3x0x0,u18_64_3x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_64_3x0x0,List.forall_mem_cons.mpr ⟨end18_64_3x0x1,(by simp)⟩⟩
  private theorem end18_64_3x1x0 : Remainder graph18_64.1 u18_64_3x1x0 18 reps18_64 :=
    close reps18_64 [x2,x41,x3,x26,x52,x14,x19,x0,x11,x15,x49,x4,x23,x45,x9,x28,x54] [941237258790981985708474369179690, 941238419644217609369342081630251, 941237258790981985708474369179691, 946150566359798206739692466208842, 941238419644217609369342081630250, 946150566359798206739692466208839, 941237259075430779325076665663546, 946151871715234596931102887641143, 941237259075430779325076665663544, 946149405506562583078824753758265, 941237259075430779325076665663542, 941237259075430779325076665663547] sub18_64 (by decide +kernel)
  private theorem end18_64_3x1x1 : Remainder graph18_64.1 u18_64_3x1x1 18 reps18_64 :=
    close reps18_64 [x2,x41,x3,x17,x45,x49,x4,x14,x23,x54,x5,x15,x24,x9,x19,x28] [941238419359768815752739785146422, 941238419359768815752739785146424, 941238419359768815752739785146427, 941238419359768815752739785146426, 946150566359798206739692466208825, 946150711430896560499574297591863, 946151871715234596931102887641133, 946151871999683390547705184124972, 946150566359798206739692466208814, 946150711430896560499574297591853, 946150566075349413123090169724975, 946150711146447766882972001108012] sub18_64 (by decide +kernel)
  private theorem end18_64_3x1 : Remainder graph18_64.1 u18_64_3x1 18 reps18_64 := by
    apply split_at [x34]
    have h : ends graph18_64.1 u18_64_3x1 [x34] = [u18_64_3x1x0,u18_64_3x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_64_3x1x0,List.forall_mem_cons.mpr ⟨end18_64_3x1x1,(by simp)⟩⟩
  private theorem end18_64_3x2x0 : Remainder graph18_64.1 u18_64_3x2x0 18 reps18_64 :=
    close reps18_64 [x31,x3,x22,x38,x17,x26,x52,x9,x1,x4,x5,x19,x11,x14,x15,x28,x49,x54] [941238419644217609369342081630282, 941238419359768815752739785146439, 941237258790981985708474369179709, 941238419359768815752739785146437, 941237258790981985708474369179715, 941237258790981985708474369179721] sub18_64 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_64_3x2x1 : Remainder graph18_64.1 u18_64_3x2x1 18 reps18_64 :=
    close reps18_64 [x12,x3,x38,x17,x26,x52,x9,x0,x1,x5,x49,x14,x23,x45,x28] [941238419644217609369342081630269, 941237259075430779325076665663557, 941238419644217609369342081630268, 946149478042111759960698404732996] sub18_64 (by decide +kernel)
  private theorem end18_64_3x2x2 : Remainder graph18_64.1 u18_64_3x2x2 18 reps18_64 :=
    close reps18_64 [x12,x3,x22,x38,x52,x17,x26,x9,x0,x1,x4,x54,x15,x24,x45,x19,x28,x49] [941238419644217609369342081630281, 941238419644217609369342081630275, 946151799464134213669697003716676, 941237258790981985708474369179708, 946150566359798206739692466208840, 946150566359798206739692466208838] sub18_64 (by decide +kernel)
  private theorem end18_64_3x2 : Remainder graph18_64.1 u18_64_3x2 18 reps18_64 := by
    apply split_at [x2]
    have h : ends graph18_64.1 u18_64_3x2 [x2] = [u18_64_3x2x0,u18_64_3x2x1,u18_64_3x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_64_3x2x0,List.forall_mem_cons.mpr ⟨end18_64_3x2x1,List.forall_mem_cons.mpr ⟨end18_64_3x2x2,(by simp)⟩⟩⟩
  theorem end18_64_3 : Remainder graph18_64.1 s18_64_3 18 reps18_64 := by
    apply split_at [x30]
    have h : ends graph18_64.1 s18_64_3 [x30] = [u18_64_3x0,u18_64_3x1,u18_64_3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_64_3x0,List.forall_mem_cons.mpr ⟨end18_64_3x1,List.forall_mem_cons.mpr ⟨end18_64_3x2,(by simp)⟩⟩⟩
  private theorem end18_64_4x0 : Remainder graph18_64.1 u18_64_4x0 18 reps18_64 :=
    close reps18_64 [x32,x2,x31,x41,x26,x52,x19,x0,x11,x14,x15,x3,x22,x38,x9,x28,x49] [946149405506562583078824753758281, 941238419644217609369342081630261, 946151871715234596931102887641146, 946149405506562583078824753758267, 946150711146447766882972001108026, 946150566075349413123090169724987, 946150566075349413123090169725001, 941237259075430779325076665663541] sub18_64 (by decide +kernel)
  private theorem end18_64_4x1 : Remainder graph18_64.1 u18_64_4x1 18 reps18_64 :=
    close reps18_64 [x41,x2,x12,x31,x17,x39,x3,x22,x38,x54,x5,x15,x24,x9,x19,x28,x49,x0,x1,x11,x23] [946150711430896560499574297591866, 946150566359798206739692466208827, 946149405791011376695427050242121, 941238419359768815752739785146421, 946149405791011376695427050242100, 946149478326560553577300701216819, 941238419644217609369342081630270, 946151799179685420053094707232819, 941237258790981985708474369179710, 946150566075349413123090169724980] sub18_64 (by decide +kernel)
  private theorem end18_64_4x2 : Remainder graph18_64.1 u18_64_4x2 18 reps18_64 :=
    close reps18_64 [x41,x2,x12,x31,x17,x40,x3,x22,x38,x58,x6,x16,x25,x9,x19,x28,x49,x0,x1,x11,x23] [946151871999683390547705184124986, 946149405791011376695427050242107, 946150566359798206739692466208841, 941237258790981985708474369179701, 946150566359798206739692466208820, 946151799464134213669697003716659, 941237259075430779325076665663550, 946149478042111759960698404732979, 941238419359768815752739785146430, 946149405506562583078824753758260] sub18_64 (by decide +kernel)
  theorem end18_64_4 : Remainder graph18_64.1 s18_64_4 18 reps18_64 := by
    apply split_at [x34]
    have h : ends graph18_64.1 s18_64_4 [x34] = [u18_64_4x0,u18_64_4x1,u18_64_4x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_64_4x0,List.forall_mem_cons.mpr ⟨end18_64_4x1,List.forall_mem_cons.mpr ⟨end18_64_4x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_64_5x0 : Remainder graph18_64.1 u18_64_5x0 18 reps18_64 :=
    close reps18_64 [x31,x21,x32,x3,x9,x1,x4,x5,x13,x17,x19,x14,x15,x41,x22,x26,x47,x52,x28] [946150711146447766882972001108006, 946149405791011376695427050242084, 946150566075349413123090169724966, 946149478326560553577300701216804] sub18_64 (by decide +kernel)
  private theorem end18_64_5x1 : Remainder graph18_64.1 u18_64_5x1 18 reps18_64 :=
    close reps18_64 [x2,x21,x32,x13,x17,x19,x0,x15,x38,x41,x3,x22,x47,x49,x4,x23,x26,x52,x9,x28,x54] [946150711147554571527394578137126, 946149405789904572051004473212964, 946150566075349413123090169724969, 941239725000760804205176082792489] sub18_64 (by decide +kernel)
  private theorem end18_64_5x2 : Remainder graph18_64.1 u18_64_5x2 18 reps18_64 :=
    close reps18_64 [x2,x21,x31,x13,x17,x19,x0,x14,x39,x41,x3,x22,x52,x54,x5,x24,x26,x47,x9,x28,x49] [946150566076456217767512746754086, 946149478325453748932878124187684, 946150711146447766882972001108009, 941239652465211627327167902384169] sub18_64 (by decide +kernel)
  private theorem end18_64_5x3 : Remainder graph18_64.1 u18_64_5x3 18 reps18_64 :=
    close reps18_64 [x31,x2,x21,x13,x17,x19,x0,x14,x41,x3,x22,x38,x56,x58,x6,x46,x9,x28] [946150711147554571527394578137129, 941239652464104822682744322654249, 946150566076456217767512746754089, 941239724999653999560752503062569] sub18_64 (by decide +kernel)
  theorem end18_64_5 : Remainder graph18_64.1 s18_64_5 18 reps18_64 := by
    apply split_at [x12]
    have h : ends graph18_64.1 s18_64_5 [x12] = [u18_64_5x0,u18_64_5x1,u18_64_5x2,u18_64_5x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_64_5x0,List.forall_mem_cons.mpr ⟨end18_64_5x1,List.forall_mem_cons.mpr ⟨end18_64_5x2,List.forall_mem_cons.mpr ⟨end18_64_5x3,(by simp)⟩⟩⟩⟩
  private theorem end18_64_6x0 : Remainder graph18_64.1 u18_64_6x0 18 reps18_64 :=
    close reps18_64 [x41,x2,x21,x31,x26,x52,x13,x19,x0,x14,x15,x3,x22,x38,x9,x28,x49,x1,x4,x5,x23,x45] [941237258790981985708474369179688, 941237258790981985708474369179687, 941238419644217609369342081630247, 941238419644217609369342081630246, 941238419644217609369342081630248, 941237258790981985708474369179686, 946150711429789755855151720562727, 946150566358691402095269889179688, 941237259075430779325076665663524, 946149405506562583078824753758245] sub18_64 (by decide +kernel)
  private theorem end18_64_6x1 : Remainder graph18_64.1 u18_64_6x1 18 reps18_64 :=
    close reps18_64 [x41,x2,x12,x31,x17,x52,x22,x28,x1,x23,x24,x3,x13,x38,x9,x19,x49,x0,x4,x5,x14,x45] [941237258792088790352897948909608, 941237258792088790352897948909607, 941238419643110804724918501900327, 941238419643110804724918501900326, 941238419643110804724918501900328, 941237258792088790352897948909606, 946150711430896560499574297591847, 946150566359798206739692466208808, 941237259074323974680653085933604, 946149405507669387723247330787365] sub18_64 (by decide +kernel)
  private theorem end18_64_6x2 : Remainder graph18_64.1 u18_64_6x2 18 reps18_64 :=
    close reps18_64 [x12,x2,x21,x41,x17,x26,x3,x13,x22,x38,x54,x5,x15,x24,x45,x9,x19,x28,x49] [946151871715234596931102887641127, 946149405506562583078824753758248, 946150566359798206739692466208805, 941238419359768815752739785146404, 946150566358691402095269889179685, 941238419360875620397163364876324, 946151871716341401575525464670247, 946149405507669387723247330787368] sub18_64 (by decide +kernel)
  theorem end18_64_6 : Remainder graph18_64.1 s18_64_6 18 reps18_64 := by
    apply split_at [x34]
    have h : ends graph18_64.1 s18_64_6 [x34] = [u18_64_6x0,u18_64_6x1,u18_64_6x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_64_6x0,List.forall_mem_cons.mpr ⟨end18_64_6x1,List.forall_mem_cons.mpr ⟨end18_64_6x2,(by simp)⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_64_0 : Remainder graph18_64.1 s18_64_7 18 reps18_64 := by
    apply branch18_64_0
    unfold kids18_64_0
    exact List.forall_mem_cons.mpr ⟨end18_64_0,List.forall_mem_cons.mpr ⟨end18_64_1,(by simp)⟩⟩
  private theorem joined18_64_1 : Remainder graph18_64.1 s18_64_8 18 reps18_64 := by
    apply branch18_64_1
    unfold kids18_64_1
    exact List.forall_mem_cons.mpr ⟨end18_64_2,List.forall_mem_cons.mpr ⟨end18_64_3,List.forall_mem_cons.mpr ⟨end18_64_4,(by simp)⟩⟩⟩
  private theorem joined18_64_2 : Remainder graph18_64.1 s18_64_9 18 reps18_64 := by
    apply branch18_64_2
    unfold kids18_64_2
    exact List.forall_mem_cons.mpr ⟨end18_64_5,List.forall_mem_cons.mpr ⟨end18_64_6,(by simp)⟩⟩
  private theorem joined18_64_3 : Remainder graph18_64.1 s18_64_10 18 reps18_64 := by
    apply branch18_64_3
    unfold kids18_64_3
    exact List.forall_mem_cons.mpr ⟨joined18_64_0,List.forall_mem_cons.mpr ⟨joined18_64_1,List.forall_mem_cons.mpr ⟨joined18_64_2,(by simp)⟩⟩⟩
end
theorem checked18_64 : Pack.Checked graph18_64.1 18 reps18_64 :=
  Orchard.Stage.finish joined18_64_3
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_64LL : passes 18 ((reps18_64.take 37).take 18) = true := by decide +kernel
  private theorem good18_64LR : passes 18 ((reps18_64.take 37).drop 18) = true := by decide +kernel
  private theorem good18_64L : passes 18 (reps18_64.take 37) = true := divide 18 good18_64LL good18_64LR
  private theorem good18_64RL : passes 18 ((reps18_64.drop 37).take 19) = true := by decide +kernel
  private theorem good18_64RR : passes 18 ((reps18_64.drop 37).drop 19) = true := by decide +kernel
  private theorem good18_64R : passes 18 (reps18_64.drop 37) = true := divide 19 good18_64RL good18_64RR
  private theorem good18_64 : passes 18 reps18_64 = true := divide 37 good18_64L good18_64R
end
theorem valid18_64 : ∀ k ∈ reps18_64, Packing (Keys.row 18 k) := sound good18_64
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_64 : List Nat := [0x78969a56745939b3583472ab24823616815a14b12707a046025013,0x78969a56745939b34826825a24b2371ab15814713607a046035012,0x9ab78946945836835934726725a23b16a15714b12807a056024013,0x9ab78956745936935834726a24823b16815a14b12707a046025013,0x9ab78956745936934826a25824723b16815a14b13707a046035012]
def set18_64_0 : List Pair := (Classify.Pack.Term.reps18_64.drop 0).zip [.s 0x110000050200020000000208010000040100000012000000010110081f,.s 0x1100000500000200000002080100000401000000120000000101080807,.s 0x4000000000006001a000000020400000002000000010000000001001c0207,.s 0x40000000000020006000000030401000100000000010200000200000c001d,.s 0x400000000000200060000000304010001000000000102000002000014001d,.s 0x4000000000006000a000002000411010000000000010000000011000c0004,.k,.s 0x4000000000006001200000200040901000000000001000000000900140004]
def set18_64_8 : List Pair := (Classify.Pack.Term.reps18_64.drop 8).zip [.s 0x1000001000000010000000100000000060012001200000012000a0202,.a 0xb1a24a072694678814256057172345f51300123412340 0x200407ab 1 [0x2040c0000259a],.s 0x100000100000001000000010000000006000a000a0000000a00120202,.a 0xb1a24a072694678816236057371425f51300123412340 0x20001ab9 1 [0x81000139b],.s 0x1200000001000004020000001200000502000201080000000201100810,.s 0x1000000000001000001000000010000000006001a000400000002001c0202,.s 0x1200000001000004020000001200000500000201080000000201080808,.s 0x1000000000001000001000000010000000006001a000400000002001c0202]
def set18_64_16 : List Pair := (Classify.Pack.Term.reps18_64.drop 16).zip [.s 0x500000000000400040000000004000000000400100004000002000100001e,.s 0x500000000000400100000000004000000000400040004000002000100001e,.s 0x1000000000100010000000000010000000006000a001400000012000c0404,.k,.s 0x10000000001000100000000000100000000060012000c0000000a00140404,.a 0xb1a24a072594578814234607371526f61300123512350 0x200407a8 1 [0xc0000139b],.s 0x1000000009041803000000000000000604001108090000020100020012,.s 0x90000000000100000040000000000000300000903000b00080000030100020012]
def set18_64_24 : List Pair := (Classify.Pack.Term.reps18_64.drop 24).zip [.a 0xb1a24a072594578812354037172356f36100152615260 0x400407a8 2 [0x100000139b,0x408100000269a],.s 0x300000000000100040000011c0000000001020004000600000100000a031b,.s 0x1000000040104000100000000000000050201000600000201001e000c,.s 0x1000000040104000100000000000000050201000600000201001e0014,.s 0x50000000400100000000900000000030502050002000001000002050f,.s 0x500000004000800000009000000000305020500020000010000020517,.a 0xb1a23a072693678812356057172534f51400132413240 0x20001ab9 1 [],.s 0x500000104001203000000000000000009001101160000020100040205]
def set18_64_32 : List Pair := (Classify.Pack.Term.reps18_64.drop 32).zip [.s 0x500000000001000040000000900000000030502110004000001000002050f,.a 0xb1a23a072693678816246047571234f45100132513250 0x200407ab 2 [0xc0000159a],.s 0x3000000010004000001040000000000040102000600000100000c001e,.s 0x30000000100040000010400000000000401020006000001000014001e,.s 0x100000000004000000302000100410009020c004500000100000100580206,.s 0x3000400050006000c0000000302030471020500050071000001000211010c0409,.s 0x1100000008000006030001001005010001000500000001020104000010,.s 0xc000000440004004400044042000900180201000103000200010005000001009e051b]
def set18_64_40 : List Pair := (Classify.Pack.Term.reps18_64.drop 40).zip [.s 0x60000000c060c002c0000022000091011010100010200000000080548000a011a,.s 0x1200000102000000000103000b000708010015011000000910010404100810,.s 0x300060001032106060004012c042900410041004101050041040200000310001a010c,.s 0x500040005000000060142012800030001400002410005004001000009006000020185,.s 0x3000200050105000601060100000a00480041014001040041050a0008007100060505,.s 0x3000200050105000601060100000a00480041014001040041050a0008007100060505,.s 0xc0000000c0041004205040108020804004001020001044001000400000548028a079a,.k]
def set18_64_48 : List Pair := (Classify.Pack.Term.reps18_64.drop 48).zip [.s 0x50110041100010842010200020003010340000841000400400154002100350018029d,.s 0x5000000210c05005609241004000002034000020900500040000a020000080002008a,.s 0x300110004000500020a0600120041000a004109080041004101020000030101140019,.s 0x300000200090407000e004c04000246064300810201025400810b02010403780050061e,.a 0xb1423934568123646072671a2a0715f73500132513250 0x40040254 1 [0xc20001458,0x4081400002789],.s 0x30000000100050010000601100301000900410301020d00414044000003000056071b,.s 0x1000140c000014006208260300020800000b0000090000014002000310011a0407,.s 0x140004000400000800003a010102000000080000090000000000050071010c0004]
def set18_64_56 : List Pair := (Classify.Pack.Term.reps18_64.drop 56).zip [.s 0x400040004000c0062000e020102080000010002010000010000040378015a020e,.k,.s 0x4000c0006000e004e040c02010603000000010201000003000004006801400219,.s 0xc000c0006004e0116141403011202000000080008000001400201060103120219,.s 0x80200012306000043012600000502000000160210000000100208007011140519,.s 0x80200012306000103002e001805020000001601100000000801080070090c0519,.s 0x30018000401000a29060208410420080100410002004100134050020110280212035f,.s 0x4030c000a000300090410000504660000000300000d6002030100030802190b05]
def set18_64_64 : List Pair := (Classify.Pack.Term.reps18_64.drop 64).zip [.s 0xc00060002000800080420000408470000000200000d4106000101033800030107,.s 0x11000400001400000910000004044200000002000001610010010103090000001c,.a 0xb1423935468123640372f37107a056a16250152615260 0x200407a8 2 [0x800001789],.a 0xb1423935468152440357f37107a026a16250125612560 0x600014b9 4 [0x2400001789],.s 0x1000000000000010104010000400000000a00120000004e0104014a00140642,.s 0x1001020804000401100000080401140000030600000000001600000438023a0909,.k,.a 0xb1423936458132446073671a2a0715f72500123512350 0x400207a8 8 [0x1000001789,0x10000019ab]]
def set18_64_72 : List Pair := (Classify.Pack.Term.reps18_64.drop 72).zip [.s 0x10000000000010008010801000000010801020000000600060042005c0555,.s 0x30208004300060401002a04100312000000000006000001320502062002600144,.s 0x30001010402040103002e00180012000001080064000001140104036202340409]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_64_0 : good 18 openCases18_64 set18_64_0 = true := by decide +kernel
  private theorem pass18_64_8 : good 18 openCases18_64 set18_64_8 = true := by decide +kernel
  private theorem pass18_64_16 : good 18 openCases18_64 set18_64_16 = true := by decide +kernel
  private theorem pass18_64_24 : good 18 openCases18_64 set18_64_24 = true := by decide +kernel
  private theorem pass18_64_32 : good 18 openCases18_64 set18_64_32 = true := by decide +kernel
  private theorem pass18_64_40 : good 18 openCases18_64 set18_64_40 = true := by decide +kernel
  private theorem pass18_64_48 : good 18 openCases18_64 set18_64_48 = true := by decide +kernel
  private theorem pass18_64_56 : good 18 openCases18_64 set18_64_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_64_64 : good 18 openCases18_64 set18_64_64 = true := by decide +kernel
  private theorem pass18_64_72 : good 18 openCases18_64 set18_64_72 = true := by decide +kernel
end
def table18_64 := set18_64_0 ++ set18_64_8 ++ set18_64_16 ++ set18_64_24 ++ set18_64_32 ++ set18_64_40 ++ set18_64_48 ++ set18_64_56 ++ set18_64_64 ++ set18_64_72
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_64 : Eliminate 18 Classify.Pack.Term.reps18_64 openCases18_64 := by
  exact Audit.Short.finish table18_64 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_64_0 pass18_64_8) pass18_64_16) pass18_64_24) pass18_64_32) pass18_64_40) pass18_64_48) pass18_64_56) pass18_64_64) pass18_64_72) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_64 : List Nat := []
theorem final18_64 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_64 retained18_64 :=
  finish18 _ _ _ screened18_64 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_65 : Certificate := ([(0,8),(0,9),(0,10),(1,9),(2,10),(3,10),(4,11),(5,11),(6,11),(7,11),(8,9),(8,11)],[0,1,8,9,10,11,2,3,4,5,6,7],1672228,48)
end Orchard.Orbit
namespace Orchard.Stage
def s18_65_0 : List Triple := Classify.Keys.row 6 0x3b1ab29b017026045
def s18_65_1 : List Triple := Classify.Keys.row 6 0x3b1ab29b012047056
def s18_65_2 : List Triple := Classify.Keys.row 6 0x3b12b9ab017026045
def s18_65_3 : List Triple := Classify.Keys.row 6 0x1b23b9ab027036045
def s18_65_4 : List Triple := Classify.Keys.row 3 0x3b1ab29b
def s18_65_5 : List Triple := Classify.Keys.row 3 0x3b12b9ab
def s18_65_6 : List Triple := Classify.Keys.row 3 0x1b23b9ab
def s18_65_7 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_65_0 : List (List Triple) := [s18_65_0,s18_65_1]
private def maps18_65_0 : List Nat := [946150566359798206739692466208769,946150711430896560499574297591809,946148086550710722226653269065729,946149247119497552270677093122048,946149392190595906026451862028288,946150552759382736070717277995008,946149251652969375829659666874368,946149405791011376695427050242048,946150566359798206739692466208768,946149469259616906467308086755328,946149478326560553577300701216768,946150711430896560499574297591808,946151790397190566559704389255168,946151799464134213669697003716608,946151867466211566992829672849408]
def kids18_65_1 : List (List Triple) := [s18_65_2]
private def maps18_65_1 : List Nat := [946149247119497552270677093122048,946149392190595906026451862028288,946150552759382736070717277995008,946149251652969375829659666874368,946149405791011376695427050242048,946150566359798206739692466208768,946149469259616906467308086755328,946149478326560553577300701216768,946150711430896560499574297591808,946151790397190566559704389255168,946151799464134213669697003716608,946151867466211566992829672849408]
def kids18_65_2 : List (List Triple) := [s18_65_3]
private def maps18_65_2 : List Nat := [946149247119497552270677093122048,946149392190595906026451862028288,946150552759382736070717277995008,946149251652969375829659666874368,946149405791011376695427050242048,946150566359798206739692466208768,946149469259616906467308086755328,946149478326560553577300701216768,946150711430896560499574297591808,946151790397190566559704389255168,946151799464134213669697003716608,946150706879715862633937553850368]
def kids18_65_3 : List (List Triple) := [s18_65_4,s18_65_5,s18_65_6]
private def maps18_65_3 : List Nat := [946148086533001847915892036599810,946151871981974516236943951659009,946151871981974516236943951659008,946148086550710722226653269065729,946148086550710722226653269065728]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_65_0 : allSteps graph18_65.1 kids18_65_0 (starPaths graph18_65.1 s18_65_4 0xba9876543210 8) maps18_65_0 = true := by decide +kernel
  theorem branch18_65_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_65_0, Remainder graph18_65.1 B m keys) :
      Remainder graph18_65.1 s18_65_4 m keys :=
    reduce 0xba9876543210 8 maps18_65_0 pass18_65_0 h
  private theorem pass18_65_1 : allSteps graph18_65.1 kids18_65_1 (starPaths graph18_65.1 s18_65_5 0xba9876543210 8) maps18_65_1 = true := by decide +kernel
  theorem branch18_65_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_65_1, Remainder graph18_65.1 B m keys) :
      Remainder graph18_65.1 s18_65_5 m keys :=
    reduce 0xba9876543210 8 maps18_65_1 pass18_65_1 h
  private theorem pass18_65_2 : allSteps graph18_65.1 kids18_65_2 (starPaths graph18_65.1 s18_65_6 0xba9876543210 8) maps18_65_2 = true := by decide +kernel
  theorem branch18_65_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_65_2, Remainder graph18_65.1 B m keys) :
      Remainder graph18_65.1 s18_65_6 m keys :=
    reduce 0xba9876543210 8 maps18_65_2 pass18_65_2 h
  private theorem pass18_65_3 : allSteps graph18_65.1 kids18_65_3 (starPaths graph18_65.1 s18_65_7 0xa9876543210b 6) maps18_65_3 = true := by decide +kernel
  theorem branch18_65_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_65_3, Remainder graph18_65.1 B m keys) :
      Remainder graph18_65.1 s18_65_7 m keys :=
    reduce 0xa9876543210b 6 maps18_65_3 pass18_65_3 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_65 : List Nat := [0x79a68a56947845a35834929b2462371ab15713612806703b025014,0x79a58a56946a45736834929b2482371ab17813512606703b025014,0x78a69a57946845a35634929b2472381ab15813712606703b025014,0x69a58a57947a45636834929b2482371ab17813512606703b025014,0x79a56a48a46945736835929b2782341ab15813712606703b025014,0x78a69a56847945a35934629b2482371ab15713812606703b025014,0x78a69a56847945a35934829b2462371ab15713612806703b025014,0x69a57a48a47936835929b2582462371ab17815613406704503b012,0x69a57a48a47945636835929b2782341ab15813712606703b025014,0x79a58a46a45936935734829b2682471ab17815612306703b025014,0x78a59a56847946a36934529b2482371ab15713812606703b025014,0x78a57956a49a46836934529b2472381ab15813712606703b025014,0x69a58a47a46845937935629b2782341ab15713812606703b025014,0x69a57a48a45937935834629b2682471ab17815612306703b025014,0x69a57a56848a45937934629b2472381ab17813512606703b025014,0x68a59a47a46945837935629b2782341ab15713812606703b025014,0x68a59a47a46937935829b2572482361ab17815613406704503b012,0x68a57a56949a45837934629b2472381ab17813512606703b025014,0x9ab57a56846a45937934827826923b18a14713612506703502401b,0x9ab57a56946a45837834927926823b18a14713612506703502401b,0x9ab58a56946a45737834927926823b17a14813612506703502401b,0x9ab57a56947846a36834927925823b18a14513712606703502401b,0x9ab78a56946a45736834927925823b15a14813712606703502401b,0x9ab57856a48a45936934727926823b17a14613812506703502401b,0x9ab78a56a46845936934727925823b15714a13812606703502401b,0x9ab58a56946a45737834927924823617a16813512b06703b025014,0x9ab58a56946a45737934827824923617a16813512b06703b025014,0x9ab57856a48a45936934727924623817a16813512b06703b025014,0x9ab57856a48a45937934626924723817a16813512b06703b025014,0x9ab56a47a46845937935827826923418a15713612b06703b025014,0x9ab56a47a46945837835927926823418a15713612b06703b025014,0x9ab68a56947845a35734927924623817a15813612b06703b025014,0x9ab68a56947945a35734827824623917a15813612b06703b025014,0x9ab56a48a46945737835927926823417a15813612b06703b025014,0x9ab57956a48a46937834526824723917a15813612b06703b025014,0x9ab68a56947a45835734927924623817815a13612b06703b025014,0x9ab68a57947a45635834926924823717815a13612b06703b025014,0x9ab68a57846945a35934727924823617a15613812b06703b025014,0x9ab68a57847945a35934626924823717a15613812b06703b025014,0x9ab58a47846a45936935727926823417a15613812b06703b025014,0x9ab58a57947846a36934526824923717a15613812b06703b025014]
theorem sub18_65 : reps18_65 ⊆ reps18_65 := fun _ h => h
private def u18_65_0x0 := Classify.Keys.row 7 0x03b1ab29b017026045123
private def u18_65_0x1 := Classify.Keys.row 7 0x03b1ab29b017026045124
private def u18_65_0x2 := Classify.Keys.row 7 0x03b1ab29b017026045125
private def u18_65_0x3 := Classify.Keys.row 7 0x03b1ab29b017026045128
private def u18_65_1x0 := Classify.Keys.row 7 0x03b1ab29b012047056134
private def u18_65_1x1 := Classify.Keys.row 7 0x03b1ab29b012047056145
private def u18_65_1x2 := Classify.Keys.row 7 0x03b1ab29b012047056146
private def u18_65_1x3 := Classify.Keys.row 7 0x03b1ab29b012047056148
private def u18_65_2x0 := Classify.Keys.row 7 0x03b12b9ab01702604514a
private def u18_65_2x0x0 := Classify.Keys.row 8 0x03b12b9ab01702604514a135
private def u18_65_2x0x1 := Classify.Keys.row 8 0x03b12b9ab01702604514a136
private def u18_65_2x0x2 := Classify.Keys.row 8 0x03b12b9ab01702604514a138
private def u18_65_2x1 := Classify.Keys.row 7 0x03b12b9ab01702604515a
private def u18_65_2x1x0 := Classify.Keys.row 8 0x03b12b9ab01702604515a134
private def u18_65_2x1x1 := Classify.Keys.row 8 0x03b12b9ab01702604515a136
private def u18_65_2x1x2 := Classify.Keys.row 8 0x03b12b9ab01702604515a138
private def u18_65_2x2 := Classify.Keys.row 7 0x03b12b9ab01702604516a
private def u18_65_2x3 := Classify.Keys.row 7 0x03b12b9ab01702604518a
private def u18_65_3x0 := Classify.Keys.row 7 0x01b23b9ab027036045249
private def u18_65_3x1 := Classify.Keys.row 7 0x01b23b9ab027036045259
private def u18_65_3x2 := Classify.Keys.row 7 0x01b23b9ab027036045269
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_65_0x0 : Remainder graph18_65.1 u18_65_0x0 18 reps18_65 :=
    close reps18_65 [x13,x14,x22,x23,x35,x30,x31,x32,x33,x63,x42,x48,x53,x43,x49,x54,x58] [946148091084182545785635842818057, 946148091084182545785635842818061, 946148086550710722226653269065741, 946148086550710722226653269065737] sub18_65 (by decide +kernel)
  private theorem end18_65_0x1 : Remainder graph18_65.1 u18_65_0x1 18 reps18_65 :=
    close reps18_65 [x12,x14,x15,x21,x23,x25,x42,x43,x30,x39,x40,x63,x35,x48,x53,x49,x54,x58,x32,x45,x51] [946148091084182545785635842818052, 946148091084182545785635842818056, 946148091084182545785635842818059, 946148091084182545785635842818050, 946148091084182545785635842818049, 946148091084182545785635842818051, 946148091084182545785635842818065, 946148091084182545785635842818062, 946148091084182545785635842818058, 946148091084182545785635842818053, 946148091084182545785635842818063, 946148091084182545785635842818060] sub18_65 (by decide +kernel)
  private theorem end18_65_0x2 : Remainder graph18_65.1 u18_65_0x2 18 reps18_65 :=
    close reps18_65 [x12,x13,x15,x21,x22,x25,x48,x49,x31,x45,x46,x63,x35,x42,x53,x43,x54,x58,x32,x39,x51] [946148086550710722226653269065732, 946148086550710722226653269065736, 946148086550710722226653269065739, 946148086550710722226653269065730, 946148086550710722226653269065729, 946148086550710722226653269065731, 946148086550710722226653269065745, 946148086550710722226653269065742, 946148086550710722226653269065738, 946148086550710722226653269065733, 946148086550710722226653269065743, 946148086550710722226653269065740] sub18_65 (by decide +kernel)
  private theorem end18_65_0x3 : Remainder graph18_65.1 u18_65_0x3 18 reps18_65 :=
    close reps18_65 [x13,x12,x14,x21,x22,x23,x61,x34,x41,x47,x63,x35,x42,x48,x54] [946148091084182545785635842818048, 946148091084182545785635842818054, 946148086550710722226653269065734, 946148086550710722226653269065728] sub18_65 (by decide +kernel)
  theorem end18_65_0 : Remainder graph18_65.1 s18_65_0 18 reps18_65 := by
    apply split_at [x11]
    have h : ends graph18_65.1 s18_65_0 [x11] = [u18_65_0x0,u18_65_0x1,u18_65_0x2,u18_65_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_65_0x0,List.forall_mem_cons.mpr ⟨end18_65_0x1,List.forall_mem_cons.mpr ⟨end18_65_0x2,List.forall_mem_cons.mpr ⟨end18_65_0x3,(by simp)⟩⟩⟩⟩
  private theorem end18_65_1x0 : Remainder graph18_65.1 u18_65_1x0 18 reps18_65 :=
    close reps18_65 [x14,x15,x21,x22,x23,x24,x25,x35,x31,x32,x33,x42,x43,x38,x39,x63,x49,x54] [946149478326560553577300701216784, 946149478326560553577300701216775, 946149405791011376695427050242055, 946149405791011376695427050242064] sub18_65 (by decide +kernel)
  private theorem end18_65_1x1 : Remainder graph18_65.1 u18_65_1x1 18 reps18_65 :=
    close reps18_65 [x12,x15,x16,x22,x23,x21,x24,x25,x42,x43,x30,x39,x48,x49,x31,x46,x63,x35,x53,x54,x58] [946151717861641389681937800757264, 946151717861641389681937800757255, 946148240688752723100634777387024, 946148240688752723100634777387015] sub18_65 (by decide +kernel)
  private theorem end18_65_1x2 : Remainder graph18_65.1 u18_65_1x2 18 reps18_65 :=
    close reps18_65 [x12,x14,x16,x22,x24,x21,x23,x25,x42,x43,x30,x38,x53,x54,x32,x51,x63,x35,x48,x49,x58] [946151790397190566559704389255184, 946151790397190566559704389255175, 946148168153203546218761126412304, 946148168153203546218761126412295] sub18_65 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_65_1x3 : Remainder graph18_65.1 u18_65_1x3 18 reps18_65 :=
    close reps18_65 [x14,x12,x15,x22,x26,x21,x23,x24,x42,x43,x30,x38,x61,x34,x47,x52,x63,x35,x48,x53] [946150552759382736070717277995015, 946150552759382736070717277995024, 946150480223833559192950689497095, 946150480223833559192950689497104] sub18_65 (by decide +kernel)
  theorem end18_65_1 : Remainder graph18_65.1 s18_65_1 18 reps18_65 := by
    apply split_at [x13]
    have h : ends graph18_65.1 s18_65_1 [x13] = [u18_65_1x0,u18_65_1x1,u18_65_1x2,u18_65_1x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_65_1x0,List.forall_mem_cons.mpr ⟨end18_65_1x1,List.forall_mem_cons.mpr ⟨end18_65_1x2,List.forall_mem_cons.mpr ⟨end18_65_1x3,(by simp)⟩⟩⟩⟩
  private theorem end18_65_2x0x0 : Remainder graph18_65.1 u18_65_2x0x0 18 reps18_65 :=
    close reps18_65 [x15,x49,x54,x58,x21,x22,x23,x27,x25,x30,x35,x32,x33,x42,x39,x40,x48] [946148086550710722226653269065761, 946148086550710722226653269065762, 946148086550710722226653269065759, 946148086550710722226653269065760] sub18_65 (by decide +kernel)
  private theorem end18_65_2x0x1 : Remainder graph18_65.1 u18_65_2x0x1 18 reps18_65 :=
    close reps18_65 [x14,x54,x49,x58,x21,x22,x27,x23,x25,x30,x35,x31,x33,x39,x53] [946148086550710722226653269065756, 946148086550710722226653269065755, 946148086550710722226653269065754, 946148086550710722226653269065753] sub18_65 (by decide +kernel)
  private theorem end18_65_2x0x2 : Remainder graph18_65.1 u18_65_2x0x2 18 reps18_65 :=
    close reps18_65 [x14,x61,x49,x54,x21,x22,x26,x27,x23,x30,x35,x31,x32,x41,x42,x39,x48,x53] [946148086550710722226653269065766, 946148086550710722226653269065765, 946148086550710722226653269065768, 946148086550710722226653269065767] sub18_65 (by decide +kernel)
  private theorem end18_65_2x0 : Remainder graph18_65.1 u18_65_2x0 18 reps18_65 := by
    apply split_at [x12]
    have h : ends graph18_65.1 u18_65_2x0 [x12] = [u18_65_2x0x0,u18_65_2x0x1,u18_65_2x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_65_2x0x0,List.forall_mem_cons.mpr ⟨end18_65_2x0x1,List.forall_mem_cons.mpr ⟨end18_65_2x0x2,(by simp)⟩⟩⟩
  private theorem end18_65_2x1x0 : Remainder graph18_65.1 u18_65_2x1x0 18 reps18_65 :=
    close reps18_65 [x15,x43,x54,x58,x21,x22,x23,x27,x25,x31,x35,x32,x33,x42,x39,x40,x48,x45,x46] [946148091084182545785635842818081, 946148091084182545785635842818082, 946148091084182545785635842818079, 946148091084182545785635842818080] sub18_65 (by decide +kernel)
  private theorem end18_65_2x1x1 : Remainder graph18_65.1 u18_65_2x1x1 18 reps18_65 :=
    close reps18_65 [x13,x54,x43,x58,x21,x23,x27,x22,x25,x31,x35,x30,x33,x45,x53] [946148091084182545785635842818076, 946148091084182545785635842818075, 946148091084182545785635842818074, 946148091084182545785635842818073] sub18_65 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_65_2x1x2 : Remainder graph18_65.1 u18_65_2x1x2 18 reps18_65 :=
    close reps18_65 [x13,x61,x43,x54,x21,x23,x26,x27,x22,x31,x35,x30,x32,x47,x48,x45,x42,x53] [946148091084182545785635842818085, 946148091084182545785635842818086, 946148091084182545785635842818088, 946148091084182545785635842818087] sub18_65 (by decide +kernel)
  private theorem end18_65_2x1 : Remainder graph18_65.1 u18_65_2x1 18 reps18_65 := by
    apply split_at [x12]
    have h : ends graph18_65.1 u18_65_2x1 [x12] = [u18_65_2x1x0,u18_65_2x1x1,u18_65_2x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_65_2x1x0,List.forall_mem_cons.mpr ⟨end18_65_2x1x1,List.forall_mem_cons.mpr ⟨end18_65_2x1x2,(by simp)⟩⟩⟩
  private theorem end18_65_2x2 : Remainder graph18_65.1 u18_65_2x2 18 reps18_65 :=
    close reps18_65 [x13,x12,x14,x43,x49,x27,x21,x22,x23,x25,x53,x32,x39,x45,x51,x35] [946148091084182545785635842818084, 946148091084182545785635842818083, 946148086550710722226653269065763, 946148086550710722226653269065764] sub18_65 (by decide +kernel)
  private theorem end18_65_2x3 : Remainder graph18_65.1 u18_65_2x3 18 reps18_65 :=
    close reps18_65 [x13,x12,x14,x43,x49,x26,x27,x21,x22,x23,x34,x41,x47,x52,x35,x42,x48,x53] [946148091084182545785635842818078, 946148091084182545785635842818077, 946148086550710722226653269065757, 946148086550710722226653269065758] sub18_65 (by decide +kernel)
  theorem end18_65_2 : Remainder graph18_65.1 s18_65_2 18 reps18_65 := by
    apply split_at [x19]
    have h : ends graph18_65.1 s18_65_2 [x19] = [u18_65_2x0,u18_65_2x1,u18_65_2x2,u18_65_2x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_65_2x0,List.forall_mem_cons.mpr ⟨end18_65_2x1,List.forall_mem_cons.mpr ⟨end18_65_2x2,List.forall_mem_cons.mpr ⟨end18_65_2x3,(by simp)⟩⟩⟩⟩
  private theorem end18_65_3x0 : Remainder graph18_65.1 u18_65_3x0 18 reps18_65 :=
    close reps18_65 [x35,x11,x23,x24,x48,x53,x30,x12,x31,x33,x43,x13,x39,x40,x19,x49,x54,x58,x14,x15,x16,x46,x51] [946148086550710722226653269065752, 946149247101788677959915860656146, 946148091084182545785635842818066, 946148086550710722226653269065751, 946149251635260501518898434408472, 946149251635260501518898434408471, 946148086550710722226653269065749, 946148086550710722226653269065750, 946148086550710722226653269065748, 946148086550710722226653269065747] sub18_65 (by decide +kernel)
  private theorem end18_65_3x1 : Remainder graph18_65.1 u18_65_3x1 18 reps18_65 :=
    close reps18_65 [x35,x11,x22,x24,x42,x53,x31,x12,x30,x33,x49,x14,x45,x46,x19,x43,x54,x58,x13,x15,x16,x40,x51] [946148091084182545785635842818072, 946149251635260501518898434408466, 946148086550710722226653269065746, 946148091084182545785635842818071, 946149247101788677959915860656152, 946149247101788677959915860656151, 946148091084182545785635842818069, 946148091084182545785635842818070, 946148091084182545785635842818068, 946148091084182545785635842818067] sub18_65 (by decide +kernel)
  private theorem end18_65_3x2 : Remainder graph18_65.1 u18_65_3x2 18 reps18_65 :=
    close reps18_65 [x22,x11,x23,x35,x42,x48,x12,x30,x31,x33,x54,x15,x39,x45,x51,x19,x43,x49,x58] [946149247101788677959915860656149, 946149247101788677959915860656150, 946149251635260501518898434408467, 946149251635260501518898434408468, 946149247101788677959915860656147, 946149247101788677959915860656148, 946149251635260501518898434408469, 946149251635260501518898434408470] sub18_65 (by decide +kernel)
  theorem end18_65_3 : Remainder graph18_65.1 s18_65_3 18 reps18_65 := by
    apply split_at [x27]
    have h : ends graph18_65.1 s18_65_3 [x27] = [u18_65_3x0,u18_65_3x1,u18_65_3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_65_3x0,List.forall_mem_cons.mpr ⟨end18_65_3x1,List.forall_mem_cons.mpr ⟨end18_65_3x2,(by simp)⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_65_0 : Remainder graph18_65.1 s18_65_4 18 reps18_65 := by
    apply branch18_65_0
    unfold kids18_65_0
    exact List.forall_mem_cons.mpr ⟨end18_65_0,List.forall_mem_cons.mpr ⟨end18_65_1,(by simp)⟩⟩
  private theorem joined18_65_1 : Remainder graph18_65.1 s18_65_5 18 reps18_65 := by
    apply branch18_65_1
    unfold kids18_65_1
    exact List.forall_mem_cons.mpr ⟨end18_65_2,(by simp)⟩
  private theorem joined18_65_2 : Remainder graph18_65.1 s18_65_6 18 reps18_65 := by
    apply branch18_65_2
    unfold kids18_65_2
    exact List.forall_mem_cons.mpr ⟨end18_65_3,(by simp)⟩
  private theorem joined18_65_3 : Remainder graph18_65.1 s18_65_7 18 reps18_65 := by
    apply branch18_65_3
    unfold kids18_65_3
    exact List.forall_mem_cons.mpr ⟨joined18_65_0,List.forall_mem_cons.mpr ⟨joined18_65_1,List.forall_mem_cons.mpr ⟨joined18_65_2,(by simp)⟩⟩⟩
end
theorem checked18_65 : Pack.Checked graph18_65.1 18 reps18_65 :=
  Orchard.Stage.finish joined18_65_3
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_65L : passes 18 (reps18_65.take 20) = true := by decide +kernel
  private theorem good18_65R : passes 18 (reps18_65.drop 20) = true := by decide +kernel
  private theorem good18_65 : passes 18 reps18_65 = true := divide 20 good18_65L good18_65R
end
theorem valid18_65 : ∀ k ∈ reps18_65, Packing (Keys.row 18 k) := sound good18_65
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_65 : List Nat := []
def set18_65_0 : List Pair := (Classify.Pack.Term.reps18_65.drop 0).zip [.s 0x200000003000000000003000b00000003000903010101000001000018,.s 0x4000300000000000303010000000302000101000100000001010a,.s 0x200000002000000000003000300000001010103000002000001010014,.s 0x40006000000000203000100000001020001000001000000010116,.s 0x10000300000000050200090000040000110101000100000010020a,.s 0x1000000000000000100000001010100000003000500050003000000140101,.s 0x1000000000000000300000003000900000003000d01050100000000140100,.s 0xa000000000302000400080000000803080002010001000000001a]
def set18_65_8 : List Pair := (Classify.Pack.Term.reps18_65.drop 8).zip [.s 0x100403000000000102040100000400011100010012000000100207,.s 0x80011000000050218000003000201011a0302000000050108,.s 0x1000000000000000100000001000100000001000500040001000000150101,.s 0x20000000200000001000300000001000102000001000001010015,.s 0x1200000000000300000503001900000003001103090400000001000004,.s 0x5001c00000205021900000100020005100311000000040009,.s 0x110000000000000003000000030011000009030019010d0800000000040100,.s 0x120000000300000503001900000402001101010001000003080200]
def set18_65_16 : List Pair := (Classify.Pack.Term.reps18_65.drop 16).zip [.s 0x11000002040010000400000302010000020004010c00000a1c,.s 0x20000000300000001000300000001000101010001000002000112,.a 0xb01239263735061024676a485a1857f82701254725471 0x800201b3 2 [0x1240111403880183018380818030400c10008348,0xa180608020201c000049ab],.s 0x900010009000900030002000305030000000504020113006c0001002405090000,.s 0x10000010101030002000301030000000000110111002c0011002c01090000,.s 0x300020004002105040002000a0140000005000052030404130001003401190000,.s 0x20000020100010002000a0100000000000006010204010001003c03090000,.s 0x1000000000001010104002302010100000000000221001800280030002801250000]
def set18_65_24 : List Pair := (Classify.Pack.Term.reps18_65.drop 24).zip [.s 0x4010400020128030200020000002400000300010802000321003c0000,.s 0x90008000800060005060000040600000000020000005000000001000000240044,.s 0x900080008010600060603000606020000000200000058000000010000002c0346,.s 0x600000411000401000043004b0043020203000b020002046c40010a41400100210356,.s 0x60000021100020106004500010045024900030b020001026c4001094340010621025b,.s 0x18001804000412060204000a0d00000602010800000423000000110204,.s 0x18001804000412060204000a0d00000602010800000413000000210204,.s 0x2000c01040012050706060006044a030904000013040800000152000001010014]
def set18_65_32 : List Pair := (Classify.Pack.Term.reps18_65.drop 32).zip [.s 0x100040006001004030214020400030602040202020551000000510000003d0853,.s 0x2000308010000420109001102000142001804080650013100000073000006041e54,.s 0x14000600000105004301050249000009000011041000000913000001050109,.s 0x300010005020000040001000600420008031101010042045c4040015200010001001a,.s 0x90008000800400005060000040a0000000000000200500000000100000028004e,.s 0x500000001000005000046002003030001010100480003000500410003400001190201,.s 0x500000001010005000046002102030001000000480003000500410021400001190b08,.s 0xc000a0018000a040a046902000000063906000000050000000620000003090804]
def set18_65_40 : List Pair := (Classify.Pack.Term.reps18_65.drop 40).zip [.s 0x50024010108160404014008420405000100020840002b060100410471400001200157]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_65_0 : good 18 openCases18_65 set18_65_0 = true := by decide +kernel
  private theorem pass18_65_8 : good 18 openCases18_65 set18_65_8 = true := by decide +kernel
  private theorem pass18_65_16 : good 18 openCases18_65 set18_65_16 = true := by decide +kernel
  private theorem pass18_65_24 : good 18 openCases18_65 set18_65_24 = true := by decide +kernel
  private theorem pass18_65_32 : good 18 openCases18_65 set18_65_32 = true := by decide +kernel
  private theorem pass18_65_40 : good 18 openCases18_65 set18_65_40 = true := by decide +kernel
end
def table18_65 := set18_65_0 ++ set18_65_8 ++ set18_65_16 ++ set18_65_24 ++ set18_65_32 ++ set18_65_40
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_65 : Eliminate 18 Classify.Pack.Term.reps18_65 openCases18_65 := by
  exact Audit.Short.finish table18_65 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_65_0 pass18_65_8) pass18_65_16) pass18_65_24) pass18_65_32) pass18_65_40) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_65 : List Nat := []
theorem final18_65 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_65 retained18_65 :=
  finish18 _ _ _ screened18_65 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_66 : Certificate := ([(0,8),(0,9),(0,10),(1,9),(2,10),(3,11),(4,11),(5,11),(6,11),(7,11),(8,9),(8,10)],[11,0,8,1,2,9,10,3,4,5,6,7],1742380,480)
end Orchard.Orbit
namespace Orchard.Stage
def s18_66_0 : List Triple := Classify.Keys.row 6 0x2b18b9ab017036045
def s18_66_1 : List Triple := Classify.Keys.row 3 0x2b18b9ab
def s18_66_2 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_66_0 : List (List Triple) := [s18_66_0]
private def maps18_66_0 : List Nat := [946149245986129596377564262432768,946149391057227950133339031339008,946150551626014780177604447305728,946149247119497552270677093122048,946149392190595906026451862028288,946150552759382736070717277995008,946149251652969375829659666874368,946149405791011376695427050242048,946150566359798206739692466208768,946149469259616906467308086755328,946149478326560553577300701216768,946150711430896560499574297591808,946151790397190566559704389255168,946151799464134213669697003716608,946151635409122598777639439433728]
def kids18_66_1 : List (List Triple) := [s18_66_1]
private def maps18_66_1 : List Nat := [941398182247720708759171367436288,941234620100087794330637171294208]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_66_0 : allSteps graph18_66.1 kids18_66_0 (starPaths graph18_66.1 s18_66_1 0xba9876543210 8) maps18_66_0 = true := by decide +kernel
  theorem branch18_66_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_66_0, Remainder graph18_66.1 B m keys) :
      Remainder graph18_66.1 s18_66_1 m keys :=
    reduce 0xba9876543210 8 maps18_66_0 pass18_66_0 h
  private theorem pass18_66_1 : allSteps graph18_66.1 kids18_66_1 (starPaths graph18_66.1 s18_66_2 0xa9876543210b 6) maps18_66_1 = true := by decide +kernel
  theorem branch18_66_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_66_1, Remainder graph18_66.1 B m keys) :
      Remainder graph18_66.1 s18_66_2 m keys :=
    reduce 0xa9876543210b 6 maps18_66_1 pass18_66_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_66 : List Nat := [0x9ab57947846a36835a34926925823718b17a15612406704502b013]
theorem sub18_66 : reps18_66 ⊆ reps18_66 := fun _ h => h
private def u18_66_0x0 := Classify.Keys.row 7 0x02b18b9ab01703604513a
private def u18_66_0x1 := Classify.Keys.row 7 0x02b18b9ab01703604514a
private def u18_66_0x2 := Classify.Keys.row 7 0x02b18b9ab01703604515a
private def u18_66_0x3 := Classify.Keys.row 7 0x02b18b9ab01703604516a
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_66_0x0 : Remainder graph18_66.1 u18_66_0x0 18 reps18_66 :=
    close reps18_66 [x13,x11,x14,x43,x49,x34,x35,x21,x30,x31,x26,x41,x47,x52,x27,x42,x48,x53] [946146920315084112734927993438208, 941237027656968090941713378050048, 941237014056552620272738189836288, 946146915781612289180052482162688] sub18_66 (by decide +kernel)
  private theorem end18_66_0x1 : Remainder graph18_66.1 u18_66_0x1 18 reps18_66 :=
    close reps18_66 [x12,x11,x14,x36,x49,x54,x41,x42,x22,x30,x39,x26,x34,x47,x52,x27,x35,x48,x53] [946146848629560902777852924264448, 941237318365848776401744516743168, 941237086308759808174187797413888, 946146771277197913373016005541888] sub18_66 (by decide +kernel)
  private theorem end18_66_0x2 : Remainder graph18_66.1 u18_66_0x2 18 reps18_66 :=
    close reps18_66 [x12,x11,x13,x36,x43,x54,x47,x48,x23,x31,x45,x26,x34,x41,x52,x27,x35,x42,x53] [946146853163032726336835498016768, 941237331966264247066597542985728, 941237099909175278839040823656448, 946146775810669736931998579294208] sub18_66 (by decide +kernel)
  private theorem end18_66_0x3 : Remainder graph18_66.1 u18_66_0x3 18 reps18_66 :=
    close reps18_66 [x13,x11,x12,x36,x43,x49,x52,x53,x24,x39,x45,x26,x34,x41,x47,x27,x35,x42,x48] [946146997667447102152086099591168, 941237259714057059156903611465728, 941237246113641588487928423251968, 946146993133975278597210588315648] sub18_66 (by decide +kernel)
  theorem end18_66_0 : Remainder graph18_66.1 s18_66_0 18 reps18_66 := by
    apply split_at [x19]
    have h : ends graph18_66.1 s18_66_0 [x19] = [u18_66_0x0,u18_66_0x1,u18_66_0x2,u18_66_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_66_0x0,List.forall_mem_cons.mpr ⟨end18_66_0x1,List.forall_mem_cons.mpr ⟨end18_66_0x2,List.forall_mem_cons.mpr ⟨end18_66_0x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_66_0 : Remainder graph18_66.1 s18_66_1 18 reps18_66 := by
    apply branch18_66_0
    unfold kids18_66_0
    exact List.forall_mem_cons.mpr ⟨end18_66_0,(by simp)⟩
  private theorem joined18_66_1 : Remainder graph18_66.1 s18_66_2 18 reps18_66 := by
    apply branch18_66_1
    unfold kids18_66_1
    exact List.forall_mem_cons.mpr ⟨joined18_66_0,(by simp)⟩
end
theorem checked18_66 : Pack.Checked graph18_66.1 18 reps18_66 :=
  Orchard.Stage.finish joined18_66_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_66 : passes 18 reps18_66 = true := by decide +kernel
theorem valid18_66 : ∀ k ∈ reps18_66, Packing (Keys.row 18 k) := sound good18_66
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_66 : List Nat := []
def set18_66_0 : List Pair := (Classify.Pack.Term.reps18_66.drop 0).zip [.s 0x110005050a00040000000003030008000000010211005e0501020400000643]
set_option maxHeartbeats 4000000 in
private theorem pass18_66_0 : good 18 openCases18_66 set18_66_0 = true := by decide +kernel
def table18_66 := set18_66_0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_66 : Eliminate 18 Classify.Pack.Term.reps18_66 openCases18_66 := by
  exact Audit.Short.finish table18_66 pass18_66_0 (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_66 : List Nat := []
theorem final18_66 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_66 retained18_66 :=
  finish18 _ _ _ screened18_66 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_67 : Certificate := ([(0,8),(0,9),(0,10),(1,9),(2,10),(3,10),(4,10),(5,11),(6,11),(7,11),(9,11),(10,11)],[0,1,8,9,10,11,2,3,4,5,6,7],2084892,72)
end Orchard.Orbit
namespace Orchard.Stage
def s18_67_0 : List Triple := Classify.Keys.row 6 0x18a59a67a289379469
def s18_67_1 : List Triple := Classify.Keys.row 6 0x18a59a67a279349689
def s18_67_2 : List Triple := Classify.Keys.row 6 0x17a59a68a289379469
def s18_67_3 : List Triple := Classify.Keys.row 6 0x17a59a68a289349679
def s18_67_4 : List Triple := Classify.Keys.row 6 0x17a59a68a269349789
def s18_67_5 : List Triple := Classify.Keys.row 6 0x17a56a89a279369459
def s18_67_6 : List Triple := Classify.Keys.row 6 0x17a56a89a269349579
def s18_67_7 : List Triple := Classify.Keys.row 3 0x18a59a67a
def s18_67_8 : List Triple := Classify.Keys.row 3 0x17a59a68a
def s18_67_9 : List Triple := Classify.Keys.row 3 0x17a56a89a
def s18_67_10 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_67_0 : List (List Triple) := [s18_67_0,s18_67_1]
private def maps18_67_0 : List Nat := [946150710846503708244454569934849,946151871415290538292585456467969,946150711413187686188813065125889,946151871981974516236943951659009,946150711430896560499574297591809,946150710846503708244454569934848,946150711413187686188813065125888,946151871716341401575525464670209,946151871415290538292585456467968,946151871981974516236943951659008,946150711430896560499574297591808,946150711147554571527394578137088]
def kids18_67_1 : List (List Triple) := [s18_67_2,s18_67_3,s18_67_4]
private def maps18_67_1 : List Nat := [946151871415290538292585456467970,946151871415290538292585456467969,946151871981974516236943951659010,946151871981974516236943951659009,946151871716341401575525464670210,946151871397581663981823280283648,946151871680923652954002056019968,946151871415290538292585456467968,946151871981974516236943951659008,946151871716341401575525464670209,946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_67_2 : List (List Triple) := [s18_67_5,s18_67_6]
private def maps18_67_2 : List Nat := [946151798879741361414577276059649,946151871415290538292585456467969,946151799446425339358935771250689,946151871981974516236943951659009,946151799464134213669697003716609,946151798879741361414577276059648,946151799446425339358935771250688,946151871716341401575525464670209,946151871415290538292585456467968,946151871981974516236943951659008,946151799464134213669697003716608,946151799180792224697517284261888]
def kids18_67_3 : List (List Triple) := [s18_67_7,s18_67_8,s18_67_9]
private def maps18_67_3 : List Nat := [946150566359798206739692466208770,946149405791011376695427050242049,946150566359798206739692466208769,946150711430896560499574297591810,946149478326560553577300701216769,946150711430896560499574297591809,946151798862032487103815099875330,946151799464134213669697003716609,946151871397581663981823280283649,946149478326560553577300701216768,946151799464134213669697003716608,946150710828794833933692393750528]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_67_0 : allSteps graph18_67.1 kids18_67_0 (starPaths graph18_67.1 s18_67_7 0xba8765432109 8) maps18_67_0 = true := by decide +kernel
  theorem branch18_67_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_67_0, Remainder graph18_67.1 B m keys) :
      Remainder graph18_67.1 s18_67_7 m keys :=
    reduce 0xba8765432109 8 maps18_67_0 pass18_67_0 h
  private theorem pass18_67_1 : allSteps graph18_67.1 kids18_67_1 (starPaths graph18_67.1 s18_67_8 0xba8765432109 8) maps18_67_1 = true := by decide +kernel
  theorem branch18_67_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_67_1, Remainder graph18_67.1 B m keys) :
      Remainder graph18_67.1 s18_67_8 m keys :=
    reduce 0xba8765432109 8 maps18_67_1 pass18_67_1 h
  private theorem pass18_67_2 : allSteps graph18_67.1 kids18_67_2 (starPaths graph18_67.1 s18_67_9 0xba8765432109 8) maps18_67_2 = true := by decide +kernel
  theorem branch18_67_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_67_2, Remainder graph18_67.1 B m keys) :
      Remainder graph18_67.1 s18_67_9 m keys :=
    reduce 0xba8765432109 8 maps18_67_2 pass18_67_2 h
  private theorem pass18_67_3 : allSteps graph18_67.1 kids18_67_3 (starPaths graph18_67.1 s18_67_10 0xb9876543210a 6) maps18_67_3 = true := by decide +kernel
  theorem branch18_67_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_67_3, Remainder graph18_67.1 B m keys) :
      Remainder graph18_67.1 s18_67_10 m keys :=
    reduce 0xb9876543210a 6 maps18_67_3 pass18_67_3 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_67 : List Nat := [0x89a57856a46938b35934727926824b17a14813612506704502301b,0x89a56a47946837835934b28b26925717a15813612406704502301b,0x89a57856a46937934828b25924723617a16814513b06704b035012,0x89a57856a47936934828b25924623717a16814513b06704b035012,0x69a58a57947838934628b25624923717a16814513b06704b035012,0x69a58a57948937834628b25624723917a16814513b06704b035012,0x89a56a47845937936828b26925723417a15814613b06704b035012,0x89a57956a47836834928b26924523717a15814613b06704b035012,0x68a59a48945737836928b27925623417a15814613b06704b035012,0x78968a59a45736934828b25624923717a15814613b06704b035012,0x79a68a56945838934728b25724923617815a14613b06704b035012,0x79a68a58945736934828b25624923717815a14613b06704b035012,0x68a59a57846938934728b27924523617a15614813b06704b035012,0x68a59a57847938934628b26924523717a15614813b06704b035012,0x69a58a47845938935734628b27925617a16813b12406704b023015,0x69a58a48945737835934628b27925617a16813b12406704b023015,0x89a56a47845937935834628b26925717a16813b12406704b023015,0x89a56a47945837835934628b26925717a16813b12406704b023015,0x69a57a56848937835934628b27924518a14713b12606704b023015,0x68a59a57846938935634728b27924517a14813b12606704b023015,0x89a57856a46936835934728b27924517a14813b12606704b023015,0x89a57856a46937936834528b25924717a14813b12606704b023015,0x69a58a56747845938934628b27923517a16813b12404b037026015,0x89a57856a46745936934828b27923517a16813b12404b037026015,0x89a57a56846745936934828b27923517816a13b12404b037026015,0x89a57a56946745836834928b27923517816a13b12404b037026015,0x89a67956a47845935834628b25723917a16813b12404b037026015,0x89a67857a47945636935828b25923416a14813b12704b037026015,0x89a67857a56947935834628b24523916a14813b12704b037026015,0x79a68a56945837834928925724623b18b15a14713606704b035012,0x79a68a58945637834926925724823b18b15a14713606704b035012,0x78a69a56845937934828925724623b18b15a14713606704b035012,0x78a69a58945637934826825724923b18b15a14713606704b035012,0x89a57856a46937934826825924723b18b17a14513606704b035012,0x89a57956a46837834926925824723b18b17a14513606704b035012,0x89a67856a46945735934827925823b18b17a13612404b037026015,0x89a67956a46845735834927825923b18b17a13612404b037026015,0x69a58a47845937936828925724623b18b17a15613406704b035012,0x69a58a48945737936827825924623b18b17a15613406704b035012,0x69a58a57946837834928925624723b18b17a14513606704b035012,0x69a58a57946838934727825624923b18b17a14513606704b035012,0x69a67858a47945635934828925723b18b17a13612404b037026015,0x69a58a56747946838934527825923b18b17a13612404b037026015,0x68a59a47945837836928925724623b18b17a15613406704b035012,0x68a59a48945737836927925824623b18b17a15613406704b035012,0x68a59a57846937934828925624723b18b17a14513606704b035012,0x68a59a57846938934727925624823b18b17a14513606704b035012,0x68a59a56747846938934527925823b18b17a13612404b037026015]
theorem sub18_67 : reps18_67 ⊆ reps18_67 := fun _ h => h
set_option maxHeartbeats 4000000 in
theorem end18_67_0 : Remainder graph18_67.1 s18_67_0 18 reps18_67 :=
  close reps18_67 [x52,x5,x15,x24,x56,x6,x16,x25,x62,x10,x20,x29,x2,x3,x12,x13,x21,x22] [867095547168881346865116513189930, 867095547168881346865116513189935, 867095547168881346865116513189929, 867095547168881346865116513189923, 946149477724458827011418797375506, 867095547168881346865116513189924, 867096707454326187932822412607529, 946151799145374476075993875611666, 867096707454326187932822412607530, 867096707454326187932822412607524, 867096707454326187932822412607535, 867096707454326187932822412607523] sub18_67 (by decide +kernel)
private def u18_67_1x0 := Classify.Keys.row 7 0x18a59a67a279349689378
private def u18_67_1x1 := Classify.Keys.row 7 0x18a59a67a279349689478
private def u18_67_1x2 := Classify.Keys.row 7 0x18a59a67a279349689578
private def u18_67_2x0 := Classify.Keys.row 7 0x17a59a68a289379469478
private def u18_67_2x1 := Classify.Keys.row 7 0x17a59a68a289379469578
private def u18_67_3x0 := Classify.Keys.row 7 0x17a59a68a289349679378
private def u18_67_3x1 := Classify.Keys.row 7 0x17a59a68a289349679478
private def u18_67_3x2 := Classify.Keys.row 7 0x17a59a68a289349679578
private def u18_67_4x0 := Classify.Keys.row 7 0x17a59a68a269349789067
private def u18_67_4x1 := Classify.Keys.row 7 0x17a59a68a269349789367
private def u18_67_4x2 := Classify.Keys.row 7 0x17a59a68a269349789467
private def u18_67_4x3 := Classify.Keys.row 7 0x17a59a68a269349789567
private def u18_67_5x0 := Classify.Keys.row 7 0x17a56a89a279369459057
private def u18_67_5x1 := Classify.Keys.row 7 0x17a56a89a279369459357
private def u18_67_5x2 := Classify.Keys.row 7 0x17a56a89a279369459578
private def u18_67_6x0 := Classify.Keys.row 7 0x17a56a89a269349579015
private def u18_67_6x1 := Classify.Keys.row 7 0x17a56a89a269349579025
private def u18_67_6x2 := Classify.Keys.row 7 0x17a56a89a269349579035
private def u18_67_6x3 := Classify.Keys.row 7 0x17a56a89a269349579045
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_67_1x0 : Remainder graph18_67.1 u18_67_1x0 18 reps18_67 :=
    close reps18_67 [x62,x6,x16,x40,x26,x41,x32,x37,x2,x12,x21,x5,x15,x24,x39,x10,x20,x0,x1,x11] [867096707737668176909124294033440, 867096707737668176909124294033439, 867096707737668176909124294033438, 867096707737668176909124294033437, 867096707737668176909124294033448, 867096707737668176909124294033454, 867096707737668176909124294033441, 867096707737668176909124294033453, 867096707737668176909124294033442, 867096707737668176909124294033447] sub18_67 (by decide +kernel)
  private theorem end18_67_1x1 : Remainder graph18_67.1 u18_67_1x1 18 reps18_67 :=
    close reps18_67 [x62,x6,x16,x33,x26,x34,x39,x44,x3,x13,x22,x5,x15,x24,x32,x10,x20,x0,x1,x11] [867096707454326187932822412607520, 867096707454326187932822412607519, 867096707454326187932822412607518, 867096707454326187932822412607517, 867096707454326187932822412607528, 867096707454326187932822412607534, 867096707454326187932822412607521, 867096707454326187932822412607533, 867096707454326187932822412607522, 867096707454326187932822412607527] sub18_67 (by decide +kernel)
  private theorem end18_67_1x2 : Remainder graph18_67.1 u18_67_1x2 18 reps18_67 :=
    close reps18_67 [x33,x6,x16,x62,x26,x34,x45,x4,x14,x23,x31,x5,x15,x24,x32,x10,x20] [867096707454326187932822412607526, 867096707454326187932822412607525, 867096707737668176909124294033452, 867096707737668176909124294033451, 867096707454326187932822412607532, 867096707454326187932822412607531, 867096707737668176909124294033446, 867096707737668176909124294033445] sub18_67 (by decide +kernel)
  theorem end18_67_1 : Remainder graph18_67.1 s18_67_1 18 reps18_67 := by
    apply split_at [x56]
    have h : ends graph18_67.1 s18_67_1 [x56] = [u18_67_1x0,u18_67_1x1,u18_67_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_67_1x0,List.forall_mem_cons.mpr ⟨end18_67_1x1,List.forall_mem_cons.mpr ⟨end18_67_1x2,(by simp)⟩⟩⟩
  private theorem end18_67_2x0 : Remainder graph18_67.1 u18_67_2x0 18 reps18_67 :=
    close reps18_67 [x62,x51,x6,x25,x17,x34,x44,x3,x13,x22,x30,x5,x15,x24,x32,x10,x20,x29,x0,x1,x2,x11,x21] [946151871716341401575525464670251, 946151871680923652954002056020012, 946151799464134213669697003716645, 946151798862032487103815099875366, 946151871981974516236943951659055, 946151798879741361414577276059690, 946151871680923652954002056019976, 867095547168881346865116513189916, 946151799446425339358935771250702, 946151799145374476075993875611663, 946151799446425339358935771250710, 867095547168881346865116513189915] sub18_67 (by decide +kernel)
  private theorem end18_67_2x1 : Remainder graph18_67.1 u18_67_2x1 18 reps18_67 :=
    close reps18_67 [x51,x6,x25,x62,x17,x34,x45,x4,x14,x23,x31,x5,x15,x24,x10,x20,x29,x37,x0,x1,x2,x11,x21] [946151871999683390547705184124973, 946151871981974516236943951659054, 946151871981974516236943951659020, 946151871981974516236943951659027, 946151871415290538292585456467981, 867095547168881346865116513189914, 946149478043218564605120981762079, 946151799180792224697517284261929, 867095547168881346865116513189913, 867095547168881346865116513189912, 867095547168881346865116513189911, 867095547168881346865116513189910] sub18_67 (by decide +kernel)
  theorem end18_67_2 : Remainder graph18_67.1 s18_67_2 18 reps18_67 := by
    apply split_at [x56]
    have h : ends graph18_67.1 s18_67_2 [x56] = [u18_67_2x0,u18_67_2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_67_2x0,List.forall_mem_cons.mpr ⟨end18_67_2x1,(by simp)⟩⟩
  private theorem end18_67_3x0 : Remainder graph18_67.1 u18_67_3x0 18 reps18_67 :=
    close reps18_67 [x62,x6,x25,x40,x17,x41,x32,x37,x2,x12,x21,x5,x15,x24,x39,x10,x20,x29,x0,x11] [946149405507669387723247330787357, 867095547168881346865116513189906, 946151799464134213669697003716647, 946151799446425339358935771250728, 946149405206618524440307322585098, 867095547168881346865116513189909, 867095547168881346865116513189908, 867095547168881346865116513189907, 946151798862032487103815099875333, 946151798879741361414577276059652] sub18_67 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_67_3x1 : Remainder graph18_67.1 u18_67_3x1 18 reps18_67 :=
    close reps18_67 [x62,x6,x25,x33,x17,x34,x39,x44,x3,x13,x22,x5,x15,x24,x32,x10,x20,x29,x0,x11] [946149405791011376695427050242077, 867095546885539357888814631763986, 946151799180792224697517284261927, 946151798879741361414577276059688, 946149405773302502384665817776138, 867095546885539357888814631763989, 867095546885539357888814631763988, 867095546885539357888814631763987, 946151799145374476075993875611653, 946151799446425339358935771250692] sub18_67 (by decide +kernel)
  private theorem end18_67_3x2 : Remainder graph18_67.1 u18_67_3x2 18 reps18_67 :=
    close reps18_67 [x33,x6,x25,x62,x17,x34,x45,x4,x14,x23,x31,x5,x15,x24,x32,x10,x20,x29] [867095546885539357888814631763983, 867095546885539357888814631763982, 867095547168881346865116513189904, 867095547168881346865116513189905, 867095546885539357888814631763984, 867095546885539357888814631763985, 867095547168881346865116513189903, 867095547168881346865116513189902] sub18_67 (by decide +kernel)
  theorem end18_67_3 : Remainder graph18_67.1 s18_67_3 18 reps18_67 := by
    apply split_at [x56]
    have h : ends graph18_67.1 s18_67_3 [x56] = [u18_67_3x0,u18_67_3x1,u18_67_3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_67_3x0,List.forall_mem_cons.mpr ⟨end18_67_3x1,List.forall_mem_cons.mpr ⟨end18_67_3x2,(by simp)⟩⟩⟩
  private theorem end18_67_4x0 : Remainder graph18_67.1 u18_67_4x0 18 reps18_67 :=
    close reps18_67 [x32,x15,x39,x25,x33,x40,x10,x0,x1,x2,x3,x62,x17,x26,x34,x41,x20] [946151871415290538292585456467977, 867095546885539357888814631763973, 867095547168881346865116513189893, 946151871981974516236943951659017] sub18_67 (by decide +kernel)
  private theorem end18_67_4x1 : Remainder graph18_67.1 u18_67_4x1 18 reps18_67 :=
    close reps18_67 [x5,x15,x39,x6,x25,x40,x34,x37,x2,x12,x21,x62,x17,x26,x41,x10,x20,x29,x0,x11] [867095547168881346865116513189900, 867095546885539357888814631763981, 867095547168881346865116513189898, 867095546885539357888814631763972, 867095547168881346865116513189890, 867095546885539357888814631763971, 867095546885539357888814631763979, 867095546885539357888814631763977, 946149478308851679266539468750880, 946149405773302502384665817776139, 946149405507669387723247330787358, 867095546885539357888814631763975] sub18_67 (by decide +kernel)
  private theorem end18_67_4x2 : Remainder graph18_67.1 u18_67_4x2 18 reps18_67 :=
    close reps18_67 [x5,x15,x32,x6,x25,x33,x41,x44,x3,x13,x22,x62,x17,x26,x34,x10,x20,x29,x0,x11] [867095546885539357888814631763980, 867095547168881346865116513189901, 867095546885539357888814631763978, 867095547168881346865116513189892, 867095546885539357888814631763970, 867095547168881346865116513189891, 867095547168881346865116513189899, 867095547168881346865116513189897, 946149477742167701322180973559840, 946149405206618524440307322585099, 946149405791011376695427050242078, 867095547168881346865116513189895] sub18_67 (by decide +kernel)
  private theorem end18_67_4x3 : Remainder graph18_67.1 u18_67_4x3 18 reps18_67 :=
    close reps18_67 [x32,x5,x15,x6,x25,x33,x47,x4,x14,x23,x31,x62,x17,x26,x10,x20,x29] [867095547168881346865116513189896, 867095546885539357888814631763974, 867095547168881346865116513189894, 867095546885539357888814631763976] sub18_67 (by decide +kernel)
  theorem end18_67_4 : Remainder graph18_67.1 s18_67_4 18 reps18_67 := by
    apply split_at [x51]
    have h : ends graph18_67.1 s18_67_4 [x51] = [u18_67_4x0,u18_67_4x1,u18_67_4x2,u18_67_4x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_67_4x0,List.forall_mem_cons.mpr ⟨end18_67_4x1,List.forall_mem_cons.mpr ⟨end18_67_4x2,List.forall_mem_cons.mpr ⟨end18_67_4x3,(by simp)⟩⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_67_5x0 : Remainder graph18_67.1 u18_67_5x0 18 reps18_67 :=
    close reps18_67 [x51,x14,x23,x31,x33,x5,x10,x0,x1,x2,x15,x24,x20,x29,x37,x44,x11,x12,x13,x21,x22] [946151798862032487103815099875329, 946151798879741361414577276059654, 946151798862032487103815099875345, 946151798879741361414577276059664, 946151799464134213669697003716628, 946151799446425339358935771250721, 946151799446425339358935771250709, 946151799464134213669697003716608, 946151799446425339358935771250690, 946151799145374476075993875611651] sub18_67 (by decide +kernel)
  private theorem end18_67_5x1 : Remainder graph18_67.1 u18_67_5x1 18 reps18_67 :=
    close reps18_67 [x4,x14,x23,x51,x6,x40,x37,x2,x12,x21,x30,x5,x15,x24,x39,x10,x20,x29,x44] [946151871981974516236943951659024, 946151871680923652954002056019985, 946151871716341401575525464670243, 946150710846503708244454569934875, 946151871981974516236943951659014, 946151871680923652954002056019969, 946151799180792224697517284261911, 946150565775405354484572738551832] sub18_67 (by decide +kernel)
  private theorem end18_67_5x2 : Remainder graph18_67.1 u18_67_5x2 18 reps18_67 :=
    close reps18_67 [x51,x4,x14,x23,x6,x33,x52,x5,x15,x24,x62,x17,x26,x34,x10,x20,x29,x0,x1,x11,x12,x21] [946151871415290538292585456467989, 946151871716341401575525464670228, 946151871415290538292585456467970, 946151871415290538292585456468001, 946151871397581663981823280283651, 946151871716341401575525464670208, 946151871999683390547705184124951, 946150711413187686188813065125912, 946151799464134213669697003716643, 946150566342089332428931233742875] sub18_67 (by decide +kernel)
  theorem end18_67_5 : Remainder graph18_67.1 s18_67_5 18 reps18_67 := by
    apply split_at [x46]
    have h : ends graph18_67.1 s18_67_5 [x46] = [u18_67_5x0,u18_67_5x1,u18_67_5x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_67_5x0,List.forall_mem_cons.mpr ⟨end18_67_5x1,List.forall_mem_cons.mpr ⟨end18_67_5x2,(by simp)⟩⟩⟩
  private theorem end18_67_6x0 : Remainder graph18_67.1 u18_67_6x0 18 reps18_67 :=
    close reps18_67 [x31,x23,x38,x5,x6,x10,x1,x2,x15,x20,x11,x12,x13,x51,x32,x39,x25,x33,x40,x29,x37,x44] [946150711430896560499574297591833, 946150711112136822905871169486876, 946150710828794833933692393750556, 946150711147554571527394578137113] sub18_67 (by decide +kernel)
  private theorem end18_67_6x1 : Remainder graph18_67.1 u18_67_6x1 18 reps18_67 :=
    close reps18_67 [x31,x14,x38,x5,x6,x10,x0,x2,x25,x29,x11,x21,x22,x51,x15,x32,x39,x20,x37,x44] [946151799464134213669697003716644, 867095619421088534766566120767489, 946151799180792224697517284261924, 867095619704430523742868002193409] sub18_67 (by decide +kernel)
  private theorem end18_67_6x2 : Remainder graph18_67.1 u18_67_6x2 18 reps18_67 :=
    close reps18_67 [x14,x23,x38,x5,x6,x10,x0,x1,x32,x33,x37,x12,x21,x51,x15,x39,x25,x40,x20,x29] [867096852525424541688324446896128, 946151871999683390547705184124962, 946151799145374476075993875611674, 946151871999683390547705184124935] sub18_67 (by decide +kernel)
  private theorem end18_67_6x3 : Remainder graph18_67.1 u18_67_6x3 18 reps18_67 :=
    close reps18_67 [x14,x23,x31,x5,x6,x10,x0,x1,x39,x40,x44,x13,x22,x51,x15,x32,x25,x33,x20,x29] [867096852808766530664626328322048, 946151871716341401575525464670242, 946151798862032487103815099875354, 946151871716341401575525464670215] sub18_67 (by decide +kernel)
  theorem end18_67_6 : Remainder graph18_67.1 s18_67_6 18 reps18_67 := by
    apply split_at [x4]
    have h : ends graph18_67.1 s18_67_6 [x4] = [u18_67_6x0,u18_67_6x1,u18_67_6x2,u18_67_6x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_67_6x0,List.forall_mem_cons.mpr ⟨end18_67_6x1,List.forall_mem_cons.mpr ⟨end18_67_6x2,List.forall_mem_cons.mpr ⟨end18_67_6x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_67_0 : Remainder graph18_67.1 s18_67_7 18 reps18_67 := by
    apply branch18_67_0
    unfold kids18_67_0
    exact List.forall_mem_cons.mpr ⟨end18_67_0,List.forall_mem_cons.mpr ⟨end18_67_1,(by simp)⟩⟩
  private theorem joined18_67_1 : Remainder graph18_67.1 s18_67_8 18 reps18_67 := by
    apply branch18_67_1
    unfold kids18_67_1
    exact List.forall_mem_cons.mpr ⟨end18_67_2,List.forall_mem_cons.mpr ⟨end18_67_3,List.forall_mem_cons.mpr ⟨end18_67_4,(by simp)⟩⟩⟩
  private theorem joined18_67_2 : Remainder graph18_67.1 s18_67_9 18 reps18_67 := by
    apply branch18_67_2
    unfold kids18_67_2
    exact List.forall_mem_cons.mpr ⟨end18_67_5,List.forall_mem_cons.mpr ⟨end18_67_6,(by simp)⟩⟩
  private theorem joined18_67_3 : Remainder graph18_67.1 s18_67_10 18 reps18_67 := by
    apply branch18_67_3
    unfold kids18_67_3
    exact List.forall_mem_cons.mpr ⟨joined18_67_0,List.forall_mem_cons.mpr ⟨joined18_67_1,List.forall_mem_cons.mpr ⟨joined18_67_2,(by simp)⟩⟩⟩
end
theorem checked18_67 : Pack.Checked graph18_67.1 18 reps18_67 :=
  Orchard.Stage.finish joined18_67_3
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_67L : passes 18 (reps18_67.take 24) = true := by decide +kernel
  private theorem good18_67R : passes 18 (reps18_67.drop 24) = true := by decide +kernel
  private theorem good18_67 : passes 18 reps18_67 = true := divide 24 good18_67L good18_67R
end
theorem valid18_67 : ∀ k ∈ reps18_67, Packing (Keys.row 18 k) := sound good18_67
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_67 : List Nat := []
def set18_67_0 : List Pair := (Classify.Pack.Term.reps18_67.drop 0).zip [.s 0x10000000104000001010120020101000000000000120233002800300028082c0000,.s 0x50005000400040001000100010001000000000200003e00000200003e0101,.s 0x30002010001000106000201020000000601220020000200200122131f,.a 0xa17569253670623681248b234b0413f45100123512350 0x40000126 1 [0x18607080e081400004578,0x80000189a],.s 0x3000700060101010600000306020600000006012a01220006012201021011,.s 0x10021020103050800001b000601020306023008140224017401020270010209260205,.s 0x800110400000201020100000208040000040201200120002600220110158f,.s 0x300030000000600000102000a00000006000a01020100010201020107]
def set18_67_8 : List Pair := (Classify.Pack.Term.reps18_67.drop 8).zip [.s 0x300030000011200020200000200ba00000004002a0002022001000000009e,.s 0x30006050300020040010801020150000600320048011602040120000400222016108a,.s 0x1000101020103030400120002000203240004022a001400740100007000020032019e,.s 0x1000103020000010401020104010403240110012a0014037600220072012000341a8d,.s 0x809210123004709000322000003002118020608480100093600000050000011140a00,.a 0xb0413a175992638814577062361534f45200123512350 0x60040000 1 [0x24403430242000328b,0x810001479,0x100000168a],.s 0x20006020c002106080461010c0000022902780200010000000825037400001a3d030c,.s 0x10008030000740600060000000000042800080410002000001818016000000a000050]
def set18_67_16 : List Pair := (Classify.Pack.Term.reps18_67.drop 16).zip [.s 0x4000500040005010001010001000000000000002100250005002100290300,.s 0x50002000002040249002400310100030002590310026100200201011100200e15005c,.s 0x1001100010000609040a14000c0004020000210004005300020008026101010a1c0854,.s 0x26000509000004002400050a00001000000023000300020001010008040019,.s 0x110010002004030009220c012800000200022000040062000002030a2400000b05005a,.s 0x400000100020000010219000400050220000003020002002300250101081c011b,.s 0x10080100140004001201010400020100000a0300210818002100310100040d,.a 0xa17569273670346602818b2343b152f24100154b154b0 0x20060000 1 [0x800001459]]
def set18_67_24 : List Pair := (Classify.Pack.Term.reps18_67.drop 24).zip [.s 0x100010400050006000000010003020000110000000101240001030301180605,.s 0x5000400060000010200000200000300000120010c0023020001000003,.s 0x500000003001200020003000000000203010001180003030001100100,.s 0x1080000010a002b04020002000100010433000009000001023a0001003302300201,.s 0x600060006000600060002060600000300010202010102020105000000,.s 0x20010010a0803010206030006016200040000000009000016002000720000031e000d,.s 0x100010002000601010301010c01080004000200040006007602780172010002380698,.s 0x20010010a0803010206030006015200040000000009000026001000720000032e000d]
def set18_67_32 : List Pair := (Classify.Pack.Term.reps18_67.drop 32).zip [.a 0xb0418a156992437826344715670625f61300123512350 0x60040000 2 [0x38303440081000323b,0x34300c20002589,0x2810080000278a],.s 0x30002020000060106000200200100000001220102000200200122138b,.s 0x30003000000000006000a0102000600000102000a0100010201020185,.s 0x5000500060003000300030101000300000201012c0003030000010200,.s 0x400050005000000030000012001020000020000090023030000030300,.s 0x100030009012102130321060a0464001a0000000001000070013803620000002a0809,.s 0x10009000300710403010304060506000200000000040000700932007200000100020d,.s 0x10021020000000a030003000600000034010200060806015a006000600102080a0188]
def set18_67_40 : List Pair := (Classify.Pack.Term.reps18_67.drop 40).zip [.s 0xa09030000004200060311030e004c0a0a00020004002411400008010001000000099b,.s 0x5000500060003000300030101000300000201012c0003030000010200,.s 0x90900000400140151000510000502000000200100002204700810002107010011110f,.s 0x100030009012102130321060c0454002a0000000001000070013803520000001a0809,.s 0x10009000300710403010304060506000200000000040000700932007200000100020d,.a 0xb0418a1759928378345770624f4510613250123512350 0x80040000 22 [0x428071001860702000423b,0x30805020440000368a],.s 0x1060003022002060004000201000002000001000222002600020002011f,.s 0x40001000500060013000302000020010000000601013c002105020000001c]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_67_0 : good 18 openCases18_67 set18_67_0 = true := by decide +kernel
  private theorem pass18_67_8 : good 18 openCases18_67 set18_67_8 = true := by decide +kernel
  private theorem pass18_67_16 : good 18 openCases18_67 set18_67_16 = true := by decide +kernel
  private theorem pass18_67_24 : good 18 openCases18_67 set18_67_24 = true := by decide +kernel
  private theorem pass18_67_32 : good 18 openCases18_67 set18_67_32 = true := by decide +kernel
  private theorem pass18_67_40 : good 18 openCases18_67 set18_67_40 = true := by decide +kernel
end
def table18_67 := set18_67_0 ++ set18_67_8 ++ set18_67_16 ++ set18_67_24 ++ set18_67_32 ++ set18_67_40
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_67 : Eliminate 18 Classify.Pack.Term.reps18_67 openCases18_67 := by
  exact Audit.Short.finish table18_67 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_67_0 pass18_67_8) pass18_67_16) pass18_67_24) pass18_67_32) pass18_67_40) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_67 : List Nat := []
theorem final18_67 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_67 retained18_67 :=
  finish18 _ _ _ screened18_67 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_68 : Certificate := ([(0,8),(0,9),(0,11),(1,9),(2,10),(3,10),(4,10),(5,10),(6,11),(7,11),(9,11),(10,11)],[10,11,0,1,8,9,6,7,2,3,4,5],2382692,96)
end Orchard.Orbit
namespace Orchard.Stage
def s18_68_0 : List Triple := Classify.Keys.row 6 0x7a18a69a15b28b34b
def s18_68_1 : List Triple := Classify.Keys.row 6 0x7a16a89a015026034
def s18_68_2 : List Triple := Classify.Keys.row 6 0x1a67a89a18b25b34b
def s18_68_3 : List Triple := Classify.Keys.row 6 0x1a67a89a15b28b34b
def s18_68_4 : List Triple := Classify.Keys.row 3 0x7a18a69a
def s18_68_5 : List Triple := Classify.Keys.row 3 0x7a16a89a
def s18_68_6 : List Triple := Classify.Keys.row 3 0x1a67a89a
def s18_68_7 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_68_0 : List (List Triple) := [s18_68_0]
private def maps18_68_0 : List Nat := [946151857496115330034255794536448,946151866563058977143975674380288,946151866846400966116154450116608,946151857531533078655795246399488,946151866598476725765515126243328,946151866899527589048455134445568,946151857814875067627990065348608,946151867448502692682068440383488,946151867466211566992829672849408,946151871415290538292585456467968,946151871981974516236943951659008,943159833509631035652338249515008]
def kids18_68_1 : List (List Triple) := [s18_68_1]
private def maps18_68_1 : List Nat := [946151857496115330034255794536448,946151866563058977143975674380288,946151866846400966116154450116608,946151857531533078655795246399488,946151866598476725765515126243328,946151866899527589048455134445568,946151857814875067627990065348608,946151867448502692682068440383488,946151867466211566992829672849408,946151871415290538292585456467968,946151871981974516236943951659008,946151871716341401575525464670208]
def kids18_68_2 : List (List Triple) := [s18_68_2,s18_68_3]
private def maps18_68_2 : List Nat := [946151857496115330034255794536449,946151866563058977143975674380289,946151866846400966116154450116609,946151857531533078655795246399489,946151866598476725765515126243329,946151866899527589048455134445569,946151857814875067627990065348609,946151867448502692682068440383489,946151867466211566992829672849409,946151871415290538292585456467969,946151871981974516236943951659009,943159833509631035652338249515009,946151866899527589048455134445568,946151867466211566992829672849408,943159833509631035652338249515008]
def kids18_68_3 : List (List Triple) := [s18_68_4,s18_68_5,s18_68_6]
private def maps18_68_3 : List Nat := [943159833509631035652338249515010,943161008865327915186098245091329,943159848296541085137967358558209,946150711430896560499574297591809,946150711430896560499574297591808,946151857212773341062076075081729,943159833509631035652338249515008]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_68_0 : allSteps graph18_68.1 kids18_68_0 (starPaths graph18_68.1 s18_68_4 0xa9876543210b 6) maps18_68_0 = true := by decide +kernel
  theorem branch18_68_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_68_0, Remainder graph18_68.1 B m keys) :
      Remainder graph18_68.1 s18_68_4 m keys :=
    reduce 0xa9876543210b 6 maps18_68_0 pass18_68_0 h
  private theorem pass18_68_1 : allSteps graph18_68.1 kids18_68_1 (starPaths graph18_68.1 s18_68_5 0xba9876543210 8) maps18_68_1 = true := by decide +kernel
  theorem branch18_68_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_68_1, Remainder graph18_68.1 B m keys) :
      Remainder graph18_68.1 s18_68_5 m keys :=
    reduce 0xba9876543210 8 maps18_68_1 pass18_68_1 h
  private theorem pass18_68_2 : allSteps graph18_68.1 kids18_68_2 (starPaths graph18_68.1 s18_68_6 0xa9876543210b 6) maps18_68_2 = true := by decide +kernel
  theorem branch18_68_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_68_2, Remainder graph18_68.1 B m keys) :
      Remainder graph18_68.1 s18_68_6 m keys :=
    reduce 0xa9876543210b 6 maps18_68_2 pass18_68_2 h
  private theorem pass18_68_3 : allSteps graph18_68.1 kids18_68_3 (starPaths graph18_68.1 s18_68_7 0xb9876543210a 6) maps18_68_3 = true := by decide +kernel
  theorem branch18_68_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_68_3, Remainder graph18_68.1 B m keys) :
      Remainder graph18_68.1 s18_68_7 m keys :=
    reduce 0xb9876543210a 6 maps18_68_3 pass18_68_3 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_68 : List Nat := [0x89a67a47945836835934b27826925b18b15613712405704602301a,0x89a67a56847938b36934527825924b15b14813712605704602301a,0x89a67a47845936935834b27926825b18b15613712405704602301a,0x89a67a48b45936935834727926825b17815613b12405704602301a,0x89a67a47845936935834b28b27925616815b13712405704602301a,0x89a67a56948b37936834527825b24915814713b12605704602301a,0x89a67a56947836835b34927925824b18b14513712605704602301a,0x89a57846945b37936826725924823b18b16a14713507a056034012,0x89a57946845b37836926725824923b18b16a14713507a056034012,0x89a58b46745937936826925724823b17816a14b13507a056034012,0x89a58b46945737936826725924823b17816a14b13507a056034012,0x89a57946745838b36926825b24923717816a14b13507a056034012,0x89a57946945838b36726825b24723917816a14b13507a056034012,0x89a57846745938b36927926824b23516a15b14813707a056034012,0x89a67846945738b35927925824b23616a15b14813707a056034012,0x89a67846945738b35927925b24823616a15814b13707a056034012,0x89a67946845738b35927825b24923616a15814b13707a056034012,0x89a57947846936835b28b26724523916a15814b13707a056034012,0x89a67947845936835b28b25724623916a15814b13707a056034012,0x89a58b47846936735927926824523b16a15714b13807a056034012,0x89a58b47946836735927826924523b16a15714b13807a056034012,0x89a67846945837935b28b25924723616a15714b13807a056034012,0x89a67847945836935b28b25924623716a15714b13807a056034012,0x69a58b47845937936828925724623b18a16714b13507a056034012,0x69a58b48945737936827825924623b18a16714b13507a056034012,0x69a58b47946837835928926724523b18a15714b13607a056034012,0x69a57846845938b37928925b24723618a16714b13507a056034012,0x69a58946845738b37927825b24923618a16714b13507a056034012,0x78969a46745838b35926825b24923718a15714b13607a056034012,0x69a58947946837835b28b26724523918a15714b13607a056034012,0x69a57846845938b37928926724b23518a15b14713607a056034012,0x78969a46845938b35726725824b23918a15b14713607a056034012]
theorem sub18_68 : reps18_68 ⊆ reps18_68 := fun _ h => h
private def u18_68_0x0 := Classify.Keys.row 7 0x07a18a69a15b28b34b012
private def u18_68_0x1 := Classify.Keys.row 7 0x07a18a69a15b28b34b013
private def u18_68_0x2 := Classify.Keys.row 7 0x07a18a69a15b28b34b014
private def u18_68_0x3 := Classify.Keys.row 7 0x07a18a69a15b28b34b016
private def u18_68_1x0 := Classify.Keys.row 7 0x07a16a89a01502603412b
private def u18_68_1x1 := Classify.Keys.row 7 0x07a16a89a01502603413b
private def u18_68_1x2 := Classify.Keys.row 7 0x07a16a89a01502603414b
private def u18_68_1x3 := Classify.Keys.row 7 0x07a16a89a01502603418b
private def u18_68_2x0 := Classify.Keys.row 7 0x01a67a89a18b25b34b023
private def u18_68_2x1 := Classify.Keys.row 7 0x01a67a89a18b25b34b024
private def u18_68_2x2 := Classify.Keys.row 7 0x01a67a89a18b25b34b026
private def u18_68_2x3 := Classify.Keys.row 7 0x01a67a89a18b25b34b027
private def u18_68_3x0 := Classify.Keys.row 7 0x01a67a89a15b28b34b023
private def u18_68_3x1 := Classify.Keys.row 7 0x01a67a89a15b28b34b035
private def u18_68_3x2 := Classify.Keys.row 7 0x01a67a89a15b28b34b036
private def u18_68_3x3 := Classify.Keys.row 7 0x01a67a89a15b28b34b037
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_68_0x0 : Remainder graph18_68.1 u18_68_0x0 18 reps18_68 :=
    close reps18_68 [x2,x3,x12,x13,x27,x21,x22,x23,x24,x60,x34,x41,x47,x52,x48] [946151867466211566992829672849437, 943159847977781347544264230453272, 943159847694439358572085454716952, 946151866899527589048455134445597] sub18_68 (by decide +kernel)
  private theorem end18_68_0x1 : Remainder graph18_68.1 u18_68_0x1 18 reps18_68 :=
    close reps18_68 [x1,x3,x4,x11,x13,x15,x34,x35,x21,x31,x32,x60,x41,x47,x52,x27,x42,x48,x23,x38,x45] [946151871981974516236943951659039, 946151871981974516236943951659038, 943159838060811733517974993256475, 943159838910837700434528307396634, 946151867448502692682068440383515, 946151867448502692682068440383514, 946151867448502692682068440383516, 943159847977781347544264230453271, 946151866846400966116154450116632, 946151866846400966116154450116631, 943159833527339909963115525193757, 946151866846400966116154450116633] sub18_68 (by decide +kernel)
  private theorem end18_68_0x2 : Remainder graph18_68.1 u18_68_0x2 18 reps18_68 :=
    close reps18_68 [x1,x2,x4,x11,x12,x15,x41,x42,x22,x38,x39,x60,x34,x47,x52,x27,x35,x48,x23,x31,x45] [946151871415290538292585456467999, 946151871415290538292585456467998, 943159838910837700434528307396635, 943159838060811733517974993256474, 946151866598476725765515126243355, 946151866598476725765515126243354, 946151866598476725765515126243356, 943159847694439358572085454716951, 946151866563058977143975674380312, 946151866563058977143975674380311, 943159834094023887907490063597597, 946151866563058977143975674380313] sub18_68 (by decide +kernel)
  private theorem end18_68_0x3 : Remainder graph18_68.1 u18_68_0x3 18 reps18_68 :=
    close reps18_68 [x2,x1,x3,x11,x12,x13,x52,x24,x32,x39,x60,x34,x41,x47,x27,x35,x42] [943159838043102859207197717577759, 943159838910837700434528307396636, 943159838060811733517974993256476, 943159838609786837151556212768799] sub18_68 (by decide +kernel)
  theorem end18_68_0 : Remainder graph18_68.1 s18_68_0 18 reps18_68 := by
    apply split_at [x0]
    have h : ends graph18_68.1 s18_68_0 [x0] = [u18_68_0x0,u18_68_0x1,u18_68_0x2,u18_68_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_68_0x0,List.forall_mem_cons.mpr ⟨end18_68_0x1,List.forall_mem_cons.mpr ⟨end18_68_0x2,List.forall_mem_cons.mpr ⟨end18_68_0x3,(by simp)⟩⟩⟩⟩
  private theorem end18_68_1x0 : Remainder graph18_68.1 u18_68_1x0 18 reps18_68 :=
    close reps18_68 [x12,x13,x37,x44,x27,x21,x22,x23,x25,x53,x32,x39,x45,x51,x48] [946151857496115330034255794536462, 946151857496115330034255794536461, 946151857212773341062076075081741, 946151857212773341062076075081742] sub18_68 (by decide +kernel)
  private theorem end18_68_1x1 : Remainder graph18_68.1 u18_68_1x1 18 reps18_68 :=
    close reps18_68 [x11,x13,x16,x29,x44,x50,x32,x35,x21,x31,x33,x53,x39,x45,x51,x27,x42,x48,x23,x38,x46] [946151857212773341062076075081739, 946151857212773341062076075081740, 946151857212773341062076075081737, 946151857212773341062076075081738, 946151857212773341062076075081750, 946151857212773341062076075081749, 946151857212773341062076075081748, 946151857212773341062076075081747, 946151857212773341062076075081746, 946151857212773341062076075081745, 946151857212773341062076075081744, 946151857212773341062076075081743] sub18_68 (by decide +kernel)
  private theorem end18_68_1x2 : Remainder graph18_68.1 u18_68_1x2 18 reps18_68 :=
    close reps18_68 [x11,x12,x16,x29,x37,x50,x39,x42,x22,x38,x40,x53,x32,x45,x51,x27,x35,x48,x23,x31,x46] [946151857496115330034255794536459, 946151857496115330034255794536460, 946151857496115330034255794536457, 946151857496115330034255794536458, 946151857496115330034255794536470, 946151857496115330034255794536469, 946151857496115330034255794536468, 946151857496115330034255794536467, 946151857496115330034255794536466, 946151857496115330034255794536465, 946151857496115330034255794536464, 946151857496115330034255794536463] sub18_68 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_68_1x3 : Remainder graph18_68.1 u18_68_1x3 18 reps18_68 :=
    close reps18_68 [x12,x11,x13,x29,x37,x44,x52,x53,x32,x39,x45,x26,x34,x41,x27,x35,x42] [946151857496115330034255794536455, 946151857496115330034255794536456, 946151857212773341062076075081736, 946151857212773341062076075081735] sub18_68 (by decide +kernel)
  theorem end18_68_1 : Remainder graph18_68.1 s18_68_1 18 reps18_68 := by
    apply split_at [x20]
    have h : ends graph18_68.1 s18_68_1 [x20] = [u18_68_1x0,u18_68_1x1,u18_68_1x2,u18_68_1x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_68_1x0,List.forall_mem_cons.mpr ⟨end18_68_1x1,List.forall_mem_cons.mpr ⟨end18_68_1x2,List.forall_mem_cons.mpr ⟨end18_68_1x3,(by simp)⟩⟩⟩⟩
  private theorem end18_68_2x0 : Remainder graph18_68.1 u18_68_2x0 18 reps18_68 :=
    close reps18_68 [x5,x3,x4,x11,x12,x13,x14,x15,x26,x27,x34,x35,x41,x47,x52,x42,x48] [946151871999683390547705184124930, 946151871999683390547705184124928, 946150706879715862633937553850370, 946150706879715862633937553850368, 946150706897424736944698786316294, 946151871981974516236943951659014, 946150711430896560499574297591808, 946150711430896560499574297591810, 946151867466211566992829672849414, 946150711413187686188813065125894, 946151867448502692682068440383490, 946151867448502692682068440383488] sub18_68 (by decide +kernel)
  private theorem end18_68_2x1 : Remainder graph18_68.1 u18_68_2x1 18 reps18_68 :=
    close reps18_68 [x5,x2,x4,x11,x13,x12,x14,x15,x26,x27,x41,x42,x34,x47,x52,x35,x48] [946151871716341401575525464670210, 946151871716341401575525464670208, 946150706029689895717384239710210, 946150706029689895717384239710208, 946150706330740759000324247912454, 946151871415290538292585456467974, 946150711147554571527394578137088, 946150711147554571527394578137090, 946151866899527589048455134445574, 946150710846503708244454569934854, 946151866598476725765515126243330, 946151866598476725765515126243328] sub18_68 (by decide +kernel)
  private theorem end18_68_2x2 : Remainder graph18_68.1 u18_68_2x2 18 reps18_68 :=
    close reps18_68 [x2,x3,x11,x15,x12,x13,x14,x26,x27,x52,x53,x34,x41,x47,x35,x42,x48] [946151862613980005844266132963328, 946151862613980005844266132963330, 946150701744142312513163151802374, 946151857797166193317227889164294, 946150696927328499986124908003330, 946150696927328499986124908003328, 946150701177458334568804656611334, 946151857230482215372853350760454, 946151861763954038927712818823168, 946151861763954038927712818823170, 946150696643986511013945188548608, 946150696643986511013945188548610] sub18_68 (by decide +kernel)
  private theorem end18_68_2x3 : Remainder graph18_68.1 u18_68_2x3 18 reps18_68 :=
    close reps18_68 [x2,x3,x11,x16,x12,x13,x14,x26,x27,x56,x57,x34,x41,x47,x35,x42,x48] [946150702045193175796135246430208, 946150702045193175796135246430210, 946151862312929142561294038335494, 946150697228379363269097002631174, 946151857496115330034255794536450, 946151857496115330034255794536448, 946151861746245164616935543144454, 946150696661695385324722464227334, 946150701195167208879581932290048, 946150701195167208879581932290050, 946151857212773341062076075081728, 946151857212773341062076075081730] sub18_68 (by decide +kernel)
  theorem end18_68_2 : Remainder graph18_68.1 s18_68_2 18 reps18_68 := by
    apply split_at [x1]
    have h : ends graph18_68.1 s18_68_2 [x1] = [u18_68_2x0,u18_68_2x1,u18_68_2x2,u18_68_2x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_68_2x0,List.forall_mem_cons.mpr ⟨end18_68_2x1,List.forall_mem_cons.mpr ⟨end18_68_2x2,List.forall_mem_cons.mpr ⟨end18_68_2x3,(by simp)⟩⟩⟩⟩
  private theorem end18_68_3x0 : Remainder graph18_68.1 u18_68_3x0 18 reps18_68 :=
    close reps18_68 [x5,x3,x4,x11,x12,x17,x13,x15,x27,x22,x23,x24,x34,x35,x31,x32,x41,x47,x52,x42] [946151871999683390547705184124932, 946151871981974516236943951659009, 946150711430896560499574297591812, 946150711413187686188813065125889] sub18_68 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_68_3x1 : Remainder graph18_68.1 u18_68_3x1 18 reps18_68 :=
    close reps18_68 [x5,x1,x3,x12,x17,x11,x13,x15,x34,x35,x21,x32,x47,x48,x23,x45,x27,x42] [946151862613980005844266132963331, 946151862613980005844266132963333, 946150702045193175796135246430211, 946150702045193175796135246430213] sub18_68 (by decide +kernel)
  private theorem end18_68_3x2 : Remainder graph18_68.1 u18_68_3x2 18 reps18_68 :=
    close reps18_68 [x1,x3,x4,x12,x15,x17,x11,x13,x34,x35,x21,x31,x52,x53,x24,x39,x41,x47,x27,x42,x48] [946151871716341401575525464670212, 946151871415290538292585456467969, 946150701195167208879581932290051, 946150701195167208879581932290053] sub18_68 (by decide +kernel)
  private theorem end18_68_3x3 : Remainder graph18_68.1 u18_68_3x3 18 reps18_68 :=
    close reps18_68 [x1,x3,x4,x12,x16,x17,x11,x13,x34,x35,x21,x31,x56,x57,x25,x40,x41,x47,x27,x42,x48] [946150711147554571527394578137092, 946150710846503708244454569934849, 946151861763954038927712818823171, 946151861763954038927712818823173] sub18_68 (by decide +kernel)
  theorem end18_68_3 : Remainder graph18_68.1 s18_68_3 18 reps18_68 := by
    apply split_at [x2]
    have h : ends graph18_68.1 s18_68_3 [x2] = [u18_68_3x0,u18_68_3x1,u18_68_3x2,u18_68_3x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_68_3x0,List.forall_mem_cons.mpr ⟨end18_68_3x1,List.forall_mem_cons.mpr ⟨end18_68_3x2,List.forall_mem_cons.mpr ⟨end18_68_3x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_68_0 : Remainder graph18_68.1 s18_68_4 18 reps18_68 := by
    apply branch18_68_0
    unfold kids18_68_0
    exact List.forall_mem_cons.mpr ⟨end18_68_0,(by simp)⟩
  private theorem joined18_68_1 : Remainder graph18_68.1 s18_68_5 18 reps18_68 := by
    apply branch18_68_1
    unfold kids18_68_1
    exact List.forall_mem_cons.mpr ⟨end18_68_1,(by simp)⟩
  private theorem joined18_68_2 : Remainder graph18_68.1 s18_68_6 18 reps18_68 := by
    apply branch18_68_2
    unfold kids18_68_2
    exact List.forall_mem_cons.mpr ⟨end18_68_2,List.forall_mem_cons.mpr ⟨end18_68_3,(by simp)⟩⟩
  private theorem joined18_68_3 : Remainder graph18_68.1 s18_68_7 18 reps18_68 := by
    apply branch18_68_3
    unfold kids18_68_3
    exact List.forall_mem_cons.mpr ⟨joined18_68_0,List.forall_mem_cons.mpr ⟨joined18_68_1,List.forall_mem_cons.mpr ⟨joined18_68_2,(by simp)⟩⟩⟩
end
theorem checked18_68 : Pack.Checked graph18_68.1 18 reps18_68 :=
  Orchard.Stage.finish joined18_68_3
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_68L : passes 18 (reps18_68.take 16) = true := by decide +kernel
  private theorem good18_68R : passes 18 (reps18_68.drop 16) = true := by decide +kernel
  private theorem good18_68 : passes 18 reps18_68 = true := divide 16 good18_68L good18_68R
end
theorem valid18_68 : ∀ k ∈ reps18_68, Packing (Keys.row 18 k) := sound good18_68
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_68 : List Nat := []
def set18_68_0 : List Pair := (Classify.Pack.Term.reps18_68.drop 0).zip [.s 0x400050000000c002100090200002103030200020500120105002404080000,.s 0x10104000001010120010002010000000000060233002400300024022a0000,.a 0xa01679273660415023575b283b1834f84701243724371 0x200234ba 1 [0xc00001459],.s 0x1000304000c003502100311000003090233000000070221020508270000,.s 0x90005000405000000000000010100000900000004003e0401020500250000,.s 0x2000001040004021900080000030403000022000004020321020400350000,.s 0x30003000000040300000c0005030100050323000604040100000100820000,.s 0x10003000303000201004a001401080002000401040060001e0108015001100596]
def set18_68_8 : List Pair := (Classify.Pack.Term.reps18_68.drop 8).zip [.s 0x30000000200030003000a000200060102000200000000012c0000010000820090,.s 0x10100030002000002120312030a0024000e0004020200600002019400600102010c0493,.s 0xa000800210602000000080012050400060004000005000000000005020926001f,.s 0x303020008001b0000020005420000002e0130052401200000000a00080060010c0800,.a 0xa07169234678124605828b345b1425f51300123412340 0x80060000 7 [0x20503220120c048401c10005367,0x2820080000289a],.s 0xb0042001000030001050001040002001804020002050e016404080052012a0d91,.s 0x2100022001002300030401050001040002001820040002096e012200080078032a0b91,.s 0x1000a01200002000305060006010601020000010c0100012c0000041a009a0a05]
def set18_68_16 : List Pair := (Classify.Pack.Term.reps18_68.drop 16).zip [.s 0x2020003000b000000040306000000100000020201060002000000100090031c,.s 0x400020202000b0003000200440014040a0102030200020440010803620138069a,.s 0x800000208002303060502001600000000040401220104000003100198130d,.s 0x300020010040200100600000201120004000002000004010400000008053e0195,.s 0x3001200120000000a050006060114000400000002000400140000030000020983,.a 0xa07169253771524605235b384b1428f81300123412340 0xa0040125 7 [0x1c401c0c08c20003678,0x6040140000289a],.s 0x1010100010a0000010a000000000706000201020042042c000000500060022a0008020f,.s 0x9000200200010002306000000000a0002000003000502009200000002003a0580]
def set18_68_24 : List Pair := (Classify.Pack.Term.reps18_68.drop 24).zip [.a 0xa071892537827367164560524f5130b14230123412340 0xa0000567 7 [0x4430050805810003489,0x10100743022080941000458b],.s 0x6001200220000002206060400001a040600000100010000000000000800800307,.a 0xb1425a071892837846577162460523f51300123412340 0x800a0000 14 [0xa1c040c0445000338b,0xb08010201c0000369a],.s 0x800010140020103020001004800260800000605100046012000360108017001b81189,.s 0x3000903000000050a00200000000200000004002001120000050201020488,.s 0x503020012044b0002000604000100041202080266010000000220000809aa0005,.s 0x20202000300020300001401200102001a0000000400200008000000180090058a,.s 0x1020000000b01010104020601060000000003060104001a000000180198060b]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_68_0 : good 18 openCases18_68 set18_68_0 = true := by decide +kernel
  private theorem pass18_68_8 : good 18 openCases18_68 set18_68_8 = true := by decide +kernel
  private theorem pass18_68_16 : good 18 openCases18_68 set18_68_16 = true := by decide +kernel
  private theorem pass18_68_24 : good 18 openCases18_68 set18_68_24 = true := by decide +kernel
end
def table18_68 := set18_68_0 ++ set18_68_8 ++ set18_68_16 ++ set18_68_24
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_68 : Eliminate 18 Classify.Pack.Term.reps18_68 openCases18_68 := by
  exact Audit.Short.finish table18_68 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_68_0 pass18_68_8) pass18_68_16) pass18_68_24) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_68 : List Nat := []
theorem final18_68 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_68 retained18_68 :=
  finish18 _ _ _ screened18_68 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_69 : Certificate := ([(0,8),(0,9),(0,11),(1,9),(2,10),(3,10),(4,11),(5,11),(6,11),(7,11),(9,11),(10,11)],[10,11,0,1,8,9,2,3,4,5,6,7],3195540,96)
end Orchard.Orbit
namespace Orchard.Stage
def s18_69_0 : List Triple := Classify.Keys.row 6 0x18b23b07a16a49a58a
def s18_69_1 : List Triple := Classify.Keys.row 6 0x18b23b07a16a45a89a
def s18_69_2 : List Triple := Classify.Keys.row 6 0x18b23b01a47a56a89a
def s18_69_3 : List Triple := Classify.Keys.row 6 0x13b28b07a18a49a56a
def s18_69_4 : List Triple := Classify.Keys.row 6 0x13b28b07a16a49a58a
def s18_69_5 : List Triple := Classify.Keys.row 6 0x13b28b07a16a45a89a
def s18_69_6 : List Triple := Classify.Keys.row 6 0x13b28b01a47a56a89a
def s18_69_7 : List Triple := Classify.Keys.row 2 0x18b23b
def s18_69_8 : List Triple := Classify.Keys.row 2 0x13b28b
def s18_69_9 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_69_0 : List (List Triple) := [s18_69_0,s18_69_1,s18_69_2]
private def maps18_69_0 : List Nat := [946150566359798206739692466208770,943161008865327915186098245091329,943159848296541085137967358558209,946150711430896560499574297591810,943160936329778738308090064683009,943159703225442731378085527175169,943157223398646372554285097566210,943158615192205078215693762183169,943158542656655901333820111208449,943160927262835091198097450221569,943158606125261431105701147721729,943158388518613900468052727840769,943159689625027260709110338961409,943158529056240430664844922994689,943158383985142076909070154088449,946149247119497552270677093122049,946148086550710722226653269065728,946149247119497552270677093122048,946149392190595906026451862028289,946148159086259899104661449474048,946149392190595906026451862028288,946150552759382736070717277995009,946150480223833559192950689497088,946150552759382736070717277995008,946149251652969375829659666874369,946148091084182545785635842818048,946149251652969375829659666874368,946149405791011376695427050242049,946148168153203546218761126412288,946149405791011376695427050242048,946150566359798206739692466208769,946150489290777206307050366435328,946150566359798206739692466208768,946149469259616906467308086755329,946148236155280899545517674201088,946149469259616906467308086755328,946149478326560553577300701216769,946148240688752723100634777387008,946149478326560553577300701216768,946150711430896560499574297591809,946150706897424736944698786316288,946150711430896560499574297591808,946151790397190566559704389255169,946151717861641389681937800757248,946151790397190566559704389255168,946151799464134213669697003716609,946151722395113213237054903943168,946151799464134213669697003716608,946151867448502692682068440383489,946151867466211566992829672849408,943157223398646372554285097566208]
def kids18_69_1 : List (List Triple) := [s18_69_3,s18_69_4,s18_69_5,s18_69_6]
private def maps18_69_1 : List Nat := [946150566359798206739692466208771,943161008847619040875337012625410,943159848278832210827206126092290,946150711430896560499574297591811,943160936312069863997328832217090,943159703207733857067324294709250,943157223398646372554285097566211,943158615174496203904932529717250,943158542638947027023058878742530,943160927245126216887336217755650,943158606107552556794939915255810,943158388500905026157291495374850,943159689607318386398349106495490,943158529038531556354083690528770,943158383967433202598308921622530,946149247119497552270677093122050,946148086550710722226653269065729,946149247119497552270677093122049,946149392190595906026451862028290,946148159086259899104661449474049,946149392190595906026451862028289,946150552759382736070717277995010,946150480223833559192950689497089,946150552759382736070717277995009,946148159086259899104661449474048,946150480223833559192950689497088,946150552759382736070717277995008,946149251652969375829659666874370,946148091084182545785635842818049,946149251652969375829659666874369,946149405791011376695427050242050,946148168153203546218761126412289,946149405791011376695427050242049,946150566359798206739692466208770,946150489290777206307050366435329,946150566359798206739692466208769,946148168153203546218761126412288,946150489290777206307050366435328,946150566359798206739692466208768,946149469259616906467308086755330,946148236155280899545517674201089,946149469259616906467308086755329,946149478326560553577300701216770,946148240688752723100634777387009,946149478326560553577300701216769,946150711430896560499574297591810,946150706897424736944698786316289,946150711430896560499574297591809,946148240688752723100634777387008,946150706897424736944698786316288,946150711430896560499574297591808,946151790397190566559704389255170,946151717861641389681937800757249,946151790397190566559704389255169,946151799464134213669697003716610,946151722395113213237054903943169,946151799464134213669697003716609,946151867466211566992829672849410,946151867466211566992829672849409,943157223398646372554285097566209,946151722395113213237054903943168,946151867466211566992829672849408,943157223398646372554285097566208]
def kids18_69_2 : List (List Triple) := [s18_69_7,s18_69_8]
private def maps18_69_2 : List Nat := [946151871981974516236943951659009,943157223398646372554285097566209,943157223398646372554285097566208]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_69_0LL : allSteps graph18_69.1 kids18_69_0 (List.take 12 (List.take 25 (starPaths graph18_69.1 s18_69_7 0xb9876543210a 8))) (List.take 12 (List.take 25 maps18_69_0)) = true := by decide +kernel
  private theorem pass18_69_0LR : allSteps graph18_69.1 kids18_69_0 (List.drop 12 (List.take 25 (starPaths graph18_69.1 s18_69_7 0xb9876543210a 8))) (List.drop 12 (List.take 25 maps18_69_0)) = true := by decide +kernel
  private theorem pass18_69_0L : allSteps graph18_69.1 kids18_69_0 (List.take 25 (starPaths graph18_69.1 s18_69_7 0xb9876543210a 8)) (List.take 25 maps18_69_0) = true := divide 12 pass18_69_0LL pass18_69_0LR
  private theorem pass18_69_0RL : allSteps graph18_69.1 kids18_69_0 (List.take 13 (List.drop 25 (starPaths graph18_69.1 s18_69_7 0xb9876543210a 8))) (List.take 13 (List.drop 25 maps18_69_0)) = true := by decide +kernel
  private theorem pass18_69_0RR : allSteps graph18_69.1 kids18_69_0 (List.drop 13 (List.drop 25 (starPaths graph18_69.1 s18_69_7 0xb9876543210a 8))) (List.drop 13 (List.drop 25 maps18_69_0)) = true := by decide +kernel
  private theorem pass18_69_0R : allSteps graph18_69.1 kids18_69_0 (List.drop 25 (starPaths graph18_69.1 s18_69_7 0xb9876543210a 8)) (List.drop 25 maps18_69_0) = true := divide 13 pass18_69_0RL pass18_69_0RR
  private theorem pass18_69_0 : allSteps graph18_69.1 kids18_69_0 (starPaths graph18_69.1 s18_69_7 0xb9876543210a 8) maps18_69_0 = true := divide 25 pass18_69_0L pass18_69_0R
  theorem branch18_69_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_69_0, Remainder graph18_69.1 B m keys) :
      Remainder graph18_69.1 s18_69_7 m keys :=
    reduce 0xb9876543210a 8 maps18_69_0 pass18_69_0 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_69_1LL : allSteps graph18_69.1 kids18_69_1 (List.take 15 (List.take 31 (starPaths graph18_69.1 s18_69_8 0xb9876543210a 8))) (List.take 15 (List.take 31 maps18_69_1)) = true := by decide +kernel
  private theorem pass18_69_1LRL : allSteps graph18_69.1 kids18_69_1 (List.take 8 (List.drop 15 (List.take 31 (starPaths graph18_69.1 s18_69_8 0xb9876543210a 8)))) (List.take 8 (List.drop 15 (List.take 31 maps18_69_1))) = true := by decide +kernel
  private theorem pass18_69_1LRR : allSteps graph18_69.1 kids18_69_1 (List.drop 8 (List.drop 15 (List.take 31 (starPaths graph18_69.1 s18_69_8 0xb9876543210a 8)))) (List.drop 8 (List.drop 15 (List.take 31 maps18_69_1))) = true := by decide +kernel
  private theorem pass18_69_1LR : allSteps graph18_69.1 kids18_69_1 (List.drop 15 (List.take 31 (starPaths graph18_69.1 s18_69_8 0xb9876543210a 8))) (List.drop 15 (List.take 31 maps18_69_1)) = true := divide 8 pass18_69_1LRL pass18_69_1LRR
  private theorem pass18_69_1L : allSteps graph18_69.1 kids18_69_1 (List.take 31 (starPaths graph18_69.1 s18_69_8 0xb9876543210a 8)) (List.take 31 maps18_69_1) = true := divide 15 pass18_69_1LL pass18_69_1LR
  private theorem pass18_69_1RLL : allSteps graph18_69.1 kids18_69_1 (List.take 8 (List.take 16 (List.drop 31 (starPaths graph18_69.1 s18_69_8 0xb9876543210a 8)))) (List.take 8 (List.take 16 (List.drop 31 maps18_69_1))) = true := by decide +kernel
  private theorem pass18_69_1RLR : allSteps graph18_69.1 kids18_69_1 (List.drop 8 (List.take 16 (List.drop 31 (starPaths graph18_69.1 s18_69_8 0xb9876543210a 8)))) (List.drop 8 (List.take 16 (List.drop 31 maps18_69_1))) = true := by decide +kernel
  private theorem pass18_69_1RL : allSteps graph18_69.1 kids18_69_1 (List.take 16 (List.drop 31 (starPaths graph18_69.1 s18_69_8 0xb9876543210a 8))) (List.take 16 (List.drop 31 maps18_69_1)) = true := divide 8 pass18_69_1RLL pass18_69_1RLR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_69_1RRL : allSteps graph18_69.1 kids18_69_1 (List.take 8 (List.drop 16 (List.drop 31 (starPaths graph18_69.1 s18_69_8 0xb9876543210a 8)))) (List.take 8 (List.drop 16 (List.drop 31 maps18_69_1))) = true := by decide +kernel
  private theorem pass18_69_1RRR : allSteps graph18_69.1 kids18_69_1 (List.drop 8 (List.drop 16 (List.drop 31 (starPaths graph18_69.1 s18_69_8 0xb9876543210a 8)))) (List.drop 8 (List.drop 16 (List.drop 31 maps18_69_1))) = true := by decide +kernel
  private theorem pass18_69_1RR : allSteps graph18_69.1 kids18_69_1 (List.drop 16 (List.drop 31 (starPaths graph18_69.1 s18_69_8 0xb9876543210a 8))) (List.drop 16 (List.drop 31 maps18_69_1)) = true := divide 8 pass18_69_1RRL pass18_69_1RRR
  private theorem pass18_69_1R : allSteps graph18_69.1 kids18_69_1 (List.drop 31 (starPaths graph18_69.1 s18_69_8 0xb9876543210a 8)) (List.drop 31 maps18_69_1) = true := divide 16 pass18_69_1RL pass18_69_1RR
  private theorem pass18_69_1 : allSteps graph18_69.1 kids18_69_1 (starPaths graph18_69.1 s18_69_8 0xb9876543210a 8) maps18_69_1 = true := divide 31 pass18_69_1L pass18_69_1R
  theorem branch18_69_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_69_1, Remainder graph18_69.1 B m keys) :
      Remainder graph18_69.1 s18_69_8 m keys :=
    reduce 0xb9876543210a 8 maps18_69_1 pass18_69_1 h
  private theorem pass18_69_2 : allSteps graph18_69.1 kids18_69_2 (starPaths graph18_69.1 s18_69_9 0xa9876543210b 4) maps18_69_2 = true := by decide +kernel
  theorem branch18_69_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_69_2, Remainder graph18_69.1 B m keys) :
      Remainder graph18_69.1 s18_69_9 m keys :=
    reduce 0xa9876543210b 4 maps18_69_2 pass18_69_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_69 : List Nat := [0x69a57848945a36835934728b27924618a16713b12507a056023014,0x69a58947845a36835734928b27924618a16713b12507a056023014,0x68958a49a45736735934828b27924617816a13b12507a056023014,0x68959a48a45736735834928b27924617816a13b12507a056023014,0x59a57848946a37936834528b26924718a16713b12507a056023014,0x78959a46a45836835734928b26924718a16713b12507a056023014,0x89a57946845a36735834928b26924717816a13b12507a056023014,0x68959a48a45737935834628b26724917816a13b12507a056023014,0x89a57946845a36935834728b26724917816a13b12507a056023014,0x78959a48a46736835734928b26924516a15813b12707a056023014,0x89a67847945a36935734828b25924616a15813b12707a056023014,0x89a67947845a36835734928b25924616a15813b12707a056023014,0x59a57848946a37936828b26924723518a16714513b07a056034012,0x68959a47846a37935828b25724923618a16714513b07a056034012,0x68959a48a46737935828b25724923617816a14513b07a056034012,0x68959a48a47936735828b25724623917816a14513b07a056034012,0x58a57949a46838936728b26924723517816a14513b07a056034012,0x67958a49a46838935728b25924723617816a14513b07a056034012,0x89a67846945a37935828b25924723616a15714813b07a056034012,0x89a67847945a36935828b25924623716a15714813b07a056034012,0x68958a49a46737835928b27924523616a15714813b07a056034012,0x78958a49a46736835928b26924523716a15714813b07a056034012,0x69a58a48946737835928b27924523616815714a13b07a056034012,0x89a57946845a37836928b26724923516a15814713b07a056034012,0x89a67946845a37835928b25724923616a15814713b07a056034012,0x78959a48a46936835728b26724523916a15814713b07a056034012,0x89a57956a47a45836834928b26923717814613b12506703502401a,0x89a57a56847946a36934828b25923717814513b12606703502401a,0x68956a49a46745837835928b27923418a15713b12607a036025014,0x69a56848946745a37835928b27923418a15713b12607a036025014,0x89a67956846a45735934828b24923717815a13b12607a036025014,0x89a67956846a45935734828b24723917815a13b12607a036025014,0x67859a48946a45737935828b26923418a15613b12707a036025014,0x89a56747946845a37835928b26923416a15813b12707a036025014,0x89a56747846a45937935828b26923416815a13b12707a036025014,0x89a56747946a45837835928b26923416815a13b12707a036025014,0x89a67856947945a35734828b24623916a15813b12707a036025014,0x59a57848a46938936727926824523b18b16a14713507a056034012,0x59a57848a46937936828926724523b18b16a14713507a056034012,0x89a57846945a37936826725924823b18b16a14713507a056034012,0x89a57946845a37836926725824923b18b16a14713507a056034012,0x69a58a47845937936828925724623b18b16714a13507a056034012,0x69a58a48945737936827825924623b18b16714a13507a056034012,0x68a59a47945837836928925724623b18b16714a13507a056034012,0x68a59a48945737836927925824623b18b16714a13507a056034012,0x67859a48a47936935828925724623b18b16a14513707a056034012,0x78959a48a46736935826825724923b18b16a14513707a056034012,0x78958a49a46736835926925724823b18b16a14513707a056034012,0x89a57a56946a45837834927926823b18b14713612506703502401a,0x89a57a56846a45937934827826923b18b14713612506703502401a,0x89a57a56947846a36834927925823b18b14513712606703502401a,0x89a67856946a45735834927924823b18b15a13712607a036025014,0x89a67956846a45735934827824923b18b15a13712607a036025014]
theorem sub18_69 : reps18_69 ⊆ reps18_69 := fun _ h => h
private def u18_69_0x0 := Classify.Keys.row 7 0x18b23b07a16a49a58a012
private def u18_69_0x1 := Classify.Keys.row 7 0x18b23b07a16a49a58a013
private def u18_69_0x2 := Classify.Keys.row 7 0x18b23b07a16a49a58a014
private def u18_69_0x3 := Classify.Keys.row 7 0x18b23b07a16a49a58a015
private def u18_69_2x0 := Classify.Keys.row 7 0x18b23b01a47a56a89a024
private def u18_69_2x1 := Classify.Keys.row 7 0x18b23b01a47a56a89a025
private def u18_69_2x2 := Classify.Keys.row 7 0x18b23b01a47a56a89a026
private def u18_69_2x3 := Classify.Keys.row 7 0x18b23b01a47a56a89a027
private def u18_69_3x0 := Classify.Keys.row 7 0x13b28b07a18a49a56a012
private def u18_69_3x1 := Classify.Keys.row 7 0x13b28b07a18a49a56a014
private def u18_69_3x2 := Classify.Keys.row 7 0x13b28b07a18a49a56a015
private def u18_69_3x3 := Classify.Keys.row 7 0x13b28b07a18a49a56a016
private def u18_69_4x0 := Classify.Keys.row 7 0x13b28b07a16a49a58a148
private def u18_69_4x1 := Classify.Keys.row 7 0x13b28b07a16a49a58a178
private def u18_69_5x0 := Classify.Keys.row 7 0x13b28b07a16a45a89a012
private def u18_69_5x1 := Classify.Keys.row 7 0x13b28b07a16a45a89a014
private def u18_69_5x2 := Classify.Keys.row 7 0x13b28b07a16a45a89a015
private def u18_69_6x0 := Classify.Keys.row 7 0x13b28b01a47a56a89a024
private def u18_69_6x1 := Classify.Keys.row 7 0x13b28b01a47a56a89a034
private def u18_69_6x2 := Classify.Keys.row 7 0x13b28b01a47a56a89a045
private def u18_69_6x3 := Classify.Keys.row 7 0x13b28b01a47a56a89a046
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_69_0x0 : Remainder graph18_69.1 u18_69_0x0 18 reps18_69 :=
    close reps18_69 [x2,x3,x4,x12,x13,x14,x26,x27,x22,x23,x24,x60,x34,x41,x52,x35,x48,x53,x32,x39,x45] [943158383967433202598308921622565, 943158383985142076909070154088486, 946151871999683390547705184124975, 943159689625027260709110338961449, 946151867466211566992829672849445, 946151867466211566992829672849446, 946151867466211566992829672849454, 946151867466211566992829672849453, 946151722395113213237054903943212, 946151722395113213237054903943211, 946151717861641389681937800757290, 946151717861641389681937800757289] sub18_69 (by decide +kernel)
  private theorem end18_69_0x1 : Remainder graph18_69.1 u18_69_0x1 18 reps18_69 :=
    close reps18_69 [x1,x3,x4,x11,x13,x14,x34,x35,x30,x31,x32,x60,x26,x41,x52,x27,x48,x53,x24,x39,x45] [943158383985142076909070154088485, 943158383967433202598308921622566, 946151871981974516236943951659055, 943159689607318386398349106495529, 946151867448502692682068440383525, 946151867448502692682068440383526, 946151867448502692682068440383534, 946151867448502692682068440383533, 946151722377404338926293671477292, 946151722377404338926293671477291, 946151717843932515371176568291370, 946151717843932515371176568291369] sub18_69 (by decide +kernel)
  private theorem end18_69_0x2 : Remainder graph18_69.1 u18_69_0x2 18 reps18_69 :=
    close reps18_69 [x1,x2,x11,x12,x41,x22,x30,x38,x60,x26,x34,x52,x27,x35,x48] [943158383967433202598308921622574, 943157223416355246865046330032175, 943157223398646372554285097566255, 943158383985142076909070154088494] sub18_69 (by decide +kernel)
  private theorem end18_69_0x3 : Remainder graph18_69.1 u18_69_0x3 18 reps18_69 :=
    close reps18_69 [x1,x2,x11,x12,x48,x23,x31,x38,x60,x26,x34,x41,x53] [943159689607318386398349106495530, 943158529056240430664844922994732, 943158529038531556354083690528812, 943159689625027260709110338961450] sub18_69 (by decide +kernel)
  theorem end18_69_0 : Remainder graph18_69.1 s18_69_0 18 reps18_69 := by
    apply split_at [x0]
    have h : ends graph18_69.1 s18_69_0 [x0] = [u18_69_0x0,u18_69_0x1,u18_69_0x2,u18_69_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_69_0x0,List.forall_mem_cons.mpr ⟨end18_69_0x1,List.forall_mem_cons.mpr ⟨end18_69_0x2,List.forall_mem_cons.mpr ⟨end18_69_0x3,(by simp)⟩⟩⟩⟩
  theorem end18_69_1 : Remainder graph18_69.1 s18_69_1 18 reps18_69 :=
    close reps18_69 [x0,x1,x2,x3,x4,x11,x12,x13,x14,x26,x34,x41,x47,x27,x35,x42,x48,x24,x32,x39,x45] [946151871999683390547705184124967, 946151871999683390547705184124968, 946151867466211566992829672849448, 946151867466211566992829672849447, 946151871981974516236943951659047, 946151871981974516236943951659048, 946151867448502692682068440383527, 946151867448502692682068440383528, 946151799446425339358935771250740, 946151799446425339358935771250739, 946151799464134213669697003716659, 946151799464134213669697003716660, 946151790379481692248943156789300, 946151790379481692248943156789299, 946151790397190566559704389255219, 946151790397190566559704389255220] sub18_69 (by decide +kernel)
  private theorem end18_69_2x0 : Remainder graph18_69.1 u18_69_2x0 18 reps18_69 :=
    close reps18_69 [x4,x2,x5,x11,x13,x12,x14,x15,x26,x27,x41,x42,x34,x47,x52,x35,x48,x53] [946150711430896560499574297591857, 946150711430896560499574297591856, 946151867448502692682068440383537, 946151867448502692682068440383536, 946150711430896560499574297591858, 946151867448502692682068440383538, 946151722377404338926293671477297, 946151722377404338926293671477296, 946150566359798206739692466208817, 946150566359798206739692466208816, 946151722377404338926293671477298, 946150566359798206739692466208818] sub18_69 (by decide +kernel)
  private theorem end18_69_2x1 : Remainder graph18_69.1 u18_69_2x1 18 reps18_69 :=
    close reps18_69 [x3,x2,x5,x11,x14,x12,x13,x15,x26,x27,x47,x48,x34,x41,x52,x35,x42,x53] [946151867466211566992829672849456, 946151867466211566992829672849457, 946151867466211566992829672849458, 946150711413187686188813065125938, 946150711413187686188813065125937, 946150711413187686188813065125936, 946148236137572025234756441735216, 946148236137572025234756441735217, 946148236137572025234756441735218, 946149392190595906026451862028338, 946149392190595906026451862028337, 946149392190595906026451862028336] sub18_69 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_69_2x2 : Remainder graph18_69.1 u18_69_2x2 18 reps18_69 :=
    close reps18_69 [x3,x2,x4,x11,x15,x12,x13,x14,x26,x27,x52,x53,x34,x41,x47,x35,x42,x48] [946151722395113213237054903943216, 946151722395113213237054903943217, 946151722395113213237054903943218, 946150566342089332428931233742898, 946150566342089332428931233742897, 946150566342089332428931233742896, 946148091066473671474874610352176, 946148091066473671474874610352177, 946148091066473671474874610352178, 946149247119497552270677093122098, 946149247119497552270677093122097, 946149247119497552270677093122096] sub18_69 (by decide +kernel)
  private theorem end18_69_2x3 : Remainder graph18_69.1 u18_69_2x3 18 reps18_69 :=
    close reps18_69 [x4,x2,x3,x11,x16,x12,x13,x14,x26,x27,x56,x57,x34,x41,x47,x35,x42] [946148236155280899545517674201138, 946149392172887031715690629562418, 946148236155280899545517674201136, 946148236155280899545517674201137, 946149392172887031715690629562416, 946149392172887031715690629562417, 946149247101788677959915860656178, 946148091084182545785635842818098, 946149247101788677959915860656176, 946149247101788677959915860656177, 946148091084182545785635842818096, 946148091084182545785635842818097] sub18_69 (by decide +kernel)
  theorem end18_69_2 : Remainder graph18_69.1 s18_69_2 18 reps18_69 := by
    apply split_at [x1]
    have h : ends graph18_69.1 s18_69_2 [x1] = [u18_69_2x0,u18_69_2x1,u18_69_2x2,u18_69_2x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_69_2x0,List.forall_mem_cons.mpr ⟨end18_69_2x1,List.forall_mem_cons.mpr ⟨end18_69_2x2,List.forall_mem_cons.mpr ⟨end18_69_2x3,(by simp)⟩⟩⟩⟩
  private theorem end18_69_3x0 : Remainder graph18_69.1 u18_69_3x0 18 reps18_69 :=
    close reps18_69 [x4,x2,x3,x13,x14,x15,x27,x21,x22,x23,x24,x60,x34,x41,x47,x52,x35] [946151867466211566992829672849421, 946151867466211566992829672849420, 946151722395113213237054903943180, 946151722395113213237054903943181] sub18_69 (by decide +kernel)
  private theorem end18_69_3x1 : Remainder graph18_69.1 u18_69_3x1 18 reps18_69 :=
    close reps18_69 [x4,x1,x2,x11,x14,x15,x41,x22,x30,x38,x39,x60,x34,x47,x52,x27,x35,x48,x53] [946151871999683390547705184124956, 943158529038531556354083690528773, 943158383967433202598308921622533, 946151799464134213669697003716636] sub18_69 (by decide +kernel)
  private theorem end18_69_3x2 : Remainder graph18_69.1 u18_69_3x2 18 reps18_69 :=
    close reps18_69 [x1,x2,x3,x11,x13,x15,x47,x48,x23,x31,x38,x60,x34,x41,x52,x27,x35,x53,x21,x30,x32] [946151867466211566992829672849413, 946151867466211566992829672849412, 946151790397190566559704389255169, 946151790397190566559704389255168, 943158529038531556354083690528780, 943158529038531556354083690528772, 943158383967433202598308921622541, 946151867466211566992829672849440, 943157223398646372554285097566236, 946151790397190566559704389255197, 943159617071769209520582517997569, 943159689607318386398349106495488] sub18_69 (by decide +kernel)
  private theorem end18_69_3x3 : Remainder graph18_69.1 u18_69_3x3 18 reps18_69 :=
    close reps18_69 [x1,x2,x3,x11,x13,x14,x52,x53,x24,x32,x39,x60,x34,x41,x47,x27,x35,x48,x21,x30,x31] [946151722395113213237054903943173, 946151722395113213237054903943172, 946151717861641389681937800757249, 946151717861641389681937800757248, 943158383967433202598308921622540, 943158383967433202598308921622532, 943158529038531556354083690528781, 946151722395113213237054903943200, 943157295934195549432293277974556, 946151717861641389681937800757277, 943159689607318386398349106495489, 943159617071769209520582517997568] sub18_69 (by decide +kernel)
  theorem end18_69_3 : Remainder graph18_69.1 s18_69_3 18 reps18_69 := by
    apply split_at [x0]
    have h : ends graph18_69.1 s18_69_3 [x0] = [u18_69_3x0,u18_69_3x1,u18_69_3x2,u18_69_3x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_69_3x0,List.forall_mem_cons.mpr ⟨end18_69_3x1,List.forall_mem_cons.mpr ⟨end18_69_3x2,List.forall_mem_cons.mpr ⟨end18_69_3x3,(by simp)⟩⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_69_4x0 : Remainder graph18_69.1 u18_69_4x0 18 reps18_69 :=
    close reps18_69 [x0,x11,x14,x60,x34,x52,x3,x1,x2,x4,x22,x30,x38,x39,x27,x35,x48,x53,x21,x23,x24,x31,x45] [943157223398646372554285097566225, 943157223398646372554285097566224, 946151871999683390547705184124948, 946151717861641389681937800757270, 946151871999683390547705184124949, 946151867466211566992829672849433, 943158383967433202598308921622542, 943158383967433202598308921622543, 943158383967433202598308921622535, 943158383967433202598308921622531, 943157223398646372554285097566210, 946151867466211566992829672849417] sub18_69 (by decide +kernel)
  private theorem end18_69_4x1 : Remainder graph18_69.1 u18_69_4x1 18 reps18_69 :=
    close reps18_69 [x60,x0,x11,x13,x34,x41,x1,x2,x3,x4,x57,x25,x33,x40,x46,x27,x35,x48,x21,x22,x23,x30,x31,x38] [946151871999683390547705184124944, 946151871999683390547705184124945, 943158383967433202598308921622553, 943157223398646372554285097566229, 943157223398646372554285097566228, 943159689607318386398349106495510, 946151867466211566992829672849422, 946151867466211566992829672849423, 946151871999683390547705184124930, 943158383967433202598308921622537, 946151867466211566992829672849411, 946151867466211566992829672849415] sub18_69 (by decide +kernel)
  theorem end18_69_4 : Remainder graph18_69.1 s18_69_4 18 reps18_69 := by
    apply split_at [x17]
    have h : ends graph18_69.1 s18_69_4 [x17] = [u18_69_4x0,u18_69_4x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_69_4x0,List.forall_mem_cons.mpr ⟨end18_69_4x1,(by simp)⟩⟩
  private theorem end18_69_5x0 : Remainder graph18_69.1 u18_69_5x0 18 reps18_69 :=
    close reps18_69 [x3,x2,x4,x17,x13,x14,x27,x21,x22,x23,x24,x34,x41,x47,x52,x35,x42,x48,x53] [946151871999683390547705184124946, 946151871999683390547705184124947, 946151871999683390547705184124951, 946151871999683390547705184124952, 946151867466211566992829672849431, 946151867466211566992829672849432, 946151867466211566992829672849426, 946151867466211566992829672849427] sub18_69 (by decide +kernel)
  private theorem end18_69_5x1 : Remainder graph18_69.1 u18_69_5x1 18 reps18_69 :=
    close reps18_69 [x17,x1,x2,x4,x11,x41,x42,x22,x30,x39,x34,x47,x52,x27,x35,x48,x53,x21,x24,x31,x32,x45] [946151871999683390547705184124938, 946151871999683390547705184124939, 946151871999683390547705184124964, 946151871999683390547705184124961, 946151799464134213669697003716643, 946151799464134213669697003716642, 946151871999683390547705184124936, 946151871999683390547705184124934, 946151799464134213669697003716638, 946151799464134213669697003716639] sub18_69 (by decide +kernel)
  private theorem end18_69_5x2 : Remainder graph18_69.1 u18_69_5x2 18 reps18_69 :=
    close reps18_69 [x17,x1,x2,x3,x11,x47,x48,x23,x31,x45,x34,x41,x52,x27,x35,x42,x53,x21,x24,x30,x32,x39] [946151867466211566992829672849418, 946151867466211566992829672849419, 946151867466211566992829672849444, 946151867466211566992829672849441, 946151790397190566559704389255203, 946151790397190566559704389255202, 946151867466211566992829672849416, 946151867466211566992829672849414, 946151790397190566559704389255198, 946151790397190566559704389255199] sub18_69 (by decide +kernel)
  theorem end18_69_5 : Remainder graph18_69.1 s18_69_5 18 reps18_69 := by
    apply split_at [x0]
    have h : ends graph18_69.1 s18_69_5 [x0] = [u18_69_5x0,u18_69_5x1,u18_69_5x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_69_5x0,List.forall_mem_cons.mpr ⟨end18_69_5x1,List.forall_mem_cons.mpr ⟨end18_69_5x2,(by simp)⟩⟩⟩
  private theorem end18_69_6x0 : Remainder graph18_69.1 u18_69_6x0 18 reps18_69 :=
    close reps18_69 [x4,x2,x5,x11,x13,x17,x14,x15,x27,x21,x23,x24,x41,x42,x30,x38,x34,x47,x52,x35,x48,x53] [946151871999683390547705184124954, 946150711430896560499574297591835, 946151799464134213669697003716634, 946150566359798206739692466208795] sub18_69 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_69_6x1 : Remainder graph18_69.1 u18_69_6x1 18 reps18_69 :=
    close reps18_69 [x4,x1,x5,x13,x17,x11,x14,x15,x34,x35,x21,x31,x32,x41,x42,x22,x38,x27,x48,x53] [946150706897424736944698786316314, 946151867466211566992829672849435, 946150489290777206307050366435354, 946151722395113213237054903943195] sub18_69 (by decide +kernel)
  private theorem end18_69_6x2 : Remainder graph18_69.1 u18_69_6x2 18 reps18_69 :=
    close reps18_69 [x1,x2,x5,x13,x14,x17,x11,x15,x41,x42,x22,x30,x47,x48,x23,x31,x34,x52,x27,x35] [946149251652969375829659666874394, 946149247119497552270677093122075, 946148091084182545785635842818075, 946148086550710722226653269065754] sub18_69 (by decide +kernel)
  private theorem end18_69_6x3 : Remainder graph18_69.1 u18_69_6x3 18 reps18_69 :=
    close reps18_69 [x1,x2,x4,x13,x15,x17,x11,x14,x41,x42,x22,x30,x52,x53,x24,x32,x34,x47,x27,x35] [946149469259616906467308086755354, 946149392190595906026451862028315, 946148236155280899545517674201115, 946148159086259899104661449474074] sub18_69 (by decide +kernel)
  theorem end18_69_6 : Remainder graph18_69.1 s18_69_6 18 reps18_69 := by
    apply split_at [x3]
    have h : ends graph18_69.1 s18_69_6 [x3] = [u18_69_6x0,u18_69_6x1,u18_69_6x2,u18_69_6x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_69_6x0,List.forall_mem_cons.mpr ⟨end18_69_6x1,List.forall_mem_cons.mpr ⟨end18_69_6x2,List.forall_mem_cons.mpr ⟨end18_69_6x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_69_0 : Remainder graph18_69.1 s18_69_7 18 reps18_69 := by
    apply branch18_69_0
    unfold kids18_69_0
    exact List.forall_mem_cons.mpr ⟨end18_69_0,List.forall_mem_cons.mpr ⟨end18_69_1,List.forall_mem_cons.mpr ⟨end18_69_2,(by simp)⟩⟩⟩
  private theorem joined18_69_1 : Remainder graph18_69.1 s18_69_8 18 reps18_69 := by
    apply branch18_69_1
    unfold kids18_69_1
    exact List.forall_mem_cons.mpr ⟨end18_69_3,List.forall_mem_cons.mpr ⟨end18_69_4,List.forall_mem_cons.mpr ⟨end18_69_5,List.forall_mem_cons.mpr ⟨end18_69_6,(by simp)⟩⟩⟩⟩
  private theorem joined18_69_2 : Remainder graph18_69.1 s18_69_9 18 reps18_69 := by
    apply branch18_69_2
    unfold kids18_69_2
    exact List.forall_mem_cons.mpr ⟨joined18_69_0,List.forall_mem_cons.mpr ⟨joined18_69_1,(by simp)⟩⟩
end
theorem checked18_69 : Pack.Checked graph18_69.1 18 reps18_69 :=
  Orchard.Stage.finish joined18_69_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_69L : passes 18 (reps18_69.take 26) = true := by decide +kernel
  private theorem good18_69R : passes 18 (reps18_69.drop 26) = true := by decide +kernel
  private theorem good18_69 : passes 18 reps18_69 = true := divide 26 good18_69L good18_69R
end
theorem valid18_69 : ∀ k ∈ reps18_69, Packing (Keys.row 18 k) := sound good18_69
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_69 : List Nat := [0x59a57848a46937936828926724523b18b16a14713507a056034012]
def set18_69_0 : List Pair := (Classify.Pack.Term.reps18_69.drop 0).zip [.a 0xb1328a071892735836577163460524f51200142314230 0x60060000 14 [0x8302010142000345a,0x8201410280000369a],.s 0x500040100000c000d0004000000010201000102030000007100080009012a021f,.s 0x504080046024d055400050000020102080003020100000275064802490d2c0146,.s 0x9000800020000050006000000000500010001000100000271000000010100005a,.s 0x10044001400220004000000180000040100410c010001000000700908002000281000,.a 0xb1328a071892634836456057172435f51200142314230 0xa0020000 7 [0x120407c0000246a,0x182023040a80000359a,0x1e0806c10002789],.s 0x9030400080020004d0005220c000002000220003202300000080902080660040a005c,.s 0x504000002000800550204000000040001020200010000026500200200012e001e]
def set18_69_8 : List Pair := (Classify.Pack.Term.reps18_69.drop 8).zip [.a 0xb13289243681735302477a026f2510a16450145614560 0x80000148 7 [0x18200b080a8604810004468,0x60c05840101000389a],.s 0x600120046040000440004000000040071000001000000020006000010002c0005,.s 0x3000a00100008000002000000060400110001000800000a48040002010326005b,.a 0xb13289253481536302577a012f2460a16450145614560 0x60020000 14 [0x102030101c30003478,0x3410001679,0x3c0000189a],.s 0x1000043031300230110020200000724014a001e0c440322012c000009420132007e0006,.s 0x10002021100200300020000000052001401000410046601000000012a0038004e0102,.s 0x80001000000120000011100000204090000040606000401740000000801300002000e,.s 0x2000100030003000a0100000003060054000a00000100007a00000000037001000607]
def set18_69_16 : List Pair := (Classify.Pack.Term.reps18_69.drop 16).zip [.s 0x2000030013010100100051000006060142002a0a140614012000000b0a0012007a000b,.a 0xb1328a071692538817467243560523f51400123412340 0xa0000000 7 [0x182022040a80000349a,0x1e040680000258a,0x130407c00002679],.s 0x24000820080403000801600000040008400002200c0240000c00000100047803280006,.a 0xb13289253681435340727a015a1645f46200125612560 0x120020000 7 [0x930c0128202200404d800004678,0x494201230404a40000389a],.s 0x801030002022201000102000005060158000c000c0126095000000022013a00660a00,.s 0x20002020101010002000000060152000800000004010a0000000a0018017a000a,.s 0x10100100022010200100000060001020016050c0212002400000028010000320504,.s 0xa0009000100030002000000000400013e00040506040200000002050201680201]
def set18_69_24 : List Pair := (Classify.Pack.Term.reps18_69.drop 24).zip [.a 0xb13289243581537340624715aa0716f72500125612560 0x80020000 14 [0x38206800002468,0x8400e180b08030202800005679,0x1020240000289a],.s 0x20002020000080009000002040052000c0000030001020000000a0028015c030b,.s 0x100000000001000001000800000a00010900030203000004120900003c00070000,.s 0x10001500000504000200000101021109000028000000210c030030002d0000,.s 0xd0408000a001004410450000002022a09020002420000020502610400016c0053,.s 0x8000000180018002804000402000000020a0004000400000000000022006000281200,.s 0x801000108000c0004000100000a00030100030401000002540003007800450741,.s 0x9000a00000006040000000242000000080410000002040101000101400219]
def set18_69_32 : List Pair := (Classify.Pack.Term.reps18_69.drop 32).zip [.s 0xd001800280402000a0541000005020005060804210000030000010000026c1208,.s 0x9000a010200080002040000000002023504000008000003040002005101210053,.s 0xc00180110040a00080501000004020024040a000900000040040204700220004a,.s 0x8000a0008000200030400000000020230000204000000030100010100036d0257,.s 0x1000000000102000300010000004000000108000a000001090003005903400341,.s 0x10201010102000003004300120112000c0000000002220140007c02220170004c0506,.k,.s 0x30002000000020003000e000600060000000000000102011c00000102012c010e]
def set18_69_40 : List Pair := (Classify.Pack.Term.reps18_69.drop 40).zip [.s 0x30002000000020003000e000600060000000000000102012c00000102011c010e,.s 0x1000a00220012022106060402001a00000000030000020150000800120100040d,.s 0x1000a00120003010305060506000e000000000112000201740008011a01000e07,.s 0x1000a00220012022106000402002a00000000030000020160000800220100040d,.s 0x1000a00220003010305060506000e000000000122000201740008012a01000e07,.s 0x3000203030003000200060162004600000000010601660164010a014001520707,.s 0x201010111004103000002050a011600180000000000620146014604680100001a070a,.s 0x201010111004103000002050a012600180000000000620146014604680100002a070a]
def set18_69_48 : List Pair := (Classify.Pack.Term.reps18_69.drop 48).zip [.s 0x100090001000901000400000104000000000000120003002f0011020804240606,.s 0x100090001000901000400000104000000000000220003001f0021020804140606,.a 0xb1823927348253635071706a5f5140612a401a241a240 0x200057ab 1 [0x2080c10002478],.s 0x80004000800080004000600020a0000000000040001000201000104180064024e,.s 0x80004000800080004000600020a0000000000040001000201000104280054024e]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_69_0 : good 18 openCases18_69 set18_69_0 = true := by decide +kernel
  private theorem pass18_69_8 : good 18 openCases18_69 set18_69_8 = true := by decide +kernel
  private theorem pass18_69_16 : good 18 openCases18_69 set18_69_16 = true := by decide +kernel
  private theorem pass18_69_24 : good 18 openCases18_69 set18_69_24 = true := by decide +kernel
  private theorem pass18_69_32 : good 18 openCases18_69 set18_69_32 = true := by decide +kernel
  private theorem pass18_69_40 : good 18 openCases18_69 set18_69_40 = true := by decide +kernel
  private theorem pass18_69_48 : good 18 openCases18_69 set18_69_48 = true := by decide +kernel
end
def table18_69 := set18_69_0 ++ set18_69_8 ++ set18_69_16 ++ set18_69_24 ++ set18_69_32 ++ set18_69_40 ++ set18_69_48
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_69 : Eliminate 18 Classify.Pack.Term.reps18_69 openCases18_69 := by
  exact Audit.Short.finish table18_69 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_69_0 pass18_69_8) pass18_69_16) pass18_69_24) pass18_69_32) pass18_69_40) pass18_69_48) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_69 : List Nat := [0x59a57848a46937936828926724523b18b16a14713507a056034012]
theorem final18_69 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_69 retained18_69 :=
  finish18 _ _ _ screened18_69 (by decide +kernel) K
end Audit.Short
namespace Classify.Site
open Classify.Twelve Classify.Pack.Term
theorem index18_18 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xde20600c0400000036087803010000000dc00e80c0400000007c20b030100000003e006c0c040000000f0a30070100000001e40581c040000001722280c03000000000e038e01010200033083041040408000c520c024101020003118240904040800010651064101020000218c419040408000 0) : Pack.Match xs 18 reps18_18 :=
  by_index hp hu he Orchard.Stage.checked18_18 (by decide +kernel)
theorem index18_19 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xde20600c0400000036087803010000000dc00e80c0400000007c20b030100000003e006c0c040000000f0a30070100000001e40581c040000001722280c03000000000e038e01010200033083041040408000c520c024101020003118240904040800010651064101020000218c419040408000 1) : Pack.Match xs 18 reps18_19 :=
  by_index hp hu he Orchard.Stage.checked18_19 (by decide +kernel)
theorem index18_20 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xde20600c0400000036087803010000000dc00e80c0400000007c20b030100000003e006c0c040000000f0a30070100000001e40581c040000001722280c03000000000e038e01010200033083041040408000c520c024101020003118240904040800010651064101020000218c419040408000 2) : Pack.Match xs 18 reps18_20 :=
  by_index hp hu he Orchard.Stage.checked18_20 (by decide +kernel)
theorem index18_21 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xde20600c0400000036087803010000000dc00e80c0400000007c20b030100000003e006c0c040000000f0a30070100000001e40581c040000001722280c03000000000e038e01010200033083041040408000c520c024101020003118240904040800010651064101020000218c419040408000 3) : Pack.Match xs 18 reps18_21 :=
  by_index hp hu he Orchard.Stage.checked18_21 (by decide +kernel)
theorem index18_22 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xde20600c0400000036087803010000000dc00e80c0400000007c20b030100000003e006c0c040000000f0a30070100000001e40581c040000001722280c03000000000e038e01010200033083041040408000c520c024101020003118240904040800010651064101020000218c419040408000 4) : Pack.Match xs 18 reps18_22 :=
  by_index hp hu he Orchard.Stage.checked18_22 (by decide +kernel)
theorem index18_23 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xde20600c0400000036087803010000000dc00e80c0400000007c20b030100000003e006c0c040000000f0a30070100000001e40581c040000001722280c03000000000e038e01010200033083041040408000c520c024101020003118240904040800010651064101020000218c419040408000 5) : Pack.Match xs 18 reps18_23 :=
  by_index hp hu he Orchard.Stage.checked18_23 (by decide +kernel)
theorem index18_62 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xde20600c0400000036087803010000000dc00e80c0400000007c20b030100000003e006c0c040000000f0a30070100000001e40581c040000001722280c03000000000e038e01010200033083041040408000c520c024101020003118240904040800010651064101020000218c419040408000 6) : Pack.Match xs 18 reps18_62 :=
  by_index hp hu he Orchard.Stage.checked18_62 (by decide +kernel)
theorem index18_63 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xde20600c0400000036087803010000000dc00e80c0400000007c20b030100000003e006c0c040000000f0a30070100000001e40581c040000001722280c03000000000e038e01010200033083041040408000c520c024101020003118240904040800010651064101020000218c419040408000 7) : Pack.Match xs 18 reps18_63 :=
  by_index hp hu he Orchard.Stage.checked18_63 (by decide +kernel)
theorem index18_64 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xde20600c0400000036087803010000000dc00e80c0400000007c20b030100000003e006c0c040000000f0a30070100000001e40581c040000001722280c03000000000e038e01010200033083041040408000c520c024101020003118240904040800010651064101020000218c419040408000 8) : Pack.Match xs 18 reps18_64 :=
  by_index hp hu he Orchard.Stage.checked18_64 (by decide +kernel)
theorem index18_65 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xde20600c0400000036087803010000000dc00e80c0400000007c20b030100000003e006c0c040000000f0a30070100000001e40581c040000001722280c03000000000e038e01010200033083041040408000c520c024101020003118240904040800010651064101020000218c419040408000 9) : Pack.Match xs 18 reps18_65 :=
  by_index hp hu he Orchard.Stage.checked18_65 (by decide +kernel)
theorem index18_66 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xde20600c0400000036087803010000000dc00e80c0400000007c20b030100000003e006c0c040000000f0a30070100000001e40581c040000001722280c03000000000e038e01010200033083041040408000c520c024101020003118240904040800010651064101020000218c419040408000 10) : Pack.Match xs 18 reps18_66 :=
  by_index hp hu he Orchard.Stage.checked18_66 (by decide +kernel)
theorem index18_67 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xde20600c0400000036087803010000000dc00e80c0400000007c20b030100000003e006c0c040000000f0a30070100000001e40581c040000001722280c03000000000e038e01010200033083041040408000c520c024101020003118240904040800010651064101020000218c419040408000 11) : Pack.Match xs 18 reps18_67 :=
  by_index hp hu he Orchard.Stage.checked18_67 (by decide +kernel)
theorem index18_68 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xde20600c0400000036087803010000000dc00e80c0400000007c20b030100000003e006c0c040000000f0a30070100000001e40581c040000001722280c03000000000e038e01010200033083041040408000c520c024101020003118240904040800010651064101020000218c419040408000 12) : Pack.Match xs 18 reps18_68 :=
  by_index hp hu he Orchard.Stage.checked18_68 (by decide +kernel)
theorem index18_69 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xde20600c0400000036087803010000000dc00e80c0400000007c20b030100000003e006c0c040000000f0a30070100000001e40581c040000001722280c03000000000e038e01010200033083041040408000c520c024101020003118240904040800010651064101020000218c419040408000 13) : Pack.Match xs 18 reps18_69 :=
  by_index hp hu he Orchard.Stage.checked18_69 (by decide +kernel)
end Classify.Site
namespace Classify.Site
open Lean.Grind Classify.Twelve Classify.Pack.Term
set_option maxHeartbeats 5000000 in
theorem group18_C3 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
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
    (∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 14 ∧
      ∀ i j : V, i < j → ((0xde20600c0400000036087803010000000dc00e80c0400000007c20b030100000003e006c0c040000000f0a30070100000001e40581c040000001722280c03000000000e038e01010200033083041040408000c520c024101020003118240904040800010651064101020000218c419040408000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
        (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) →
    ∃ r ∈ ([0x59a57848a46937936828926724523b18b16a14713507a056034012] : List Nat), ∃ f : V → V, Function.Injective f ∧
    ∀ a : Nat, a < 18 →
      let d := fun b : Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
      E (d 8) (d 4) (d 0) := by
  intro V₀ p np D E T size shape U disj code
  have hp := to_packing p shape disj
  obtain ⟨u,hu,b,hb,he⟩ := code
  have h : Survives p 18 [0x59a57848a46937936828926724523b18b16a14713507a056034012] := by
    have range : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 := by omega
    rcases range with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact result np shape size (index18_18 hp hu he) valid18_18 (Audit.Short.final18_18 K) (by decide +kernel)
    · exact result np shape size (index18_19 hp hu he) valid18_19 (Audit.Short.final18_19 K) (by decide +kernel)
    · exact result np shape size (index18_20 hp hu he) valid18_20 (Audit.Short.final18_20 K) (by decide +kernel)
    · exact result np shape size (index18_21 hp hu he) valid18_21 (Audit.Short.final18_21 K) (by decide +kernel)
    · exact result np shape size (index18_22 hp hu he) valid18_22 (Audit.Short.final18_22 K) (by decide +kernel)
    · exact result np shape size (index18_23 hp hu he) valid18_23 (Audit.Short.final18_23 K) (by decide +kernel)
    · exact result np shape size (index18_62 hp hu he) valid18_62 (Audit.Short.final18_62 K) (by decide +kernel)
    · exact result np shape size (index18_63 hp hu he) valid18_63 (Audit.Short.final18_63 K) (by decide +kernel)
    · exact result np shape size (index18_64 hp hu he) valid18_64 (Audit.Short.final18_64 K) (by decide +kernel)
    · exact result np shape size (index18_65 hp hu he) valid18_65 (Audit.Short.final18_65 K) (by decide +kernel)
    · exact result np shape size (index18_66 hp hu he) valid18_66 (Audit.Short.final18_66 K) (by decide +kernel)
    · exact result np shape size (index18_67 hp hu he) valid18_67 (Audit.Short.final18_67 K) (by decide +kernel)
    · exact result np shape size (index18_68 hp hu he) valid18_68 (Audit.Short.final18_68 K) (by decide +kernel)
    · exact result np shape size (index18_69 hp hu he) valid18_69 (Audit.Short.final18_69 K) (by decide +kernel)
  exact h
end Classify.Site

theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H3_R1.H3 :=
  Classify.Site.group18_C3 ℝ
