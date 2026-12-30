import OMAReductions.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H4_R1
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
def graph19_0 : Certificate := ([(0,6),(0,10),(0,11),(1,7),(2,8),(3,9),(4,10),(5,11),(10,11)],[0,6,4,5,10,11,1,7,2,8,3,9],675684,288)
end Orchard.Orbit
namespace Orchard.Stage
def s19_0_0 : List Triple := Classify.Keys.row 9 0x1902703804516b26a367469568
def s19_0_1 : List Triple := Classify.Keys.row 9 0x1902703804516b26a367468569
def s19_0_2 : List Triple := Classify.Keys.row 9 0x1902703804516b26a356469678
def s19_0_3 : List Triple := Classify.Keys.row 9 0x1902703804516b26a356468679
def s19_0_4 : List Triple := Classify.Keys.row 9 0x1902703804516b26a356467689
def s19_0_5 : List Triple := Classify.Keys.row 9 0x1902703804516b26a346569678
def s19_0_6 : List Triple := Classify.Keys.row 9 0x1902703804516b26a346568679
def s19_0_7 : List Triple := Classify.Keys.row 9 0x1902703804516b26a346567689
def s19_0_8 : List Triple := Classify.Keys.row 9 0x1902703804516b26936746856a
def s19_0_9 : List Triple := Classify.Keys.row 12 0x1902703804516b26935646867a12a134158
def s19_0_10 : List Triple := Classify.Keys.row 12 0x1902703804516b26935646867a12513418a
def s19_0_11 : List Triple := Classify.Keys.row 12 0x1902703804516b26935646867a12413a158
def s19_0_12 : List Triple := Classify.Keys.row 9 0x1902703804516b26935646768a
def s19_0_13 : List Triple := Classify.Keys.row 9 0x1902703804516b26934656a678
def s19_0_14 : List Triple := Classify.Keys.row 12 0x1902703804516b26934656867a12a135148
def s19_0_15 : List Triple := Classify.Keys.row 12 0x1902703804516b26934656867a12513a148
def s19_0_16 : List Triple := Classify.Keys.row 12 0x1902703804516b26934656867a12413518a
def s19_0_17 : List Triple := Classify.Keys.row 12 0x1902703804516b26934656867a12314815a
def s19_0_18 : List Triple := Classify.Keys.row 9 0x1902703804516b26934656768a
def s19_0_19 : List Triple := Classify.Keys.row 12 0x1902703804516b25636746869a12a134158
def s19_0_20 : List Triple := Classify.Keys.row 12 0x1902703804516b25636746869a12413a158
def s19_0_21 : List Triple := Classify.Keys.row 12 0x1902703804516b25636746869a12413518a
def s19_0_22 : List Triple := Classify.Keys.row 9 0x1902703804516b25634667a689
def s19_0_23 : List Triple := Classify.Keys.row 9 0x1902703804516b25634667968a
def s19_0_24 : List Triple := Classify.Keys.row 9 0x1902703804516b25634667869a
def s19_0_25 : List Triple := Classify.Keys.row 9 0x1902703804516b24636756a689
def s19_0_26 : List Triple := Classify.Keys.row 12 0x1902703804516b24636756869a12a135148
def s19_0_27 : List Triple := Classify.Keys.row 12 0x1902703804516b24636756869a12513a148
def s19_0_28 : List Triple := Classify.Keys.row 12 0x1902703804516b24636756869a12513418a
def s19_0_29 : List Triple := Classify.Keys.row 12 0x1902703804516b24636756869a12314815a
def s19_0_30 : List Triple := Classify.Keys.row 9 0x1902703804516b24635667a689
def s19_0_31 : List Triple := Classify.Keys.row 9 0x1902703804516b24635667968a
def s19_0_32 : List Triple := Classify.Keys.row 9 0x1902703804516b24635667869a
def s19_0_33 : List Triple := Classify.Keys.row 9 0x1902703804516b23646956a678
def s19_0_34 : List Triple := Classify.Keys.row 9 0x1902703804516b23646856a679
def s19_0_35 : List Triple := Classify.Keys.row 9 0x1902703804516b23646756a689
def s19_0_36 : List Triple := Classify.Keys.row 9 0x1902703504816b26a368469567
def s19_0_37 : List Triple := Classify.Keys.row 9 0x1902703504816b26a368467569
def s19_0_38 : List Triple := Classify.Keys.row 9 0x1902703504816b26a368456679
def s19_0_39 : List Triple := Classify.Keys.row 9 0x1902703504816b26a367469568
def s19_0_40 : List Triple := Classify.Keys.row 9 0x1902703504816b26a367456689
def s19_0_41 : List Triple := Classify.Keys.row 9 0x1902703504816b26a346569678
def s19_0_42 : List Triple := Classify.Keys.row 9 0x1902703504816b26a346568679
def s19_0_43 : List Triple := Classify.Keys.row 9 0x1902703504816b26a346567689
def s19_0_44 : List Triple := Classify.Keys.row 9 0x1902703504816b26936a467568
def s19_0_45 : List Triple := Classify.Keys.row 9 0x1902703504816b26936a456678
def s19_0_46 : List Triple := Classify.Keys.row 9 0x1902703504816b26936846756a
def s19_0_47 : List Triple := Classify.Keys.row 12 0x1902703504816b26936845667a12a134158
def s19_0_48 : List Triple := Classify.Keys.row 12 0x1902703504816b26936845667a12513418a
def s19_0_49 : List Triple := Classify.Keys.row 12 0x1902703504816b26936845667a12413a158
def s19_0_50 : List Triple := Classify.Keys.row 9 0x1902703504816b26936745668a
def s19_0_51 : List Triple := Classify.Keys.row 9 0x1902703504816b26934656a678
def s19_0_52 : List Triple := Classify.Keys.row 12 0x1902703504816b26934656867a12a138145
def s19_0_53 : List Triple := Classify.Keys.row 12 0x1902703504816b26934656867a12413815a
def s19_0_54 : List Triple := Classify.Keys.row 12 0x1902703504816b26934656867a12314518a
def s19_0_55 : List Triple := Classify.Keys.row 9 0x1902703504816b26934656768a
def s19_0_56 : List Triple := Classify.Keys.row 9 0x1902703504816b25636a469678
def s19_0_57 : List Triple := Classify.Keys.row 9 0x1902703504816b25636a467689
def s19_0_58 : List Triple := Classify.Keys.row 12 0x1902703504816b25636846967a12a134158
def s19_0_59 : List Triple := Classify.Keys.row 12 0x1902703504816b25636846967a12413a158
def s19_0_60 : List Triple := Classify.Keys.row 12 0x1902703504816b25636846967a12314518a
def s19_0_61 : List Triple := Classify.Keys.row 9 0x1902703504816b25636846769a
def s19_0_62 : List Triple := Classify.Keys.row 9 0x1902703504816b25636746968a
def s19_0_63 : List Triple := Classify.Keys.row 9 0x1902703504816b25634667a689
def s19_0_64 : List Triple := Classify.Keys.row 9 0x1902703504816b25634667968a
def s19_0_65 : List Triple := Classify.Keys.row 9 0x1902703504816b25634667869a
def s19_0_66 : List Triple := Classify.Keys.row 9 0x1902703504816b24636a569678
def s19_0_67 : List Triple := Classify.Keys.row 9 0x1902703504816b24636a568679
def s19_0_68 : List Triple := Classify.Keys.row 9 0x1902703504816b24636a567689
def s19_0_69 : List Triple := Classify.Keys.row 9 0x1902703504816b24636856a679
def s19_0_70 : List Triple := Classify.Keys.row 12 0x1902703504816b24636856967a12a134158
def s19_0_71 : List Triple := Classify.Keys.row 12 0x1902703504816b24636856967a12513418a
def s19_0_72 : List Triple := Classify.Keys.row 12 0x1902703504816b24636856967a12314518a
def s19_0_73 : List Triple := Classify.Keys.row 9 0x1902703504816b24636856769a
def s19_0_74 : List Triple := Classify.Keys.row 9 0x1902703504816b24636756a689
def s19_0_75 : List Triple := Classify.Keys.row 9 0x1902703504816b24636756968a
def s19_0_76 : List Triple := Classify.Keys.row 9 0x1902703504816b24636756869a
def s19_0_77 : List Triple := Classify.Keys.row 9 0x1902703504816b23646956a678
def s19_0_78 : List Triple := Classify.Keys.row 9 0x1902703504816b23646956768a
def s19_0_79 : List Triple := Classify.Keys.row 9 0x1902703504816b23646756a689
def s19_0_80 : List Triple := Classify.Keys.row 9 0x1902703504816b23646756968a
def s19_0_81 : List Triple := Classify.Keys.row 9 0x1902703504816b23646756869a
def s19_0_82 : List Triple := Classify.Keys.row 12 0x1902703504816b23645667a68912a134158
def s19_0_83 : List Triple := Classify.Keys.row 12 0x1902703504816b23645667a68912513418a
def s19_0_84 : List Triple := Classify.Keys.row 12 0x1902703504816b23645667a68912413a158
def s19_0_85 : List Triple := Classify.Keys.row 12 0x1902703504816b23645667a68912413815a
def s19_0_86 : List Triple := Classify.Keys.row 9 0x1902703504816b23645667968a
def s19_0_87 : List Triple := Classify.Keys.row 9 0x1902703504816b23645667869a
def s19_0_88 : List Triple := Classify.Keys.row 9 0x1902703504816a26b368469567
def s19_0_89 : List Triple := Classify.Keys.row 9 0x1902703504816a26b368467569
def s19_0_90 : List Triple := Classify.Keys.row 9 0x1902703504816a26b368456679
def s19_0_91 : List Triple := Classify.Keys.row 9 0x1902703504816a26b367469568
def s19_0_92 : List Triple := Classify.Keys.row 9 0x1902703504816a26b367456689
def s19_0_93 : List Triple := Classify.Keys.row 9 0x1902703504816a26b346569678
def s19_0_94 : List Triple := Classify.Keys.row 9 0x1902703504816a26b346568679
def s19_0_95 : List Triple := Classify.Keys.row 9 0x1902703504816a26b346567689
def s19_0_96 : List Triple := Classify.Keys.row 9 0x1902703504816a26936b467568
def s19_0_97 : List Triple := Classify.Keys.row 9 0x1902703504816a26936b456678
def s19_0_98 : List Triple := Classify.Keys.row 9 0x1902703504816a26936846b567
def s19_0_99 : List Triple := Classify.Keys.row 12 0x1902703504816a26936845667b12b134158
def s19_0_100 : List Triple := Classify.Keys.row 12 0x1902703504816a26936845667b12513418b
def s19_0_101 : List Triple := Classify.Keys.row 12 0x1902703504816a26936845667b12413b158
def s19_0_102 : List Triple := Classify.Keys.row 12 0x1902703504816a26936845667b12314b158
def s19_0_103 : List Triple := Classify.Keys.row 9 0x1902703504816a26936746b568
def s19_0_104 : List Triple := Classify.Keys.row 9 0x1902703504816a26936745668b
def s19_0_105 : List Triple := Classify.Keys.row 12 0x1902703504816a26934656867b12b138145
def s19_0_106 : List Triple := Classify.Keys.row 12 0x1902703504816a26934656867b12513814b
def s19_0_107 : List Triple := Classify.Keys.row 12 0x1902703504816a26934656867b12314518b
def s19_0_108 : List Triple := Classify.Keys.row 9 0x1902703504816a26934656768b
def s19_0_109 : List Triple := Classify.Keys.row 9 0x1902703504816a25636b469678
def s19_0_110 : List Triple := Classify.Keys.row 9 0x1902703504816a25636b467689
def s19_0_111 : List Triple := Classify.Keys.row 9 0x1902703504816a25636846b679
def s19_0_112 : List Triple := Classify.Keys.row 12 0x1902703504816a25636846967b12b134158
def s19_0_113 : List Triple := Classify.Keys.row 12 0x1902703504816a25636846967b12413b158
def s19_0_114 : List Triple := Classify.Keys.row 12 0x1902703504816a25636846967b12314b158
def s19_0_115 : List Triple := Classify.Keys.row 12 0x1902703504816a25636846967b12314518b
def s19_0_116 : List Triple := Classify.Keys.row 9 0x1902703504816a25636846769b
def s19_0_117 : List Triple := Classify.Keys.row 9 0x1902703504816a25636746b689
def s19_0_118 : List Triple := Classify.Keys.row 9 0x1902703504816a25636746968b
def s19_0_119 : List Triple := Classify.Keys.row 9 0x1902703504816a25634667b689
def s19_0_120 : List Triple := Classify.Keys.row 9 0x1902703504816a25634667968b
def s19_0_121 : List Triple := Classify.Keys.row 9 0x1902703504816a25634667869b
def s19_0_122 : List Triple := Classify.Keys.row 9 0x1902703504816a24636b569678
def s19_0_123 : List Triple := Classify.Keys.row 9 0x1902703504816a24636b568679
def s19_0_124 : List Triple := Classify.Keys.row 9 0x1902703504816a24636b567689
def s19_0_125 : List Triple := Classify.Keys.row 12 0x1902703504816a24636856967b12b134158
def s19_0_126 : List Triple := Classify.Keys.row 12 0x1902703504816a24636856967b12513418b
def s19_0_127 : List Triple := Classify.Keys.row 12 0x1902703504816a24636856967b12314b158
def s19_0_128 : List Triple := Classify.Keys.row 12 0x1902703504816a24636856967b12314518b
def s19_0_129 : List Triple := Classify.Keys.row 9 0x1902703504816a24636856769b
def s19_0_130 : List Triple := Classify.Keys.row 9 0x1902703504816a24636756968b
def s19_0_131 : List Triple := Classify.Keys.row 9 0x1902703504816a24636756869b
def s19_0_132 : List Triple := Classify.Keys.row 9 0x1902703504816a23646b569678
def s19_0_133 : List Triple := Classify.Keys.row 9 0x1902703504816a23646b568679
def s19_0_134 : List Triple := Classify.Keys.row 9 0x1902703504816a23646b567689
def s19_0_135 : List Triple := Classify.Keys.row 9 0x1902703504816a23646956768b
def s19_0_136 : List Triple := Classify.Keys.row 9 0x1902703504816a23646756968b
def s19_0_137 : List Triple := Classify.Keys.row 9 0x1902703504816a23646756869b
def s19_0_138 : List Triple := Classify.Keys.row 12 0x1902703504816a23645667b68912b134158
def s19_0_139 : List Triple := Classify.Keys.row 12 0x1902703504816a23645667b68912513814b
def s19_0_140 : List Triple := Classify.Keys.row 12 0x1902703504816a23645667b68912513418b
def s19_0_141 : List Triple := Classify.Keys.row 12 0x1902703504816a23645667b68912413b158
def s19_0_142 : List Triple := Classify.Keys.row 9 0x1902703504816a23645667968b
def s19_0_143 : List Triple := Classify.Keys.row 9 0x1902703504816a23645667869b
def s19_0_144 : List Triple := Classify.Keys.row 9 0x1902703504816826b36a469567
def s19_0_145 : List Triple := Classify.Keys.row 9 0x1902703504816826b36a467569
def s19_0_146 : List Triple := Classify.Keys.row 9 0x1902703504816826b36a456679
def s19_0_147 : List Triple := Classify.Keys.row 9 0x1902703504816826b36746956a
def s19_0_148 : List Triple := Classify.Keys.row 12 0x1902703504816826b36745669a12513a14b
def s19_0_149 : List Triple := Classify.Keys.row 12 0x1902703504816826b36745669a12413b15a
def s19_0_150 : List Triple := Classify.Keys.row 12 0x1902703504816826b36745669a12314b15a
def s19_0_151 : List Triple := Classify.Keys.row 9 0x1902703504816826b34656a679
def s19_0_152 : List Triple := Classify.Keys.row 9 0x1902703504816826b34656769a
def s19_0_153 : List Triple := Classify.Keys.row 9 0x1902703504816826a36b469567
def s19_0_154 : List Triple := Classify.Keys.row 9 0x1902703504816826a36b467569
def s19_0_155 : List Triple := Classify.Keys.row 9 0x1902703504816826a36b456679
def s19_0_156 : List Triple := Classify.Keys.row 9 0x1902703504816826a36746b569
def s19_0_157 : List Triple := Classify.Keys.row 12 0x1902703504816826a36745669b12b13415a
def s19_0_158 : List Triple := Classify.Keys.row 12 0x1902703504816826a36745669b12513a14b
def s19_0_159 : List Triple := Classify.Keys.row 12 0x1902703504816826a36745669b12413b15a
def s19_0_160 : List Triple := Classify.Keys.row 12 0x1902703504816826a36745669b12314b15a
def s19_0_161 : List Triple := Classify.Keys.row 9 0x1902703504816826a34656769b
def s19_0_162 : List Triple := Classify.Keys.row 9 0x1902703504816826936b46756a
def s19_0_163 : List Triple := Classify.Keys.row 9 0x1902703504816826936a46b567
def s19_0_164 : List Triple := Classify.Keys.row 12 0x1902703504816826936746b56a12b13a145
def s19_0_165 : List Triple := Classify.Keys.row 12 0x1902703504816826936746b56a12a13b145
def s19_0_166 : List Triple := Classify.Keys.row 9 0x1902703504816825636b46769a
def s19_0_167 : List Triple := Classify.Keys.row 9 0x1902703504816825636a46b679
def s19_0_168 : List Triple := Classify.Keys.row 9 0x1902703504816825636a46769b
def s19_0_169 : List Triple := Classify.Keys.row 9 0x1902703504816824636b56a679
def s19_0_170 : List Triple := Classify.Keys.row 9 0x1902703504816824636b56769a
def s19_0_171 : List Triple := Classify.Keys.row 9 0x1902703504816824636a56769b
def s19_0_172 : List Triple := Classify.Keys.row 9 0x1902703504816823646b56a679
def s19_0_173 : List Triple := Classify.Keys.row 9 0x1902703504816823646b56769a
def s19_0_174 : List Triple := Classify.Keys.row 9 0x1902703504816823646756a69b
def s19_0_175 : List Triple := Classify.Keys.row 9 0x1902703504815626b36a469678
def s19_0_176 : List Triple := Classify.Keys.row 9 0x1902703504815626b36a467689
def s19_0_177 : List Triple := Classify.Keys.row 12 0x1902703504815626b36846769a12a13418b
def s19_0_178 : List Triple := Classify.Keys.row 12 0x1902703504815626b36846769a12413b18a
def s19_0_179 : List Triple := Classify.Keys.row 12 0x1902703504815626b36846769a12413a18b
def s19_0_180 : List Triple := Classify.Keys.row 12 0x1902703504815626b36846769a12314b18a
def s19_0_181 : List Triple := Classify.Keys.row 9 0x1902703504815626b34667968a
def s19_0_182 : List Triple := Classify.Keys.row 9 0x1902703504815626b34667869a
def s19_0_183 : List Triple := Classify.Keys.row 9 0x1902703504815626a36b469678
def s19_0_184 : List Triple := Classify.Keys.row 9 0x1902703504815626a36b467689
def s19_0_185 : List Triple := Classify.Keys.row 9 0x1902703504815626a36846b679
def s19_0_186 : List Triple := Classify.Keys.row 12 0x1902703504815626a36846769b12b13418a
def s19_0_187 : List Triple := Classify.Keys.row 12 0x1902703504815626a36846769b12413b18a
def s19_0_188 : List Triple := Classify.Keys.row 12 0x1902703504815626a36846769b12413a18b
def s19_0_189 : List Triple := Classify.Keys.row 12 0x1902703504815626a36846769b12314b18a
def s19_0_190 : List Triple := Classify.Keys.row 9 0x1902703504815626a34667968b
def s19_0_191 : List Triple := Classify.Keys.row 9 0x1902703504815626a34667869b
def s19_0_192 : List Triple := Classify.Keys.row 12 0x1902703504815626936b46768a12a13814b
def s19_0_193 : List Triple := Classify.Keys.row 12 0x1902703504815626936b46768a12a13418b
def s19_0_194 : List Triple := Classify.Keys.row 12 0x1902703504815626936b46768a12413a18b
def s19_0_195 : List Triple := Classify.Keys.row 9 0x1902703504815626936a46b678
def s19_0_196 : List Triple := Classify.Keys.row 12 0x1902703504815626936a46768b12b13418a
def s19_0_197 : List Triple := Classify.Keys.row 12 0x1902703504815626936a46768b12a13814b
def s19_0_198 : List Triple := Classify.Keys.row 12 0x1902703504815626936a46768b12413b18a
def s19_0_199 : List Triple := Classify.Keys.row 12 0x1902703504815626936a46768b12314b18a
def s19_0_200 : List Triple := Classify.Keys.row 9 0x1902703504815624636b67968a
def s19_0_201 : List Triple := Classify.Keys.row 9 0x1902703504815624636b67869a
def s19_0_202 : List Triple := Classify.Keys.row 9 0x1902703504815624636a67968b
def s19_0_203 : List Triple := Classify.Keys.row 9 0x1902703504815624636a67869b
def s19_0_204 : List Triple := Classify.Keys.row 9 0x1902703504815623646b67968a
def s19_0_205 : List Triple := Classify.Keys.row 9 0x1902703504815623646b67869a
def s19_0_206 : List Triple := Classify.Keys.row 9 0x1902703504814626b36a569678
def s19_0_207 : List Triple := Classify.Keys.row 9 0x1902703504814626b36a568679
def s19_0_208 : List Triple := Classify.Keys.row 9 0x1902703504814626b36a567689
def s19_0_209 : List Triple := Classify.Keys.row 9 0x1902703504814626b36856a679
def s19_0_210 : List Triple := Classify.Keys.row 12 0x1902703504814626b36856769a12a13b158
def s19_0_211 : List Triple := Classify.Keys.row 12 0x1902703504814626b36856769a12513b18a
def s19_0_212 : List Triple := Classify.Keys.row 12 0x1902703504814626b36856769a12513a18b
def s19_0_213 : List Triple := Classify.Keys.row 12 0x1902703504814626b36856769a12315a18b
def s19_0_214 : List Triple := Classify.Keys.row 9 0x1902703504814626a36b569678
def s19_0_215 : List Triple := Classify.Keys.row 9 0x1902703504814626a36b568679
def s19_0_216 : List Triple := Classify.Keys.row 9 0x1902703504814626a36b567689
def s19_0_217 : List Triple := Classify.Keys.row 12 0x1902703504814626a36856769b12b13a158
def s19_0_218 : List Triple := Classify.Keys.row 12 0x1902703504814626a36856769b12513b18a
def s19_0_219 : List Triple := Classify.Keys.row 12 0x1902703504814626a36856769b12513a18b
def s19_0_220 : List Triple := Classify.Keys.row 12 0x1902703504814626a36856769b12315a18b
def s19_0_221 : List Triple := Classify.Keys.row 9 0x1902703504814626936b56a678
def s19_0_222 : List Triple := Classify.Keys.row 12 0x1902703504814626936b56768a12b13a158
def s19_0_223 : List Triple := Classify.Keys.row 12 0x1902703504814626936b56768a12b13815a
def s19_0_224 : List Triple := Classify.Keys.row 12 0x1902703504814626936b56768a12513a18b
def s19_0_225 : List Triple := Classify.Keys.row 12 0x1902703504814626936b56768a12315a18b
def s19_0_226 : List Triple := Classify.Keys.row 12 0x1902703504814626936a56768b12b13815a
def s19_0_227 : List Triple := Classify.Keys.row 12 0x1902703504814626936a56768b12a13b158
def s19_0_228 : List Triple := Classify.Keys.row 12 0x1902703504814626936a56768b12513b18a
def s19_0_229 : List Triple := Classify.Keys.row 9 0x1902703504814625636b67968a
def s19_0_230 : List Triple := Classify.Keys.row 9 0x1902703504814625636b67869a
def s19_0_231 : List Triple := Classify.Keys.row 9 0x1902703504814625636a67968b
def s19_0_232 : List Triple := Classify.Keys.row 9 0x1902703504814625636a67869b
def s19_0_233 : List Triple := Classify.Keys.row 9 0x1902703504814623656a67968b
def s19_0_234 : List Triple := Classify.Keys.row 9 0x1902703504814623656a67869b
def s19_0_235 : List Triple := Classify.Keys.row 9 0x1902703504813626b46956a678
def s19_0_236 : List Triple := Classify.Keys.row 9 0x1902703504813626b45667968a
def s19_0_237 : List Triple := Classify.Keys.row 12 0x1902703504813626b45667869a12a14b158
def s19_0_238 : List Triple := Classify.Keys.row 12 0x1902703504813626b45667869a12514b18a
def s19_0_239 : List Triple := Classify.Keys.row 12 0x1902703504813626b45667869a12415a18b
def s19_0_240 : List Triple := Classify.Keys.row 9 0x1902703504813626a46b569678
def s19_0_241 : List Triple := Classify.Keys.row 9 0x1902703504813626a46b568679
def s19_0_242 : List Triple := Classify.Keys.row 9 0x1902703504813626a45667968b
def s19_0_243 : List Triple := Classify.Keys.row 12 0x1902703504813626a45667869b12514b18a
def s19_0_244 : List Triple := Classify.Keys.row 12 0x1902703504813626a45667869b12415a18b
def s19_0_245 : List Triple := Classify.Keys.row 12 0x1902703504813626946b56a67812b14518a
def s19_0_246 : List Triple := Classify.Keys.row 12 0x1902703504813626946b56a67812a14518b
def s19_0_247 : List Triple := Classify.Keys.row 9 0x1902703504813625646b67968a
def s19_0_248 : List Triple := Classify.Keys.row 9 0x1902703504813624656a67968b
def s19_0_249 : List Triple := Classify.Keys.row 12 0x1902703504812636b45667968a13a14b158
def s19_0_250 : List Triple := Classify.Keys.row 12 0x1902703504812636b45667968a13814b15a
def s19_0_251 : List Triple := Classify.Keys.row 12 0x1902703504812636b45667968a13415a18b
def s19_0_252 : List Triple := Classify.Keys.row 9 0x1902703504812636a46b568679
def s19_0_253 : List Triple := Classify.Keys.row 12 0x1902703504812636a45667968b13814b15a
def s19_0_254 : List Triple := Classify.Keys.row 12 0x1902703504812636846b56a67913b14518a
def s19_0_255 : List Triple := Classify.Keys.row 12 0x1902703504812636846b56a67913a14518b
def s19_0_256 : List Triple := Classify.Keys.row 9 0x1902503704816b26a368469567
def s19_0_257 : List Triple := Classify.Keys.row 9 0x1902503704816b26a368467569
def s19_0_258 : List Triple := Classify.Keys.row 9 0x1902503704816b26a368456679
def s19_0_259 : List Triple := Classify.Keys.row 9 0x1902503704816b26a356469678
def s19_0_260 : List Triple := Classify.Keys.row 9 0x1902503704816b26a356467689
def s19_0_261 : List Triple := Classify.Keys.row 9 0x1902503704816b26a346569678
def s19_0_262 : List Triple := Classify.Keys.row 9 0x1902503704816b26a346568679
def s19_0_263 : List Triple := Classify.Keys.row 9 0x1902503704816b26a346567689
def s19_0_264 : List Triple := Classify.Keys.row 9 0x1902503704816b26936a467568
def s19_0_265 : List Triple := Classify.Keys.row 12 0x1902503704816b26936a45667812a134158
def s19_0_266 : List Triple := Classify.Keys.row 12 0x1902503704816b26936a45667812413815a
def s19_0_267 : List Triple := Classify.Keys.row 12 0x1902503704816b26936a45667812413518a
def s19_0_268 : List Triple := Classify.Keys.row 9 0x1902503704816b26936846756a
def s19_0_269 : List Triple := Classify.Keys.row 12 0x1902503704816b26936845667a12a134158
def s19_0_270 : List Triple := Classify.Keys.row 12 0x1902503704816b26936845667a12413a158
def s19_0_271 : List Triple := Classify.Keys.row 12 0x1902503704816b26936845667a12413518a
def s19_0_272 : List Triple := Classify.Keys.row 9 0x1902503704816b26935646768a
def s19_0_273 : List Triple := Classify.Keys.row 9 0x1902503704816b26934656a678
def s19_0_274 : List Triple := Classify.Keys.row 9 0x1902503704816b26934656867a
def s19_0_275 : List Triple := Classify.Keys.row 9 0x1902503704816b26934656768a
def s19_0_276 : List Triple := Classify.Keys.row 9 0x1902503704816b26736a469568
def s19_0_277 : List Triple := Classify.Keys.row 12 0x1902503704816b26736a45668912a134158
def s19_0_278 : List Triple := Classify.Keys.row 12 0x1902503704816b26736a45668912413815a
def s19_0_279 : List Triple := Classify.Keys.row 12 0x1902503704816b26736a45668912413518a
def s19_0_280 : List Triple := Classify.Keys.row 9 0x1902503704816b26736846956a
def s19_0_281 : List Triple := Classify.Keys.row 12 0x1902503704816b26736845669a12a134158
def s19_0_282 : List Triple := Classify.Keys.row 12 0x1902503704816b26736845669a12413a158
def s19_0_283 : List Triple := Classify.Keys.row 12 0x1902503704816b26736845669a12413518a
def s19_0_284 : List Triple := Classify.Keys.row 9 0x1902503704816b26735646968a
def s19_0_285 : List Triple := Classify.Keys.row 9 0x1902503704816b26734656a689
def s19_0_286 : List Triple := Classify.Keys.row 9 0x1902503704816b26734656968a
def s19_0_287 : List Triple := Classify.Keys.row 9 0x1902503704816b26734656869a
def s19_0_288 : List Triple := Classify.Keys.row 12 0x1902503704816b24636a56867912a138145
def s19_0_289 : List Triple := Classify.Keys.row 12 0x1902503704816b24636a56867912314518a
def s19_0_290 : List Triple := Classify.Keys.row 9 0x1902503704816b24636856a679
def s19_0_291 : List Triple := Classify.Keys.row 9 0x1902503704816b24635667a689
def s19_0_292 : List Triple := Classify.Keys.row 9 0x1902503704816b24635667968a
def s19_0_293 : List Triple := Classify.Keys.row 9 0x1902503704816b24635667869a
def s19_0_294 : List Triple := Classify.Keys.row 9 0x1902503704816b23646956a678
def s19_0_295 : List Triple := Classify.Keys.row 9 0x1902503704816b23646956768a
def s19_0_296 : List Triple := Classify.Keys.row 9 0x1902503704816b23646756a689
def s19_0_297 : List Triple := Classify.Keys.row 9 0x1902503704816b23646756968a
def s19_0_298 : List Triple := Classify.Keys.row 12 0x1902503704816b23645667a68912a134158
def s19_0_299 : List Triple := Classify.Keys.row 12 0x1902503704816b23645667a68912413a158
def s19_0_300 : List Triple := Classify.Keys.row 12 0x1902503704816b23645667a68912413815a
def s19_0_301 : List Triple := Classify.Keys.row 12 0x1902503704816b23645667a68912413518a
def s19_0_302 : List Triple := Classify.Keys.row 9 0x1902503704816b23645667968a
def s19_0_303 : List Triple := Classify.Keys.row 12 0x1902503704816b23645667869a12a134158
def s19_0_304 : List Triple := Classify.Keys.row 12 0x1902503704816b23645667869a12413a158
def s19_0_305 : List Triple := Classify.Keys.row 12 0x1902503704816b23645667869a12413815a
def s19_0_306 : List Triple := Classify.Keys.row 12 0x1902503704816b23645667869a12413518a
def s19_0_307 : List Triple := Classify.Keys.row 9 0x1902503704816826b34656a679
def s19_0_308 : List Triple := Classify.Keys.row 9 0x1902503704816826a35646b679
def s19_0_309 : List Triple := Classify.Keys.row 12 0x1902503704816823646b56a67912b13a145
def s19_0_310 : List Triple := Classify.Keys.row 12 0x1902503704816823646b56a67912a13b145
def s19_0_311 : List Triple := Classify.Keys.row 12 0x1902503704815626b34667968a12a13814b
def s19_0_312 : List Triple := Classify.Keys.row 12 0x1902503704815626b34667968a12413a18b
def s19_0_313 : List Triple := Classify.Keys.row 12 0x1902503704815626a34667968b12413b18a
def s19_0_314 : List Triple := Classify.Keys.row 12 0x1902503704815626a34667968b12314b18a
def s19_0_315 : List Triple := Classify.Keys.row 9 0x1902703804516b26935646867a
def s19_0_316 : List Triple := Classify.Keys.row 9 0x1902703804516b26934656867a
def s19_0_317 : List Triple := Classify.Keys.row 9 0x1902703804516b25636746869a
def s19_0_318 : List Triple := Classify.Keys.row 9 0x1902703804516b24636756869a
def s19_0_319 : List Triple := Classify.Keys.row 9 0x1902703804516826936746b56a
def s19_0_320 : List Triple := Classify.Keys.row 9 0x1902703804516823646b56a679
def s19_0_321 : List Triple := Classify.Keys.row 4 0x19027038045
def s19_0_322 : List Triple := Classify.Keys.row 9 0x1902703504816b26936845667a
def s19_0_323 : List Triple := Classify.Keys.row 9 0x1902703504816b26934656867a
def s19_0_324 : List Triple := Classify.Keys.row 9 0x1902703504816b25636846967a
def s19_0_325 : List Triple := Classify.Keys.row 9 0x1902703504816b24636856967a
def s19_0_326 : List Triple := Classify.Keys.row 9 0x1902703504816b23645667a689
def s19_0_327 : List Triple := Classify.Keys.row 9 0x1902703504816a26936845667b
def s19_0_328 : List Triple := Classify.Keys.row 9 0x1902703504816a26934656867b
def s19_0_329 : List Triple := Classify.Keys.row 9 0x1902703504816a25636846967b
def s19_0_330 : List Triple := Classify.Keys.row 9 0x1902703504816a24636856967b
def s19_0_331 : List Triple := Classify.Keys.row 9 0x1902703504816a23645667b689
def s19_0_332 : List Triple := Classify.Keys.row 9 0x1902703504816826b36745669a
def s19_0_333 : List Triple := Classify.Keys.row 9 0x1902703504816826a36745669b
def s19_0_334 : List Triple := Classify.Keys.row 9 0x1902703504816826936746b56a
def s19_0_335 : List Triple := Classify.Keys.row 9 0x1902703504815626b36846769a
def s19_0_336 : List Triple := Classify.Keys.row 9 0x1902703504815626a36846769b
def s19_0_337 : List Triple := Classify.Keys.row 9 0x1902703504815626936b46768a
def s19_0_338 : List Triple := Classify.Keys.row 9 0x1902703504815626936a46768b
def s19_0_339 : List Triple := Classify.Keys.row 9 0x1902703504814626b36856769a
def s19_0_340 : List Triple := Classify.Keys.row 9 0x1902703504814626a36856769b
def s19_0_341 : List Triple := Classify.Keys.row 9 0x1902703504814626936b56768a
def s19_0_342 : List Triple := Classify.Keys.row 9 0x1902703504814626936a56768b
def s19_0_343 : List Triple := Classify.Keys.row 9 0x1902703504813626b45667869a
def s19_0_344 : List Triple := Classify.Keys.row 9 0x1902703504813626a45667869b
def s19_0_345 : List Triple := Classify.Keys.row 9 0x1902703504813626946b56a678
def s19_0_346 : List Triple := Classify.Keys.row 9 0x1902703504812636b45667968a
def s19_0_347 : List Triple := Classify.Keys.row 9 0x1902703504812636a45667968b
def s19_0_348 : List Triple := Classify.Keys.row 9 0x1902703504812636846b56a679
def s19_0_349 : List Triple := Classify.Keys.row 4 0x19027035048
def s19_0_350 : List Triple := Classify.Keys.row 9 0x1902503704816b26936a456678
def s19_0_351 : List Triple := Classify.Keys.row 9 0x1902503704816b26936845667a
def s19_0_352 : List Triple := Classify.Keys.row 9 0x1902503704816b26736a456689
def s19_0_353 : List Triple := Classify.Keys.row 9 0x1902503704816b26736845669a
def s19_0_354 : List Triple := Classify.Keys.row 9 0x1902503704816b24636a568679
def s19_0_355 : List Triple := Classify.Keys.row 9 0x1902503704816b23645667a689
def s19_0_356 : List Triple := Classify.Keys.row 9 0x1902503704816b23645667869a
def s19_0_357 : List Triple := Classify.Keys.row 9 0x1902503704816823646b56a679
def s19_0_358 : List Triple := Classify.Keys.row 9 0x1902503704815626b34667968a
def s19_0_359 : List Triple := Classify.Keys.row 9 0x1902503704815626a34667968b
def s19_0_360 : List Triple := Classify.Keys.row 9 0x1902503704813626b45667968a
def s19_0_361 : List Triple := Classify.Keys.row 9 0x1902503704813626a46b568679
def s19_0_362 : List Triple := Classify.Keys.row 9 0x1902503704813626a45667968b
def s19_0_363 : List Triple := Classify.Keys.row 4 0x19025037048
def s19_0_364 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids19_0_0 : List (List Triple) := [s19_0_9,s19_0_10,s19_0_11]
private def maps19_0_0 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_1 : List (List Triple) := [s19_0_14,s19_0_15,s19_0_16,s19_0_17]
private def maps19_0_1 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_2 : List (List Triple) := [s19_0_19,s19_0_20,s19_0_21]
private def maps19_0_2 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_3 : List (List Triple) := [s19_0_26,s19_0_27,s19_0_28,s19_0_29]
private def maps19_0_3 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_4 : List (List Triple) := []
private def maps19_0_4 : List Nat := []
def kids19_0_5 : List (List Triple) := []
private def maps19_0_5 : List Nat := []
def kids19_0_6 : List (List Triple) := [s19_0_0,s19_0_1,s19_0_2,s19_0_3,s19_0_4,s19_0_5,s19_0_6,s19_0_7,s19_0_8,s19_0_315,s19_0_12,s19_0_13,s19_0_316,s19_0_18,s19_0_317,s19_0_22,s19_0_23,s19_0_24,s19_0_25,s19_0_318,s19_0_30,s19_0_31,s19_0_32,s19_0_33,s19_0_34,s19_0_35,s19_0_319,s19_0_320]
private def maps19_0_6 : List Nat := [943492776878530093530795752030212,867433736331364235670140406202375,867767980161893773131442114265094,943827020709059630992097460092931,944105557234500912209848883478530,868046516687335054349193537650693,943492776878530093530795752030233,944105557234500912209848883478551,943827020709059630992097460092952,943492776878530093530795752030215,867433736331364235670140406202372,867767980161893773131442114265091,943827020709059630992097460092934,944105557234500912209848883478533,868046516687335054349193537650690,867433736331364235670140406202393,868046516687335054349193537650711,867767980161893773131442114265112,943492776878530093530795752030226,944105557234500912209848883478539,867433736331364235670140406202386,868046516687335054349193537650699,945539091643712572858212576657435,943492776878530093530795752030223,944105557234500912209848883478550,943492776878530093530795752030228,943827020709059630992097460092944,944105557234500912209848883478545,943827020709059630992097460092949,869480051096546714997557230829592,869480051096546714997557230829591,869480051096546714997557230829593,867433736331364235670140406202388,868046516687335054349193537650705,945539091643712572858212576657432,867433736331364235670140406202383,867767980161893773131442114265109,945539091643712572858212576657431,868046516687335054349193537650710,867767980161893773131442114265104,945539091643712572858212576657433,943492776878530093530795752030211,867433736331364235670140406202374,867767980161893773131442114265093,943827020709059630992097460092930,944105557234500912209848883478532,868046516687335054349193537650695,943492776878530093530795752030232,944105557234500912209848883478553,943827020709059630992097460092951,943492776878530093530795752030214,867433736331364235670140406202371,867767980161893773131442114265090,943827020709059630992097460092933,944105557234500912209848883478535,868046516687335054349193537650692,867433736331364235670140406202392,868046516687335054349193537650713,867767980161893773131442114265111,944105557234500912209848883478546,943827020709059630992097460092939,868046516687335054349193537650706,867767980161893773131442114265099,945817628169153852096842952081435,943492776878530093530795752030224,944105557234500912209848883478548,943492776878530093530795752030229,943827020709059630992097460092945,944105557234500912209848883478543,943827020709059630992097460092950,869758587621987994236187606253591,869758587621987994236187606253593,869758587621987994236187606253592,867433736331364235670140406202389,868046516687335054349193537650703,945817628169153852096842952081431,867433736331364235670140406202384,867767980161893773131442114265110,945817628169153852096842952081433,868046516687335054349193537650708,867767980161893773131442114265105,945817628169153852096842952081432,943492776878530093530795752030210,867433736331364235670140406202373,867767980161893773131442114265095,943827020709059630992097460092932,944105557234500912209848883478531,868046516687335054349193537650694,943492776878530093530795752030231,944105557234500912209848883478552,943827020709059630992097460092953,943492776878530093530795752030208,867433736331364235670140406202369,869480051096546714997557230829583,869480051096546714997557230829585,869480051096546714997557230829584,945539091643712572858212576657428,945539091643712572858212576657430,945539091643712572858212576657429,944105557234500912209848883478529,868046516687335054349193537650688,944105557234500912209848883478536,944105557234500912209848883478542,943827020709059630992097460092938,945539091643712572858212576657427,867767980161893773131442114265101,945539091643712572858212576657426,869758587621987994236187606253589,869758587621987994236187606253588,869758587621987994236187606253590,869758587621987994236187606253578,944105557234500912209848883478537,869758587621987994236187606253570,869758587621987994236187606253572,869758587621987994236187606253571,945817628169153852096842952081424,945817628169153852096842952081423,945817628169153852096842952081425,945817628169153852096842952081421,945817628169153852096842952081420,945817628169153852096842952081419,945817628169153852096842952081413,945817628169153852096842952081415,945817628169153852096842952081414,943492776878530093530795752030213,867433736331364235670140406202370,867767980161893773131442114265092,943827020709059630992097460092935,944105557234500912209848883478534,868046516687335054349193537650691,867433736331364235670140406202391,868046516687335054349193537650712,867767980161893773131442114265113,943492776878530093530795752030209,867433736331364235670140406202368,869480051096546714997557230829588,869480051096546714997557230829590,869480051096546714997557230829589,945539091643712572858212576657423,945539091643712572858212576657425,945539091643712572858212576657424,944105557234500912209848883478528,868046516687335054349193537650689,868046516687335054349193537650696,944105557234500912209848883478547,943827020709059630992097460092941,869480051096546714997557230829586,945539091643712572858212576657422,867767980161893773131442114265098,869758587621987994236187606253584,869758587621987994236187606253583,869758587621987994236187606253585,869758587621987994236187606253581,944105557234500912209848883478540,869758587621987994236187606253579,869758587621987994236187606253573,869758587621987994236187606253575,869758587621987994236187606253574,945817628169153852096842952081429,945817628169153852096842952081428,945817628169153852096842952081430,945817628169153852096842952081418,945817628169153852096842952081417,945817628169153852096842952081410,945817628169153852096842952081412,945817628169153852096842952081411,943492776878530093530795752030219,943827020709059630992097460092946,867433736331364235670140406202379,867767980161893773131442114265106,868046516687335054349193537650715,867767980161893773131442114265089,943827020709059630992097460092928,943492776878530093530795752030216,943492776878530093530795752030217,869480051096546714997557230829578,945539091643712572858212576657420,945539091643712572858212576657421,945539091643712572858212576657419,867767980161893773131442114265088,943827020709059630992097460092929,867433736331364235670140406202376,943492776878530093530795752030220,869480051096546714997557230829581,869480051096546714997557230829579,945539091643712572858212576657417,945539091643712572858212576657418,943827020709059630992097460092936,867767980161893773131442114265096,867433736331364235670140406202394,869480051096546714997557230829576,945539091643712572858212576657416,943492776878530093530795752030218,943827020709059630992097460092942,943492776878530093530795752030221,943827020709059630992097460092947,869758587621987994236187606253586,869758587621987994236187606253576,869758587621987994236187606253569,869758587621987994236187606253568,867433736331364235670140406202381,945817628169153852096842952081427,945817628169153852096842952081426,867433736331364235670140406202378,945817628169153852096842952081422,945817628169153852096842952081416,945817628169153852096842952081408,945817628169153852096842952081409,943492776878530093530795752030225,944105557234500912209848883478549,943492776878530093530795752030230,943827020709059630992097460092943,944105557234500912209848883478544,943827020709059630992097460092948,870092831452517532687049838297113,870092831452517532687049838297112,870092831452517532687049838297111,870092831452517532687049838297105,870092831452517532687049838297104,870092831452517532687049838297103,943492776878530093530795752030222,944105557234500912209848883478538,945539091643712572858212576657414,945539091643712572858212576657413,945539091643712572858212576657415,870092831452517532687049838297110,870092831452517532687049838297109,870092831452517532687049838297108,943492776878530093530795752030227,944105557234500912209848883478541,870092831452517532687049838297106,945539091643712572858212576657411,945539091643712572858212576657410,945539091643712572858212576657412,870092831452517532687049838297098,943827020709059630992097460092937,870092831452517532687049838297101,943827020709059630992097460092940,870092831452517532687049838297099,870092831452517532687049838297096,945539091643712572858212576657409,945539091643712572858212576657408,870092831452517532687049838297092,870092831452517532687049838297091,870092831452517532687049838297090,870092831452517532687049838297095,870092831452517532687049838297094,870092831452517532687049838297093,870092831452517532687049838297088,870092831452517532687049838297089,867433736331364235670140406202390,868046516687335054349193537650704,946151871999683390547705184124953,867433736331364235670140406202385,867767980161893773131442114265108,946151871999683390547705184124952,868046516687335054349193537650709,867767980161893773131442114265103,946151871999683390547705184124951,946151871999683390547705184124950,946151871999683390547705184124949,946151871999683390547705184124948,867433736331364235670140406202387,868046516687335054349193537650701,946151871999683390547705184124946,869480051096546714997557230829571,869480051096546714997557230829570,869480051096546714997557230829572,946151871999683390547705184124945,946151871999683390547705184124944,946151871999683390547705184124943,867433736331364235670140406202382,868046516687335054349193537650698,869480051096546714997557230829574,869480051096546714997557230829573,869480051096546714997557230829575,946151871999683390547705184124941,867767980161893773131442114265100,946151871999683390547705184124939,946151871999683390547705184124938,867767980161893773131442114265097,946151871999683390547705184124936,869480051096546714997557230829568,869480051096546714997557230829569,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_7 : List (List Triple) := [s19_0_47,s19_0_48,s19_0_49]
private def maps19_0_7 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_8 : List (List Triple) := [s19_0_52,s19_0_53,s19_0_54]
private def maps19_0_8 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_9 : List (List Triple) := [s19_0_58,s19_0_59,s19_0_60]
private def maps19_0_9 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_10 : List (List Triple) := [s19_0_70,s19_0_71,s19_0_72]
private def maps19_0_10 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_11 : List (List Triple) := [s19_0_82,s19_0_83,s19_0_84,s19_0_85]
private def maps19_0_11 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_12 : List (List Triple) := [s19_0_99,s19_0_100,s19_0_101,s19_0_102]
private def maps19_0_12 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_13 : List (List Triple) := [s19_0_105,s19_0_106,s19_0_107]
private def maps19_0_13 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_14 : List (List Triple) := [s19_0_112,s19_0_113,s19_0_114,s19_0_115]
private def maps19_0_14 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_15 : List (List Triple) := [s19_0_125,s19_0_126,s19_0_127,s19_0_128]
private def maps19_0_15 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_16 : List (List Triple) := [s19_0_138,s19_0_139,s19_0_140,s19_0_141]
private def maps19_0_16 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_17 : List (List Triple) := [s19_0_148,s19_0_149,s19_0_150]
private def maps19_0_17 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_18 : List (List Triple) := [s19_0_157,s19_0_158,s19_0_159,s19_0_160]
private def maps19_0_18 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_19 : List (List Triple) := [s19_0_164,s19_0_165]
private def maps19_0_19 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_20 : List (List Triple) := [s19_0_177,s19_0_178,s19_0_179,s19_0_180]
private def maps19_0_20 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_21 : List (List Triple) := [s19_0_186,s19_0_187,s19_0_188,s19_0_189]
private def maps19_0_21 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_22 : List (List Triple) := [s19_0_192,s19_0_193,s19_0_194]
private def maps19_0_22 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_23 : List (List Triple) := [s19_0_196,s19_0_197,s19_0_198,s19_0_199]
private def maps19_0_23 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_24 : List (List Triple) := [s19_0_210,s19_0_211,s19_0_212,s19_0_213]
private def maps19_0_24 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_25 : List (List Triple) := [s19_0_217,s19_0_218,s19_0_219,s19_0_220]
private def maps19_0_25 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_26 : List (List Triple) := [s19_0_222,s19_0_223,s19_0_224,s19_0_225]
private def maps19_0_26 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_27 : List (List Triple) := [s19_0_226,s19_0_227,s19_0_228]
private def maps19_0_27 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_28 : List (List Triple) := [s19_0_237,s19_0_238,s19_0_239]
private def maps19_0_28 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_29 : List (List Triple) := [s19_0_243,s19_0_244]
private def maps19_0_29 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_30 : List (List Triple) := [s19_0_245,s19_0_246]
private def maps19_0_30 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_31 : List (List Triple) := [s19_0_249,s19_0_250,s19_0_251]
private def maps19_0_31 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_32 : List (List Triple) := [s19_0_253]
private def maps19_0_32 : List Nat := [946151871999683390547705184124928]
def kids19_0_33 : List (List Triple) := [s19_0_254,s19_0_255]
private def maps19_0_33 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_34 : List (List Triple) := [s19_0_36,s19_0_37,s19_0_38,s19_0_39,s19_0_40,s19_0_41,s19_0_42,s19_0_43,s19_0_44,s19_0_45,s19_0_46,s19_0_322,s19_0_50,s19_0_51,s19_0_323,s19_0_55,s19_0_56,s19_0_57,s19_0_324,s19_0_61,s19_0_62,s19_0_63,s19_0_64,s19_0_65,s19_0_66,s19_0_67,s19_0_68,s19_0_69,s19_0_325,s19_0_73,s19_0_74,s19_0_75,s19_0_76,s19_0_77,s19_0_78,s19_0_79,s19_0_80,s19_0_81,s19_0_326,s19_0_86,s19_0_87,s19_0_88,s19_0_89,s19_0_90,s19_0_91,s19_0_92,s19_0_93,s19_0_94,s19_0_95,s19_0_96,s19_0_97,s19_0_98,s19_0_327,s19_0_103,s19_0_104,s19_0_328,s19_0_108,s19_0_109,s19_0_110,s19_0_111,s19_0_329,s19_0_116,s19_0_117,s19_0_118,s19_0_119,s19_0_120,s19_0_121,s19_0_122,s19_0_123,s19_0_124,s19_0_330,s19_0_129,s19_0_130,s19_0_131,s19_0_132,s19_0_133,s19_0_134,s19_0_135,s19_0_136,s19_0_137,s19_0_331,s19_0_142,s19_0_143,s19_0_144,s19_0_145,s19_0_146,s19_0_147,s19_0_332,s19_0_151,s19_0_152,s19_0_153,s19_0_154,s19_0_155,s19_0_156,s19_0_333,s19_0_161,s19_0_162,s19_0_163,s19_0_334,s19_0_166,s19_0_167,s19_0_168,s19_0_169,s19_0_170,s19_0_171,s19_0_172,s19_0_173,s19_0_174,s19_0_175,s19_0_176,s19_0_335,s19_0_181,s19_0_182,s19_0_183,s19_0_184,s19_0_185,s19_0_336,s19_0_190,s19_0_191,s19_0_337,s19_0_195,s19_0_338,s19_0_200,s19_0_201,s19_0_202,s19_0_203,s19_0_204,s19_0_205,s19_0_206,s19_0_207,s19_0_208,s19_0_209,s19_0_339,s19_0_214,s19_0_215,s19_0_216,s19_0_340,s19_0_221,s19_0_341,s19_0_342,s19_0_229,s19_0_230,s19_0_231,s19_0_232,s19_0_233,s19_0_234,s19_0_235,s19_0_236,s19_0_343,s19_0_240,s19_0_241,s19_0_242,s19_0_344,s19_0_345,s19_0_247,s19_0_248,s19_0_346,s19_0_252,s19_0_347,s19_0_348]
private def maps19_0_34 : List Nat := [867767980161893773131442114265222,867767980161893773131442114265217,867767980161893773131442114265094,867767980161893773131442114265135,867767980161893773131442114265113,867767980161893773131442114265156,867767980161893773131442114265238,867767980161893773131442114265245,867767980161893773131442114265163,867767980161893773131442114265180,867767980161893773131442114265173,867767980161893773131442114265188,867767980161893773131442114265176,867767980161893773131442114265190,867767980161893773131442114265193,867767980161893773131442114265090,867767980161893773131442114265131,867767980161893773131442114265203,867767980161893773131442114265147,867767980161893773131442114265219,867767980161893773131442114265115,867767980161893773131442114265247,867767980161893773131442114265239,867767980161893773131442114265246,867767980161893773131442114265169,867767980161893773131442114265205,867767980161893773131442114265212,867767980161893773131442114265230,867767980161893773131442114265153,867767980161893773131442114265232,946151871999683390547705184125085,867767980161893773131442114265243,867767980161893773131442114265235,867767980161893773131442114265244,867767980161893773131442114265127,867767980161893773131442114265199,867767980161893773131442114265210,867767980161893773131442114265214,867767980161893773131442114265228,867767980161893773131442114265110,867767980161893773131442114265242,867767980161893773131442114265221,867767980161893773131442114265216,867767980161893773131442114265093,867767980161893773131442114265134,867767980161893773131442114265112,867767980161893773131442114265155,867767980161893773131442114265237,946151871999683390547705184125083,867767980161893773131442114265162,867767980161893773131442114265201,867767980161893773131442114265196,867767980161893773131442114265104,867767980161893773131442114265145,867767980161893773131442114265234,946151871999683390547705184125082,867767980161893773131442114265121,867767980161893773131442114265097,867767980161893773131442114265138,867767980161893773131442114265208,867767980161893773131442114265225,867767980161893773131442114265101,867767980161893773131442114265241,867767980161893773131442114265240,946151871999683390547705184125079,867767980161893773131442114265170,867767980161893773131442114265206,867767980161893773131442114265213,867767980161893773131442114265231,867767980161893773131442114265154,867767980161893773131442114265233,946151871999683390547705184125078,946151871999683390547705184125077,867767980161893773131442114265236,946151871999683390547705184125075,867767980161893773131442114265128,867767980161893773131442114265200,867767980161893773131442114265211,867767980161893773131442114265215,867767980161893773131442114265229,867767980161893773131442114265111,946151871999683390547705184125074,867767980161893773131442114265223,867767980161893773131442114265218,867767980161893773131442114265095,867767980161893773131442114265136,867767980161893773131442114265114,867767980161893773131442114265157,946151871999683390547705184125073,946151871999683390547705184125072,867767980161893773131442114265164,867767980161893773131442114265178,867767980161893773131442114265171,867767980161893773131442114265088,867767980161893773131442114265129,946151871999683390547705184125071,946151871999683390547705184125070,867767980161893773131442114265165,946151871999683390547705184125069,946151871999683390547705184125068,867767980161893773131442114265122,867767980161893773131442114265185,867767980161893773131442114265139,867767980161893773131442114265227,867767980161893773131442114265144,867767980161893773131442114265226,867767980161893773131442114265103,946151871999683390547705184125065,867767980161893773131442114265183,867767980161893773131442114265192,867767980161893773131442114265224,867767980161893773131442114265159,946151871999683390547705184125063,946151871999683390547705184125062,946151871999683390547705184125061,867767980161893773131442114265177,867767980161893773131442114265191,867767980161893773131442114265194,867767980161893773131442114265220,867767980161893773131442114265117,946151871999683390547705184125059,946151871999683390547705184125058,946151871999683390547705184125057,946151871999683390547705184125056,867767980161893773131442114265202,867767980161893773131442114265197,867767980161893773131442114265105,867767980161893773131442114265146,946151871999683390547705184125055,946151871999683390547705184125054,867767980161893773131442114265123,867767980161893773131442114265179,867767980161893773131442114265172,867767980161893773131442114265089,867767980161893773131442114265130,946151871999683390547705184125053,946151871999683390547705184125052,867767980161893773131442114265166,946151871999683390547705184125051,946151871999683390547705184125050,867767980161893773131442114265124,867767980161893773131442114265096,867767980161893773131442114265137,867767980161893773131442114265184,867767980161893773131442114265098,867767980161893773131442114265209,946151871999683390547705184125048,867767980161893773131442114265207,946151871999683390547705184125046,946151871999683390547705184125045,867767980161893773131442114265167,867767980161893773131442114265189,867767980161893773131442114265195,867767980161893773131442114265204,867767980161893773131442114265149,946151871999683390547705184125043,946151871999683390547705184125042,946151871999683390547705184125041,946151871999683390547705184125040,946151871999683390547705184125039,867767980161893773131442114265125,867767980161893773131442114265187,867767980161893773131442114265198,867767980161893773131442114265107,946151871999683390547705184125037,946151871999683390547705184125036,867767980161893773131442114265092,867767980161893773131442114265133,946151871999683390547705184125035,867767980161893773131442114265150,946151871999683390547705184125034,867767980161893773131442114265118,946151871999683390547705184125033,867767980161893773131442114265181,946151871999683390547705184125032,867767980161893773131442114265160,946151871999683390547705184125031,867767980161893773131442114265119,946151871999683390547705184125030,867767980161893773131442114265091,867767980161893773131442114265132,867767980161893773131442114265174,946151871999683390547705184125029,867767980161893773131442114265151,946151871999683390547705184125028,946151871999683390547705184125027,867767980161893773131442114265108,867767980161893773131442114265141,867767980161893773131442114265186,867767980161893773131442114265142,946151871999683390547705184125025,867767980161893773131442114265100,946151871999683390547705184125024,946151871999683390547705184125023,867767980161893773131442114265161,867767980161893773131442114265182,946151871999683390547705184125021,946151871999683390547705184125020,946151871999683390547705184125019,946151871999683390547705184125018,946151871999683390547705184125017,867767980161893773131442114265120,946151871999683390547705184125016,867767980161893773131442114265175,946151871999683390547705184125014,946151871999683390547705184125013,946151871999683390547705184125012,946151871999683390547705184125011,946151871999683390547705184125010,946151871999683390547705184125009,867767980161893773131442114265168,946151871999683390547705184125007,946151871999683390547705184125006,946151871999683390547705184125005,867767980161893773131442114265152,946151871999683390547705184125004,946151871999683390547705184125003,946151871999683390547705184125002,946151871999683390547705184125001,946151871999683390547705184125000,946151871999683390547705184124999,867767980161893773131442114265158,946151871999683390547705184124997,946151871999683390547705184124996,946151871999683390547705184124995,946151871999683390547705184124994,946151871999683390547705184124993,946151871999683390547705184124992,946151871999683390547705184124991,946151871999683390547705184124990,946151871999683390547705184124989,867767980161893773131442114265148,946151871999683390547705184124987,946151871999683390547705184124986,946151871999683390547705184124985,946151871999683390547705184124984,867767980161893773131442114265143,946151871999683390547705184124982,946151871999683390547705184124981,867767980161893773131442114265140,946151871999683390547705184124979,946151871999683390547705184124978,946151871999683390547705184124977,946151871999683390547705184124976,946151871999683390547705184124975,946151871999683390547705184124974,946151871999683390547705184124973,946151871999683390547705184124972,946151871999683390547705184124971,946151871999683390547705184124970,946151871999683390547705184124969,946151871999683390547705184124968,946151871999683390547705184124967,867767980161893773131442114265126,946151871999683390547705184124965,946151871999683390547705184124964,946151871999683390547705184124963,946151871999683390547705184124962,867767980161893773131442114265109,946151871999683390547705184124961,946151871999683390547705184124960,946151871999683390547705184124959,946151871999683390547705184124958,946151871999683390547705184124957,867767980161893773131442114265116,946151871999683390547705184124955,946151871999683390547705184124954,946151871999683390547705184124953,946151871999683390547705184124952,946151871999683390547705184124951,946151871999683390547705184124950,946151871999683390547705184124949,946151871999683390547705184124948,946151871999683390547705184124947,867767980161893773131442114265106,946151871999683390547705184124945,946151871999683390547705184124944,946151871999683390547705184124943,867767980161893773131442114265102,946151871999683390547705184124941,946151871999683390547705184124940,867767980161893773131442114265099,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_35 : List (List Triple) := [s19_0_265,s19_0_266,s19_0_267]
private def maps19_0_35 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_36 : List (List Triple) := [s19_0_269,s19_0_270,s19_0_271]
private def maps19_0_36 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_37 : List (List Triple) := [s19_0_277,s19_0_278,s19_0_279]
private def maps19_0_37 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_38 : List (List Triple) := [s19_0_281,s19_0_282,s19_0_283]
private def maps19_0_38 : List Nat := [946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_39 : List (List Triple) := [s19_0_288,s19_0_289]
private def maps19_0_39 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_40 : List (List Triple) := [s19_0_298,s19_0_299,s19_0_300,s19_0_301]
private def maps19_0_40 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_41 : List (List Triple) := [s19_0_303,s19_0_304,s19_0_305,s19_0_306]
private def maps19_0_41 : List Nat := [946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_42 : List (List Triple) := [s19_0_309,s19_0_310]
private def maps19_0_42 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_43 : List (List Triple) := [s19_0_311,s19_0_312]
private def maps19_0_43 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_44 : List (List Triple) := [s19_0_313,s19_0_314]
private def maps19_0_44 : List Nat := [946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_45 : List (List Triple) := []
private def maps19_0_45 : List Nat := []
def kids19_0_46 : List (List Triple) := []
private def maps19_0_46 : List Nat := []
def kids19_0_47 : List (List Triple) := []
private def maps19_0_47 : List Nat := []
def kids19_0_48 : List (List Triple) := [s19_0_256,s19_0_257,s19_0_258,s19_0_259,s19_0_260,s19_0_261,s19_0_262,s19_0_263,s19_0_264,s19_0_350,s19_0_268,s19_0_351,s19_0_272,s19_0_273,s19_0_274,s19_0_275,s19_0_276,s19_0_352,s19_0_280,s19_0_353,s19_0_284,s19_0_285,s19_0_286,s19_0_287,s19_0_354,s19_0_290,s19_0_291,s19_0_292,s19_0_293,s19_0_294,s19_0_295,s19_0_296,s19_0_297,s19_0_355,s19_0_302,s19_0_356,s19_0_307,s19_0_308,s19_0_357,s19_0_358,s19_0_359,s19_0_360,s19_0_361,s19_0_362]
private def maps19_0_48 : List Nat := [943611619115217940735094040035340,867433736331364235670140406202375,943611619115217940735094040035336,944242968572884844828663933042704,868065085789031139763710299209733,944242968572884844828663933042708,943611619115217940735094040035338,869973989215829685482751550292005,944242968572884844828663933042706,943611619115217940735094040035343,867433736331364235670140406202372,868065085789031139763710299209731,944242968572884844828663933042710,867433736331364235670140406202399,869973989215829685482751550292004,868065085789031139763710299209757,943611619115217940735094040035337,944242968572884844828663933042705,943611619115217940735094040035341,944242968572884844828663933042709,867433736331364235670140406202389,868065085789031139763710299209741,945520522542016486454135291117606,943611619115217940735094040035339,869342639758162781389181657284610,944242968572884844828663933042707,943611619115217940735094040035342,869342639758162781389181657284609,869342639758162781389181657284608,944242968572884844828663933042711,869342639758162781389181657284626,869342639758162781389181657284633,869342639758162781389181657284618,945520522542016486454135291117601,945520522542016486454135291117602,945520522542016486454135291117603,867433736331364235670140406202394,945520522542016486454135291117598,945520522542016486454135291117597,945520522542016486454135291117600,868065085789031139763710299209756,945520522542016486454135291117599,943611619115217940735094040035355,867433736331364235670140406202374,943611619115217940735094040035352,944242968572884844828663933042712,868065085789031139763710299209734,944242968572884844828663933042715,943611619115217940735094040035353,869973989215829685482751550292010,944242968572884844828663933042713,943611619115217940735094040035362,867433736331364235670140406202370,868065085789031139763710299209765,867433736331364235670140406202393,868065085789031139763710299209764,943611619115217940735094040035366,868065085789031139763710299209730,944242968572884844828663933042722,867433736331364235670140406202405,867433736331364235670140406202404,868065085789031139763710299209753,944242968572884844828663933042726,943611619115217940735094040035330,867433736331364235670140406202411,944242968572884844828663933042690,943611619115217940735094040035334,943611619115217940735094040035368,944242968572884844828663933042728,944242968572884844828663933042694,943611619115217940735094040035365,943611619115217940735094040035370,944242968572884844828663933042725,867433736331364235670140406202402,867433736331364235670140406202409,868065085789031139763710299209762,867433736331364235670140406202395,943611619115217940735094040035367,943611619115217940735094040035364,944242968572884844828663933042727,868065085789031139763710299209755,944242968572884844828663933042724,943611619115217940735094040035348,867433736331364235670140406202373,943611619115217940735094040035344,944242968572884844828663933042696,868065085789031139763710299209735,944242968572884844828663933042700,943611619115217940735094040035346,869342639758162781389181657284645,944242968572884844828663933042698,943611619115217940735094040035358,867433736331364235670140406202369,943611619115217940735094040035357,869342639758162781389181657284634,869342639758162781389181657284612,945520522542016486454135291117582,945520522542016486454135291117583,945520522542016486454135291117581,868065085789031139763710299209728,944242968572884844828663933042720,944242968572884844828663933042719,869342639758162781389181657284611,869342639758162781389181657284636,945520522542016486454135291117590,945520522542016486454135291117591,945520522542016486454135291117589,943611619115217940735094040035328,945520522542016486454135291117608,944242968572884844828663933042689,943611619115217940735094040035331,944242968572884844828663933042692,945520522542016486454135291117573,945520522542016486454135291117574,945520522542016486454135291117575,867433736331364235670140406202400,945520522542016486454135291117607,868065085789031139763710299209758,867433736331364235670140406202390,868065085789031139763710299209743,945520522542016486454135291117604,869342639758162781389181657284628,869342639758162781389181657284635,869342639758162781389181657284620,943611619115217940735094040035350,867433736331364235670140406202371,868065085789031139763710299209732,944242968572884844828663933042703,867433736331364235670140406202397,869342639758162781389181657284644,868065085789031139763710299209759,868065085789031139763710299209736,867433736331364235670140406202384,869342639758162781389181657284622,869342639758162781389181657284614,869342639758162781389181657284631,945520522542016486454135291117594,945520522542016486454135291117595,945520522542016486454135291117596,943611619115217940735094040035360,867433736331364235670140406202368,867433736331364235670140406202386,869342639758162781389181657284615,869342639758162781389181657284629,945520522542016486454135291117580,868065085789031139763710299209729,944242968572884844828663933042718,868065085789031139763710299209738,869342639758162781389181657284613,869342639758162781389181657284621,945520522542016486454135291117588,943611619115217940735094040035329,869342639758162781389181657284648,944242968572884844828663933042688,943611619115217940735094040035333,944242968572884844828663933042695,945520522542016486454135291117605,945520522542016486454135291117571,945520522542016486454135291117572,867433736331364235670140406202398,869342639758162781389181657284647,868065085789031139763710299209760,867433736331364235670140406202388,868065085789031139763710299209740,869342639758162781389181657284630,869342639758162781389181657284623,943611619115217940735094040035345,944242968572884844828663933042697,943611619115217940735094040035349,944242968572884844828663933042701,867433736331364235670140406202381,868065085789031139763710299209749,869342639758162781389181657284646,868065085789031139763710299209744,867433736331364235670140406202376,943611619115217940735094040035354,944242968572884844828663933042716,867433736331364235670140406202382,868065085789031139763710299209751,945520522542016486454135291117593,943611619115217940735094040035359,867433736331364235670140406202378,943611619115217940735094040035361,869342639758162781389181657284639,945520522542016486454135291117579,945520522542016486454135291117578,944242968572884844828663933042717,868065085789031139763710299209746,944242968572884844828663933042723,869342639758162781389181657284637,945520522542016486454135291117587,945520522542016486454135291117586,943611619115217940735094040035332,944242968572884844828663933042691,943611619115217940735094040035335,944242968572884844828663933042693,946151871999683390547705184124965,945520522542016486454135291117570,945520522542016486454135291117568,945520522542016486454135291117569,867433736331364235670140406202383,868065085789031139763710299209750,946151871999683390547705184124964,867433736331364235670140406202380,868065085789031139763710299209748,869342639758162781389181657284642,869342639758162781389181657284640,869342639758162781389181657284638,943611619115217940735094040035347,869973989215829685482751550291970,944242968572884844828663933042699,943611619115217940735094040035351,869973989215829685482751550291968,869973989215829685482751550291969,944242968572884844828663933042702,869973989215829685482751550291978,869973989215829685482751550291993,869973989215829685482751550291986,869973989215829685482751550291991,869973989215829685482751550291974,869973989215829685482751550291982,943611619115217940735094040035356,944242968572884844828663933042714,869973989215829685482751550291976,945520522542016486454135291117592,869973989215829685482751550291984,869973989215829685482751550291996,869973989215829685482751550291971,869973989215829685482751550291973,869973989215829685482751550291981,943611619115217940735094040035363,869973989215829685482751550291997,945520522542016486454135291117577,945520522542016486454135291117576,869973989215829685482751550291972,869973989215829685482751550291994,869973989215829685482751550291975,869973989215829685482751550291989,944242968572884844828663933042721,869973989215829685482751550291999,945520522542016486454135291117585,945520522542016486454135291117584,869973989215829685482751550291980,869973989215829685482751550291995,869973989215829685482751550291988,869973989215829685482751550291983,869973989215829685482751550291990,869973989215829685482751550292002,869973989215829685482751550291998,869973989215829685482751550292000,867433736331364235670140406202403,946151871999683390547705184124962,868065085789031139763710299209761,867433736331364235670140406202396,946151871999683390547705184124960,946151871999683390547705184124959,946151871999683390547705184124958,868065085789031139763710299209754,946151871999683390547705184124957,946151871999683390547705184124956,946151871999683390547705184124955,946151871999683390547705184124954,867433736331364235670140406202391,868065085789031139763710299209742,946151871999683390547705184124953,869342639758162781389181657284624,869342639758162781389181657284632,869342639758162781389181657284616,946151871999683390547705184124951,946151871999683390547705184124950,946151871999683390547705184124949,946151871999683390547705184124948,867433736331364235670140406202387,946151871999683390547705184124946,869342639758162781389181657284625,946151871999683390547705184124944,946151871999683390547705184124943,946151871999683390547705184124942,946151871999683390547705184124941,946151871999683390547705184124940,868065085789031139763710299209739,946151871999683390547705184124938,869342639758162781389181657284617,946151871999683390547705184124936,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_0_49 : List (List Triple) := [s19_0_321,s19_0_349,s19_0_363]
private def maps19_0_49 : List Nat := [943908724742355305981977538592769,943834448348852621442366103093249,943834448348852621442366103093250,946014460661299458324714296967169,946144444359890400097436541124609,945735924135858170377952112672770,945735924135858170377952112672768,944242968572884844828663933042689,945735924135858170377952112672769,943834448348852621442366103093248,944112984874293903055941688885249,945810200529360854917563548172289,945394252665535642070557599203329,944131553975989988074634288037890,944131553975989988074634288037889,943637615856707024318450729484289,944250396212677835278932576043010,945847338732753033465168356179969,944250396212677835278932576043008,944250396212677835278932576043009,945728496496065179927683469672449,944131553975989988074634288037888,943518773620019170780965842976769,945513094902223489274855887208449,944224399471188759018323009077250,945412821767231728474634884743169,944224399471188759018323009077249,943630188216914033472357924077569,945531664003919582012119771250689,946007033021506467478621491560449,944105557234500912209848883478529,946125875258194314287095617159169,943511345980226179934873037570049,946125875258194314287095617159170,944231827110981749864415814483970,943619046755010937914373443944449,945698785932466005288368826482689,945401680305328639249837003112449,943500204518323090710075155939329,943916152382148303161256942501889,945817628169153852096842952081409,943797310145460456352782816903169,945520522542016486454135291117569,946133302897987305133188422565890,943953290585540474979850989600768,944231827110981749864415814483969,945691358292673008109089422573569,946025602123202552893138253119489,944124126336196997624365645037569,943953290585540474979850989600769,945854766372546023915436999180289,943953290585540474979850989600770,945854766372546023915436999180290,943789882505667459173503412994049,946133302897987305133188422565889,945854766372546023915436999180288,946033029762995543343406896119808,945420249407024719320727690149889,943611619115217940735094040035329,946033029762995543343406896119809,946033029762995543343406896119810,943492776878530093530795752030209,943945862945747484529582346600449,867433736331364235670140406202370,945539091643712572858212576657409,943827020709059630992097460092929,867767980161893773131442114265089,867433736331364235670140406202368]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_0 : allSteps graph19_0.1 kids19_0_0 (starPaths graph19_0.1 s19_0_315 0xba9876543201 10) maps19_0_0 = true := by decide +kernel
  theorem branch19_0_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_0, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_315 m keys :=
    reduce 0xba9876543201 10 maps19_0_0 pass19_0_0 h
  private theorem pass19_0_1 : allSteps graph19_0.1 kids19_0_1 (starPaths graph19_0.1 s19_0_316 0xba9876543201 10) maps19_0_1 = true := by decide +kernel
  theorem branch19_0_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_1, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_316 m keys :=
    reduce 0xba9876543201 10 maps19_0_1 pass19_0_1 h
  private theorem pass19_0_2 : allSteps graph19_0.1 kids19_0_2 (starPaths graph19_0.1 s19_0_317 0xba9876543201 10) maps19_0_2 = true := by decide +kernel
  theorem branch19_0_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_2, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_317 m keys :=
    reduce 0xba9876543201 10 maps19_0_2 pass19_0_2 h
  private theorem pass19_0_3 : allSteps graph19_0.1 kids19_0_3 (starPaths graph19_0.1 s19_0_318 0xba9876543201 10) maps19_0_3 = true := by decide +kernel
  theorem branch19_0_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_3, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_318 m keys :=
    reduce 0xba9876543201 10 maps19_0_3 pass19_0_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_4 : allSteps graph19_0.1 kids19_0_4 (starPaths graph19_0.1 s19_0_319 0xba9876532104 10) maps19_0_4 = true := by decide +kernel
  theorem branch19_0_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_4, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_319 m keys :=
    reduce 0xba9876532104 10 maps19_0_4 pass19_0_4 h
  private theorem pass19_0_5 : allSteps graph19_0.1 kids19_0_5 (starPaths graph19_0.1 s19_0_320 0xba9876543201 10) maps19_0_5 = true := by decide +kernel
  theorem branch19_0_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_5, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_320 m keys :=
    reduce 0xba9876543201 10 maps19_0_5 pass19_0_5 h
  private theorem pass19_0_6LLLLL : allSteps graph19_0.1 kids19_0_6 (List.take 9 (List.take 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6LLLLR : allSteps graph19_0.1 kids19_0_6 (List.drop 9 (List.take 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6LLLL : allSteps graph19_0.1 kids19_0_6 (List.take 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))))) (List.take 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_6)))) = true := divide 9 pass19_0_6LLLLL pass19_0_6LLLLR
  private theorem pass19_0_6LLLRL : allSteps graph19_0.1 kids19_0_6 (List.take 9 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_6))))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_6LLLRR : allSteps graph19_0.1 kids19_0_6 (List.drop 9 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6LLLR : allSteps graph19_0.1 kids19_0_6 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))))) (List.drop 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_6)))) = true := divide 9 pass19_0_6LLLRL pass19_0_6LLLRR
  private theorem pass19_0_6LLL : allSteps graph19_0.1 kids19_0_6 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))) (List.take 36 (List.take 73 (List.take 146 maps19_0_6))) = true := divide 18 pass19_0_6LLLL pass19_0_6LLLR
  private theorem pass19_0_6LLRLL : allSteps graph19_0.1 kids19_0_6 (List.take 9 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6LLRLR : allSteps graph19_0.1 kids19_0_6 (List.drop 9 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6LLRL : allSteps graph19_0.1 kids19_0_6 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))))) (List.take 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_6)))) = true := divide 9 pass19_0_6LLRLL pass19_0_6LLRLR
  private theorem pass19_0_6LLRRL : allSteps graph19_0.1 kids19_0_6 (List.take 9 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6LLRRR : allSteps graph19_0.1 kids19_0_6 (List.drop 9 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_6))))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_6LLRR : allSteps graph19_0.1 kids19_0_6 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))))) (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_6)))) = true := divide 9 pass19_0_6LLRRL pass19_0_6LLRRR
  private theorem pass19_0_6LLR : allSteps graph19_0.1 kids19_0_6 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))) (List.drop 36 (List.take 73 (List.take 146 maps19_0_6))) = true := divide 18 pass19_0_6LLRL pass19_0_6LLRR
  private theorem pass19_0_6LL : allSteps graph19_0.1 kids19_0_6 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))) (List.take 73 (List.take 146 maps19_0_6)) = true := divide 36 pass19_0_6LLL pass19_0_6LLR
  private theorem pass19_0_6LRLLL : allSteps graph19_0.1 kids19_0_6 (List.take 9 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6LRLLR : allSteps graph19_0.1 kids19_0_6 (List.drop 9 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6LRLL : allSteps graph19_0.1 kids19_0_6 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))))) (List.take 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_6)))) = true := divide 9 pass19_0_6LRLLL pass19_0_6LRLLR
  private theorem pass19_0_6LRLRL : allSteps graph19_0.1 kids19_0_6 (List.take 9 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6LRLRR : allSteps graph19_0.1 kids19_0_6 (List.drop 9 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_6))))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_6LRLR : allSteps graph19_0.1 kids19_0_6 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))))) (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_6)))) = true := divide 9 pass19_0_6LRLRL pass19_0_6LRLRR
  private theorem pass19_0_6LRL : allSteps graph19_0.1 kids19_0_6 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))) (List.take 36 (List.drop 73 (List.take 146 maps19_0_6))) = true := divide 18 pass19_0_6LRLL pass19_0_6LRLR
  private theorem pass19_0_6LRRLL : allSteps graph19_0.1 kids19_0_6 (List.take 9 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6LRRLR : allSteps graph19_0.1 kids19_0_6 (List.drop 9 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6LRRL : allSteps graph19_0.1 kids19_0_6 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))))) (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_6)))) = true := divide 9 pass19_0_6LRRLL pass19_0_6LRRLR
  private theorem pass19_0_6LRRRL : allSteps graph19_0.1 kids19_0_6 (List.take 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6LRRRR : allSteps graph19_0.1 kids19_0_6 (List.drop 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6LRRR : allSteps graph19_0.1 kids19_0_6 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))))) (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_6)))) = true := divide 9 pass19_0_6LRRRL pass19_0_6LRRRR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_6LRR : allSteps graph19_0.1 kids19_0_6 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))) (List.drop 36 (List.drop 73 (List.take 146 maps19_0_6))) = true := divide 18 pass19_0_6LRRL pass19_0_6LRRR
  private theorem pass19_0_6LR : allSteps graph19_0.1 kids19_0_6 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))) (List.drop 73 (List.take 146 maps19_0_6)) = true := divide 36 pass19_0_6LRL pass19_0_6LRR
  private theorem pass19_0_6L : allSteps graph19_0.1 kids19_0_6 (List.take 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)) (List.take 146 maps19_0_6) = true := divide 73 pass19_0_6LL pass19_0_6LR
  private theorem pass19_0_6RLLLL : allSteps graph19_0.1 kids19_0_6 (List.take 9 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6RLLLR : allSteps graph19_0.1 kids19_0_6 (List.drop 9 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6RLLL : allSteps graph19_0.1 kids19_0_6 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))))) (List.take 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_6)))) = true := divide 9 pass19_0_6RLLLL pass19_0_6RLLLR
  private theorem pass19_0_6RLLRL : allSteps graph19_0.1 kids19_0_6 (List.take 9 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6RLLRR : allSteps graph19_0.1 kids19_0_6 (List.drop 9 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_6))))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_6RLLR : allSteps graph19_0.1 kids19_0_6 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))))) (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_6)))) = true := divide 9 pass19_0_6RLLRL pass19_0_6RLLRR
  private theorem pass19_0_6RLL : allSteps graph19_0.1 kids19_0_6 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))) (List.take 36 (List.take 73 (List.drop 146 maps19_0_6))) = true := divide 18 pass19_0_6RLLL pass19_0_6RLLR
  private theorem pass19_0_6RLRLL : allSteps graph19_0.1 kids19_0_6 (List.take 9 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6RLRLR : allSteps graph19_0.1 kids19_0_6 (List.drop 9 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6RLRL : allSteps graph19_0.1 kids19_0_6 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))))) (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_6)))) = true := divide 9 pass19_0_6RLRLL pass19_0_6RLRLR
  private theorem pass19_0_6RLRRL : allSteps graph19_0.1 kids19_0_6 (List.take 9 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6RLRRR : allSteps graph19_0.1 kids19_0_6 (List.drop 9 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6RLRR : allSteps graph19_0.1 kids19_0_6 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))))) (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_6)))) = true := divide 9 pass19_0_6RLRRL pass19_0_6RLRRR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_6RLR : allSteps graph19_0.1 kids19_0_6 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))) (List.drop 36 (List.take 73 (List.drop 146 maps19_0_6))) = true := divide 18 pass19_0_6RLRL pass19_0_6RLRR
  private theorem pass19_0_6RL : allSteps graph19_0.1 kids19_0_6 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))) (List.take 73 (List.drop 146 maps19_0_6)) = true := divide 36 pass19_0_6RLL pass19_0_6RLR
  private theorem pass19_0_6RRLLL : allSteps graph19_0.1 kids19_0_6 (List.take 9 (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6RRLLR : allSteps graph19_0.1 kids19_0_6 (List.drop 9 (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6RRLL : allSteps graph19_0.1 kids19_0_6 (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))))) (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 maps19_0_6)))) = true := divide 9 pass19_0_6RRLLL pass19_0_6RRLLR
  private theorem pass19_0_6RRLRL : allSteps graph19_0.1 kids19_0_6 (List.take 9 (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6RRLRR : allSteps graph19_0.1 kids19_0_6 (List.drop 9 (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6RRLR : allSteps graph19_0.1 kids19_0_6 (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))))) (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 maps19_0_6)))) = true := divide 9 pass19_0_6RRLRL pass19_0_6RRLRR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_6RRL : allSteps graph19_0.1 kids19_0_6 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))) (List.take 36 (List.drop 73 (List.drop 146 maps19_0_6))) = true := divide 18 pass19_0_6RRLL pass19_0_6RRLR
  private theorem pass19_0_6RRRLL : allSteps graph19_0.1 kids19_0_6 (List.take 9 (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6RRRLR : allSteps graph19_0.1 kids19_0_6 (List.drop 9 (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6RRRL : allSteps graph19_0.1 kids19_0_6 (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))))) (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 maps19_0_6)))) = true := divide 9 pass19_0_6RRRLL pass19_0_6RRRLR
  private theorem pass19_0_6RRRRL : allSteps graph19_0.1 kids19_0_6 (List.take 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6RRRRR : allSteps graph19_0.1 kids19_0_6 (List.drop 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 maps19_0_6))))) = true := by decide +kernel
  private theorem pass19_0_6RRRR : allSteps graph19_0.1 kids19_0_6 (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))))) (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 maps19_0_6)))) = true := divide 9 pass19_0_6RRRRL pass19_0_6RRRRR
  private theorem pass19_0_6RRR : allSteps graph19_0.1 kids19_0_6 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)))) (List.drop 36 (List.drop 73 (List.drop 146 maps19_0_6))) = true := divide 18 pass19_0_6RRRL pass19_0_6RRRR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_6RR : allSteps graph19_0.1 kids19_0_6 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10))) (List.drop 73 (List.drop 146 maps19_0_6)) = true := divide 36 pass19_0_6RRL pass19_0_6RRR
  private theorem pass19_0_6R : allSteps graph19_0.1 kids19_0_6 (List.drop 146 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10)) (List.drop 146 maps19_0_6) = true := divide 73 pass19_0_6RL pass19_0_6RR
  private theorem pass19_0_6 : allSteps graph19_0.1 kids19_0_6 (starPaths graph19_0.1 s19_0_321 0xba9875432106 10) maps19_0_6 = true := divide 146 pass19_0_6L pass19_0_6R
  theorem branch19_0_6 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_6, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_321 m keys :=
    reduce 0xba9875432106 10 maps19_0_6 pass19_0_6 h
  private theorem pass19_0_7 : allSteps graph19_0.1 kids19_0_7 (starPaths graph19_0.1 s19_0_322 0xba9876543201 10) maps19_0_7 = true := by decide +kernel
  theorem branch19_0_7 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_7, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_322 m keys :=
    reduce 0xba9876543201 10 maps19_0_7 pass19_0_7 h
  private theorem pass19_0_8 : allSteps graph19_0.1 kids19_0_8 (starPaths graph19_0.1 s19_0_323 0xba9876543201 10) maps19_0_8 = true := by decide +kernel
  theorem branch19_0_8 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_8, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_323 m keys :=
    reduce 0xba9876543201 10 maps19_0_8 pass19_0_8 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_9 : allSteps graph19_0.1 kids19_0_9 (starPaths graph19_0.1 s19_0_324 0xba9876543201 10) maps19_0_9 = true := by decide +kernel
  theorem branch19_0_9 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_9, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_324 m keys :=
    reduce 0xba9876543201 10 maps19_0_9 pass19_0_9 h
  private theorem pass19_0_10 : allSteps graph19_0.1 kids19_0_10 (starPaths graph19_0.1 s19_0_325 0xba9876543201 10) maps19_0_10 = true := by decide +kernel
  theorem branch19_0_10 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_10, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_325 m keys :=
    reduce 0xba9876543201 10 maps19_0_10 pass19_0_10 h
  private theorem pass19_0_11 : allSteps graph19_0.1 kids19_0_11 (starPaths graph19_0.1 s19_0_326 0xba9876543201 10) maps19_0_11 = true := by decide +kernel
  theorem branch19_0_11 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_11, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_326 m keys :=
    reduce 0xba9876543201 10 maps19_0_11 pass19_0_11 h
  private theorem pass19_0_12 : allSteps graph19_0.1 kids19_0_12 (starPaths graph19_0.1 s19_0_327 0xba9876543201 10) maps19_0_12 = true := by decide +kernel
  theorem branch19_0_12 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_12, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_327 m keys :=
    reduce 0xba9876543201 10 maps19_0_12 pass19_0_12 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_13 : allSteps graph19_0.1 kids19_0_13 (starPaths graph19_0.1 s19_0_328 0xba9876543201 10) maps19_0_13 = true := by decide +kernel
  theorem branch19_0_13 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_13, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_328 m keys :=
    reduce 0xba9876543201 10 maps19_0_13 pass19_0_13 h
  private theorem pass19_0_14 : allSteps graph19_0.1 kids19_0_14 (starPaths graph19_0.1 s19_0_329 0xba9876543201 10) maps19_0_14 = true := by decide +kernel
  theorem branch19_0_14 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_14, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_329 m keys :=
    reduce 0xba9876543201 10 maps19_0_14 pass19_0_14 h
  private theorem pass19_0_15 : allSteps graph19_0.1 kids19_0_15 (starPaths graph19_0.1 s19_0_330 0xba9876543201 10) maps19_0_15 = true := by decide +kernel
  theorem branch19_0_15 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_15, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_330 m keys :=
    reduce 0xba9876543201 10 maps19_0_15 pass19_0_15 h
  private theorem pass19_0_16 : allSteps graph19_0.1 kids19_0_16 (starPaths graph19_0.1 s19_0_331 0xba9876543201 10) maps19_0_16 = true := by decide +kernel
  theorem branch19_0_16 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_16, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_331 m keys :=
    reduce 0xba9876543201 10 maps19_0_16 pass19_0_16 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_17 : allSteps graph19_0.1 kids19_0_17 (starPaths graph19_0.1 s19_0_332 0xba9876543201 10) maps19_0_17 = true := by decide +kernel
  theorem branch19_0_17 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_17, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_332 m keys :=
    reduce 0xba9876543201 10 maps19_0_17 pass19_0_17 h
  private theorem pass19_0_18 : allSteps graph19_0.1 kids19_0_18 (starPaths graph19_0.1 s19_0_333 0xba9876543201 10) maps19_0_18 = true := by decide +kernel
  theorem branch19_0_18 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_18, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_333 m keys :=
    reduce 0xba9876543201 10 maps19_0_18 pass19_0_18 h
  private theorem pass19_0_19 : allSteps graph19_0.1 kids19_0_19 (starPaths graph19_0.1 s19_0_334 0xba9876543201 10) maps19_0_19 = true := by decide +kernel
  theorem branch19_0_19 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_19, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_334 m keys :=
    reduce 0xba9876543201 10 maps19_0_19 pass19_0_19 h
  private theorem pass19_0_20 : allSteps graph19_0.1 kids19_0_20 (starPaths graph19_0.1 s19_0_335 0xba9876543201 10) maps19_0_20 = true := by decide +kernel
  theorem branch19_0_20 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_20, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_335 m keys :=
    reduce 0xba9876543201 10 maps19_0_20 pass19_0_20 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_21 : allSteps graph19_0.1 kids19_0_21 (starPaths graph19_0.1 s19_0_336 0xba9876543201 10) maps19_0_21 = true := by decide +kernel
  theorem branch19_0_21 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_21, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_336 m keys :=
    reduce 0xba9876543201 10 maps19_0_21 pass19_0_21 h
  private theorem pass19_0_22 : allSteps graph19_0.1 kids19_0_22 (starPaths graph19_0.1 s19_0_337 0xba9876543201 10) maps19_0_22 = true := by decide +kernel
  theorem branch19_0_22 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_22, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_337 m keys :=
    reduce 0xba9876543201 10 maps19_0_22 pass19_0_22 h
  private theorem pass19_0_23 : allSteps graph19_0.1 kids19_0_23 (starPaths graph19_0.1 s19_0_338 0xba9876543201 10) maps19_0_23 = true := by decide +kernel
  theorem branch19_0_23 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_23, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_338 m keys :=
    reduce 0xba9876543201 10 maps19_0_23 pass19_0_23 h
  private theorem pass19_0_24 : allSteps graph19_0.1 kids19_0_24 (starPaths graph19_0.1 s19_0_339 0xba9876543201 10) maps19_0_24 = true := by decide +kernel
  theorem branch19_0_24 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_24, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_339 m keys :=
    reduce 0xba9876543201 10 maps19_0_24 pass19_0_24 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_25 : allSteps graph19_0.1 kids19_0_25 (starPaths graph19_0.1 s19_0_340 0xba9876543201 10) maps19_0_25 = true := by decide +kernel
  theorem branch19_0_25 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_25, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_340 m keys :=
    reduce 0xba9876543201 10 maps19_0_25 pass19_0_25 h
  private theorem pass19_0_26 : allSteps graph19_0.1 kids19_0_26 (starPaths graph19_0.1 s19_0_341 0xba9876543201 10) maps19_0_26 = true := by decide +kernel
  theorem branch19_0_26 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_26, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_341 m keys :=
    reduce 0xba9876543201 10 maps19_0_26 pass19_0_26 h
  private theorem pass19_0_27 : allSteps graph19_0.1 kids19_0_27 (starPaths graph19_0.1 s19_0_342 0xba9876543201 10) maps19_0_27 = true := by decide +kernel
  theorem branch19_0_27 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_27, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_342 m keys :=
    reduce 0xba9876543201 10 maps19_0_27 pass19_0_27 h
  private theorem pass19_0_28 : allSteps graph19_0.1 kids19_0_28 (starPaths graph19_0.1 s19_0_343 0xba9876543201 10) maps19_0_28 = true := by decide +kernel
  theorem branch19_0_28 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_28, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_343 m keys :=
    reduce 0xba9876543201 10 maps19_0_28 pass19_0_28 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_29 : allSteps graph19_0.1 kids19_0_29 (starPaths graph19_0.1 s19_0_344 0xba9876543201 10) maps19_0_29 = true := by decide +kernel
  theorem branch19_0_29 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_29, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_344 m keys :=
    reduce 0xba9876543201 10 maps19_0_29 pass19_0_29 h
  private theorem pass19_0_30 : allSteps graph19_0.1 kids19_0_30 (starPaths graph19_0.1 s19_0_345 0xba9876543201 10) maps19_0_30 = true := by decide +kernel
  theorem branch19_0_30 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_30, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_345 m keys :=
    reduce 0xba9876543201 10 maps19_0_30 pass19_0_30 h
  private theorem pass19_0_31 : allSteps graph19_0.1 kids19_0_31 (starPaths graph19_0.1 s19_0_346 0xba9876543201 10) maps19_0_31 = true := by decide +kernel
  theorem branch19_0_31 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_31, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_346 m keys :=
    reduce 0xba9876543201 10 maps19_0_31 pass19_0_31 h
  private theorem pass19_0_32 : allSteps graph19_0.1 kids19_0_32 (starPaths graph19_0.1 s19_0_347 0xba9876543201 10) maps19_0_32 = true := by decide +kernel
  theorem branch19_0_32 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_32, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_347 m keys :=
    reduce 0xba9876543201 10 maps19_0_32 pass19_0_32 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_33 : allSteps graph19_0.1 kids19_0_33 (starPaths graph19_0.1 s19_0_348 0xba9876543201 10) maps19_0_33 = true := by decide +kernel
  theorem branch19_0_33 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_33, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_348 m keys :=
    reduce 0xba9876543201 10 maps19_0_33 pass19_0_33 h
  private theorem pass19_0_34LLLLL : allSteps graph19_0.1 kids19_0_34 (List.take 9 (List.take 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34LLLLR : allSteps graph19_0.1 kids19_0_34 (List.drop 9 (List.take 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34LLLL : allSteps graph19_0.1 kids19_0_34 (List.take 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))))) (List.take 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_34)))) = true := divide 9 pass19_0_34LLLLL pass19_0_34LLLLR
  private theorem pass19_0_34LLLRL : allSteps graph19_0.1 kids19_0_34 (List.take 9 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34LLLRR : allSteps graph19_0.1 kids19_0_34 (List.drop 9 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34LLLR : allSteps graph19_0.1 kids19_0_34 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))))) (List.drop 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_34)))) = true := divide 9 pass19_0_34LLLRL pass19_0_34LLLRR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_34LLL : allSteps graph19_0.1 kids19_0_34 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))) (List.take 36 (List.take 73 (List.take 146 maps19_0_34))) = true := divide 18 pass19_0_34LLLL pass19_0_34LLLR
  private theorem pass19_0_34LLRLL : allSteps graph19_0.1 kids19_0_34 (List.take 9 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34LLRLR : allSteps graph19_0.1 kids19_0_34 (List.drop 9 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34LLRL : allSteps graph19_0.1 kids19_0_34 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))))) (List.take 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_34)))) = true := divide 9 pass19_0_34LLRLL pass19_0_34LLRLR
  private theorem pass19_0_34LLRRL : allSteps graph19_0.1 kids19_0_34 (List.take 9 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34LLRRR : allSteps graph19_0.1 kids19_0_34 (List.drop 9 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34LLRR : allSteps graph19_0.1 kids19_0_34 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))))) (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_34)))) = true := divide 9 pass19_0_34LLRRL pass19_0_34LLRRR
  private theorem pass19_0_34LLR : allSteps graph19_0.1 kids19_0_34 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))) (List.drop 36 (List.take 73 (List.take 146 maps19_0_34))) = true := divide 18 pass19_0_34LLRL pass19_0_34LLRR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_34LL : allSteps graph19_0.1 kids19_0_34 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))) (List.take 73 (List.take 146 maps19_0_34)) = true := divide 36 pass19_0_34LLL pass19_0_34LLR
  private theorem pass19_0_34LRLLL : allSteps graph19_0.1 kids19_0_34 (List.take 9 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34LRLLR : allSteps graph19_0.1 kids19_0_34 (List.drop 9 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34LRLL : allSteps graph19_0.1 kids19_0_34 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))))) (List.take 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_34)))) = true := divide 9 pass19_0_34LRLLL pass19_0_34LRLLR
  private theorem pass19_0_34LRLRL : allSteps graph19_0.1 kids19_0_34 (List.take 9 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34LRLRR : allSteps graph19_0.1 kids19_0_34 (List.drop 9 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34LRLR : allSteps graph19_0.1 kids19_0_34 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))))) (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_34)))) = true := divide 9 pass19_0_34LRLRL pass19_0_34LRLRR
  private theorem pass19_0_34LRL : allSteps graph19_0.1 kids19_0_34 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))) (List.take 36 (List.drop 73 (List.take 146 maps19_0_34))) = true := divide 18 pass19_0_34LRLL pass19_0_34LRLR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_34LRRLL : allSteps graph19_0.1 kids19_0_34 (List.take 9 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34LRRLR : allSteps graph19_0.1 kids19_0_34 (List.drop 9 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34LRRL : allSteps graph19_0.1 kids19_0_34 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))))) (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_34)))) = true := divide 9 pass19_0_34LRRLL pass19_0_34LRRLR
  private theorem pass19_0_34LRRRL : allSteps graph19_0.1 kids19_0_34 (List.take 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34LRRRR : allSteps graph19_0.1 kids19_0_34 (List.drop 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34LRRR : allSteps graph19_0.1 kids19_0_34 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))))) (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_34)))) = true := divide 9 pass19_0_34LRRRL pass19_0_34LRRRR
  private theorem pass19_0_34LRR : allSteps graph19_0.1 kids19_0_34 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))) (List.drop 36 (List.drop 73 (List.take 146 maps19_0_34))) = true := divide 18 pass19_0_34LRRL pass19_0_34LRRR
  private theorem pass19_0_34LR : allSteps graph19_0.1 kids19_0_34 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))) (List.drop 73 (List.take 146 maps19_0_34)) = true := divide 36 pass19_0_34LRL pass19_0_34LRR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_34L : allSteps graph19_0.1 kids19_0_34 (List.take 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)) (List.take 146 maps19_0_34) = true := divide 73 pass19_0_34LL pass19_0_34LR
  private theorem pass19_0_34RLLLL : allSteps graph19_0.1 kids19_0_34 (List.take 9 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34RLLLR : allSteps graph19_0.1 kids19_0_34 (List.drop 9 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34RLLL : allSteps graph19_0.1 kids19_0_34 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))))) (List.take 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_34)))) = true := divide 9 pass19_0_34RLLLL pass19_0_34RLLLR
  private theorem pass19_0_34RLLRL : allSteps graph19_0.1 kids19_0_34 (List.take 9 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34RLLRR : allSteps graph19_0.1 kids19_0_34 (List.drop 9 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34RLLR : allSteps graph19_0.1 kids19_0_34 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))))) (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_34)))) = true := divide 9 pass19_0_34RLLRL pass19_0_34RLLRR
  private theorem pass19_0_34RLL : allSteps graph19_0.1 kids19_0_34 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))) (List.take 36 (List.take 73 (List.drop 146 maps19_0_34))) = true := divide 18 pass19_0_34RLLL pass19_0_34RLLR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_34RLRLL : allSteps graph19_0.1 kids19_0_34 (List.take 9 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34RLRLR : allSteps graph19_0.1 kids19_0_34 (List.drop 9 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34RLRL : allSteps graph19_0.1 kids19_0_34 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))))) (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_34)))) = true := divide 9 pass19_0_34RLRLL pass19_0_34RLRLR
  private theorem pass19_0_34RLRRL : allSteps graph19_0.1 kids19_0_34 (List.take 9 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34RLRRR : allSteps graph19_0.1 kids19_0_34 (List.drop 9 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34RLRR : allSteps graph19_0.1 kids19_0_34 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))))) (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_34)))) = true := divide 9 pass19_0_34RLRRL pass19_0_34RLRRR
  private theorem pass19_0_34RLR : allSteps graph19_0.1 kids19_0_34 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))) (List.drop 36 (List.take 73 (List.drop 146 maps19_0_34))) = true := divide 18 pass19_0_34RLRL pass19_0_34RLRR
  private theorem pass19_0_34RL : allSteps graph19_0.1 kids19_0_34 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))) (List.take 73 (List.drop 146 maps19_0_34)) = true := divide 36 pass19_0_34RLL pass19_0_34RLR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_34RRLLL : allSteps graph19_0.1 kids19_0_34 (List.take 9 (List.take 18 (List.take 37 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.take 37 (List.drop 73 (List.drop 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34RRLLR : allSteps graph19_0.1 kids19_0_34 (List.drop 9 (List.take 18 (List.take 37 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.take 37 (List.drop 73 (List.drop 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34RRLL : allSteps graph19_0.1 kids19_0_34 (List.take 18 (List.take 37 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))))) (List.take 18 (List.take 37 (List.drop 73 (List.drop 146 maps19_0_34)))) = true := divide 9 pass19_0_34RRLLL pass19_0_34RRLLR
  private theorem pass19_0_34RRLRL : allSteps graph19_0.1 kids19_0_34 (List.take 9 (List.drop 18 (List.take 37 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.take 37 (List.drop 73 (List.drop 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34RRLRR : allSteps graph19_0.1 kids19_0_34 (List.drop 9 (List.drop 18 (List.take 37 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.take 37 (List.drop 73 (List.drop 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34RRLR : allSteps graph19_0.1 kids19_0_34 (List.drop 18 (List.take 37 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))))) (List.drop 18 (List.take 37 (List.drop 73 (List.drop 146 maps19_0_34)))) = true := divide 9 pass19_0_34RRLRL pass19_0_34RRLRR
  private theorem pass19_0_34RRL : allSteps graph19_0.1 kids19_0_34 (List.take 37 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))) (List.take 37 (List.drop 73 (List.drop 146 maps19_0_34))) = true := divide 18 pass19_0_34RRLL pass19_0_34RRLR
  private theorem pass19_0_34RRRLL : allSteps graph19_0.1 kids19_0_34 (List.take 9 (List.take 18 (List.drop 37 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.drop 37 (List.drop 73 (List.drop 146 maps19_0_34))))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_34RRRLR : allSteps graph19_0.1 kids19_0_34 (List.drop 9 (List.take 18 (List.drop 37 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.drop 37 (List.drop 73 (List.drop 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34RRRL : allSteps graph19_0.1 kids19_0_34 (List.take 18 (List.drop 37 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))))) (List.take 18 (List.drop 37 (List.drop 73 (List.drop 146 maps19_0_34)))) = true := divide 9 pass19_0_34RRRLL pass19_0_34RRRLR
  private theorem pass19_0_34RRRRL : allSteps graph19_0.1 kids19_0_34 (List.take 9 (List.drop 18 (List.drop 37 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.drop 37 (List.drop 73 (List.drop 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34RRRRR : allSteps graph19_0.1 kids19_0_34 (List.drop 9 (List.drop 18 (List.drop 37 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.drop 37 (List.drop 73 (List.drop 146 maps19_0_34))))) = true := by decide +kernel
  private theorem pass19_0_34RRRR : allSteps graph19_0.1 kids19_0_34 (List.drop 18 (List.drop 37 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))))) (List.drop 18 (List.drop 37 (List.drop 73 (List.drop 146 maps19_0_34)))) = true := divide 9 pass19_0_34RRRRL pass19_0_34RRRRR
  private theorem pass19_0_34RRR : allSteps graph19_0.1 kids19_0_34 (List.drop 37 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)))) (List.drop 37 (List.drop 73 (List.drop 146 maps19_0_34))) = true := divide 18 pass19_0_34RRRL pass19_0_34RRRR
  private theorem pass19_0_34RR : allSteps graph19_0.1 kids19_0_34 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10))) (List.drop 73 (List.drop 146 maps19_0_34)) = true := divide 37 pass19_0_34RRL pass19_0_34RRR
  private theorem pass19_0_34R : allSteps graph19_0.1 kids19_0_34 (List.drop 146 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10)) (List.drop 146 maps19_0_34) = true := divide 73 pass19_0_34RL pass19_0_34RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_34 : allSteps graph19_0.1 kids19_0_34 (starPaths graph19_0.1 s19_0_349 0xba9875432106 10) maps19_0_34 = true := divide 146 pass19_0_34L pass19_0_34R
  theorem branch19_0_34 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_34, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_349 m keys :=
    reduce 0xba9875432106 10 maps19_0_34 pass19_0_34 h
  private theorem pass19_0_35 : allSteps graph19_0.1 kids19_0_35 (starPaths graph19_0.1 s19_0_350 0xba9876543201 10) maps19_0_35 = true := by decide +kernel
  theorem branch19_0_35 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_35, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_350 m keys :=
    reduce 0xba9876543201 10 maps19_0_35 pass19_0_35 h
  private theorem pass19_0_36 : allSteps graph19_0.1 kids19_0_36 (starPaths graph19_0.1 s19_0_351 0xba9876543201 10) maps19_0_36 = true := by decide +kernel
  theorem branch19_0_36 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_36, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_351 m keys :=
    reduce 0xba9876543201 10 maps19_0_36 pass19_0_36 h
  private theorem pass19_0_37 : allSteps graph19_0.1 kids19_0_37 (starPaths graph19_0.1 s19_0_352 0xba9876543201 10) maps19_0_37 = true := by decide +kernel
  theorem branch19_0_37 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_37, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_352 m keys :=
    reduce 0xba9876543201 10 maps19_0_37 pass19_0_37 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_38 : allSteps graph19_0.1 kids19_0_38 (starPaths graph19_0.1 s19_0_353 0xba9876543201 10) maps19_0_38 = true := by decide +kernel
  theorem branch19_0_38 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_38, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_353 m keys :=
    reduce 0xba9876543201 10 maps19_0_38 pass19_0_38 h
  private theorem pass19_0_39 : allSteps graph19_0.1 kids19_0_39 (starPaths graph19_0.1 s19_0_354 0xba9876543201 10) maps19_0_39 = true := by decide +kernel
  theorem branch19_0_39 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_39, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_354 m keys :=
    reduce 0xba9876543201 10 maps19_0_39 pass19_0_39 h
  private theorem pass19_0_40 : allSteps graph19_0.1 kids19_0_40 (starPaths graph19_0.1 s19_0_355 0xba9876543201 10) maps19_0_40 = true := by decide +kernel
  theorem branch19_0_40 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_40, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_355 m keys :=
    reduce 0xba9876543201 10 maps19_0_40 pass19_0_40 h
  private theorem pass19_0_41 : allSteps graph19_0.1 kids19_0_41 (starPaths graph19_0.1 s19_0_356 0xba9876543201 10) maps19_0_41 = true := by decide +kernel
  theorem branch19_0_41 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_41, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_356 m keys :=
    reduce 0xba9876543201 10 maps19_0_41 pass19_0_41 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_42 : allSteps graph19_0.1 kids19_0_42 (starPaths graph19_0.1 s19_0_357 0xba9876543201 10) maps19_0_42 = true := by decide +kernel
  theorem branch19_0_42 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_42, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_357 m keys :=
    reduce 0xba9876543201 10 maps19_0_42 pass19_0_42 h
  private theorem pass19_0_43 : allSteps graph19_0.1 kids19_0_43 (starPaths graph19_0.1 s19_0_358 0xba9876543201 10) maps19_0_43 = true := by decide +kernel
  theorem branch19_0_43 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_43, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_358 m keys :=
    reduce 0xba9876543201 10 maps19_0_43 pass19_0_43 h
  private theorem pass19_0_44 : allSteps graph19_0.1 kids19_0_44 (starPaths graph19_0.1 s19_0_359 0xba9876543201 10) maps19_0_44 = true := by decide +kernel
  theorem branch19_0_44 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_44, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_359 m keys :=
    reduce 0xba9876543201 10 maps19_0_44 pass19_0_44 h
  private theorem pass19_0_45 : allSteps graph19_0.1 kids19_0_45 (starPaths graph19_0.1 s19_0_360 0xba9876543102 10) maps19_0_45 = true := by decide +kernel
  theorem branch19_0_45 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_45, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_360 m keys :=
    reduce 0xba9876543102 10 maps19_0_45 pass19_0_45 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_46 : allSteps graph19_0.1 kids19_0_46 (starPaths graph19_0.1 s19_0_361 0xba9876543102 10) maps19_0_46 = true := by decide +kernel
  theorem branch19_0_46 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_46, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_361 m keys :=
    reduce 0xba9876543102 10 maps19_0_46 pass19_0_46 h
  private theorem pass19_0_47 : allSteps graph19_0.1 kids19_0_47 (starPaths graph19_0.1 s19_0_362 0xba9876543102 10) maps19_0_47 = true := by decide +kernel
  theorem branch19_0_47 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_47, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_362 m keys :=
    reduce 0xba9876543102 10 maps19_0_47 pass19_0_47 h
  private theorem pass19_0_48LLLLL : allSteps graph19_0.1 kids19_0_48 (List.take 9 (List.take 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48LLLLR : allSteps graph19_0.1 kids19_0_48 (List.drop 9 (List.take 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48LLLL : allSteps graph19_0.1 kids19_0_48 (List.take 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))))) (List.take 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_48)))) = true := divide 9 pass19_0_48LLLLL pass19_0_48LLLLR
  private theorem pass19_0_48LLLRL : allSteps graph19_0.1 kids19_0_48 (List.take 9 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_48))))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_48LLLRR : allSteps graph19_0.1 kids19_0_48 (List.drop 9 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48LLLR : allSteps graph19_0.1 kids19_0_48 (List.drop 18 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))))) (List.drop 18 (List.take 36 (List.take 73 (List.take 146 maps19_0_48)))) = true := divide 9 pass19_0_48LLLRL pass19_0_48LLLRR
  private theorem pass19_0_48LLL : allSteps graph19_0.1 kids19_0_48 (List.take 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))) (List.take 36 (List.take 73 (List.take 146 maps19_0_48))) = true := divide 18 pass19_0_48LLLL pass19_0_48LLLR
  private theorem pass19_0_48LLRLL : allSteps graph19_0.1 kids19_0_48 (List.take 9 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48LLRLR : allSteps graph19_0.1 kids19_0_48 (List.drop 9 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48LLRL : allSteps graph19_0.1 kids19_0_48 (List.take 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))))) (List.take 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_48)))) = true := divide 9 pass19_0_48LLRLL pass19_0_48LLRLR
  private theorem pass19_0_48LLRRL : allSteps graph19_0.1 kids19_0_48 (List.take 9 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48LLRRR : allSteps graph19_0.1 kids19_0_48 (List.drop 9 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_48))))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_48LLRR : allSteps graph19_0.1 kids19_0_48 (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))))) (List.drop 18 (List.drop 36 (List.take 73 (List.take 146 maps19_0_48)))) = true := divide 9 pass19_0_48LLRRL pass19_0_48LLRRR
  private theorem pass19_0_48LLR : allSteps graph19_0.1 kids19_0_48 (List.drop 36 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))) (List.drop 36 (List.take 73 (List.take 146 maps19_0_48))) = true := divide 18 pass19_0_48LLRL pass19_0_48LLRR
  private theorem pass19_0_48LL : allSteps graph19_0.1 kids19_0_48 (List.take 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))) (List.take 73 (List.take 146 maps19_0_48)) = true := divide 36 pass19_0_48LLL pass19_0_48LLR
  private theorem pass19_0_48LRLLL : allSteps graph19_0.1 kids19_0_48 (List.take 9 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48LRLLR : allSteps graph19_0.1 kids19_0_48 (List.drop 9 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48LRLL : allSteps graph19_0.1 kids19_0_48 (List.take 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))))) (List.take 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_48)))) = true := divide 9 pass19_0_48LRLLL pass19_0_48LRLLR
  private theorem pass19_0_48LRLRL : allSteps graph19_0.1 kids19_0_48 (List.take 9 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48LRLRR : allSteps graph19_0.1 kids19_0_48 (List.drop 9 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_48))))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_48LRLR : allSteps graph19_0.1 kids19_0_48 (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))))) (List.drop 18 (List.take 36 (List.drop 73 (List.take 146 maps19_0_48)))) = true := divide 9 pass19_0_48LRLRL pass19_0_48LRLRR
  private theorem pass19_0_48LRL : allSteps graph19_0.1 kids19_0_48 (List.take 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))) (List.take 36 (List.drop 73 (List.take 146 maps19_0_48))) = true := divide 18 pass19_0_48LRLL pass19_0_48LRLR
  private theorem pass19_0_48LRRLL : allSteps graph19_0.1 kids19_0_48 (List.take 9 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48LRRLR : allSteps graph19_0.1 kids19_0_48 (List.drop 9 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48LRRL : allSteps graph19_0.1 kids19_0_48 (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))))) (List.take 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_48)))) = true := divide 9 pass19_0_48LRRLL pass19_0_48LRRLR
  private theorem pass19_0_48LRRRL : allSteps graph19_0.1 kids19_0_48 (List.take 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48LRRRR : allSteps graph19_0.1 kids19_0_48 (List.drop 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48LRRR : allSteps graph19_0.1 kids19_0_48 (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))))) (List.drop 18 (List.drop 36 (List.drop 73 (List.take 146 maps19_0_48)))) = true := divide 9 pass19_0_48LRRRL pass19_0_48LRRRR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_48LRR : allSteps graph19_0.1 kids19_0_48 (List.drop 36 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))) (List.drop 36 (List.drop 73 (List.take 146 maps19_0_48))) = true := divide 18 pass19_0_48LRRL pass19_0_48LRRR
  private theorem pass19_0_48LR : allSteps graph19_0.1 kids19_0_48 (List.drop 73 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))) (List.drop 73 (List.take 146 maps19_0_48)) = true := divide 36 pass19_0_48LRL pass19_0_48LRR
  private theorem pass19_0_48L : allSteps graph19_0.1 kids19_0_48 (List.take 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)) (List.take 146 maps19_0_48) = true := divide 73 pass19_0_48LL pass19_0_48LR
  private theorem pass19_0_48RLLLL : allSteps graph19_0.1 kids19_0_48 (List.take 9 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48RLLLR : allSteps graph19_0.1 kids19_0_48 (List.drop 9 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48RLLL : allSteps graph19_0.1 kids19_0_48 (List.take 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))))) (List.take 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_48)))) = true := divide 9 pass19_0_48RLLLL pass19_0_48RLLLR
  private theorem pass19_0_48RLLRL : allSteps graph19_0.1 kids19_0_48 (List.take 9 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48RLLRR : allSteps graph19_0.1 kids19_0_48 (List.drop 9 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_48))))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_48RLLR : allSteps graph19_0.1 kids19_0_48 (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))))) (List.drop 18 (List.take 36 (List.take 73 (List.drop 146 maps19_0_48)))) = true := divide 9 pass19_0_48RLLRL pass19_0_48RLLRR
  private theorem pass19_0_48RLL : allSteps graph19_0.1 kids19_0_48 (List.take 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))) (List.take 36 (List.take 73 (List.drop 146 maps19_0_48))) = true := divide 18 pass19_0_48RLLL pass19_0_48RLLR
  private theorem pass19_0_48RLRLL : allSteps graph19_0.1 kids19_0_48 (List.take 9 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48RLRLR : allSteps graph19_0.1 kids19_0_48 (List.drop 9 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48RLRL : allSteps graph19_0.1 kids19_0_48 (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))))) (List.take 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_48)))) = true := divide 9 pass19_0_48RLRLL pass19_0_48RLRLR
  private theorem pass19_0_48RLRRL : allSteps graph19_0.1 kids19_0_48 (List.take 9 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48RLRRR : allSteps graph19_0.1 kids19_0_48 (List.drop 9 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48RLRR : allSteps graph19_0.1 kids19_0_48 (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))))) (List.drop 18 (List.drop 36 (List.take 73 (List.drop 146 maps19_0_48)))) = true := divide 9 pass19_0_48RLRRL pass19_0_48RLRRR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_48RLR : allSteps graph19_0.1 kids19_0_48 (List.drop 36 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))) (List.drop 36 (List.take 73 (List.drop 146 maps19_0_48))) = true := divide 18 pass19_0_48RLRL pass19_0_48RLRR
  private theorem pass19_0_48RL : allSteps graph19_0.1 kids19_0_48 (List.take 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))) (List.take 73 (List.drop 146 maps19_0_48)) = true := divide 36 pass19_0_48RLL pass19_0_48RLR
  private theorem pass19_0_48RRLLL : allSteps graph19_0.1 kids19_0_48 (List.take 9 (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48RRLLR : allSteps graph19_0.1 kids19_0_48 (List.drop 9 (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48RRLL : allSteps graph19_0.1 kids19_0_48 (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))))) (List.take 18 (List.take 36 (List.drop 73 (List.drop 146 maps19_0_48)))) = true := divide 9 pass19_0_48RRLLL pass19_0_48RRLLR
  private theorem pass19_0_48RRLRL : allSteps graph19_0.1 kids19_0_48 (List.take 9 (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48RRLRR : allSteps graph19_0.1 kids19_0_48 (List.drop 9 (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48RRLR : allSteps graph19_0.1 kids19_0_48 (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))))) (List.drop 18 (List.take 36 (List.drop 73 (List.drop 146 maps19_0_48)))) = true := divide 9 pass19_0_48RRLRL pass19_0_48RRLRR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_48RRL : allSteps graph19_0.1 kids19_0_48 (List.take 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))) (List.take 36 (List.drop 73 (List.drop 146 maps19_0_48))) = true := divide 18 pass19_0_48RRLL pass19_0_48RRLR
  private theorem pass19_0_48RRRLL : allSteps graph19_0.1 kids19_0_48 (List.take 9 (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.take 9 (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48RRRLR : allSteps graph19_0.1 kids19_0_48 (List.drop 9 (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.drop 9 (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48RRRL : allSteps graph19_0.1 kids19_0_48 (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))))) (List.take 18 (List.drop 36 (List.drop 73 (List.drop 146 maps19_0_48)))) = true := divide 9 pass19_0_48RRRLL pass19_0_48RRRLR
  private theorem pass19_0_48RRRRL : allSteps graph19_0.1 kids19_0_48 (List.take 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.take 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48RRRRR : allSteps graph19_0.1 kids19_0_48 (List.drop 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))))) (List.drop 9 (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 maps19_0_48))))) = true := by decide +kernel
  private theorem pass19_0_48RRRR : allSteps graph19_0.1 kids19_0_48 (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))))) (List.drop 18 (List.drop 36 (List.drop 73 (List.drop 146 maps19_0_48)))) = true := divide 9 pass19_0_48RRRRL pass19_0_48RRRRR
  private theorem pass19_0_48RRR : allSteps graph19_0.1 kids19_0_48 (List.drop 36 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)))) (List.drop 36 (List.drop 73 (List.drop 146 maps19_0_48))) = true := divide 18 pass19_0_48RRRL pass19_0_48RRRR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_48RR : allSteps graph19_0.1 kids19_0_48 (List.drop 73 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10))) (List.drop 73 (List.drop 146 maps19_0_48)) = true := divide 36 pass19_0_48RRL pass19_0_48RRR
  private theorem pass19_0_48R : allSteps graph19_0.1 kids19_0_48 (List.drop 146 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10)) (List.drop 146 maps19_0_48) = true := divide 73 pass19_0_48RL pass19_0_48RR
  private theorem pass19_0_48 : allSteps graph19_0.1 kids19_0_48 (starPaths graph19_0.1 s19_0_363 0xba9875432106 10) maps19_0_48 = true := divide 146 pass19_0_48L pass19_0_48R
  theorem branch19_0_48 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_48, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_363 m keys :=
    reduce 0xba9875432106 10 maps19_0_48 pass19_0_48 h
  private theorem pass19_0_49LLL : allSteps graph19_0.1 kids19_0_49 (List.take 8 (List.take 17 (List.take 34 (starPaths graph19_0.1 s19_0_364 0xba9876543210 8)))) (List.take 8 (List.take 17 (List.take 34 maps19_0_49))) = true := by decide +kernel
  private theorem pass19_0_49LLR : allSteps graph19_0.1 kids19_0_49 (List.drop 8 (List.take 17 (List.take 34 (starPaths graph19_0.1 s19_0_364 0xba9876543210 8)))) (List.drop 8 (List.take 17 (List.take 34 maps19_0_49))) = true := by decide +kernel
  private theorem pass19_0_49LL : allSteps graph19_0.1 kids19_0_49 (List.take 17 (List.take 34 (starPaths graph19_0.1 s19_0_364 0xba9876543210 8))) (List.take 17 (List.take 34 maps19_0_49)) = true := divide 8 pass19_0_49LLL pass19_0_49LLR
  private theorem pass19_0_49LRL : allSteps graph19_0.1 kids19_0_49 (List.take 8 (List.drop 17 (List.take 34 (starPaths graph19_0.1 s19_0_364 0xba9876543210 8)))) (List.take 8 (List.drop 17 (List.take 34 maps19_0_49))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_49LRR : allSteps graph19_0.1 kids19_0_49 (List.drop 8 (List.drop 17 (List.take 34 (starPaths graph19_0.1 s19_0_364 0xba9876543210 8)))) (List.drop 8 (List.drop 17 (List.take 34 maps19_0_49))) = true := by decide +kernel
  private theorem pass19_0_49LR : allSteps graph19_0.1 kids19_0_49 (List.drop 17 (List.take 34 (starPaths graph19_0.1 s19_0_364 0xba9876543210 8))) (List.drop 17 (List.take 34 maps19_0_49)) = true := divide 8 pass19_0_49LRL pass19_0_49LRR
  private theorem pass19_0_49L : allSteps graph19_0.1 kids19_0_49 (List.take 34 (starPaths graph19_0.1 s19_0_364 0xba9876543210 8)) (List.take 34 maps19_0_49) = true := divide 17 pass19_0_49LL pass19_0_49LR
  private theorem pass19_0_49RLL : allSteps graph19_0.1 kids19_0_49 (List.take 8 (List.take 17 (List.drop 34 (starPaths graph19_0.1 s19_0_364 0xba9876543210 8)))) (List.take 8 (List.take 17 (List.drop 34 maps19_0_49))) = true := by decide +kernel
  private theorem pass19_0_49RLR : allSteps graph19_0.1 kids19_0_49 (List.drop 8 (List.take 17 (List.drop 34 (starPaths graph19_0.1 s19_0_364 0xba9876543210 8)))) (List.drop 8 (List.take 17 (List.drop 34 maps19_0_49))) = true := by decide +kernel
  private theorem pass19_0_49RL : allSteps graph19_0.1 kids19_0_49 (List.take 17 (List.drop 34 (starPaths graph19_0.1 s19_0_364 0xba9876543210 8))) (List.take 17 (List.drop 34 maps19_0_49)) = true := divide 8 pass19_0_49RLL pass19_0_49RLR
  private theorem pass19_0_49RRL : allSteps graph19_0.1 kids19_0_49 (List.take 8 (List.drop 17 (List.drop 34 (starPaths graph19_0.1 s19_0_364 0xba9876543210 8)))) (List.take 8 (List.drop 17 (List.drop 34 maps19_0_49))) = true := by decide +kernel
  private theorem pass19_0_49RRR : allSteps graph19_0.1 kids19_0_49 (List.drop 8 (List.drop 17 (List.drop 34 (starPaths graph19_0.1 s19_0_364 0xba9876543210 8)))) (List.drop 8 (List.drop 17 (List.drop 34 maps19_0_49))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_49RR : allSteps graph19_0.1 kids19_0_49 (List.drop 17 (List.drop 34 (starPaths graph19_0.1 s19_0_364 0xba9876543210 8))) (List.drop 17 (List.drop 34 maps19_0_49)) = true := divide 8 pass19_0_49RRL pass19_0_49RRR
  private theorem pass19_0_49R : allSteps graph19_0.1 kids19_0_49 (List.drop 34 (starPaths graph19_0.1 s19_0_364 0xba9876543210 8)) (List.drop 34 maps19_0_49) = true := divide 17 pass19_0_49RL pass19_0_49RR
  private theorem pass19_0_49 : allSteps graph19_0.1 kids19_0_49 (starPaths graph19_0.1 s19_0_364 0xba9876543210 8) maps19_0_49 = true := divide 34 pass19_0_49L pass19_0_49R
  theorem branch19_0_49 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_0_49, Remainder graph19_0.1 B m keys) :
      Remainder graph19_0.1 s19_0_364 m keys :=
    reduce 0xba9876543210 8 maps19_0_49 pass19_0_49 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps19_0 : List Nat := [0x78a59a56847946b38b36727b26924523a19b16a148135089057034012,0x78b59a56847946b38a36727a26924523b19b16a148135089057034012,0x78a59a56847b46938b36727926b24523a19b16a148135089057034012,0x79a78b56846b45938a36726925a24723b19b16a148135089057034012,0x78b67958a46b45937a36829a25624723b19b16a148135089057034012,0x79a58a56947846b37b36829b26724523a18b16a149135089057034012,0x79a69b58a47845637b36826725924b23a18b16a149135089057034012,0x79b58a56947846b37a36829a26724523b18b16a149135089057034012,0x79a58a56947b46837836b29b26724523a18b16a149135089057034012,0x79a67856946b45838a37b29b25a24723618b16a149135089057034012,0x79a67856947b45838a36b29b25a24623718b16a149135089057034012,0x79b59a56847846b38a36727a26924523b18b16a149135089057034012,0x68b67959a47b45837836a27a25624923b19b18a146135089057034012,0x79a67856947b45838b36a26b25a24923719b18a146135089057034012,0x79a68b56947b45837836a26725a24923b19b18a146135089057034012,0x79a67856947b45838b36a29b25a24623718a16b149135089057034012,0x79b68b59a46745837836a27a25624923b18a16914b135089057034012,0x67a59a56848b47937836b27b26924523a19b18a146135089057034012,0x67b59a56848b47937836a27a26924523b19b18a146135089057034012,0x79b59a56848b46737836a27a26924523b18a16b149135089057034012,0x69a67b56847845938b37a27925a24b23619b18a146135089057034012,0x79a67b56847845938b36a26925a24b23719b18a146135089057034012,0x79a67b56847845938b36a29b25a24623718a16914b135089057034012,0x78a67956a49b45837b36826b25924723a19a18b146135089057034012,0x69b67856a47945838a37b27a25924b23619a18b146135089057034012,0x78a69b56a47945837b36826725924b23a19a18b146135089057034012,0x67a58a56949b47837b36827926b24523a19a18b146135089057034012,0x69b67a58a47845937b36827925624b23a19a18b146135089057034012,0x67b58a56949b47837a36827926a24523b19a18b146135089057034012,0x69b67a56847845938a37b27925a24b23619a18b146135089057034012,0x78a67956847b45938b36a29b25a24623719a16b148135089057034012,0x78b58a56949b46737a36827926a24523b19a16b148135089057034012,0x78b67958a49b45637a36826a25924723b19a16b148135089057034012,0x79a67856946b45838a37b29b26a24723518b15a149136089057034012,0x79a68a56947846b37b35829b26724523a18b15a149136089057034012,0x79a69b68a47845637b35826725924b23a18b15a149136089057034012,0x68b67a59a47846937b35827925624b23a19b18a145136089057034012,0x79a67856a48b46937b35826b25924723a19b18a145136089057034012,0x79a68b56a47846937b35826725924b23a19b18a145136089057034012,0x79a67b56847846938b35a29b26a24523718a15914b136089057034012,0x79b69a68b46745837835a27a25624923b18a15914b136089057034012,0x68a67b56949b47837a35827925a24623b19a18b145136089057034012,0x79b68a56947846b37a35826725a24923b19a18b145136089057034012,0x78a67956a49b46837b35826b25924723a19a18b145136089057034012,0x79a58a56947846b38b36727b26a24923519b16814513a089057034012,0x79a69b58a47845638b36727b26a24923516815914b13a089057034012,0x79a68a67b47845938b35629b25a24623716915814b13a089057034012,0x79a67858a47b46938b35629b26a24523716b15914813a089057034012,0x79a67b58a47846938b35629b26a24523716815914b13a089057034012,0x79a78b68a46b45936735826925a24723b19b15614813a089057034012,0x79a78b68a49b45636735826925a24723b16b15914813a089057034012,0x79a78b56a49b46836735826b25924723a18a16914513b089057034012,0x79a78b68a49b45636735826b25924723a16915a14813b089057034012,0x89a57a56847946b38b36727b26924523a19b16a148135078059034012,0x79b68957a46b45838a36729a25624723b18b16a149135078059034012,0x89b58a56747b46937a36827926a24523b19a16b148135078059034012,0x89b67958a47b45637a36826a25724923b19a16b148135078059034012]
theorem sub19_0 : reps19_0 ⊆ reps19_0 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_0 : Remainder graph19_0.1 s19_0_0 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x14,x21,x22,x23,x27,x30,x31] [] sub19_0 (by decide +kernel)
  theorem end19_0_1 : Remainder graph19_0.1 s19_0_1 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23,x27,x30,x31,x40,x46,x56,x57,x60] [53599507027027435373516048744455, 892924010069788793262921591717925] sub19_0 (by decide +kernel)
  theorem end19_0_2 : Remainder graph19_0.1 s19_0_2 19 reps19_0 :=
    close reps19_0 [x23,x11,x12,x13,x14,x17,x21,x22,x27,x30,x33,x36,x40,x41,x46,x57,x60] [51400925612884513472475255717888] sub19_0 (by decide +kernel)
  theorem end19_0_3 : Remainder graph19_0.1 s19_0_3 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23,x30,x33,x40,x42,x46,x48,x56,x60] [51698031240021880104743440662533, 812277240848112797338747302740017] sub19_0 (by decide +kernel)
  theorem end19_0_4 : Remainder graph19_0.1 s19_0_4 19 reps19_0 :=
    close reps19_0 [x23,x11,x12,x13,x14,x17,x21,x22,x27,x30,x33,x41,x42,x46,x47,x48,x57] [812277240848112797338747302739971] sub19_0 (by decide +kernel)
  theorem end19_0_5 : Remainder graph19_0.1 s19_0_5 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23,x27,x31,x33,x40,x41,x46,x47,x57,x60] [53302401399890062408061265297409, 811991276682878525274903073947701] sub19_0 (by decide +kernel)
  theorem end19_0_6 : Remainder graph19_0.1 s19_0_6 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23,x31,x33,x36,x40,x41,x42,x46,x48,x56,x60] [812269813208319806492654497333292] sub19_0 (by decide +kernel)
  theorem end19_0_7 : Remainder graph19_0.1 s19_0_7 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23,x27,x31,x33,x40,x41,x42,x47,x48,x56] [894832913496587332648776244297752] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_8 : Remainder graph19_0.1 s19_0_8 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23,x28,x31,x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_9 : Remainder graph19_0.1 s19_0_9 19 reps19_0 :=
    close reps19_0 [x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_10 : Remainder graph19_0.1 s19_0_10 19 reps19_0 :=
    close reps19_0 [x22,x21,x33,x40,x47,x49,x60] [894806916755098249065419554848819] sub19_0 (by decide +kernel)
  theorem end19_0_11 : Remainder graph19_0.1 s19_0_11 19 reps19_0 :=
    close reps19_0 [x21,x23,x30,x42,x46,x61,x56] [814019022346364918198242613035042] sub19_0 (by decide +kernel)
  theorem end19_0_12 : Remainder graph19_0.1 s19_0_12 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x14,x21,x22,x23,x28,x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_13 : Remainder graph19_0.1 s19_0_13 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23,x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_14 : Remainder graph19_0.1 s19_0_14 19 reps19_0 :=
    close reps19_0 [x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_15 : Remainder graph19_0.1 s19_0_15 19 reps19_0 :=
    close reps19_0 [x28] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_16 : Remainder graph19_0.1 s19_0_16 19 reps19_0 :=
    close reps19_0 [x23,x21,x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_17 : Remainder graph19_0.1 s19_0_17 19 reps19_0 :=
    close reps19_0 [x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_18 : Remainder graph19_0.1 s19_0_18 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23,x28,x31] [] sub19_0 (by decide +kernel)
  theorem end19_0_19 : Remainder graph19_0.1 s19_0_19 19 reps19_0 :=
    close reps19_0 [x21,x22,x31,x40,x46,x61,x60] [814189858097021447175943866974262] sub19_0 (by decide +kernel)
  theorem end19_0_20 : Remainder graph19_0.1 s19_0_20 19 reps19_0 :=
    close reps19_0 [x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_21 : Remainder graph19_0.1 s19_0_21 19 reps19_0 :=
    close reps19_0 [x28,x27,x30,x40,x47,x49,x56] [813677350876042383557661501063179] sub19_0 (by decide +kernel)
  theorem end19_0_22 : Remainder graph19_0.1 s19_0_22 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x27,x28,x31,x33,x36,x40,x41,x42,x46,x48] [56560582617863193288737446084631] sub19_0 (by decide +kernel)
  theorem end19_0_23 : Remainder graph19_0.1 s19_0_23 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x27,x28,x31,x33,x36,x40,x41,x42,x46,x48,x60] [812396083084800644147221428338730] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_24 : Remainder graph19_0.1 s19_0_24 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x27,x28,x33,x40,x41,x46,x47,x60] [56560582617863193288737446084633, 893525648963856509654979482124326] sub19_0 (by decide +kernel)
  theorem end19_0_25 : Remainder graph19_0.1 s19_0_25 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x23,x27,x30,x31,x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_26 : Remainder graph19_0.1 s19_0_26 19 reps19_0 :=
    close reps19_0 [x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_27 : Remainder graph19_0.1 s19_0_27 19 reps19_0 :=
    close reps19_0 [x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_28 : Remainder graph19_0.1 s19_0_28 19 reps19_0 :=
    close reps19_0 [x28,x27,x31] [] sub19_0 (by decide +kernel)
  theorem end19_0_29 : Remainder graph19_0.1 s19_0_29 19 reps19_0 :=
    close reps19_0 [x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_30 : Remainder graph19_0.1 s19_0_30 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x23,x27,x28,x30,x33,x40,x41,x42,x46,x47,x48,x56] [56560582617863193288737446084651, 51698031240021880104743440662561] sub19_0 (by decide +kernel)
  theorem end19_0_31 : Remainder graph19_0.1 s19_0_31 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x23,x27,x28,x30,x33,x40,x41,x42,x46,x47,x48,x56] [51698031240021880104743440662537] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_32 : Remainder graph19_0.1 s19_0_32 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x23,x27,x28,x33,x40,x41,x46,x47] [53302401399890062408061265297412] sub19_0 (by decide +kernel)
  theorem end19_0_33 : Remainder graph19_0.1 s19_0_33 19 reps19_0 :=
    close reps19_0 [x22,x11,x12,x13,x14,x17,x23,x27,x28,x30,x31,x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_34 : Remainder graph19_0.1 s19_0_34 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x22,x23,x27,x28,x31,x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_35 : Remainder graph19_0.1 s19_0_35 19 reps19_0 :=
    close reps19_0 [x23,x11,x12,x13,x14,x17,x22,x27,x28,x30,x31,x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_36 : Remainder graph19_0.1 s19_0_36 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x21,x22,x23,x30,x36,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_37 : Remainder graph19_0.1 s19_0_37 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x21,x22,x23,x33,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_38 : Remainder graph19_0.1 s19_0_38 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23,x30,x33,x40,x42,x46,x48,x56,x60] [51698031240021880104743440662534, 870066834711028456426440271331378] sub19_0 (by decide +kernel)
  theorem end19_0_39 : Remainder graph19_0.1 s19_0_39 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x14,x21,x22,x23,x30] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_40 : Remainder graph19_0.1 s19_0_40 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23,x30,x34] [] sub19_0 (by decide +kernel)
  theorem end19_0_41 : Remainder graph19_0.1 s19_0_41 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_42 : Remainder graph19_0.1 s19_0_42 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23,x33,x34,x36,x38,x40,x42,x56,x60] [51698031240021880104743440662555] sub19_0 (by decide +kernel)
  theorem end19_0_43 : Remainder graph19_0.1 s19_0_43 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23,x33,x34,x36,x38,x40,x47] [] sub19_0 (by decide +kernel)
  theorem end19_0_44 : Remainder graph19_0.1 s19_0_44 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x14,x21,x22,x23,x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_45 : Remainder graph19_0.1 s19_0_45 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_46 : Remainder graph19_0.1 s19_0_46 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x21,x22,x23,x33,x38,x42,x46,x56,x57,x60] [58164952777731376581615794700292, 943518773620019170780965842976819] sub19_0 (by decide +kernel)
  theorem end19_0_47 : Remainder graph19_0.1 s19_0_47 19 reps19_0 :=
    close reps19_0 [x23] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_48 : Remainder graph19_0.1 s19_0_48 19 reps19_0 :=
    close reps19_0 [x22,x21,x33,x40,x47,x49,x60] [943518773620019170780965842976820] sub19_0 (by decide +kernel)
  theorem end19_0_49 : Remainder graph19_0.1 s19_0_49 19 reps19_0 :=
    close reps19_0 [x21,x23,x30,x42,x46,x61,x56] [814019022346364918198242613035043] sub19_0 (by decide +kernel)
  theorem end19_0_50 : Remainder graph19_0.1 s19_0_50 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23,x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_51 : Remainder graph19_0.1 s19_0_51 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_52 : Remainder graph19_0.1 s19_0_52 19 reps19_0 :=
    close reps19_0 [x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_53 : Remainder graph19_0.1 s19_0_53 19 reps19_0 :=
    close reps19_0 [x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_54 : Remainder graph19_0.1 s19_0_54 19 reps19_0 :=
    close reps19_0 [x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_55 : Remainder graph19_0.1 s19_0_55 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x23,x33,x38,x40,x57,x60] [870066834711028456426440271331374] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_56 : Remainder graph19_0.1 s19_0_56 19 reps19_0 :=
    close reps19_0 [x27,x11,x12,x13,x14,x17,x21,x22,x30,x33,x34,x38,x40,x46,x47,x57] [943518773620019170780965842976794] sub19_0 (by decide +kernel)
  theorem end19_0_57 : Remainder graph19_0.1 s19_0_57 19 reps19_0 :=
    close reps19_0 [x28,x11,x12,x13,x14,x17,x21,x22,x27,x30,x33,x38,x42] [] sub19_0 (by decide +kernel)
  theorem end19_0_58 : Remainder graph19_0.1 s19_0_58 19 reps19_0 :=
    close reps19_0 [x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_59 : Remainder graph19_0.1 s19_0_59 19 reps19_0 :=
    close reps19_0 [x21,x28,x30,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_60 : Remainder graph19_0.1 s19_0_60 19 reps19_0 :=
    close reps19_0 [x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_61 : Remainder graph19_0.1 s19_0_61 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x21,x22,x27,x28,x33,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_62 : Remainder graph19_0.1 s19_0_62 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x14,x21,x22,x27,x30,x36,x38,x47,x56,x57] [943518773620019170780965842976781] sub19_0 (by decide +kernel)
  theorem end19_0_63 : Remainder graph19_0.1 s19_0_63 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x27,x28,x33,x34,x36,x38,x40,x42,x46,x48] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_64 : Remainder graph19_0.1 s19_0_64 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x27,x33,x38,x40,x42,x46,x47,x48,x56,x60] [51698031240021880104743440662557, 895022318348939939718247137312798, 895029745988732930168515780313110, 812396083084800644147221428338729] sub19_0 (by decide +kernel)
  theorem end19_0_65 : Remainder graph19_0.1 s19_0_65 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x27,x28,x33,x38,x40,x42,x46,x47,x60] [893525648963856509654979482124324] sub19_0 (by decide +kernel)
  theorem end19_0_66 : Remainder graph19_0.1 s19_0_66 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x23,x27,x30,x33,x34,x42] [] sub19_0 (by decide +kernel)
  theorem end19_0_67 : Remainder graph19_0.1 s19_0_67 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x23,x27,x28,x30,x33,x34,x38,x40,x42,x46,x48,x56,x60] [811775875089036835017899653890060, 811657032852348987813601365884930] sub19_0 (by decide +kernel)
  theorem end19_0_68 : Remainder graph19_0.1 s19_0_68 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x23,x27,x28,x30,x33,x34,x38,x40,x42,x47,x56,x57] [811675601954045074217678651424776] sub19_0 (by decide +kernel)
  theorem end19_0_69 : Remainder graph19_0.1 s19_0_69 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x23,x27,x28,x33,x38,x40,x42,x46,x47,x56,x60] [51698031240021880104743440662552, 870066834711028456426440271331377, 51698031240021880104743440662553] sub19_0 (by decide +kernel)
  theorem end19_0_70 : Remainder graph19_0.1 s19_0_70 19 reps19_0 :=
    close reps19_0 [x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_71 : Remainder graph19_0.1 s19_0_71 19 reps19_0 :=
    close reps19_0 [x49] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_72 : Remainder graph19_0.1 s19_0_72 19 reps19_0 :=
    close reps19_0 [x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_73 : Remainder graph19_0.1 s19_0_73 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x23,x27,x28,x30,x33,x36,x38,x40,x47,x56] [943518773620019170780965842976770] sub19_0 (by decide +kernel)
  theorem end19_0_74 : Remainder graph19_0.1 s19_0_74 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x23,x27,x28,x30,x34,x38,x40,x42,x46,x56,x57] [943518773620019170780965842976805, 58164952777731376581615794700295] sub19_0 (by decide +kernel)
  theorem end19_0_75 : Remainder graph19_0.1 s19_0_75 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_76 : Remainder graph19_0.1 s19_0_76 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x23,x27,x28,x30,x34,x38,x40,x42,x46,x56] [813677350876042383557661501063184] sub19_0 (by decide +kernel)
  theorem end19_0_77 : Remainder graph19_0.1 s19_0_77 19 reps19_0 :=
    close reps19_0 [x28,x11,x12,x13,x14,x17,x22,x23,x27,x30,x33,x34,x36,x38,x40,x46,x47,x57,x60] [870066834711028456426440271331370, 58343216168180895415849330065441, 870066834711028456426440271331362, 943518773620019170780965842976791] sub19_0 (by decide +kernel)
  theorem end19_0_78 : Remainder graph19_0.1 s19_0_78 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x14,x22,x23,x27,x28,x30,x33,x34,x36,x38,x40,x48,x56] [870066834711028456426440271331369] sub19_0 (by decide +kernel)
  theorem end19_0_79 : Remainder graph19_0.1 s19_0_79 19 reps19_0 :=
    close reps19_0 [x28,x11,x12,x13,x14,x17,x22,x23,x27,x30,x33,x34,x36,x38,x42,x46,x57] [943518773620019170780965842976811] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_80 : Remainder graph19_0.1 s19_0_80 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x14,x22,x23,x27,x30,x33,x34,x36,x38,x42] [] sub19_0 (by decide +kernel)
  theorem end19_0_81 : Remainder graph19_0.1 s19_0_81 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x14,x22,x23,x27,x28,x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_82 : Remainder graph19_0.1 s19_0_82 19 reps19_0 :=
    close reps19_0 [x23,x22,x34,x36,x33,x40,x49] [] sub19_0 (by decide +kernel)
  theorem end19_0_83 : Remainder graph19_0.1 s19_0_83 19 reps19_0 :=
    close reps19_0 [x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_84 : Remainder graph19_0.1 s19_0_84 19 reps19_0 :=
    close reps19_0 [x61] [] sub19_0 (by decide +kernel)
  theorem end19_0_85 : Remainder graph19_0.1 s19_0_85 19 reps19_0 :=
    close reps19_0 [x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_86 : Remainder graph19_0.1 s19_0_86 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x22,x23,x27,x28,x30,x33,x34,x36,x40,x42] [] sub19_0 (by decide +kernel)
  theorem end19_0_87 : Remainder graph19_0.1 s19_0_87 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x22,x23,x27,x28,x30,x33,x34,x40,x42,x46,x60] [870066834711028456426440271331363] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_88 : Remainder graph19_0.1 s19_0_88 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x21,x22,x23,x27,x30,x36,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_89 : Remainder graph19_0.1 s19_0_89 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x21,x22,x23,x27,x30,x33,x38,x46,x57,x60] [56274618452628923599838427660305] sub19_0 (by decide +kernel)
  theorem end19_0_90 : Remainder graph19_0.1 s19_0_90 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x23,x30,x33,x36,x40,x42,x46,x56,x60] [943518773620019170780965842976813] sub19_0 (by decide +kernel)
  theorem end19_0_91 : Remainder graph19_0.1 s19_0_91 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x27,x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_92 : Remainder graph19_0.1 s19_0_92 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x23,x27,x30,x34,x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_93 : Remainder graph19_0.1 s19_0_93 19 reps19_0 :=
    close reps19_0 [x21,x11,x12,x13,x14,x17,x22,x23,x27,x33,x34,x38,x40,x46,x47,x57,x60] [51371215049285338833160612528168, 893091131998335216143346484543496, 894992607785340765078932494123018, 811991276682878525274903073947665] sub19_0 (by decide +kernel)
  theorem end19_0_94 : Remainder graph19_0.1 s19_0_94 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x23,x33,x34,x36,x38,x40,x48,x56,x60] [812288382310015891907171258892314] sub19_0 (by decide +kernel)
  theorem end19_0_95 : Remainder graph19_0.1 s19_0_95 19 reps19_0 :=
    close reps19_0 [x21,x11,x12,x13,x14,x17,x22,x23,x27,x33,x34,x36,x38,x40,x48] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_96 : Remainder graph19_0.1 s19_0_96 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x23,x28,x30,x33,x38,x42,x46,x56,x57,x60] [51204093120738915952735719702556, 870066834711028456426440271331344] sub19_0 (by decide +kernel)
  theorem end19_0_97 : Remainder graph19_0.1 s19_0_97 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x28,x33] [] sub19_0 (by decide +kernel)
  theorem end19_0_98 : Remainder graph19_0.1 s19_0_98 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x21,x22,x23,x33,x40,x48,x56,x60] [812288382310015891907171258892331] sub19_0 (by decide +kernel)
  theorem end19_0_99 : Remainder graph19_0.1 s19_0_99 19 reps19_0 :=
    close reps19_0 [x22] [] sub19_0 (by decide +kernel)
  theorem end19_0_100 : Remainder graph19_0.1 s19_0_100 19 reps19_0 :=
    close reps19_0 [x22,x21,x37] [] sub19_0 (by decide +kernel)
  theorem end19_0_101 : Remainder graph19_0.1 s19_0_101 19 reps19_0 :=
    close reps19_0 [x29] [] sub19_0 (by decide +kernel)
  theorem end19_0_102 : Remainder graph19_0.1 s19_0_102 19 reps19_0 :=
    close reps19_0 [x22] [] sub19_0 (by decide +kernel)
  theorem end19_0_103 : Remainder graph19_0.1 s19_0_103 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x23,x36] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_104 : Remainder graph19_0.1 s19_0_104 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x23,x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_105 : Remainder graph19_0.1 s19_0_105 19 reps19_0 :=
    close reps19_0 [x22] [] sub19_0 (by decide +kernel)
  theorem end19_0_106 : Remainder graph19_0.1 s19_0_106 19 reps19_0 :=
    close reps19_0 [x22] [] sub19_0 (by decide +kernel)
  theorem end19_0_107 : Remainder graph19_0.1 s19_0_107 19 reps19_0 :=
    close reps19_0 [x37] [] sub19_0 (by decide +kernel)
  theorem end19_0_108 : Remainder graph19_0.1 s19_0_108 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x14,x21,x22,x23,x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_109 : Remainder graph19_0.1 s19_0_109 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x27,x30,x33,x34,x40,x46,x47,x57,x60] [943518773620019170780965842976796, 870066834711028456426440271331342] sub19_0 (by decide +kernel)
  theorem end19_0_110 : Remainder graph19_0.1 s19_0_110 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x27,x28,x30,x33,x38,x42,x46,x47,x48,x56] [870066834711028456426440271331340] sub19_0 (by decide +kernel)
  theorem end19_0_111 : Remainder graph19_0.1 s19_0_111 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x27,x28,x30,x33,x38,x46,x48,x56,x60] [943518773620019170780965842976812, 812288382310015891907171258892311] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_112 : Remainder graph19_0.1 s19_0_112 19 reps19_0 :=
    close reps19_0 [x22] [] sub19_0 (by decide +kernel)
  theorem end19_0_113 : Remainder graph19_0.1 s19_0_113 19 reps19_0 :=
    close reps19_0 [x44] [] sub19_0 (by decide +kernel)
  theorem end19_0_114 : Remainder graph19_0.1 s19_0_114 19 reps19_0 :=
    close reps19_0 [x22] [] sub19_0 (by decide +kernel)
  theorem end19_0_115 : Remainder graph19_0.1 s19_0_115 19 reps19_0 :=
    close reps19_0 [x22,x27,x30,x37] [] sub19_0 (by decide +kernel)
  theorem end19_0_116 : Remainder graph19_0.1 s19_0_116 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x27,x28,x30,x33,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_117 : Remainder graph19_0.1 s19_0_117 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x27,x28,x30,x34,x36,x38,x48,x56,x57] [943518773620019170780965842976801] sub19_0 (by decide +kernel)
  theorem end19_0_118 : Remainder graph19_0.1 s19_0_118 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x27,x30,x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_119 : Remainder graph19_0.1 s19_0_119 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x27,x28,x33,x34,x36,x38,x40,x42] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_120 : Remainder graph19_0.1 s19_0_120 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x27,x28,x33,x38,x40,x42,x46,x60] [58380354371573060505432616255527] sub19_0 (by decide +kernel)
  theorem end19_0_121 : Remainder graph19_0.1 s19_0_121 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x22,x27,x28,x33,x34,x40,x46,x47] [943518773620019170780965842976799] sub19_0 (by decide +kernel)
  theorem end19_0_122 : Remainder graph19_0.1 s19_0_122 19 reps19_0 :=
    close reps19_0 [x21,x11,x12,x13,x14,x17,x23,x27,x30,x33,x34,x38,x42] [] sub19_0 (by decide +kernel)
  theorem end19_0_123 : Remainder graph19_0.1 s19_0_123 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x23,x27,x28,x30,x33,x34,x38,x40,x42,x46,x56,x60] [51185524019042823215471835660306, 58670032358917443020618756702223, 943518773620019170780965842976816] sub19_0 (by decide +kernel)
  theorem end19_0_124 : Remainder graph19_0.1 s19_0_124 19 reps19_0 :=
    close reps19_0 [x21,x11,x12,x13,x14,x17,x23,x27,x28,x30,x33,x34,x38,x40,x42,x47,x56,x57] [58670032358917443020618756702222, 895111450022028611887406619721757, 58670032358917443020618756702221, 943518773620019170780965842976807] sub19_0 (by decide +kernel)
  theorem end19_0_125 : Remainder graph19_0.1 s19_0_125 19 reps19_0 :=
    close reps19_0 [x37] [] sub19_0 (by decide +kernel)
  theorem end19_0_126 : Remainder graph19_0.1 s19_0_126 19 reps19_0 :=
    close reps19_0 [x37,x27,x33,x38,x44,x47,x56] [893209974235023062951820610142234] sub19_0 (by decide +kernel)
  theorem end19_0_127 : Remainder graph19_0.1 s19_0_127 19 reps19_0 :=
    close reps19_0 [x37] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_128 : Remainder graph19_0.1 s19_0_128 19 reps19_0 :=
    close reps19_0 [x23,x29,x30,x37,x33,x40,x47,x60] [56256049350932830862574543618074] sub19_0 (by decide +kernel)
  theorem end19_0_129 : Remainder graph19_0.1 s19_0_129 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x21,x23,x27,x28,x33,x38,x40,x47,x56] [893209974235023062951820610142235] sub19_0 (by decide +kernel)
  theorem end19_0_130 : Remainder graph19_0.1 s19_0_130 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x21,x23,x27,x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_131 : Remainder graph19_0.1 s19_0_131 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x21,x23,x27,x28,x30,x34,x38,x40,x42,x46,x56,x60] [53086999806048371755233682833427, 943518773620019170780965842976815] sub19_0 (by decide +kernel)
  theorem end19_0_132 : Remainder graph19_0.1 s19_0_132 19 reps19_0 :=
    close reps19_0 [x28,x11,x12,x13,x14,x17,x22,x23,x27,x30,x33,x34,x36,x38,x40,x46,x57,x60] [893091131998335216143346484543493, 894992607785340765078932494123017, 870066834711028456426440271331366] sub19_0 (by decide +kernel)
  theorem end19_0_133 : Remainder graph19_0.1 s19_0_133 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x22,x23,x28,x30,x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_134 : Remainder graph19_0.1 s19_0_134 19 reps19_0 :=
    close reps19_0 [x28,x11,x12,x13,x14,x17,x22,x23,x27,x30,x33,x34,x36,x38,x40,x48,x56,x57] [894992607785340765078932494123011] sub19_0 (by decide +kernel)
  theorem end19_0_135 : Remainder graph19_0.1 s19_0_135 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x14,x22,x23,x27,x28,x30,x33,x34,x36,x38,x40] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_136 : Remainder graph19_0.1 s19_0_136 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x14,x22,x23,x27,x28,x30,x33,x34,x36,x38,x42,x46,x56,x57,x60] [53707207801812187613566218190858, 870066834711028456426440271331364] sub19_0 (by decide +kernel)
  theorem end19_0_137 : Remainder graph19_0.1 s19_0_137 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x22,x23,x27,x28,x30,x33,x34,x36,x38,x46,x56,x60] [53105568907744464492497566875679, 870066834711028456426440271331368] sub19_0 (by decide +kernel)
  theorem end19_0_138 : Remainder graph19_0.1 s19_0_138 19 reps19_0 :=
    close reps19_0 [x22,x23,x34,x37,x33,x44] [] sub19_0 (by decide +kernel)
  theorem end19_0_139 : Remainder graph19_0.1 s19_0_139 19 reps19_0 :=
    close reps19_0 [x37] [] sub19_0 (by decide +kernel)
  theorem end19_0_140 : Remainder graph19_0.1 s19_0_140 19 reps19_0 :=
    close reps19_0 [x37] [] sub19_0 (by decide +kernel)
  theorem end19_0_141 : Remainder graph19_0.1 s19_0_141 19 reps19_0 :=
    close reps19_0 [x62] [] sub19_0 (by decide +kernel)
  theorem end19_0_142 : Remainder graph19_0.1 s19_0_142 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x22,x23,x27,x28,x30,x33,x34,x36,x40,x42] [] sub19_0 (by decide +kernel)
  theorem end19_0_143 : Remainder graph19_0.1 s19_0_143 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x17,x22,x23,x27,x28,x33,x34,x40,x46,x47,x60] [943518773620019170780965842976800, 893091131998335216143346484543494] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_144 : Remainder graph19_0.1 s19_0_144 19 reps19_0 :=
    close reps19_0 [x19,x11,x12,x13,x14,x21,x22,x23,x27,x30,x33,x34,x40,x47,x56,x57,x60] [870066834711028456426440271331338, 943518773620019170780965842976797] sub19_0 (by decide +kernel)
  theorem end19_0_145 : Remainder graph19_0.1 s19_0_145 19 reps19_0 :=
    close reps19_0 [x19,x11,x12,x13,x14,x21,x22,x23,x27,x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_146 : Remainder graph19_0.1 s19_0_146 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x19,x21,x22,x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_147 : Remainder graph19_0.1 s19_0_147 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x19,x21,x23,x27,x34,x38,x40,x46,x47,x56,x57,x60] [943518773620019170780965842976792, 870066834711028456426440271331337] sub19_0 (by decide +kernel)
  theorem end19_0_148 : Remainder graph19_0.1 s19_0_148 19 reps19_0 :=
    close reps19_0 [x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_149 : Remainder graph19_0.1 s19_0_149 19 reps19_0 :=
    close reps19_0 [x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_150 : Remainder graph19_0.1 s19_0_150 19 reps19_0 :=
    close reps19_0 [x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_151 : Remainder graph19_0.1 s19_0_151 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x19,x21] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_152 : Remainder graph19_0.1 s19_0_152 19 reps19_0 :=
    close reps19_0 [x20,x11,x12,x13,x14,x21,x22,x23,x27,x33,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_153 : Remainder graph19_0.1 s19_0_153 19 reps19_0 :=
    close reps19_0 [x19,x11,x12,x13,x14,x21,x22,x23,x27,x30,x33,x34,x38,x40,x47,x56,x57,x60] [870066834711028456426440271331343, 943518773620019170780965842976788] sub19_0 (by decide +kernel)
  theorem end19_0_154 : Remainder graph19_0.1 s19_0_154 19 reps19_0 :=
    close reps19_0 [x19,x11,x12,x13,x14,x21,x22,x23,x27,x30,x33,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_155 : Remainder graph19_0.1 s19_0_155 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x19,x21,x22,x23,x27,x33,x40] [] sub19_0 (by decide +kernel)
  theorem end19_0_156 : Remainder graph19_0.1 s19_0_156 19 reps19_0 :=
    close reps19_0 [x19,x11,x12,x13,x14,x21,x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_157 : Remainder graph19_0.1 s19_0_157 19 reps19_0 :=
    close reps19_0 [x21] [] sub19_0 (by decide +kernel)
  theorem end19_0_158 : Remainder graph19_0.1 s19_0_158 19 reps19_0 :=
    close reps19_0 [x29,x22,x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_159 : Remainder graph19_0.1 s19_0_159 19 reps19_0 :=
    close reps19_0 [x21] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_160 : Remainder graph19_0.1 s19_0_160 19 reps19_0 :=
    close reps19_0 [x29] [] sub19_0 (by decide +kernel)
  theorem end19_0_161 : Remainder graph19_0.1 s19_0_161 19 reps19_0 :=
    close reps19_0 [x19,x11,x12,x13,x14,x21,x22,x23,x27,x33,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_162 : Remainder graph19_0.1 s19_0_162 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x19,x21,x23,x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_163 : Remainder graph19_0.1 s19_0_163 19 reps19_0 :=
    close reps19_0 [x19,x11,x12,x13,x14,x21,x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_164 : Remainder graph19_0.1 s19_0_164 19 reps19_0 :=
    close reps19_0 [x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_165 : Remainder graph19_0.1 s19_0_165 19 reps19_0 :=
    close reps19_0 [x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_166 : Remainder graph19_0.1 s19_0_166 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x19,x21,x22,x27,x28,x33,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_167 : Remainder graph19_0.1 s19_0_167 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x19,x21,x27,x33,x40] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_168 : Remainder graph19_0.1 s19_0_168 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x19,x21,x22,x27,x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_169 : Remainder graph19_0.1 s19_0_169 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x19,x21] [] sub19_0 (by decide +kernel)
  theorem end19_0_170 : Remainder graph19_0.1 s19_0_170 19 reps19_0 :=
    close reps19_0 [x20,x11,x12,x13,x14,x21,x23,x28,x33,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_171 : Remainder graph19_0.1 s19_0_171 19 reps19_0 :=
    close reps19_0 [x19,x11,x12,x13,x14,x21,x23,x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_172 : Remainder graph19_0.1 s19_0_172 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x19,x22,x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_173 : Remainder graph19_0.1 s19_0_173 19 reps19_0 :=
    close reps19_0 [x20,x11,x12,x13,x14,x22,x23,x27,x28,x30,x34,x47,x56,x57] [893399379087375672000412551118849] sub19_0 (by decide +kernel)
  theorem end19_0_174 : Remainder graph19_0.1 s19_0_174 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x19,x22,x23,x28,x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_175 : Remainder graph19_0.1 s19_0_175 19 reps19_0 :=
    close reps19_0 [x19,x11,x12,x13,x17,x21,x22,x23,x27,x30,x33,x34,x38,x46,x47,x57,x60] [870066834711028456426440271331336, 943518773620019170780965842976795] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_176 : Remainder graph19_0.1 s19_0_176 19 reps19_0 :=
    close reps19_0 [x19,x11,x12,x13,x17,x21,x22,x23,x27,x30,x33,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_177 : Remainder graph19_0.1 s19_0_177 19 reps19_0 :=
    close reps19_0 [x21] [] sub19_0 (by decide +kernel)
  theorem end19_0_178 : Remainder graph19_0.1 s19_0_178 19 reps19_0 :=
    close reps19_0 [x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_179 : Remainder graph19_0.1 s19_0_179 19 reps19_0 :=
    close reps19_0 [x21] [] sub19_0 (by decide +kernel)
  theorem end19_0_180 : Remainder graph19_0.1 s19_0_180 19 reps19_0 :=
    close reps19_0 [x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_181 : Remainder graph19_0.1 s19_0_181 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x17,x19,x21] [] sub19_0 (by decide +kernel)
  theorem end19_0_182 : Remainder graph19_0.1 s19_0_182 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x17,x19,x21,x22,x23,x27,x33,x34,x38,x47,x57] [893406806727168662846505356525570] sub19_0 (by decide +kernel)
  theorem end19_0_183 : Remainder graph19_0.1 s19_0_183 19 reps19_0 :=
    close reps19_0 [x19,x11,x12,x13,x17,x21,x22,x27,x30,x34] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_184 : Remainder graph19_0.1 s19_0_184 19 reps19_0 :=
    close reps19_0 [x19,x11,x12,x13,x17,x21,x22,x23,x27,x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_185 : Remainder graph19_0.1 s19_0_185 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x17,x21,x23,x30,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_186 : Remainder graph19_0.1 s19_0_186 19 reps19_0 :=
    close reps19_0 [x21] [] sub19_0 (by decide +kernel)
  theorem end19_0_187 : Remainder graph19_0.1 s19_0_187 19 reps19_0 :=
    close reps19_0 [x21] [] sub19_0 (by decide +kernel)
  theorem end19_0_188 : Remainder graph19_0.1 s19_0_188 19 reps19_0 :=
    close reps19_0 [x21,x23,x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_189 : Remainder graph19_0.1 s19_0_189 19 reps19_0 :=
    close reps19_0 [x29] [] sub19_0 (by decide +kernel)
  theorem end19_0_190 : Remainder graph19_0.1 s19_0_190 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x17,x19,x21,x22,x23,x27,x33,x34,x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_191 : Remainder graph19_0.1 s19_0_191 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x17,x19,x21,x22,x23,x27,x33] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_192 : Remainder graph19_0.1 s19_0_192 19 reps19_0 :=
    close reps19_0 [x29] [] sub19_0 (by decide +kernel)
  theorem end19_0_193 : Remainder graph19_0.1 s19_0_193 19 reps19_0 :=
    close reps19_0 [x21] [] sub19_0 (by decide +kernel)
  theorem end19_0_194 : Remainder graph19_0.1 s19_0_194 19 reps19_0 :=
    close reps19_0 [x21] [] sub19_0 (by decide +kernel)
  theorem end19_0_195 : Remainder graph19_0.1 s19_0_195 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x17,x19,x21,x22,x33] [] sub19_0 (by decide +kernel)
  theorem end19_0_196 : Remainder graph19_0.1 s19_0_196 19 reps19_0 :=
    close reps19_0 [x21] [] sub19_0 (by decide +kernel)
  theorem end19_0_197 : Remainder graph19_0.1 s19_0_197 19 reps19_0 :=
    close reps19_0 [x29,x22,x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_198 : Remainder graph19_0.1 s19_0_198 19 reps19_0 :=
    close reps19_0 [x21] [] sub19_0 (by decide +kernel)
  theorem end19_0_199 : Remainder graph19_0.1 s19_0_199 19 reps19_0 :=
    close reps19_0 [x29] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_200 : Remainder graph19_0.1 s19_0_200 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x17,x21] [] sub19_0 (by decide +kernel)
  theorem end19_0_201 : Remainder graph19_0.1 s19_0_201 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x17,x21,x23,x27,x28,x30,x33,x34] [] sub19_0 (by decide +kernel)
  theorem end19_0_202 : Remainder graph19_0.1 s19_0_202 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x17,x21,x23,x27,x28,x30,x34,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_203 : Remainder graph19_0.1 s19_0_203 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x17,x21,x23,x27,x28,x30,x33,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_204 : Remainder graph19_0.1 s19_0_204 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x17,x19,x22,x23,x27,x28,x30,x33,x34,x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_205 : Remainder graph19_0.1 s19_0_205 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x17,x19,x22,x23,x27,x28,x30,x33,x34,x38,x40,x46,x47,x57] [943518773620019170780965842976772, 893406806727168662846505356525568] sub19_0 (by decide +kernel)
  theorem end19_0_206 : Remainder graph19_0.1 s19_0_206 19 reps19_0 :=
    close reps19_0 [x20,x11,x12,x14,x17,x21,x22,x23,x27,x30,x33,x34] [] sub19_0 (by decide +kernel)
  theorem end19_0_207 : Remainder graph19_0.1 s19_0_207 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x17,x19,x21,x22,x23,x27,x30,x33,x34,x38,x40,x42,x46,x48,x60] [811775875089036835017899653890062] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_208 : Remainder graph19_0.1 s19_0_208 19 reps19_0 :=
    close reps19_0 [x20,x11,x12,x14,x17,x21,x22,x23,x27,x30,x33,x34,x38,x40,x47] [] sub19_0 (by decide +kernel)
  theorem end19_0_209 : Remainder graph19_0.1 s19_0_209 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x17,x19,x21,x22,x23,x27,x30,x33,x38,x40,x42,x46,x47,x56,x60] [870066834711028456426440271331328, 870066834711028456426440271331329, 870066834711028456426440271331331, 870066834711028456426440271331339] sub19_0 (by decide +kernel)
  theorem end19_0_210 : Remainder graph19_0.1 s19_0_210 19 reps19_0 :=
    close reps19_0 [x49] [] sub19_0 (by decide +kernel)
  theorem end19_0_211 : Remainder graph19_0.1 s19_0_211 19 reps19_0 :=
    close reps19_0 [x49] [] sub19_0 (by decide +kernel)
  theorem end19_0_212 : Remainder graph19_0.1 s19_0_212 19 reps19_0 :=
    close reps19_0 [x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_213 : Remainder graph19_0.1 s19_0_213 19 reps19_0 :=
    close reps19_0 [x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_214 : Remainder graph19_0.1 s19_0_214 19 reps19_0 :=
    close reps19_0 [x20,x11,x12,x14,x21,x22,x23,x27,x30,x33,x34,x42] [] sub19_0 (by decide +kernel)
  theorem end19_0_215 : Remainder graph19_0.1 s19_0_215 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x17,x19,x21,x22,x23,x27,x30,x33,x34,x38,x40,x42,x46,x56,x60] [895148588225420783706000666820628, 870066834711028456426440271331347] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_216 : Remainder graph19_0.1 s19_0_216 19 reps19_0 :=
    close reps19_0 [x20,x11,x12,x14,x21,x22,x23,x27,x30,x33,x34,x38,x40,x42,x47,x57] [870066834711028456426440271331358] sub19_0 (by decide +kernel)
  theorem end19_0_217 : Remainder graph19_0.1 s19_0_217 19 reps19_0 :=
    close reps19_0 [x21,x23,x37,x49] [] sub19_0 (by decide +kernel)
  theorem end19_0_218 : Remainder graph19_0.1 s19_0_218 19 reps19_0 :=
    close reps19_0 [x21,x29] [] sub19_0 (by decide +kernel)
  theorem end19_0_219 : Remainder graph19_0.1 s19_0_219 19 reps19_0 :=
    close reps19_0 [x27,x21,x30,x47,x49,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_220 : Remainder graph19_0.1 s19_0_220 19 reps19_0 :=
    close reps19_0 [x29,x23,x36,x37] [] sub19_0 (by decide +kernel)
  theorem end19_0_221 : Remainder graph19_0.1 s19_0_221 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x17,x19,x21,x23,x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_222 : Remainder graph19_0.1 s19_0_222 19 reps19_0 :=
    close reps19_0 [x21,x23,x34,x38,x62,x58,x44] [870066834711028456426440271331350] sub19_0 (by decide +kernel)
  theorem end19_0_223 : Remainder graph19_0.1 s19_0_223 19 reps19_0 :=
    close reps19_0 [x23,x21,x30,x47,x62,x58,x44] [943518773620019170780965842976790] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_224 : Remainder graph19_0.1 s19_0_224 19 reps19_0 :=
    close reps19_0 [x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_225 : Remainder graph19_0.1 s19_0_225 19 reps19_0 :=
    close reps19_0 [x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_226 : Remainder graph19_0.1 s19_0_226 19 reps19_0 :=
    close reps19_0 [x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_227 : Remainder graph19_0.1 s19_0_227 19 reps19_0 :=
    close reps19_0 [x21,x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_228 : Remainder graph19_0.1 s19_0_228 19 reps19_0 :=
    close reps19_0 [x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_229 : Remainder graph19_0.1 s19_0_229 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x17,x19,x21,x22,x27,x28,x30,x33,x34,x38,x40,x42,x46,x47,x48,x56,x60] [870066834711028456426440271331349, 870066834711028456426440271331346, 51066681782354976011173547655188] sub19_0 (by decide +kernel)
  theorem end19_0_230 : Remainder graph19_0.1 s19_0_230 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x17,x19,x21,x22,x27,x28,x30,x38] [] sub19_0 (by decide +kernel)
  theorem end19_0_231 : Remainder graph19_0.1 s19_0_231 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x17,x19,x21,x27,x33,x38,x40,x42,x46,x47,x56,x60] [811657032852348987813601365884941, 870066834711028456426440271331345] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_232 : Remainder graph19_0.1 s19_0_232 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x17,x19,x21,x22,x27,x28,x30,x33,x34,x38,x40,x42] [] sub19_0 (by decide +kernel)
  theorem end19_0_233 : Remainder graph19_0.1 s19_0_233 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x17,x19,x22,x23,x27,x28,x30,x33,x34,x38,x40,x42] [] sub19_0 (by decide +kernel)
  theorem end19_0_234 : Remainder graph19_0.1 s19_0_234 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x17,x19,x22,x23,x27,x28,x30,x33,x34,x38,x42] [] sub19_0 (by decide +kernel)
  theorem end19_0_235 : Remainder graph19_0.1 s19_0_235 19 reps19_0 :=
    close reps19_0 [x19,x11,x13,x14,x17,x21,x22,x23,x27,x33,x34,x38,x40,x47,x57,x60] [870066834711028456426440271331335, 870066834711028456426440271331333, 943518773620019170780965842976793] sub19_0 (by decide +kernel)
  theorem end19_0_236 : Remainder graph19_0.1 s19_0_236 19 reps19_0 :=
    close reps19_0 [x13,x11,x14,x17,x19,x21,x23,x30,x33,x34,x36,x40] [] sub19_0 (by decide +kernel)
  theorem end19_0_237 : Remainder graph19_0.1 s19_0_237 19 reps19_0 :=
    close reps19_0 [x23,x22,x40,x49,x61,x62,x37] [870066834711028456426440271331334] sub19_0 (by decide +kernel)
  theorem end19_0_238 : Remainder graph19_0.1 s19_0_238 19 reps19_0 :=
    close reps19_0 [x28,x22,x30,x47,x49,x62,x59] [943518773620019170780965842976774] sub19_0 (by decide +kernel)
  theorem end19_0_239 : Remainder graph19_0.1 s19_0_239 19 reps19_0 :=
    close reps19_0 [x23,x28,x44,x30,x40,x47] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_240 : Remainder graph19_0.1 s19_0_240 19 reps19_0 :=
    close reps19_0 [x13,x11,x14,x17,x19,x21,x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_241 : Remainder graph19_0.1 s19_0_241 19 reps19_0 :=
    close reps19_0 [x13,x11,x14,x17,x21,x23,x30,x33,x34,x36,x38,x40] [] sub19_0 (by decide +kernel)
  theorem end19_0_242 : Remainder graph19_0.1 s19_0_242 19 reps19_0 :=
    close reps19_0 [x13,x11,x14,x17,x19,x21,x22,x27,x30,x33,x34,x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_243 : Remainder graph19_0.1 s19_0_243 19 reps19_0 :=
    close reps19_0 [x29,x22,x30,x47,x49,x62] [] sub19_0 (by decide +kernel)
  theorem end19_0_244 : Remainder graph19_0.1 s19_0_244 19 reps19_0 :=
    close reps19_0 [x23,x29,x44,x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_245 : Remainder graph19_0.1 s19_0_245 19 reps19_0 :=
    close reps19_0 [x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_246 : Remainder graph19_0.1 s19_0_246 19 reps19_0 :=
    close reps19_0 [x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_247 : Remainder graph19_0.1 s19_0_247 19 reps19_0 :=
    close reps19_0 [x13,x11,x14,x17,x19,x21,x22,x27,x30,x33,x34,x36] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_248 : Remainder graph19_0.1 s19_0_248 19 reps19_0 :=
    close reps19_0 [x13,x11,x14,x17,x21,x23,x27,x30,x33,x34,x38,x40] [] sub19_0 (by decide +kernel)
  theorem end19_0_249 : Remainder graph19_0.1 s19_0_249 19 reps19_0 :=
    close reps19_0 [x34,x30,x40] [] sub19_0 (by decide +kernel)
  theorem end19_0_250 : Remainder graph19_0.1 s19_0_250 19 reps19_0 :=
    close reps19_0 [x40,x36,x22,x47,x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_251 : Remainder graph19_0.1 s19_0_251 19 reps19_0 :=
    close reps19_0 [x34,x36,x44,x22,x40,x47,x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_252 : Remainder graph19_0.1 s19_0_252 19 reps19_0 :=
    close reps19_0 [x13,x12,x14,x17,x19,x21,x22,x23,x27,x28,x33,x40] [] sub19_0 (by decide +kernel)
  theorem end19_0_253 : Remainder graph19_0.1 s19_0_253 19 reps19_0 :=
    close reps19_0 [x40,x37,x22,x47,x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_254 : Remainder graph19_0.1 s19_0_254 19 reps19_0 :=
    close reps19_0 [x40,x36,x22,x47,x23] [] sub19_0 (by decide +kernel)
  theorem end19_0_255 : Remainder graph19_0.1 s19_0_255 19 reps19_0 :=
    close reps19_0 [x40,x37,x22,x47,x23] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_256 : Remainder graph19_0.1 s19_0_256 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x21,x22,x25,x27,x30,x31,x40,x47,x48,x56,x57,x60] [814178716635118352607519910821903, 812269813208319806492654497333295] sub19_0 (by decide +kernel)
  theorem end19_0_257 : Remainder graph19_0.1 s19_0_257 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x21,x22,x25,x30,x31,x42,x46,x56,x57,x60] [814178716635118352607519910821918, 895148588225420783706000666820648] sub19_0 (by decide +kernel)
  theorem end19_0_258 : Remainder graph19_0.1 s19_0_258 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x21,x25] [] sub19_0 (by decide +kernel)
  theorem end19_0_259 : Remainder graph19_0.1 s19_0_259 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x21,x22,x25,x27,x30,x34] [] sub19_0 (by decide +kernel)
  theorem end19_0_260 : Remainder graph19_0.1 s19_0_260 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x21,x22,x25,x30,x34] [] sub19_0 (by decide +kernel)
  theorem end19_0_261 : Remainder graph19_0.1 s19_0_261 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x21,x22,x25,x27,x31,x34,x36,x40,x42] [] sub19_0 (by decide +kernel)
  theorem end19_0_262 : Remainder graph19_0.1 s19_0_262 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x21,x22,x25,x27,x31,x34,x40,x42] [] sub19_0 (by decide +kernel)
  theorem end19_0_263 : Remainder graph19_0.1 s19_0_263 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x21,x22,x25,x27,x31,x34,x36,x40,x42] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_264 : Remainder graph19_0.1 s19_0_264 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x14,x21,x22,x25,x30,x31,x42,x46,x56,x60] [51698031240021880104743440662564] sub19_0 (by decide +kernel)
  theorem end19_0_265 : Remainder graph19_0.1 s19_0_265 19 reps19_0 :=
    close reps19_0 [x31] [] sub19_0 (by decide +kernel)
  theorem end19_0_266 : Remainder graph19_0.1 s19_0_266 19 reps19_0 :=
    close reps19_0 [x31] [] sub19_0 (by decide +kernel)
  theorem end19_0_267 : Remainder graph19_0.1 s19_0_267 19 reps19_0 :=
    close reps19_0 [x21,x28,x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_268 : Remainder graph19_0.1 s19_0_268 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x21,x22,x25,x30,x38,x42,x46,x56,x57,x60] [51698031240021880104743440662566, 56144634754037980837555659522097] sub19_0 (by decide +kernel)
  theorem end19_0_269 : Remainder graph19_0.1 s19_0_269 19 reps19_0 :=
    close reps19_0 [x21,x22,x31,x42,x46,x61,x56] [892786598731404853321359419670560] sub19_0 (by decide +kernel)
  theorem end19_0_270 : Remainder graph19_0.1 s19_0_270 19 reps19_0 :=
    close reps19_0 [x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_271 : Remainder graph19_0.1 s19_0_271 19 reps19_0 :=
    close reps19_0 [x28,x25,x30,x40,x47,x49,x60] [894806916755098249065419554848818] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_272 : Remainder graph19_0.1 s19_0_272 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x14,x21,x22,x25,x30,x36,x38,x46,x57,x60] [893120842561934390782661127733260] sub19_0 (by decide +kernel)
  theorem end19_0_273 : Remainder graph19_0.1 s19_0_273 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x25,x28,x31,x34,x36,x38,x40,x42,x47,x57] [58046110541043529377317506695210] sub19_0 (by decide +kernel)
  theorem end19_0_274 : Remainder graph19_0.1 s19_0_274 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x25,x28,x31,x34,x38,x40,x42,x46,x48,x56,x60] [58046110541043529377317506695209, 892786598731404853321359419670559] sub19_0 (by decide +kernel)
  theorem end19_0_275 : Remainder graph19_0.1 s19_0_275 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x25,x31,x42,x47,x56,x57] [892805167833100939725436705210387] sub19_0 (by decide +kernel)
  theorem end19_0_276 : Remainder graph19_0.1 s19_0_276 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x14,x21,x22,x27,x30,x31,x40,x46,x56,x60] [895319423976077312683701920759855] sub19_0 (by decide +kernel)
  theorem end19_0_277 : Remainder graph19_0.1 s19_0_277 19 reps19_0 :=
    close reps19_0 [x31] [] sub19_0 (by decide +kernel)
  theorem end19_0_278 : Remainder graph19_0.1 s19_0_278 19 reps19_0 :=
    close reps19_0 [x31] [] sub19_0 (by decide +kernel)
  theorem end19_0_279 : Remainder graph19_0.1 s19_0_279 19 reps19_0 :=
    close reps19_0 [x21,x28,x30] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_280 : Remainder graph19_0.1 s19_0_280 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x21,x22,x27,x30,x38,x40,x46,x47,x56,x57,x60] [867894250038374617119195643772982, 56263476990725828041853947527212] sub19_0 (by decide +kernel)
  theorem end19_0_281 : Remainder graph19_0.1 s19_0_281 19 reps19_0 :=
    close reps19_0 [x21,x22,x31,x40,x46,x61,x60] [943834448348852621442366103093304] sub19_0 (by decide +kernel)
  theorem end19_0_282 : Remainder graph19_0.1 s19_0_282 19 reps19_0 :=
    close reps19_0 [x28] [] sub19_0 (by decide +kernel)
  theorem end19_0_283 : Remainder graph19_0.1 s19_0_283 19 reps19_0 :=
    close reps19_0 [x28,x27,x30,x40,x47,x49,x56] [893425375828864747865197955678253] sub19_0 (by decide +kernel)
  theorem end19_0_284 : Remainder graph19_0.1 s19_0_284 19 reps19_0 :=
    close reps19_0 [x17,x11,x12,x13,x14,x21,x22,x27,x30,x36,x38,x47,x56,x57] [813981884142972746379648565936167] sub19_0 (by decide +kernel)
  theorem end19_0_285 : Remainder graph19_0.1 s19_0_285 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x27,x28,x31,x34,x36,x38,x40,x42,x46,x57] [867894250038374617119195643772981] sub19_0 (by decide +kernel)
  theorem end19_0_286 : Remainder graph19_0.1 s19_0_286 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x27,x31,x40,x46,x57,x60] [814297558871806199415994036420654] sub19_0 (by decide +kernel)
  theorem end19_0_287 : Remainder graph19_0.1 s19_0_287 19 reps19_0 :=
    close reps19_0 [x13,x11,x12,x14,x17,x21,x22,x27,x28,x31,x34,x38,x40,x42,x46,x56,x60] [893425375828864747865197955678256, 867578575309541166457795383656503] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_288 : Remainder graph19_0.1 s19_0_288 19 reps19_0 :=
    close reps19_0 [x31] [] sub19_0 (by decide +kernel)
  theorem end19_0_289 : Remainder graph19_0.1 s19_0_289 19 reps19_0 :=
    close reps19_0 [x31] [] sub19_0 (by decide +kernel)
  theorem end19_0_290 : Remainder graph19_0.1 s19_0_290 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x21,x25,x27,x30,x31] [] sub19_0 (by decide +kernel)
  theorem end19_0_291 : Remainder graph19_0.1 s19_0_291 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x21,x25,x27,x28,x30,x34,x38,x40,x42,x46,x48,x56] [58164952777731376581615794700316] sub19_0 (by decide +kernel)
  theorem end19_0_292 : Remainder graph19_0.1 s19_0_292 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x21,x25] [] sub19_0 (by decide +kernel)
  theorem end19_0_293 : Remainder graph19_0.1 s19_0_293 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x21,x25,x27,x28,x30,x34,x38,x40,x42,x46,x48,x60] [893544218065552595069496243683374] sub19_0 (by decide +kernel)
  theorem end19_0_294 : Remainder graph19_0.1 s19_0_294 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x22,x25,x27,x28,x30,x31,x34,x40,x46,x60] [56560582617863193288737446084661] sub19_0 (by decide +kernel)
  theorem end19_0_295 : Remainder graph19_0.1 s19_0_295 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x22,x25,x27,x28,x30,x31,x34,x36,x38,x40,x47,x48,x56,x57] [812388655445007653301128622932016, 892805167833100939725436705210386] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_296 : Remainder graph19_0.1 s19_0_296 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x22,x25,x27,x28,x30,x31,x34,x42,x46,x56] [51816873476709727309041728667685] sub19_0 (by decide +kernel)
  theorem end19_0_297 : Remainder graph19_0.1 s19_0_297 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x22,x25,x27,x28,x30,x31,x34,x36,x38,x42,x46,x56,x57,x60] [895029745988732930168515780313104, 814297558871806199415994036420630] sub19_0 (by decide +kernel)
  theorem end19_0_298 : Remainder graph19_0.1 s19_0_298 19 reps19_0 :=
    close reps19_0 [x31,x22,x25,x27,x34,x40,x42] [] sub19_0 (by decide +kernel)
  theorem end19_0_299 : Remainder graph19_0.1 s19_0_299 19 reps19_0 :=
    close reps19_0 [x31] [] sub19_0 (by decide +kernel)
  theorem end19_0_300 : Remainder graph19_0.1 s19_0_300 19 reps19_0 :=
    close reps19_0 [x31] [] sub19_0 (by decide +kernel)
  theorem end19_0_301 : Remainder graph19_0.1 s19_0_301 19 reps19_0 :=
    close reps19_0 [x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_302 : Remainder graph19_0.1 s19_0_302 19 reps19_0 :=
    close reps19_0 [x11,x12,x13,x14,x17,x22,x25,x27,x30,x31,x34,x40,x42] [] sub19_0 (by decide +kernel)
  theorem end19_0_303 : Remainder graph19_0.1 s19_0_303 19 reps19_0 :=
    close reps19_0 [x31,x22,x25,x27,x34,x40,x42] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_304 : Remainder graph19_0.1 s19_0_304 19 reps19_0 :=
    close reps19_0 [x31] [] sub19_0 (by decide +kernel)
  theorem end19_0_305 : Remainder graph19_0.1 s19_0_305 19 reps19_0 :=
    close reps19_0 [x31] [] sub19_0 (by decide +kernel)
  theorem end19_0_306 : Remainder graph19_0.1 s19_0_306 19 reps19_0 :=
    close reps19_0 [x36] [] sub19_0 (by decide +kernel)
  theorem end19_0_307 : Remainder graph19_0.1 s19_0_307 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x19,x21] [] sub19_0 (by decide +kernel)
  theorem end19_0_308 : Remainder graph19_0.1 s19_0_308 19 reps19_0 :=
    close reps19_0 [x14,x11,x12,x13,x19,x21,x25] [] sub19_0 (by decide +kernel)
  theorem end19_0_309 : Remainder graph19_0.1 s19_0_309 19 reps19_0 :=
    close reps19_0 [x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_310 : Remainder graph19_0.1 s19_0_310 19 reps19_0 :=
    close reps19_0 [x30] [] sub19_0 (by decide +kernel)
  theorem end19_0_311 : Remainder graph19_0.1 s19_0_311 19 reps19_0 :=
    close reps19_0 [x21] [] sub19_0 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_0_312 : Remainder graph19_0.1 s19_0_312 19 reps19_0 :=
    close reps19_0 [x21] [] sub19_0 (by decide +kernel)
  theorem end19_0_313 : Remainder graph19_0.1 s19_0_313 19 reps19_0 :=
    close reps19_0 [x21] [] sub19_0 (by decide +kernel)
  theorem end19_0_314 : Remainder graph19_0.1 s19_0_314 19 reps19_0 :=
    close reps19_0 [x37] [] sub19_0 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_0_0 : Remainder graph19_0.1 s19_0_315 19 reps19_0 := by
    apply branch19_0_0
    unfold kids19_0_0
    exact List.forall_mem_cons.mpr ⟨end19_0_9,List.forall_mem_cons.mpr ⟨end19_0_10,List.forall_mem_cons.mpr ⟨end19_0_11,(by simp)⟩⟩⟩
  private theorem joined19_0_1 : Remainder graph19_0.1 s19_0_316 19 reps19_0 := by
    apply branch19_0_1
    unfold kids19_0_1
    exact List.forall_mem_cons.mpr ⟨end19_0_14,List.forall_mem_cons.mpr ⟨end19_0_15,List.forall_mem_cons.mpr ⟨end19_0_16,List.forall_mem_cons.mpr ⟨end19_0_17,(by simp)⟩⟩⟩⟩
  private theorem joined19_0_2 : Remainder graph19_0.1 s19_0_317 19 reps19_0 := by
    apply branch19_0_2
    unfold kids19_0_2
    exact List.forall_mem_cons.mpr ⟨end19_0_19,List.forall_mem_cons.mpr ⟨end19_0_20,List.forall_mem_cons.mpr ⟨end19_0_21,(by simp)⟩⟩⟩
  private theorem joined19_0_3 : Remainder graph19_0.1 s19_0_318 19 reps19_0 := by
    apply branch19_0_3
    unfold kids19_0_3
    exact List.forall_mem_cons.mpr ⟨end19_0_26,List.forall_mem_cons.mpr ⟨end19_0_27,List.forall_mem_cons.mpr ⟨end19_0_28,List.forall_mem_cons.mpr ⟨end19_0_29,(by simp)⟩⟩⟩⟩
  private theorem joined19_0_4 : Remainder graph19_0.1 s19_0_319 19 reps19_0 := by
    apply branch19_0_4
    unfold kids19_0_4
    exact (by simp)
  private theorem joined19_0_5 : Remainder graph19_0.1 s19_0_320 19 reps19_0 := by
    apply branch19_0_5
    unfold kids19_0_5
    exact (by simp)
  private theorem joined19_0_6 : Remainder graph19_0.1 s19_0_321 19 reps19_0 := by
    apply branch19_0_6
    unfold kids19_0_6
    exact List.forall_mem_cons.mpr ⟨end19_0_0,List.forall_mem_cons.mpr ⟨end19_0_1,List.forall_mem_cons.mpr ⟨end19_0_2,List.forall_mem_cons.mpr ⟨end19_0_3,List.forall_mem_cons.mpr ⟨end19_0_4,List.forall_mem_cons.mpr ⟨end19_0_5,List.forall_mem_cons.mpr ⟨end19_0_6,List.forall_mem_cons.mpr ⟨end19_0_7,List.forall_mem_cons.mpr ⟨end19_0_8,List.forall_mem_cons.mpr ⟨joined19_0_0,List.forall_mem_cons.mpr ⟨end19_0_12,List.forall_mem_cons.mpr ⟨end19_0_13,List.forall_mem_cons.mpr ⟨joined19_0_1,List.forall_mem_cons.mpr ⟨end19_0_18,List.forall_mem_cons.mpr ⟨joined19_0_2,List.forall_mem_cons.mpr ⟨end19_0_22,List.forall_mem_cons.mpr ⟨end19_0_23,List.forall_mem_cons.mpr ⟨end19_0_24,List.forall_mem_cons.mpr ⟨end19_0_25,List.forall_mem_cons.mpr ⟨joined19_0_3,List.forall_mem_cons.mpr ⟨end19_0_30,List.forall_mem_cons.mpr ⟨end19_0_31,List.forall_mem_cons.mpr ⟨end19_0_32,List.forall_mem_cons.mpr ⟨end19_0_33,List.forall_mem_cons.mpr ⟨end19_0_34,List.forall_mem_cons.mpr ⟨end19_0_35,List.forall_mem_cons.mpr ⟨joined19_0_4,List.forall_mem_cons.mpr ⟨joined19_0_5,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined19_0_7 : Remainder graph19_0.1 s19_0_322 19 reps19_0 := by
    apply branch19_0_7
    unfold kids19_0_7
    exact List.forall_mem_cons.mpr ⟨end19_0_47,List.forall_mem_cons.mpr ⟨end19_0_48,List.forall_mem_cons.mpr ⟨end19_0_49,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_0_8 : Remainder graph19_0.1 s19_0_323 19 reps19_0 := by
    apply branch19_0_8
    unfold kids19_0_8
    exact List.forall_mem_cons.mpr ⟨end19_0_52,List.forall_mem_cons.mpr ⟨end19_0_53,List.forall_mem_cons.mpr ⟨end19_0_54,(by simp)⟩⟩⟩
  private theorem joined19_0_9 : Remainder graph19_0.1 s19_0_324 19 reps19_0 := by
    apply branch19_0_9
    unfold kids19_0_9
    exact List.forall_mem_cons.mpr ⟨end19_0_58,List.forall_mem_cons.mpr ⟨end19_0_59,List.forall_mem_cons.mpr ⟨end19_0_60,(by simp)⟩⟩⟩
  private theorem joined19_0_10 : Remainder graph19_0.1 s19_0_325 19 reps19_0 := by
    apply branch19_0_10
    unfold kids19_0_10
    exact List.forall_mem_cons.mpr ⟨end19_0_70,List.forall_mem_cons.mpr ⟨end19_0_71,List.forall_mem_cons.mpr ⟨end19_0_72,(by simp)⟩⟩⟩
  private theorem joined19_0_11 : Remainder graph19_0.1 s19_0_326 19 reps19_0 := by
    apply branch19_0_11
    unfold kids19_0_11
    exact List.forall_mem_cons.mpr ⟨end19_0_82,List.forall_mem_cons.mpr ⟨end19_0_83,List.forall_mem_cons.mpr ⟨end19_0_84,List.forall_mem_cons.mpr ⟨end19_0_85,(by simp)⟩⟩⟩⟩
  private theorem joined19_0_12 : Remainder graph19_0.1 s19_0_327 19 reps19_0 := by
    apply branch19_0_12
    unfold kids19_0_12
    exact List.forall_mem_cons.mpr ⟨end19_0_99,List.forall_mem_cons.mpr ⟨end19_0_100,List.forall_mem_cons.mpr ⟨end19_0_101,List.forall_mem_cons.mpr ⟨end19_0_102,(by simp)⟩⟩⟩⟩
  private theorem joined19_0_13 : Remainder graph19_0.1 s19_0_328 19 reps19_0 := by
    apply branch19_0_13
    unfold kids19_0_13
    exact List.forall_mem_cons.mpr ⟨end19_0_105,List.forall_mem_cons.mpr ⟨end19_0_106,List.forall_mem_cons.mpr ⟨end19_0_107,(by simp)⟩⟩⟩
  private theorem joined19_0_14 : Remainder graph19_0.1 s19_0_329 19 reps19_0 := by
    apply branch19_0_14
    unfold kids19_0_14
    exact List.forall_mem_cons.mpr ⟨end19_0_112,List.forall_mem_cons.mpr ⟨end19_0_113,List.forall_mem_cons.mpr ⟨end19_0_114,List.forall_mem_cons.mpr ⟨end19_0_115,(by simp)⟩⟩⟩⟩
  private theorem joined19_0_15 : Remainder graph19_0.1 s19_0_330 19 reps19_0 := by
    apply branch19_0_15
    unfold kids19_0_15
    exact List.forall_mem_cons.mpr ⟨end19_0_125,List.forall_mem_cons.mpr ⟨end19_0_126,List.forall_mem_cons.mpr ⟨end19_0_127,List.forall_mem_cons.mpr ⟨end19_0_128,(by simp)⟩⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_0_16 : Remainder graph19_0.1 s19_0_331 19 reps19_0 := by
    apply branch19_0_16
    unfold kids19_0_16
    exact List.forall_mem_cons.mpr ⟨end19_0_138,List.forall_mem_cons.mpr ⟨end19_0_139,List.forall_mem_cons.mpr ⟨end19_0_140,List.forall_mem_cons.mpr ⟨end19_0_141,(by simp)⟩⟩⟩⟩
  private theorem joined19_0_17 : Remainder graph19_0.1 s19_0_332 19 reps19_0 := by
    apply branch19_0_17
    unfold kids19_0_17
    exact List.forall_mem_cons.mpr ⟨end19_0_148,List.forall_mem_cons.mpr ⟨end19_0_149,List.forall_mem_cons.mpr ⟨end19_0_150,(by simp)⟩⟩⟩
  private theorem joined19_0_18 : Remainder graph19_0.1 s19_0_333 19 reps19_0 := by
    apply branch19_0_18
    unfold kids19_0_18
    exact List.forall_mem_cons.mpr ⟨end19_0_157,List.forall_mem_cons.mpr ⟨end19_0_158,List.forall_mem_cons.mpr ⟨end19_0_159,List.forall_mem_cons.mpr ⟨end19_0_160,(by simp)⟩⟩⟩⟩
  private theorem joined19_0_19 : Remainder graph19_0.1 s19_0_334 19 reps19_0 := by
    apply branch19_0_19
    unfold kids19_0_19
    exact List.forall_mem_cons.mpr ⟨end19_0_164,List.forall_mem_cons.mpr ⟨end19_0_165,(by simp)⟩⟩
  private theorem joined19_0_20 : Remainder graph19_0.1 s19_0_335 19 reps19_0 := by
    apply branch19_0_20
    unfold kids19_0_20
    exact List.forall_mem_cons.mpr ⟨end19_0_177,List.forall_mem_cons.mpr ⟨end19_0_178,List.forall_mem_cons.mpr ⟨end19_0_179,List.forall_mem_cons.mpr ⟨end19_0_180,(by simp)⟩⟩⟩⟩
  private theorem joined19_0_21 : Remainder graph19_0.1 s19_0_336 19 reps19_0 := by
    apply branch19_0_21
    unfold kids19_0_21
    exact List.forall_mem_cons.mpr ⟨end19_0_186,List.forall_mem_cons.mpr ⟨end19_0_187,List.forall_mem_cons.mpr ⟨end19_0_188,List.forall_mem_cons.mpr ⟨end19_0_189,(by simp)⟩⟩⟩⟩
  private theorem joined19_0_22 : Remainder graph19_0.1 s19_0_337 19 reps19_0 := by
    apply branch19_0_22
    unfold kids19_0_22
    exact List.forall_mem_cons.mpr ⟨end19_0_192,List.forall_mem_cons.mpr ⟨end19_0_193,List.forall_mem_cons.mpr ⟨end19_0_194,(by simp)⟩⟩⟩
  private theorem joined19_0_23 : Remainder graph19_0.1 s19_0_338 19 reps19_0 := by
    apply branch19_0_23
    unfold kids19_0_23
    exact List.forall_mem_cons.mpr ⟨end19_0_196,List.forall_mem_cons.mpr ⟨end19_0_197,List.forall_mem_cons.mpr ⟨end19_0_198,List.forall_mem_cons.mpr ⟨end19_0_199,(by simp)⟩⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_0_24 : Remainder graph19_0.1 s19_0_339 19 reps19_0 := by
    apply branch19_0_24
    unfold kids19_0_24
    exact List.forall_mem_cons.mpr ⟨end19_0_210,List.forall_mem_cons.mpr ⟨end19_0_211,List.forall_mem_cons.mpr ⟨end19_0_212,List.forall_mem_cons.mpr ⟨end19_0_213,(by simp)⟩⟩⟩⟩
  private theorem joined19_0_25 : Remainder graph19_0.1 s19_0_340 19 reps19_0 := by
    apply branch19_0_25
    unfold kids19_0_25
    exact List.forall_mem_cons.mpr ⟨end19_0_217,List.forall_mem_cons.mpr ⟨end19_0_218,List.forall_mem_cons.mpr ⟨end19_0_219,List.forall_mem_cons.mpr ⟨end19_0_220,(by simp)⟩⟩⟩⟩
  private theorem joined19_0_26 : Remainder graph19_0.1 s19_0_341 19 reps19_0 := by
    apply branch19_0_26
    unfold kids19_0_26
    exact List.forall_mem_cons.mpr ⟨end19_0_222,List.forall_mem_cons.mpr ⟨end19_0_223,List.forall_mem_cons.mpr ⟨end19_0_224,List.forall_mem_cons.mpr ⟨end19_0_225,(by simp)⟩⟩⟩⟩
  private theorem joined19_0_27 : Remainder graph19_0.1 s19_0_342 19 reps19_0 := by
    apply branch19_0_27
    unfold kids19_0_27
    exact List.forall_mem_cons.mpr ⟨end19_0_226,List.forall_mem_cons.mpr ⟨end19_0_227,List.forall_mem_cons.mpr ⟨end19_0_228,(by simp)⟩⟩⟩
  private theorem joined19_0_28 : Remainder graph19_0.1 s19_0_343 19 reps19_0 := by
    apply branch19_0_28
    unfold kids19_0_28
    exact List.forall_mem_cons.mpr ⟨end19_0_237,List.forall_mem_cons.mpr ⟨end19_0_238,List.forall_mem_cons.mpr ⟨end19_0_239,(by simp)⟩⟩⟩
  private theorem joined19_0_29 : Remainder graph19_0.1 s19_0_344 19 reps19_0 := by
    apply branch19_0_29
    unfold kids19_0_29
    exact List.forall_mem_cons.mpr ⟨end19_0_243,List.forall_mem_cons.mpr ⟨end19_0_244,(by simp)⟩⟩
  private theorem joined19_0_30 : Remainder graph19_0.1 s19_0_345 19 reps19_0 := by
    apply branch19_0_30
    unfold kids19_0_30
    exact List.forall_mem_cons.mpr ⟨end19_0_245,List.forall_mem_cons.mpr ⟨end19_0_246,(by simp)⟩⟩
  private theorem joined19_0_31 : Remainder graph19_0.1 s19_0_346 19 reps19_0 := by
    apply branch19_0_31
    unfold kids19_0_31
    exact List.forall_mem_cons.mpr ⟨end19_0_249,List.forall_mem_cons.mpr ⟨end19_0_250,List.forall_mem_cons.mpr ⟨end19_0_251,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_0_32 : Remainder graph19_0.1 s19_0_347 19 reps19_0 := by
    apply branch19_0_32
    unfold kids19_0_32
    exact List.forall_mem_cons.mpr ⟨end19_0_253,(by simp)⟩
  private theorem joined19_0_33 : Remainder graph19_0.1 s19_0_348 19 reps19_0 := by
    apply branch19_0_33
    unfold kids19_0_33
    exact List.forall_mem_cons.mpr ⟨end19_0_254,List.forall_mem_cons.mpr ⟨end19_0_255,(by simp)⟩⟩
  private theorem joined19_0_34 : Remainder graph19_0.1 s19_0_349 19 reps19_0 := by
    apply branch19_0_34
    unfold kids19_0_34
    exact List.forall_mem_cons.mpr ⟨end19_0_36,List.forall_mem_cons.mpr ⟨end19_0_37,List.forall_mem_cons.mpr ⟨end19_0_38,List.forall_mem_cons.mpr ⟨end19_0_39,List.forall_mem_cons.mpr ⟨end19_0_40,List.forall_mem_cons.mpr ⟨end19_0_41,List.forall_mem_cons.mpr ⟨end19_0_42,List.forall_mem_cons.mpr ⟨end19_0_43,List.forall_mem_cons.mpr ⟨end19_0_44,List.forall_mem_cons.mpr ⟨end19_0_45,List.forall_mem_cons.mpr ⟨end19_0_46,List.forall_mem_cons.mpr ⟨joined19_0_7,List.forall_mem_cons.mpr ⟨end19_0_50,List.forall_mem_cons.mpr ⟨end19_0_51,List.forall_mem_cons.mpr ⟨joined19_0_8,List.forall_mem_cons.mpr ⟨end19_0_55,List.forall_mem_cons.mpr ⟨end19_0_56,List.forall_mem_cons.mpr ⟨end19_0_57,List.forall_mem_cons.mpr ⟨joined19_0_9,List.forall_mem_cons.mpr ⟨end19_0_61,List.forall_mem_cons.mpr ⟨end19_0_62,List.forall_mem_cons.mpr ⟨end19_0_63,List.forall_mem_cons.mpr ⟨end19_0_64,List.forall_mem_cons.mpr ⟨end19_0_65,List.forall_mem_cons.mpr ⟨end19_0_66,List.forall_mem_cons.mpr ⟨end19_0_67,List.forall_mem_cons.mpr ⟨end19_0_68,List.forall_mem_cons.mpr ⟨end19_0_69,List.forall_mem_cons.mpr ⟨joined19_0_10,List.forall_mem_cons.mpr ⟨end19_0_73,List.forall_mem_cons.mpr ⟨end19_0_74,List.forall_mem_cons.mpr ⟨end19_0_75,List.forall_mem_cons.mpr ⟨end19_0_76,List.forall_mem_cons.mpr ⟨end19_0_77,List.forall_mem_cons.mpr ⟨end19_0_78,List.forall_mem_cons.mpr ⟨end19_0_79,List.forall_mem_cons.mpr ⟨end19_0_80,List.forall_mem_cons.mpr ⟨end19_0_81,List.forall_mem_cons.mpr ⟨joined19_0_11,List.forall_mem_cons.mpr ⟨end19_0_86,List.forall_mem_cons.mpr ⟨end19_0_87,List.forall_mem_cons.mpr ⟨end19_0_88,List.forall_mem_cons.mpr ⟨end19_0_89,List.forall_mem_cons.mpr ⟨end19_0_90,List.forall_mem_cons.mpr ⟨end19_0_91,List.forall_mem_cons.mpr ⟨end19_0_92,List.forall_mem_cons.mpr ⟨end19_0_93,List.forall_mem_cons.mpr ⟨end19_0_94,List.forall_mem_cons.mpr ⟨end19_0_95,List.forall_mem_cons.mpr ⟨end19_0_96,List.forall_mem_cons.mpr ⟨end19_0_97,List.forall_mem_cons.mpr ⟨end19_0_98,List.forall_mem_cons.mpr ⟨joined19_0_12,List.forall_mem_cons.mpr ⟨end19_0_103,List.forall_mem_cons.mpr ⟨end19_0_104,List.forall_mem_cons.mpr ⟨joined19_0_13,List.forall_mem_cons.mpr ⟨end19_0_108,List.forall_mem_cons.mpr ⟨end19_0_109,List.forall_mem_cons.mpr ⟨end19_0_110,List.forall_mem_cons.mpr ⟨end19_0_111,List.forall_mem_cons.mpr ⟨joined19_0_14,List.forall_mem_cons.mpr ⟨end19_0_116,List.forall_mem_cons.mpr ⟨end19_0_117,List.forall_mem_cons.mpr ⟨end19_0_118,List.forall_mem_cons.mpr ⟨end19_0_119,List.forall_mem_cons.mpr ⟨end19_0_120,List.forall_mem_cons.mpr ⟨end19_0_121,List.forall_mem_cons.mpr ⟨end19_0_122,List.forall_mem_cons.mpr ⟨end19_0_123,List.forall_mem_cons.mpr ⟨end19_0_124,List.forall_mem_cons.mpr ⟨joined19_0_15,List.forall_mem_cons.mpr ⟨end19_0_129,List.forall_mem_cons.mpr ⟨end19_0_130,List.forall_mem_cons.mpr ⟨end19_0_131,List.forall_mem_cons.mpr ⟨end19_0_132,List.forall_mem_cons.mpr ⟨end19_0_133,List.forall_mem_cons.mpr ⟨end19_0_134,List.forall_mem_cons.mpr ⟨end19_0_135,List.forall_mem_cons.mpr ⟨end19_0_136,List.forall_mem_cons.mpr ⟨end19_0_137,List.forall_mem_cons.mpr ⟨joined19_0_16,List.forall_mem_cons.mpr ⟨end19_0_142,List.forall_mem_cons.mpr ⟨end19_0_143,List.forall_mem_cons.mpr ⟨end19_0_144,List.forall_mem_cons.mpr ⟨end19_0_145,List.forall_mem_cons.mpr ⟨end19_0_146,List.forall_mem_cons.mpr ⟨end19_0_147,List.forall_mem_cons.mpr ⟨joined19_0_17,List.forall_mem_cons.mpr ⟨end19_0_151,List.forall_mem_cons.mpr ⟨end19_0_152,List.forall_mem_cons.mpr ⟨end19_0_153,List.forall_mem_cons.mpr ⟨end19_0_154,List.forall_mem_cons.mpr ⟨end19_0_155,List.forall_mem_cons.mpr ⟨end19_0_156,List.forall_mem_cons.mpr ⟨joined19_0_18,List.forall_mem_cons.mpr ⟨end19_0_161,List.forall_mem_cons.mpr ⟨end19_0_162,List.forall_mem_cons.mpr ⟨end19_0_163,List.forall_mem_cons.mpr ⟨joined19_0_19,List.forall_mem_cons.mpr ⟨end19_0_166,List.forall_mem_cons.mpr ⟨end19_0_167,List.forall_mem_cons.mpr ⟨end19_0_168,List.forall_mem_cons.mpr ⟨end19_0_169,List.forall_mem_cons.mpr ⟨end19_0_170,List.forall_mem_cons.mpr ⟨end19_0_171,List.forall_mem_cons.mpr ⟨end19_0_172,List.forall_mem_cons.mpr ⟨end19_0_173,List.forall_mem_cons.mpr ⟨end19_0_174,List.forall_mem_cons.mpr ⟨end19_0_175,List.forall_mem_cons.mpr ⟨end19_0_176,List.forall_mem_cons.mpr ⟨joined19_0_20,List.forall_mem_cons.mpr ⟨end19_0_181,List.forall_mem_cons.mpr ⟨end19_0_182,List.forall_mem_cons.mpr ⟨end19_0_183,List.forall_mem_cons.mpr ⟨end19_0_184,List.forall_mem_cons.mpr ⟨end19_0_185,List.forall_mem_cons.mpr ⟨joined19_0_21,List.forall_mem_cons.mpr ⟨end19_0_190,List.forall_mem_cons.mpr ⟨end19_0_191,List.forall_mem_cons.mpr ⟨joined19_0_22,List.forall_mem_cons.mpr ⟨end19_0_195,List.forall_mem_cons.mpr ⟨joined19_0_23,List.forall_mem_cons.mpr ⟨end19_0_200,List.forall_mem_cons.mpr ⟨end19_0_201,List.forall_mem_cons.mpr ⟨end19_0_202,List.forall_mem_cons.mpr ⟨end19_0_203,List.forall_mem_cons.mpr ⟨end19_0_204,List.forall_mem_cons.mpr ⟨end19_0_205,List.forall_mem_cons.mpr ⟨end19_0_206,List.forall_mem_cons.mpr ⟨end19_0_207,List.forall_mem_cons.mpr ⟨end19_0_208,List.forall_mem_cons.mpr ⟨end19_0_209,List.forall_mem_cons.mpr ⟨joined19_0_24,List.forall_mem_cons.mpr ⟨end19_0_214,List.forall_mem_cons.mpr ⟨end19_0_215,List.forall_mem_cons.mpr ⟨end19_0_216,List.forall_mem_cons.mpr ⟨joined19_0_25,List.forall_mem_cons.mpr ⟨end19_0_221,List.forall_mem_cons.mpr ⟨joined19_0_26,List.forall_mem_cons.mpr ⟨joined19_0_27,List.forall_mem_cons.mpr ⟨end19_0_229,List.forall_mem_cons.mpr ⟨end19_0_230,List.forall_mem_cons.mpr ⟨end19_0_231,List.forall_mem_cons.mpr ⟨end19_0_232,List.forall_mem_cons.mpr ⟨end19_0_233,List.forall_mem_cons.mpr ⟨end19_0_234,List.forall_mem_cons.mpr ⟨end19_0_235,List.forall_mem_cons.mpr ⟨end19_0_236,List.forall_mem_cons.mpr ⟨joined19_0_28,List.forall_mem_cons.mpr ⟨end19_0_240,List.forall_mem_cons.mpr ⟨end19_0_241,List.forall_mem_cons.mpr ⟨end19_0_242,List.forall_mem_cons.mpr ⟨joined19_0_29,List.forall_mem_cons.mpr ⟨joined19_0_30,List.forall_mem_cons.mpr ⟨end19_0_247,List.forall_mem_cons.mpr ⟨end19_0_248,List.forall_mem_cons.mpr ⟨joined19_0_31,List.forall_mem_cons.mpr ⟨end19_0_252,List.forall_mem_cons.mpr ⟨joined19_0_32,List.forall_mem_cons.mpr ⟨joined19_0_33,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined19_0_35 : Remainder graph19_0.1 s19_0_350 19 reps19_0 := by
    apply branch19_0_35
    unfold kids19_0_35
    exact List.forall_mem_cons.mpr ⟨end19_0_265,List.forall_mem_cons.mpr ⟨end19_0_266,List.forall_mem_cons.mpr ⟨end19_0_267,(by simp)⟩⟩⟩
  private theorem joined19_0_36 : Remainder graph19_0.1 s19_0_351 19 reps19_0 := by
    apply branch19_0_36
    unfold kids19_0_36
    exact List.forall_mem_cons.mpr ⟨end19_0_269,List.forall_mem_cons.mpr ⟨end19_0_270,List.forall_mem_cons.mpr ⟨end19_0_271,(by simp)⟩⟩⟩
  private theorem joined19_0_37 : Remainder graph19_0.1 s19_0_352 19 reps19_0 := by
    apply branch19_0_37
    unfold kids19_0_37
    exact List.forall_mem_cons.mpr ⟨end19_0_277,List.forall_mem_cons.mpr ⟨end19_0_278,List.forall_mem_cons.mpr ⟨end19_0_279,(by simp)⟩⟩⟩
  private theorem joined19_0_38 : Remainder graph19_0.1 s19_0_353 19 reps19_0 := by
    apply branch19_0_38
    unfold kids19_0_38
    exact List.forall_mem_cons.mpr ⟨end19_0_281,List.forall_mem_cons.mpr ⟨end19_0_282,List.forall_mem_cons.mpr ⟨end19_0_283,(by simp)⟩⟩⟩
  private theorem joined19_0_39 : Remainder graph19_0.1 s19_0_354 19 reps19_0 := by
    apply branch19_0_39
    unfold kids19_0_39
    exact List.forall_mem_cons.mpr ⟨end19_0_288,List.forall_mem_cons.mpr ⟨end19_0_289,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_0_40 : Remainder graph19_0.1 s19_0_355 19 reps19_0 := by
    apply branch19_0_40
    unfold kids19_0_40
    exact List.forall_mem_cons.mpr ⟨end19_0_298,List.forall_mem_cons.mpr ⟨end19_0_299,List.forall_mem_cons.mpr ⟨end19_0_300,List.forall_mem_cons.mpr ⟨end19_0_301,(by simp)⟩⟩⟩⟩
  private theorem joined19_0_41 : Remainder graph19_0.1 s19_0_356 19 reps19_0 := by
    apply branch19_0_41
    unfold kids19_0_41
    exact List.forall_mem_cons.mpr ⟨end19_0_303,List.forall_mem_cons.mpr ⟨end19_0_304,List.forall_mem_cons.mpr ⟨end19_0_305,List.forall_mem_cons.mpr ⟨end19_0_306,(by simp)⟩⟩⟩⟩
  private theorem joined19_0_42 : Remainder graph19_0.1 s19_0_357 19 reps19_0 := by
    apply branch19_0_42
    unfold kids19_0_42
    exact List.forall_mem_cons.mpr ⟨end19_0_309,List.forall_mem_cons.mpr ⟨end19_0_310,(by simp)⟩⟩
  private theorem joined19_0_43 : Remainder graph19_0.1 s19_0_358 19 reps19_0 := by
    apply branch19_0_43
    unfold kids19_0_43
    exact List.forall_mem_cons.mpr ⟨end19_0_311,List.forall_mem_cons.mpr ⟨end19_0_312,(by simp)⟩⟩
  private theorem joined19_0_44 : Remainder graph19_0.1 s19_0_359 19 reps19_0 := by
    apply branch19_0_44
    unfold kids19_0_44
    exact List.forall_mem_cons.mpr ⟨end19_0_313,List.forall_mem_cons.mpr ⟨end19_0_314,(by simp)⟩⟩
  private theorem joined19_0_45 : Remainder graph19_0.1 s19_0_360 19 reps19_0 := by
    apply branch19_0_45
    unfold kids19_0_45
    exact (by simp)
  private theorem joined19_0_46 : Remainder graph19_0.1 s19_0_361 19 reps19_0 := by
    apply branch19_0_46
    unfold kids19_0_46
    exact (by simp)
  private theorem joined19_0_47 : Remainder graph19_0.1 s19_0_362 19 reps19_0 := by
    apply branch19_0_47
    unfold kids19_0_47
    exact (by simp)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_0_48 : Remainder graph19_0.1 s19_0_363 19 reps19_0 := by
    apply branch19_0_48
    unfold kids19_0_48
    exact List.forall_mem_cons.mpr ⟨end19_0_256,List.forall_mem_cons.mpr ⟨end19_0_257,List.forall_mem_cons.mpr ⟨end19_0_258,List.forall_mem_cons.mpr ⟨end19_0_259,List.forall_mem_cons.mpr ⟨end19_0_260,List.forall_mem_cons.mpr ⟨end19_0_261,List.forall_mem_cons.mpr ⟨end19_0_262,List.forall_mem_cons.mpr ⟨end19_0_263,List.forall_mem_cons.mpr ⟨end19_0_264,List.forall_mem_cons.mpr ⟨joined19_0_35,List.forall_mem_cons.mpr ⟨end19_0_268,List.forall_mem_cons.mpr ⟨joined19_0_36,List.forall_mem_cons.mpr ⟨end19_0_272,List.forall_mem_cons.mpr ⟨end19_0_273,List.forall_mem_cons.mpr ⟨end19_0_274,List.forall_mem_cons.mpr ⟨end19_0_275,List.forall_mem_cons.mpr ⟨end19_0_276,List.forall_mem_cons.mpr ⟨joined19_0_37,List.forall_mem_cons.mpr ⟨end19_0_280,List.forall_mem_cons.mpr ⟨joined19_0_38,List.forall_mem_cons.mpr ⟨end19_0_284,List.forall_mem_cons.mpr ⟨end19_0_285,List.forall_mem_cons.mpr ⟨end19_0_286,List.forall_mem_cons.mpr ⟨end19_0_287,List.forall_mem_cons.mpr ⟨joined19_0_39,List.forall_mem_cons.mpr ⟨end19_0_290,List.forall_mem_cons.mpr ⟨end19_0_291,List.forall_mem_cons.mpr ⟨end19_0_292,List.forall_mem_cons.mpr ⟨end19_0_293,List.forall_mem_cons.mpr ⟨end19_0_294,List.forall_mem_cons.mpr ⟨end19_0_295,List.forall_mem_cons.mpr ⟨end19_0_296,List.forall_mem_cons.mpr ⟨end19_0_297,List.forall_mem_cons.mpr ⟨joined19_0_40,List.forall_mem_cons.mpr ⟨end19_0_302,List.forall_mem_cons.mpr ⟨joined19_0_41,List.forall_mem_cons.mpr ⟨end19_0_307,List.forall_mem_cons.mpr ⟨end19_0_308,List.forall_mem_cons.mpr ⟨joined19_0_42,List.forall_mem_cons.mpr ⟨joined19_0_43,List.forall_mem_cons.mpr ⟨joined19_0_44,List.forall_mem_cons.mpr ⟨joined19_0_45,List.forall_mem_cons.mpr ⟨joined19_0_46,List.forall_mem_cons.mpr ⟨joined19_0_47,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined19_0_49 : Remainder graph19_0.1 s19_0_364 19 reps19_0 := by
    apply branch19_0_49
    unfold kids19_0_49
    exact List.forall_mem_cons.mpr ⟨joined19_0_6,List.forall_mem_cons.mpr ⟨joined19_0_34,List.forall_mem_cons.mpr ⟨joined19_0_48,(by simp)⟩⟩⟩
end
theorem checked19_0 : Pack.Checked graph19_0.1 19 reps19_0 :=
  Orchard.Stage.finish joined19_0_49
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases19_0 : List Nat := []
def set19_0_0 : List Pair := (Classify.Pack.Term.reps19_0.drop 0).zip [.s 0x2000100a1001009410a420400002209000406001006140002000011740a0a005a052a0441,.s 0x20000000163000200030a00014303200806001a006201040a100128111c08920118003829cd,.s 0x30000000200020001000100000004002a000400020002000200680002010001ac00c5,.s 0x6000a000b0082031200130006002a00161052050403040542010a00000102008425c9,.s 0x20102030a008302030201010e0434004c004a051000460040001a0052014a012200cf,.s 0x300220113001005010c0000000004003400040022000201200550080200100cb4014f,.s 0x900090103005903120580060001000932000803340502080a007a000a0412052a17c3,.s 0x201600012002001110803090407040070012005020a16006804000810004a008434eb]
def set19_0_8 : List Pair := (Classify.Pack.Term.reps19_0.drop 8).zip [.s 0x2220010081004110620005002040428000003000000010000080912011a0cba111b,.s 0x10b0101000900c905030300004405020884001a05240020012a016a011a011211281355,.s 0x20109000a008200000000004400000512000e05000000052a0122011005080002101a,.s 0x122024203010603010305220804001a0108001600120120010c0812011a11ac09a1,.s 0x81020a120000500401030300060044044200501100040609480008004a041209222101,.s 0x201000008008006020000002200000100000c00000000002201040012050a10b80103,.s 0x20301090002004100130321020e05080402016a0106060405f000680092010800a82368,.s 0x2000000010003000400020002000200020002010001000002000200a801ef]
def set19_0_16 : List Pair := (Classify.Pack.Term.reps19_0.drop 16).zip [.s 0x3000000004a020301030603050a055400200020002200200020000601000510040c0ab5,.s 0xa00a2000a00200094300220a001006000006060000018205000c00001201860101,.s 0x30221028204020303001200140014002004040006004200140088003008180080,.s 0x1220300024201030603051208000012002000220020002001040810001a05040884,.s 0x41030a0140002100430503100000220102001a1202052205ba0104060800320880108c,.a 0xb1924a18259082684756f614070523f51300123412340 0x181810000 29 [0x6c00838c40411600108f82086c7d002514801ae5020588408207508003a82002b80040b36a,0x88008671800330200100ec0040438b,0x20041112020860740031c400201d400805459,0x28208607900330280100e80040467b,0x60400081d40000279a],.s 0x6000300080020001003220000002600c4080c03100020010000140402050000a81145,.s 0x30202010100020080030e018000020004000202040182017400880002019407ed]
def set19_0_24 : List Pair := (Classify.Pack.Term.reps19_0.drop 24).zip [.s 0x900000141040000010008014001000002010200060502007e004801021182226f,.s 0x50303000a0123000300a1000601040022000c0006030601e201780608040001061320,.s 0x120022100200603088000140352000a00000000020200a0050c0c9a010009280486,.s 0x300000000000000010001000100080020010800000000000201a2000a0002010200a600ac,.s 0x41022300800041000106020900000e01420a0604060140010c00800102009c0529,.s 0x4100030100004302030300100c05620010000c15040020006a005e004a0132002a22c9,.s 0x10018000020800080103000100000405c2000600100942000811000098090a008a2565,.s 0x162001100200042080006040902002000080a1005040020042408180002000c00ef]
def set19_0_32 : List Pair := (Classify.Pack.Term.reps19_0.drop 32).zip [.s 0x1000200020200000100040104004201020002000200000070000a004200a602e4,.s 0x1800020002080800000002000600000800002c0000000001000100000a090000bc0101,.s 0x2000200030009028000440100003e0000030600000020000a0108030a01181415,.s 0x2000000030208010300010420011602140100001c000601020120005e0202057a02b00649,.s 0x2060011033100400123060e0026014005640304010201180120064a010200b630ec,.s 0x300030213002200010021052c038400080004010400040160009c06800002009227cd,.s 0x100090001011100020301000104060004081000000020002401400194000a007800ae01a6,.s 0x301010200020300430000031600000000011a000000200140019a02100010018c21a8]
def set19_0_40 : List Pair := (Classify.Pack.Term.reps19_0.drop 40).zip [.s 0x3030000000201010300110308005401080020002000060020007000020312003009ec,.s 0x30300210080004200020604004200200020030005040020002000000002001830ad,.s 0x500030003000a00200006030200200002000400040068050603000200010002f3,.s 0x90005000000a1000900a1050003000804050000060600016204ae06000302000e070a,.s 0x300000000000100020002000200020100005200040004011200040002000201a600cf,.s 0x10000000b0100015300120183030205020002017a061801100010001c00000178000a0eed,.s 0x500060008002000080090000000020080080c00080028010009080402050000a80145,.s 0x100000007000000820109008204000006015001040606001001840514008801620012002b]
def set19_0_48 : List Pair := (Classify.Pack.Term.reps19_0.drop 48).zip [.s 0x300050101020101010311011400020026000802180100016a0504009a001001b0236f,.s 0x2000005000900800000010a000000020010002004040600010c090800820010003201cb,.a 0xb1623a1325908158143567345f5701f72400123412340 0x100030000 28 [0x44205021000d0c0198202a410405269,0x402041818094080810202a01040549b,0x6420562100130c02d0203f41040568a,0x5c20446100070c08f02039c1040578b,0x201045408006080658001500040579a],.s 0x6030300130402000b0138050002040092000c001404240152100a021a000205b20529,.s 0xc00020140020a002900060304000e0904000c0502082201000202030801b40069,.s 0x30000000000020001000100040004002a0004000200020002006800020100018400ed,.s 0x300020301020300110010010000760014010800160306004a012203080140008624ac,.s 0x100012000100430000000100040c00000a01000400000600120100080a004201ac0028]
def set19_0_56 : List Pair := (Classify.Pack.Term.reps19_0.drop 56).zip [.s 0x20009000902c1001101110600050800080008000005040418005802120008001406ab]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_0_0 : good 19 openCases19_0 set19_0_0 = true := by decide +kernel
  private theorem pass19_0_8 : good 19 openCases19_0 set19_0_8 = true := by decide +kernel
  private theorem pass19_0_16 : good 19 openCases19_0 set19_0_16 = true := by decide +kernel
  private theorem pass19_0_24 : good 19 openCases19_0 set19_0_24 = true := by decide +kernel
  private theorem pass19_0_32 : good 19 openCases19_0 set19_0_32 = true := by decide +kernel
  private theorem pass19_0_40 : good 19 openCases19_0 set19_0_40 = true := by decide +kernel
  private theorem pass19_0_48 : good 19 openCases19_0 set19_0_48 = true := by decide +kernel
  private theorem pass19_0_56 : good 19 openCases19_0 set19_0_56 = true := by decide +kernel
end
def table19_0 := set19_0_0 ++ set19_0_8 ++ set19_0_16 ++ set19_0_24 ++ set19_0_32 ++ set19_0_40 ++ set19_0_48 ++ set19_0_56
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened19_0 : Eliminate 19 Classify.Pack.Term.reps19_0 openCases19_0 := by
  exact Audit.Short.finish table19_0 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass19_0_0 pass19_0_8) pass19_0_16) pass19_0_24) pass19_0_32) pass19_0_40) pass19_0_48) pass19_0_56) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
theorem final19_0 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 19 Classify.Pack.Term.reps19_0 openCases19_0 :=
  fun k hk => screened19_0 k hk K orderedSign
end Audit.Short
namespace Classify.Site
open Classify.Twelve Classify.Pack.Term
theorem index19_0 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x21082208040408000 0) : Pack.Match xs 19 reps19_0 :=
  by_index hp hu he Orchard.Stage.checked19_0 (by decide +kernel)
end Classify.Site
namespace Classify.Site
open Lean.Grind Classify.Twelve Classify.Pack.Term
set_option maxHeartbeats 5000000 in
theorem group19_0_1 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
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
      ∀ i j : V, i < j → ((0x21082208040408000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
        (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) →
    False := by
  intro V₀ p np D E T size shape U disj code
  have hp := to_packing p shape disj
  obtain ⟨u,hu,b,hb,he⟩ := code
  have h : Survives p 19 [] := by
    have range : b=0 := by omega
    rcases range with rfl
    · exact result np shape size (index19_0 hp hu he) (Audit.Short.final19_0 K) (by decide +kernel)
  obtain ⟨k,hk,_⟩ := h
  contradiction
end Classify.Site

theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H4_R1.H2 :=
  Classify.Site.group19_0_1 ℝ
