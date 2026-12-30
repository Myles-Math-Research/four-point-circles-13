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
def graph19_2 : Certificate := ([(0,8),(1,9),(2,9),(3,10),(4,10),(5,10),(6,11),(7,11),(9,11)],[10,0,8,9,11,1,2,6,7,3,4,5],257340,96)
end Orchard.Orbit
namespace Orchard.Stage
def s19_2_0 : List Triple := Classify.Keys.row 10 0xab18a27a69a079389459016025034
def s19_2_1 : List Triple := Classify.Keys.row 10 0xab18a27a69a079389459015026034
def s19_2_2 : List Triple := Classify.Keys.row 10 0xab18a27a69a079389459015024036
def s19_2_3 : List Triple := Classify.Keys.row 10 0xab18a27a69a079389459015023046
def s19_2_4 : List Triple := Classify.Keys.row 10 0xab18a27a69a079389459013025046
def s19_2_5 : List Triple := Classify.Keys.row 10 0xab18a27a69a079389459012035046
def s19_2_6 : List Triple := Classify.Keys.row 7 0xab18a27a69a059389479
def s19_2_7 : List Triple := Classify.Keys.row 10 0xab18a27a69a059349789017024036
def s19_2_8 : List Triple := Classify.Keys.row 10 0xab18a27a69a059349789016024037
def s19_2_9 : List Triple := Classify.Keys.row 10 0xab18a27a69a059349789014026037
def s19_2_10 : List Triple := Classify.Keys.row 10 0xab18a27a69a059349789014023067
def s19_2_11 : List Triple := Classify.Keys.row 10 0xab18a27a69a059349789012037046
def s19_2_12 : List Triple := Classify.Keys.row 10 0xab17a26a89a079369459016025034
def s19_2_13 : List Triple := Classify.Keys.row 10 0xab17a26a89a079369459015023046
def s19_2_14 : List Triple := Classify.Keys.row 10 0xab17a26a89a079369459013025046
def s19_2_15 : List Triple := Classify.Keys.row 10 0xab17a26a89a079369459012035046
def s19_2_16 : List Triple := Classify.Keys.row 10 0xab17a26a89a059379469016027034
def s19_2_17 : List Triple := Classify.Keys.row 10 0xab17a26a89a059379469016023047
def s19_2_18 : List Triple := Classify.Keys.row 10 0xab17a26a89a059379469014023067
def s19_2_19 : List Triple := Classify.Keys.row 10 0xab17a26a89a059379469013024067
def s19_2_20 : List Triple := Classify.Keys.row 10 0xab17a26a89a059379469012036047
def s19_2_21 : List Triple := Classify.Keys.row 10 0xab17a26a89a059379469012034067
def s19_2_22 : List Triple := Classify.Keys.row 10 0xab17a26a89a059349679016024037
def s19_2_23 : List Triple := Classify.Keys.row 10 0xab17a26a89a059349679012037046
def s19_2_24 : List Triple := Classify.Keys.row 10 0xab12a69a78a079389459016025034
def s19_2_25 : List Triple := Classify.Keys.row 10 0xab12a69a78a079389459015024036
def s19_2_26 : List Triple := Classify.Keys.row 10 0xab12a69a78a079389459015023046
def s19_2_27 : List Triple := Classify.Keys.row 10 0xab12a69a78a059389479017026034
def s19_2_28 : List Triple := Classify.Keys.row 10 0xab12a69a78a059389479017024036
def s19_2_29 : List Triple := Classify.Keys.row 10 0xab12a69a78a059389479017023046
def s19_2_30 : List Triple := Classify.Keys.row 10 0xab12a69a78a059389479016024037
def s19_2_31 : List Triple := Classify.Keys.row 10 0xab12a69a78a059389479014023067
def s19_2_32 : List Triple := Classify.Keys.row 10 0xab12a67a89a079369459016025034
def s19_2_33 : List Triple := Classify.Keys.row 10 0xab12a67a89a079369459015023046
def s19_2_34 : List Triple := Classify.Keys.row 10 0xab12a67a89a059379469017026034
def s19_2_35 : List Triple := Classify.Keys.row 10 0xab12a67a89a059379469017024036
def s19_2_36 : List Triple := Classify.Keys.row 7 0x7a1ab28a69a059389479
def s19_2_37 : List Triple := Classify.Keys.row 10 0x7a1ab28a69a05934978901602403b
def s19_2_38 : List Triple := Classify.Keys.row 10 0x7a1ab28a69a05934978901402b036
def s19_2_39 : List Triple := Classify.Keys.row 10 0x7a1ab28a69a05934978901402603b
def s19_2_40 : List Triple := Classify.Keys.row 10 0x7a1ab28a69a05934978901203b046
def s19_2_41 : List Triple := Classify.Keys.row 7 0xab18a27a69a079389459
def s19_2_42 : List Triple := Classify.Keys.row 7 0xab18a27a69a059349789
def s19_2_43 : List Triple := Classify.Keys.row 4 0xab18a27a69a
def s19_2_44 : List Triple := Classify.Keys.row 7 0xab17a26a89a079369459
def s19_2_45 : List Triple := Classify.Keys.row 7 0xab17a26a89a059379469
def s19_2_46 : List Triple := Classify.Keys.row 7 0xab17a26a89a059349679
def s19_2_47 : List Triple := Classify.Keys.row 4 0xab17a26a89a
def s19_2_48 : List Triple := Classify.Keys.row 7 0xab12a69a78a079389459
def s19_2_49 : List Triple := Classify.Keys.row 7 0xab12a69a78a059389479
def s19_2_50 : List Triple := Classify.Keys.row 4 0xab12a69a78a
def s19_2_51 : List Triple := Classify.Keys.row 7 0xab12a67a89a079369459
def s19_2_52 : List Triple := Classify.Keys.row 7 0xab12a67a89a059379469
def s19_2_53 : List Triple := Classify.Keys.row 4 0xab12a67a89a
def s19_2_54 : List Triple := Classify.Keys.row 7 0x7a1ab28a69a059349789
def s19_2_55 : List Triple := Classify.Keys.row 4 0x7a1ab28a69a
def s19_2_56 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids19_2_0 : List (List Triple) := [s19_2_0,s19_2_1,s19_2_2,s19_2_3,s19_2_4,s19_2_5]
private def maps19_2_0 : List Nat := [946151867466211566992829672849413,946151871999683390547705184124933,946151867466211566992829672849412,946151871999683390547705184124932,946151867466211566992829672849411,946151867466211566992829672849410,946151867466211566992829672849409,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151867466211566992829672849408,946151871999683390547705184124928]
def kids19_2_1 : List (List Triple) := [s19_2_7,s19_2_8,s19_2_9,s19_2_10,s19_2_11]
private def maps19_2_1 : List Nat := [946151871716341401575525464670212,946151871999683390547705184124932,946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124931,946151871999683390547705184124930,946151871716341401575525464670209,946151871999683390547705184124929,946151871716341401575525464670208,946151871999683390547705184124928]
def kids19_2_2 : List (List Triple) := [s19_2_41,s19_2_6,s19_2_42]
private def maps19_2_2 : List Nat := [946151866899527589048455134445570,946151862366055765493594722664449,946151866899527589048455134445569,946151867466211566992829672849410,946151862649397754465789541613569,946151867466211566992829672849409,946151871716341401575525464670210,946151871716341401575525464670209,946151871999683390547705184124929,946151862649397754465789541613568,946151871716341401575525464670208,946151867466211566992829672849408]
def kids19_2_3 : List (List Triple) := [s19_2_12,s19_2_13,s19_2_14,s19_2_15]
private def maps19_2_3 : List Nat := [946151867466211566992829672849411,946151871999683390547705184124931,946151867466211566992829672849410,946151871999683390547705184124930,946151867466211566992829672849409,946151871999683390547705184124929,946151867466211566992829672849408,946151871999683390547705184124928]
def kids19_2_4 : List (List Triple) := [s19_2_16,s19_2_17,s19_2_18,s19_2_19,s19_2_20,s19_2_21]
private def maps19_2_4 : List Nat := [946150711146447766882972001107973,946150711146447766882972001107972,946150711146447766882972001107971,946150711146447766882972001107970,946150711146447766882972001107969,946151871999683390547705184124929,946150711146447766882972001107968]
def kids19_2_5 : List (List Triple) := [s19_2_22,s19_2_23]
private def maps19_2_5 : List Nat := [946151871716341401575525464670209,946150711146447766882972001107969,946150711146447766882972001107968,946150711429789755855151720562688,946151871716341401575525464670208,946151871999683390547705184124928]
def kids19_2_6 : List (List Triple) := [s19_2_44,s19_2_45,s19_2_46]
private def maps19_2_6 : List Nat := [946151866899527589048455134445570,946151862366055765493594722664449,946151866899527589048455134445569,946151867466211566992829672849410,946151862649397754465789541613569,946151867466211566992829672849409,946150711146447766882972001107970,946151871716341401575525464670209,946150711146447766882972001107969,946150702079504119773236078051328,946150711146447766882972001107968,946150711429789755855151720562688,946151862649397754465789541613568,946151871716341401575525464670208,946151867466211566992829672849408]
def kids19_2_7 : List (List Triple) := [s19_2_24,s19_2_25,s19_2_26]
private def maps19_2_7 : List Nat := [946151867465104762348407095820290,946151871998576585903282607095810,946151867466211566992829672849410,946151867466211566992829672849409,946151867465104762348407095820288,946151871999683390547705184124930,946151867465104762348407095820289,946151871998576585903282607095808,946151867466211566992829672849408,946151871999683390547705184124928]
def kids19_2_8 : List (List Triple) := [s19_2_27,s19_2_28,s19_2_29,s19_2_30,s19_2_31]
private def maps19_2_8 : List Nat := [946151871998576585903282607095812,946151871998576585903282607095810,946151871999683390547705184124932,946151871998576585903282607095811,946151871998576585903282607095809,946151871999683390547705184124931,946151871998576585903282607095808,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_2_9 : List (List Triple) := [s19_2_48,s19_2_49]
private def maps19_2_9 : List Nat := [946151862366055765493594722664449,946151866899527589048455134445569,946151862649397754465789541613569,946151867466211566992829672849409,946151871716341401575525464670209,946151871998576585903282607095809,946151862649397754465789541613568,946151871716341401575525464670208,946151867465104762348407095820288]
def kids19_2_10 : List (List Triple) := [s19_2_32,s19_2_33]
private def maps19_2_10 : List Nat := [946151867465104762348407095820289,946151871998576585903282607095809,946151867466211566992829672849409,946151867465104762348407095820288,946151871999683390547705184124929,946151871998576585903282607095808,946151867466211566992829672849408,946151871999683390547705184124928]
def kids19_2_11 : List (List Triple) := [s19_2_34,s19_2_35]
private def maps19_2_11 : List Nat := [946150711146447766882972001107969,946151871998576585903282607095809,946150711147554571527394578137089,946150711147554571527394578137088,946151871999683390547705184124929,946150711146447766882972001107968]
def kids19_2_12 : List (List Triple) := [s19_2_51,s19_2_52]
private def maps19_2_12 : List Nat := [946150706330740759000324247912449,946151866899527589048455134445569,946150706897424736944698786316289,946151867466211566992829672849409,946150711430896560499574297591809,946150711146447766882972001107969,946150702080610924417658655080448,946150711147554571527394578137088,946150711430896560499574297591808,946151862649397754465789541613568,946151871716341401575525464670208,946151867465104762348407095820288]
def kids19_2_13 : List (List Triple) := [s19_2_37,s19_2_38,s19_2_39,s19_2_40]
private def maps19_2_13 : List Nat := [946151871716341401575525464670211,946151871999683390547705184124931,946151871716341401575525464670210,946151871716341401575525464670209,946151871999683390547705184124930,946151871999683390547705184124929,946151871716341401575525464670208,946151871999683390547705184124928]
def kids19_2_14 : List (List Triple) := [s19_2_36,s19_2_54]
private def maps19_2_14 : List Nat := [946151866899527589048455134445569,946151862366055765493594722664448,946151866899527589048455134445568,946151867466211566992829672849409,946151862649397754465789541613568,946151867466211566992829672849408,946151871716341401575525464670209,946151871716341401575525464670208,946151871999683390547705184124928]
def kids19_2_15 : List (List Triple) := [s19_2_43,s19_2_47,s19_2_50,s19_2_53,s19_2_55]
private def maps19_2_15 : List Nat := [945992255105904924749584675504128,945993415674691754797715562037248,784361387594298316628373918056450,945992255104798120105162098475012,945993415673584950153292985008132,945992255104798120105162098475008,945993415673584950153292985008128,784361387595405121276919659757570,945992255105904924749584675504132,945993415674691754797715562037252,945992255105904924749584675504130,784361387594298316628373918056448,946150711429789755855151720562692,784361387595405121276919659757568,946150711430896560499574297591812,945993415674691754797715562037250,784360227025511486584366196195328,946151871998576585903282607095812,784360227026618291232911937896448,784361377961777496222809198297092,945993415674691754797715562037251,945992255105904924749584675504129,784518683350503122334355818283008,945993415674691754797715562037249,784519843919289952378363540144128,784519843919289952378363540144130,784518683351609926982901559984128,784519843920396757026909281845248,784519843920396757026909281845250,784360217391883861530255734734851,946150711430896560499574297591810,946151862364948960849172145635330,946150711430896560499574297591809,946150711429789755855151720562688,784360217391883861530255734734849,946151871998576585903282607095808,946150711430896560499574297591808,946151862366055765493594722664448]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_2_0 : allSteps graph19_2.1 kids19_2_0 (starPaths graph19_2.1 s19_2_41 0xba9876543210 10) maps19_2_0 = true := by decide +kernel
  theorem branch19_2_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_2_0, Remainder graph19_2.1 B m keys) :
      Remainder graph19_2.1 s19_2_41 m keys :=
    reduce 0xba9876543210 10 maps19_2_0 pass19_2_0 h
  private theorem pass19_2_1 : allSteps graph19_2.1 kids19_2_1 (starPaths graph19_2.1 s19_2_42 0xba9876543210 10) maps19_2_1 = true := by decide +kernel
  theorem branch19_2_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_2_1, Remainder graph19_2.1 B m keys) :
      Remainder graph19_2.1 s19_2_42 m keys :=
    reduce 0xba9876543210 10 maps19_2_1 pass19_2_1 h
  private theorem pass19_2_2 : allSteps graph19_2.1 kids19_2_2 (starPaths graph19_2.1 s19_2_43 0xba8765432109 8) maps19_2_2 = true := by decide +kernel
  theorem branch19_2_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_2_2, Remainder graph19_2.1 B m keys) :
      Remainder graph19_2.1 s19_2_43 m keys :=
    reduce 0xba8765432109 8 maps19_2_2 pass19_2_2 h
  private theorem pass19_2_3 : allSteps graph19_2.1 kids19_2_3 (starPaths graph19_2.1 s19_2_44 0xba9876543210 10) maps19_2_3 = true := by decide +kernel
  theorem branch19_2_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_2_3, Remainder graph19_2.1 B m keys) :
      Remainder graph19_2.1 s19_2_44 m keys :=
    reduce 0xba9876543210 10 maps19_2_3 pass19_2_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_2_4 : allSteps graph19_2.1 kids19_2_4 (starPaths graph19_2.1 s19_2_45 0xba9876543210 10) maps19_2_4 = true := by decide +kernel
  theorem branch19_2_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_2_4, Remainder graph19_2.1 B m keys) :
      Remainder graph19_2.1 s19_2_45 m keys :=
    reduce 0xba9876543210 10 maps19_2_4 pass19_2_4 h
  private theorem pass19_2_5 : allSteps graph19_2.1 kids19_2_5 (starPaths graph19_2.1 s19_2_46 0xba9876543210 10) maps19_2_5 = true := by decide +kernel
  theorem branch19_2_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_2_5, Remainder graph19_2.1 B m keys) :
      Remainder graph19_2.1 s19_2_46 m keys :=
    reduce 0xba9876543210 10 maps19_2_5 pass19_2_5 h
  private theorem pass19_2_6 : allSteps graph19_2.1 kids19_2_6 (starPaths graph19_2.1 s19_2_47 0xba8765432109 8) maps19_2_6 = true := by decide +kernel
  theorem branch19_2_6 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_2_6, Remainder graph19_2.1 B m keys) :
      Remainder graph19_2.1 s19_2_47 m keys :=
    reduce 0xba8765432109 8 maps19_2_6 pass19_2_6 h
  private theorem pass19_2_7 : allSteps graph19_2.1 kids19_2_7 (starPaths graph19_2.1 s19_2_48 0xba9876543210 10) maps19_2_7 = true := by decide +kernel
  theorem branch19_2_7 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_2_7, Remainder graph19_2.1 B m keys) :
      Remainder graph19_2.1 s19_2_48 m keys :=
    reduce 0xba9876543210 10 maps19_2_7 pass19_2_7 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_2_8 : allSteps graph19_2.1 kids19_2_8 (starPaths graph19_2.1 s19_2_49 0xba9876543210 10) maps19_2_8 = true := by decide +kernel
  theorem branch19_2_8 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_2_8, Remainder graph19_2.1 B m keys) :
      Remainder graph19_2.1 s19_2_49 m keys :=
    reduce 0xba9876543210 10 maps19_2_8 pass19_2_8 h
  private theorem pass19_2_9 : allSteps graph19_2.1 kids19_2_9 (starPaths graph19_2.1 s19_2_50 0xba8765432109 8) maps19_2_9 = true := by decide +kernel
  theorem branch19_2_9 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_2_9, Remainder graph19_2.1 B m keys) :
      Remainder graph19_2.1 s19_2_50 m keys :=
    reduce 0xba8765432109 8 maps19_2_9 pass19_2_9 h
  private theorem pass19_2_10 : allSteps graph19_2.1 kids19_2_10 (starPaths graph19_2.1 s19_2_51 0xba9876543210 10) maps19_2_10 = true := by decide +kernel
  theorem branch19_2_10 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_2_10, Remainder graph19_2.1 B m keys) :
      Remainder graph19_2.1 s19_2_51 m keys :=
    reduce 0xba9876543210 10 maps19_2_10 pass19_2_10 h
  private theorem pass19_2_11 : allSteps graph19_2.1 kids19_2_11 (starPaths graph19_2.1 s19_2_52 0xba9876543210 10) maps19_2_11 = true := by decide +kernel
  theorem branch19_2_11 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_2_11, Remainder graph19_2.1 B m keys) :
      Remainder graph19_2.1 s19_2_52 m keys :=
    reduce 0xba9876543210 10 maps19_2_11 pass19_2_11 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_2_12 : allSteps graph19_2.1 kids19_2_12 (starPaths graph19_2.1 s19_2_53 0xba8765432109 8) maps19_2_12 = true := by decide +kernel
  theorem branch19_2_12 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_2_12, Remainder graph19_2.1 B m keys) :
      Remainder graph19_2.1 s19_2_53 m keys :=
    reduce 0xba8765432109 8 maps19_2_12 pass19_2_12 h
  private theorem pass19_2_13 : allSteps graph19_2.1 kids19_2_13 (starPaths graph19_2.1 s19_2_54 0xba9876543210 10) maps19_2_13 = true := by decide +kernel
  theorem branch19_2_13 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_2_13, Remainder graph19_2.1 B m keys) :
      Remainder graph19_2.1 s19_2_54 m keys :=
    reduce 0xba9876543210 10 maps19_2_13 pass19_2_13 h
  private theorem pass19_2_14 : allSteps graph19_2.1 kids19_2_14 (starPaths graph19_2.1 s19_2_55 0xba8765432109 8) maps19_2_14 = true := by decide +kernel
  theorem branch19_2_14 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_2_14, Remainder graph19_2.1 B m keys) :
      Remainder graph19_2.1 s19_2_55 m keys :=
    reduce 0xba8765432109 8 maps19_2_14 pass19_2_14 h
  private theorem pass19_2_15LL : allSteps graph19_2.1 kids19_2_15 (List.take 9 (List.take 19 (starPaths graph19_2.1 s19_2_56 0xb9876543210a 8))) (List.take 9 (List.take 19 maps19_2_15)) = true := by decide +kernel
  private theorem pass19_2_15LR : allSteps graph19_2.1 kids19_2_15 (List.drop 9 (List.take 19 (starPaths graph19_2.1 s19_2_56 0xb9876543210a 8))) (List.drop 9 (List.take 19 maps19_2_15)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_2_15L : allSteps graph19_2.1 kids19_2_15 (List.take 19 (starPaths graph19_2.1 s19_2_56 0xb9876543210a 8)) (List.take 19 maps19_2_15) = true := divide 9 pass19_2_15LL pass19_2_15LR
  private theorem pass19_2_15RL : allSteps graph19_2.1 kids19_2_15 (List.take 9 (List.drop 19 (starPaths graph19_2.1 s19_2_56 0xb9876543210a 8))) (List.take 9 (List.drop 19 maps19_2_15)) = true := by decide +kernel
  private theorem pass19_2_15RR : allSteps graph19_2.1 kids19_2_15 (List.drop 9 (List.drop 19 (starPaths graph19_2.1 s19_2_56 0xb9876543210a 8))) (List.drop 9 (List.drop 19 maps19_2_15)) = true := by decide +kernel
  private theorem pass19_2_15R : allSteps graph19_2.1 kids19_2_15 (List.drop 19 (starPaths graph19_2.1 s19_2_56 0xb9876543210a 8)) (List.drop 19 maps19_2_15) = true := divide 9 pass19_2_15RL pass19_2_15RR
  private theorem pass19_2_15 : allSteps graph19_2.1 kids19_2_15 (starPaths graph19_2.1 s19_2_56 0xb9876543210a 8) maps19_2_15 = true := divide 19 pass19_2_15L pass19_2_15R
  theorem branch19_2_15 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_2_15, Remainder graph19_2.1 B m keys) :
      Remainder graph19_2.1 s19_2_56 m keys :=
    reduce 0xb9876543210a 8 maps19_2_15 pass19_2_15 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps19_2 : List Nat := [0x78a68957945638b34926a25824b2371ab16714813509a05b047036012,0x68a67948b45938935727a25824623b1ab17815613409a05b047036012,0x68967a57945838b34928a25624b2371ab17814613509a05b047036012,0x68967a48b45937935828a25724623b1ab17815613409a05b047036012,0x68a67957845938934b2ab25624823718b17a14613509a05b047036012,0x68a57856948937934b2ab26724523818b17a14613509a05b047036012,0x8ab58956746937934827a26824523b17816a14b13509a05b047036012,0x8ab68956745937934827a25824623b17816a14b13509a05b047036012,0x8ab67857946938934527a25624823b16a15814b13709a05b047036012,0x8ab67858946937934527a25624823b16a15714b13809a05b047036012,0x8ab58956746937934827826a24523b17a16814b13509a05b047036012,0x8ab67958945637834926a25724823b17a16814b13509a05b047036012,0x8ab67858946937934526a25724823b17a15614b13809a05b047036012,0x78969a56845738b3593462ab24823718a16714b12507a05b049026013,0x78969a46845738b3673592ab25823418a15614b12707a05b049026013,0x78969a56848b35934728a25724623b1ab16714513807a05b049036012,0x78969a56848b35934728a26724523b1ab15714613807a05b049036012,0x78969a48b45636835934728a25723b1ab16715812407a05b049026013,0x78969a56748b36835934728a24523b1ab15814612707a05b049026013,0x78969a46745838b35928a25624b2371ab16815713407a05b049036012,0x78969a46845738b35928a25624b2371ab16715813407a05b049036012,0x78969a56745838b35934628a24b2371ab16814712507a05b049026013,0x78969a56845738b35934628a24b2371ab16714812507a05b049026013,0x8ab69a58946737935634827824523b16815714b12a07a05b049026013,0x69a58946845738b3793562ab27823418a16714b12507a05b049026013,0x69a58946845738b37928a26724b2351ab17815613407a05b049036012,0x69a58947845638b37928a26724b2351ab16815713407a05b049036012,0x69a67858948b37934528a25624723b1ab15714613807a05b049036012,0x69a67858948b37934528a25724623b1ab15614713807a05b049036012,0x69a58948b46737936834528a25723b1ab17815612407a05b049026013,0x69a58956748b37936834528a24723b1ab17814612507a05b049026013,0x69a67857948b38934528a25624723b1ab15814613707a05b049036012,0x69a57956848b38936734528a24723b1ab17814612507a05b049026013,0x69a57956848b38934728a26724523b1ab17814613507a05b049036012,0x78969a56745838b34928a25b24623717a16814b1350ab059047036012,0x78969a56745836835b34928a24b23718b17a1461250ab059047026013,0x78969a56748b36835b34928a24523717a15814612b0ab059047026013,0x78969a46845b36735834928a25723b18b17a1561240ab059047026013,0x78969a48b45636735834928a25723b17a16815b1240ab059047026013,0x78969a56845b38b36734927a24823518a15714612b0ab059047026013,0x78969a56848b36735b34927a24523818a15714612b0ab059047026013,0x78969a48b45636835734927a25823b18a16715b1240ab059047026013,0x78969a58b45636835734927a24823b18a16714b1250ab059047026013,0x78a69a56848937935b34625724b23818b16714512a0ab059047026013,0x78a69a48945637936835b28b25723416715814b12a0ab059047026013,0x69a57848945638b37928a25b24723617a16814b1350ab067059034012,0x69a57848945638b37928a26724b23517a16815b1340ab059047036012,0x69a57848945b37936828a25624723b18b17a1461350ab067059034012,0x69a57848945638b37927a26824b23518a16715b1340ab059047036012,0x78a69a48945736835934b28b2562371ab16715812407905b04602a013,0x78a69a56845938935734b28b2472361ab16714812507905b04602a013,0x78a69a48945b36835934726725823b18b15714612a0ab079056024013,0x78a69a56848936735934b25b24723818b15714612a0ab079045026013,0x78a69a56748938b35934625824b23716815b14712a0ab079045026013,0x78a69a48b45938935734626725823b16815b14712a0ab079056024013,0x69a58948b46737835634928a25723b17a16815b1240ab079045026013,0x69a58948b46737835b34928a25723617a16814512b0ab079056024013,0x69a58947845b36835734928a26723b18b17a1461250ab079056024013,0x69a58b48946737835934b28a25723617a16814512b0ab079056024013,0x69a57848946736835934b28a25b23718b17a1451260ab079056024013,0x69a57848945b36835934728a26723b18b17a1461250ab079056024013,0x69a58b47845938936728a25724623b17a16814b1350ab079056034012,0x69a58b48945737835934627a26823b18a16714b1250ab079056024013,0x69a58b47845938935734627a26823b18a16714b1250ab079056024013,0x69a67848b45938935727a25824623b18a15b1471360ab079056034012,0x79a68956745838b34928a25b24623717816a14b1350ab059047036012,0x79a68957845638b36734928a24b23516a15b1481270ab059047026013,0x79a68948b45636735834928a25723b17816a15b1240ab059047026013,0x79a68957845638b34926a25b24823718a16714b1350ab059047036012,0x79a68958b45637834926a25724823b18a16714b1350ab059047036012,0x79a68a56748936935834b28b24523717815b14612a0ab059047026013,0x79a68a56748938b36934525824b23717815b14612a0ab059047026013,0x79a68a48945637836935b28b25723416715814b12a0ab059047026013,0x79a68a48945638b36935727825b23416715814b12a0ab059047026013,0x79a68a46945838936735b28b25723417815614b12a0ab059047026013,0x79a68a58b46938936734525724823b17815614b12a0ab059047026013,0x79a68a57846938935634b25b24823718b16714512a0ab059047026013,0x79a68a57846938935634b28b24523716715b14812a0ab059047026013,0x79a56848b46938936734528a25723b17816a15b1240ab059047026013,0x79a56848b46938936735b28a25723417816a14512b0ab059047026013,0x79a67858b46938934526a25724823b18a15614b1370ab059047036012,0x89a67a58b46937935634827824523b16815714b12a0ab059047026013,0x89a67a58b46937936834525724823b17815614b12a0ab059047026013,0x89a67a46945838b37935627825b23416815714b12a0ab059047026013,0x89a67a56948b36835734925824723b17815b14612a0ab079045026013,0x89a67a48b45936935834726825723b17815b14612a0ab079056024013,0x89a67a47845936935834b26825b23718b15714612a0ab079056024013,0x89a67858b46937934527a25624823b16a15714b1380ab059047036012,0x89a58b56746937934827a26824523b17816a14b1350ab059047036012,0x89a57846945b36735934827a26823b18b16a1471250ab079056024013,0x89a56948b46736835734927a25823b17816a15b1240ab079045026013,0x89a56748b46936835934727a25823b17816a15b1240ab079045026013,0x89a67948b45636835734927a25823b17816a15b1240ab059047026013,0x89a67958b45636835734927a24823b17816a14b1250ab059047026013,0x89a56748b46937936834527a25823b17816a15b1240ab059047026013,0x89a58b56746937936834527a24823b17816a14b1250ab059047026013,0x89a67846945738b35926a25824b23717a15b1481360ab079056034012,0x89a67846945738b35926a25b24823717a15814b1360ab079056034012,0x89a56847945b37836926a25724823b18b17a1461350ab067059034012,0x89a67956845b37834926a25724823b18b17a1461350ab059047036012,0x89a67858b46937934526a25724823b17a15614b1380ab059047036012,0x89a56748b46937935827826a24523b17a16815b1340ab059047036012,0x89a56746945838b37927826a24b23517a16815b1340ab059047036012,0x89a58b56746937934827826a24523b17a16814b1350ab059047036012,0x89a58b46745937836926a25724823b17a16814b1350ab079056034012,0x89a58b47945637836926a25724823b17a16814b1350ab067059034012,0x89a67958b45637834926a25724823b17a16814b1350ab059047036012,0x89a57846745938b36926a25b24823717a16814b1350ab079056034012,0x89a57847945638b36926a25b24823717a16814b1350ab067059034012,0x89a67957845638b34926a25b24823717a16814b1350ab059047036012,0x89a58b46745936935734827826a23b17a16814b1250ab079056024013,0x89a58b46945736735934827826a23b17a16814b1250ab079056024013,0x89a58b47846936735934b26a25723817a16814512b0ab079056024013,0x89a67a48b45936935834726825723b1ab17815612407905b04602a013,0x89a67a48b45936935834727825623b1ab16815712407905b04602a013,0x89a67a56945838b35734927824b2361ab16814712507905b04602a013,0x89a67946845738b35926a25824b2371ab17815613407a05b049036012,0x89a67947845638b35926a25824b2371ab16815713407a05b049036012,0x89a67948b45637835926a25824723b1ab16815713407a05b049036012,0x89a67956848b35934727826a24523b1ab15714613807a05b049036012,0x89a56946745838b37927826a24b2351ab16815713407a05b049036012,0x89a56948b46737935827826a24523b1ab16815713407a05b049036012,0x89a56946845738b37927826a24b2351ab16715813407a05b049036012,0x89a57948b45636735834927826a23b1ab16814712507a06905b024013,0x89a57948b46737835634926a25823b1ab16814512707a06905b024013,0x89a67847945638b35926a25824b2371ab15714813607a06905b034012,0x89a56748b47937835934626a25823b1ab16814512707a06905b024013,0x89a56747945836835934b28b26a2371ab17814612507a06905b024013,0x89a56748b45937936826a25824723b1ab17814613507a06905b034012,0x89a56748b45937935834627826a23b1ab16814712507a06905b024013,0x89a67956847835934b2ab25724623818b16a14513707a05b049036012,0x89a67957846835934b2ab25624723818b16a14513707a05b049036012,0x89a57856946837934b2ab26724523818b16a14713507a05b049036012,0x89a56746845938b3792ab25824723617816a14b13507a06905b034012,0x89a56846745938b3792ab25724823617816a14b13507a06905b034012]
theorem sub19_2 : reps19_2 ⊆ reps19_2 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_2_0 : Remainder graph19_2.1 s19_2_0 19 reps19_2 :=
    close reps19_2 [x11,x12,x13,x14,x16,x21,x22,x24,x26,x31,x32,x33,x39,x40,x41,x45,x46] [784361377960670691574263456596095, 946151862364948960849172145635383] sub19_2 (by decide +kernel)
  theorem end19_2_1 : Remainder graph19_2.1 s19_2_1 19 reps19_2 :=
    close reps19_2 [x11,x12,x13,x15,x16,x21,x22,x23,x26,x31,x32,x33] [] sub19_2 (by decide +kernel)
  theorem end19_2_2 : Remainder graph19_2.1 s19_2_2 19 reps19_2 :=
    close reps19_2 [x11,x12,x13,x15,x16,x21,x23,x24,x26,x30,x31,x33,x39,x40,x45,x46,x47] [946151866898420784404032557416505, 946151866898420784404032557416504] sub19_2 (by decide +kernel)
  theorem end19_2_3 : Remainder graph19_2.1 s19_2_3 19 reps19_2 :=
    close reps19_2 [x11,x12,x13,x15,x16,x22,x23,x24,x26,x30,x31,x32,x41,x46,x47,x51] [946151862649397754465789541613630, 784360221925355685085116146516098] sub19_2 (by decide +kernel)
  theorem end19_2_4 : Remainder graph19_2.1 s19_2_4 19 reps19_2 :=
    close reps19_2 [x11,x13,x14,x15,x16,x21,x22,x24,x26,x30,x31,x32,x33,x40,x41,x45,x46,x47,x51] [946151862648290949821366964584508, 946151867466211566992829672849471, 946151862648290949821366964584507, 784360221925355685085116146516100, 946151862648290949821366964584506, 784360221925355685085116146516099] sub19_2 (by decide +kernel)
  theorem end19_2_5 : Remainder graph19_2.1 s19_2_5 19 reps19_2 :=
    close reps19_2 [x13,x12,x14,x15,x16,x21,x22,x23,x24,x26,x30,x32,x33,x41,x46,x47,x51] [946151867465104762348407095820349, 946151867466211566992829672849472] sub19_2 (by decide +kernel)
end
private def u19_2_6x0 := Classify.Keys.row 8 0x0ab18a27a69a059389479578
private def u19_2_6x1 := Classify.Keys.row 8 0x0ab18a27a69a059389479678
private def u19_2_36x0 := Classify.Keys.row 8 0x07a1ab28a69a05938947948b
private def u19_2_36x1 := Classify.Keys.row 8 0x07a1ab28a69a05938947958b
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end19_2_6x0 : Remainder graph19_2.1 u19_2_6x0 19 reps19_2 :=
    close reps19_2 [x62,x6,x16,x33,x26,x41,x0,x1,x2,x3,x50,x14,x23,x31,x38,x20,x29,x37,x11,x12,x13,x21,x30] [784361382494142515129123868377217, 784361382494142515129123868377211, 784361382494142515129123868377214, 784361382494142515129123868377212, 946151871715234596931102887641135, 784519843919289952378363540144128, 946150711429789755855151720562766, 946150711429789755855151720562767, 946151871716341401575525464670256, 946151871715234596931102887641134, 946151871715234596931102887641133, 784519843637054768054729562390529] sub19_2 (by decide +kernel)
  private theorem end19_2_6x1 : Remainder graph19_2.1 u19_2_6x1 19 reps19_2 :=
    close reps19_2 [x6,x16,x33,x62,x26,x41,x5,x0,x1,x2,x15,x24,x32,x39,x20,x29,x37,x44,x11,x12,x13,x21,x30] [784360217391883861530255734734981, 784360217391883861530255734734982, 784361377960670691574263456596088, 784361377960670691574263456596090, 784361382494142515129123868377209, 784361382494142515129123868377207, 784361382494142515129123868377216, 784361377960670691574263456596093, 784361377960670691574263456596084, 784361377960670691574263456596085, 784361382494142515129123868377206, 946150711430896560499574297591888] sub19_2 (by decide +kernel)
  theorem end19_2_6 : Remainder graph19_2.1 s19_2_6 19 reps19_2 := by
    apply split_at [x56]
    have h : ends graph19_2.1 s19_2_6 [x56] = [u19_2_6x0,u19_2_6x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end19_2_6x0,List.forall_mem_cons.mpr ⟨end19_2_6x1,(by simp)⟩⟩
  theorem end19_2_7 : Remainder graph19_2.1 s19_2_7 19 reps19_2 :=
    close reps19_2 [x33,x40,x11,x12,x13,x15,x21,x24,x29,x34,x41,x52] [946150711146447766882972001108035, 946150711146447766882972001108034] sub19_2 (by decide +kernel)
  theorem end19_2_8 : Remainder graph19_2.1 s19_2_8 19 reps19_2 :=
    close reps19_2 [x16,x40,x51,x11,x12,x13,x20,x21,x24,x26,x29,x32,x34,x37,x39,x41,x44] [946151871715234596931102887641123, 946151871715234596931102887641124, 946151871715234596931102887641125, 946151871715234596931102887641126] sub19_2 (by decide +kernel)
  theorem end19_2_9 : Remainder graph19_2.1 s19_2_9 19 reps19_2 :=
    close reps19_2 [x16,x40,x11,x12,x15,x20,x21,x22,x26,x29,x32,x34,x37,x39,x41,x44,x52,x62] [946151871716341401575525464670248, 946151871716341401575525464670247, 946151871716341401575525464670249, 946151871716341401575525464670250] sub19_2 (by decide +kernel)
  theorem end19_2_10 : Remainder graph19_2.1 s19_2_10 19 reps19_2 :=
    close reps19_2 [x40,x16,x11,x15,x20,x22,x24,x26,x29,x32,x34,x37,x39,x41] [784518683068267938010721840529413, 784518683068267938010721840529412] sub19_2 (by decide +kernel)
  theorem end19_2_11 : Remainder graph19_2.1 s19_2_11 19 reps19_2 :=
    close reps19_2 [x40,x16,x51,x12,x13,x15,x20,x21,x22,x24,x29,x32,x34,x41,x52,x62] [946150711429789755855151720562753, 946151871715234596931102887641122, 946150711430896560499574297591876, 946150711430896560499574297591877] sub19_2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_2_12 : Remainder graph19_2.1 s19_2_12 19 reps19_2 :=
    close reps19_2 [x39,x45,x11,x12,x13,x14,x20,x21,x22,x25,x29,x31,x33,x37,x44,x50] [946151862648290949821366964584539, 946151862364948960849172145635418, 784360227026618291232911937896537, 945992255105904924749584675504135] sub19_2 (by decide +kernel)
  theorem end19_2_13 : Remainder graph19_2.1 s19_2_13 19 reps19_2 :=
    close reps19_2 [x15,x45,x11,x12,x22,x23,x25,x30,x31,x33,x44] [946151862649397754465789541613679, 946151862649397754465789541613680] sub19_2 (by decide +kernel)
  theorem end19_2_14 : Remainder graph19_2.1 s19_2_14 19 reps19_2 :=
    close reps19_2 [x15,x45,x51,x11,x13,x14,x20,x21,x22,x25,x29,x30,x31,x40,x44,x50] [784360227025511486584366196195426, 784360227025511486584366196195427, 946151862648290949821366964584537, 946151867466211566992829672849518] sub19_2 (by decide +kernel)
  theorem end19_2_15 : Remainder graph19_2.1 s19_2_15 19 reps19_2 :=
    close reps19_2 [x15,x45,x51,x12,x13,x14,x20,x21,x22,x23,x25,x29,x30,x33,x37,x40,x44,x50] [946151862649397754465789541613664, 946151862649397754465789541613665, 946151867466211566992829672849515, 946151867466211566992829672849512] sub19_2 (by decide +kernel)
  theorem end19_2_16 : Remainder graph19_2.1 s19_2_16 19 reps19_2 :=
    close reps19_2 [x51,x32,x40,x11,x12,x13,x20,x14,x21,x22,x29,x23,x37,x44,x50] [784360226742169497612186476740718, 784361387595405121276919659757679, 784360226742169497612186476740719, 784361387595405121276919659757678, 945993415674691754797715562037258, 945992254822562935777404956049414, 784360217391883861530255734734950, 784360221925355685085116146516069, 784361383061933297722044148482149, 784361378245119485195004017246310, 784361387595405121276919659757671, 784361387594298316628373918056536] sub19_2 (by decide +kernel)
  theorem end19_2_17 : Remainder graph19_2.1 s19_2_17 19 reps19_2 :=
    close reps19_2 [x51,x32,x25,x11,x12,x13,x20,x14,x22,x29,x30,x37,x44,x38,x50] [784361383060826493073498406781019, 946151871998576585903282607095902, 784361383060826493073498406781018, 946151871998576585903282607095903, 784361383060826493073498406781020, 784361387594298316628373918056541, 784361377961777496222809198297195, 784361387595405121276919659757672, 784361377961777496222809198297196, 784361387595405121276919659757673, 784361377961777496222809198297197, 784361387595405121276919659757674] sub19_2 (by decide +kernel)
  theorem end19_2_18 : Remainder graph19_2.1 s19_2_18 19 reps19_2 :=
    close reps19_2 [x15,x32,x45,x25,x40,x46,x11,x12,x20,x14,x22,x29,x30,x37,x44,x50] [945993406039957325099182523547656, 784518683068267938010721840529415, 945992245755619288667669032992776, 945992254822562935777404956049417, 784519843919289952378363540144135, 784519843919289952378363540144134] sub19_2 (by decide +kernel)
  theorem end19_2_19 : Remainder graph19_2.1 s19_2_19 19 reps19_2 :=
    close reps19_2 [x15,x32,x25,x40,x11,x13,x21,x30,x50] [945993415674691754797715562037260, 784518683067161133362176098828299, 784519843920396757026909281845259, 784519843920396757026909281845258] sub19_2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_2_20 : Remainder graph19_2.1 s19_2_20 19 reps19_2 :=
    close reps19_2 [x51,x15,x25,x12,x13,x20,x21,x22,x29,x30,x37,x31,x44,x38,x50] [946151871999683390547705184125030, 946151871999683390547705184125029, 946150711146447766882972001108069, 946151871999683390547705184125031, 946150711146447766882972001108070, 946150711147554571527394578137176, 784360217391883861530255734734944, 784360217675225850502450553684065, 784361377961777496222809198297185, 946151871999683390547705184125028, 784361378245119485195004017246304, 946150711147554571527394578137175] sub19_2 (by decide +kernel)
  theorem end19_2_21 : Remainder graph19_2.1 s19_2_21 19 reps19_2 :=
    close reps19_2 [x15,x32,x45,x25,x40,x46,x12,x13,x20,x14,x21,x22,x29,x37,x44,x50] [946151871716341401575525464670306, 946150711429789755855151720562796, 946150711429789755855151720562786, 946150711429789755855151720562793, 946151871716341401575525464670316, 946151871716341401575525464670313] sub19_2 (by decide +kernel)
  theorem end19_2_22 : Remainder graph19_2.1 s19_2_22 19 reps19_2 :=
    close reps19_2 [x32,x39,x25,x40,x11,x12,x13,x14,x21,x29,x37,x50] [946151871715234596931102887641180, 946151871715234596931102887641181, 784361387595405121276919659757680, 945993415674691754797715562037259] sub19_2 (by decide +kernel)
  theorem end19_2_23 : Remainder graph19_2.1 s19_2_23 19 reps19_2 :=
    close reps19_2 [x15,x32,x45,x25,x40,x46,x12,x13,x20,x14,x21,x22,x29,x37,x44,x50] [946151871716341401575525464670307, 946150711429789755855151720562797, 946150711429789755855151720562787, 946150711429789755855151720562794, 946151871716341401575525464670317, 946151871716341401575525464670314] sub19_2 (by decide +kernel)
  theorem end19_2_24 : Remainder graph19_2.1 s19_2_24 19 reps19_2 :=
    close reps19_2 [x12,x13,x14,x16,x17,x21,x22,x24,x25,x26,x31,x32,x39,x40,x41,x45,x47] [946151862648290949821366964584500, 946151862648290949821366964584501] sub19_2 (by decide +kernel)
  theorem end19_2_25 : Remainder graph19_2.1 s19_2_25 19 reps19_2 :=
    close reps19_2 [x12,x13,x15,x16,x17,x21,x23,x24,x25,x26,x30,x31] [] sub19_2 (by decide +kernel)
  theorem end19_2_26 : Remainder graph19_2.1 s19_2_26 19 reps19_2 :=
    close reps19_2 [x15,x12,x13,x16,x17,x22,x23,x24,x25,x26,x30,x31,x32,x33,x45,x47] [946151862649397754465789541613619, 946151867465104762348407095820342] sub19_2 (by decide +kernel)
  theorem end19_2_27 : Remainder graph19_2.1 s19_2_27 19 reps19_2 :=
    close reps19_2 [x25,x33,x51,x12,x13,x15,x17,x20,x21,x22,x26,x29,x32,x37,x39,x44,x52,x62] [784361382494142515129123868377202, 784361382495249319777669610078321, 784361377960670691574263456596083, 945993415390242961181113265553431] sub19_2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_2_28 : Remainder graph19_2.1 s19_2_28 19 reps19_2 :=
    close reps19_2 [x33,x25,x51,x12,x13,x15,x17,x20,x21,x24,x26,x29,x30,x39,x41,x44] [946150711146447766882972001108038, 946150711146447766882972001108039, 946150711146447766882972001108040, 946150711146447766882972001108041] sub19_2 (by decide +kernel)
  theorem end19_2_29 : Remainder graph19_2.1 s19_2_29 19 reps19_2 :=
    close reps19_2 [x25,x33,x12,x13,x15,x17,x20,x22,x24,x26,x29,x30,x32,x37,x41,x52,x62] [946150711429789755855151720562762, 946150711429789755855151720562763, 946150711429789755855151720562765, 946150711429789755855151720562764] sub19_2 (by decide +kernel)
  theorem end19_2_30 : Remainder graph19_2.1 s19_2_30 19 reps19_2 :=
    close reps19_2 [x16,x25,x12,x13,x17,x21,x26,x30,x32,x39,x44,x52] [946151871715234596931102887641132, 946151871715234596931102887641131] sub19_2 (by decide +kernel)
  theorem end19_2_31 : Remainder graph19_2.1 s19_2_31 19 reps19_2 :=
    close reps19_2 [x25,x16,x15,x17,x20,x22,x24,x26,x30,x32,x37,x41] [784519843637054768054729562390531, 784519843919289952378363540144130] sub19_2 (by decide +kernel)
  theorem end19_2_32 : Remainder graph19_2.1 s19_2_32 19 reps19_2 :=
    close reps19_2 [x45,x24,x12,x13,x14,x16,x20,x21,x25,x29,x31,x33,x37,x40,x44] [946151862364948960849172145635412, 784360221926462489733661888217174] sub19_2 (by decide +kernel)
  theorem end19_2_33 : Remainder graph19_2.1 s19_2_33 19 reps19_2 :=
    close reps19_2 [x15,x24,x12,x13,x16,x22,x25,x29,x30,x31,x46,x50] [946151867465104762348407095820374, 946151867465104762348407095820373] sub19_2 (by decide +kernel)
  theorem end19_2_34 : Remainder graph19_2.1 s19_2_34 19 reps19_2 :=
    close reps19_2 [x15,x32,x45,x25,x40,x46,x12,x13,x20,x14,x21,x22,x29,x37,x44,x50] [784360221925355685085116146516053, 784361377960670691574263456596051, 784361383061933297722044148482133, 784361387594298316628373918056529, 784360217676332655150996295385171, 784360226743276302260732218441809] sub19_2 (by decide +kernel)
  theorem end19_2_35 : Remainder graph19_2.1 s19_2_35 19 reps19_2 :=
    close reps19_2 [x15,x24,x25,x40,x12,x13,x20,x21,x30,x31,x44,x50] [784360221925355685085116146516052, 946150711146447766882972001108050, 946150711146447766882972001108051, 946150711146447766882972001108049] sub19_2 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end19_2_36x0 : Remainder graph19_2.1 u19_2_36x0 19 reps19_2 :=
    close reps19_2 [x10,x56,x17,x47,x29,x37,x3,x0,x1,x2,x13,x22,x30,x38,x16,x25,x33,x46,x11,x12,x21,x23,x31] [784361377961777496222809198297109, 784361377961777496222809198297110, 784360217392990666178801476435982, 784360217392990666178801476435981, 784361377961777496222809198297108, 784361377961777496222809198297107, 946151866898420784404032557416472, 946151866899527589048455134445593, 784360217392990666178801476435992, 946151866899527589048455134445594, 784361377961777496222809198297113, 784361377961777496222809198297114] sub19_2 (by decide +kernel)
  private theorem end19_2_36x1 : Remainder graph19_2.1 u19_2_36x1 19 reps19_2 :=
    close reps19_2 [x56,x17,x41,x10,x29,x37,x0,x1,x2,x3,x46,x14,x23,x31,x38,x16,x25,x33,x11,x12,x21,x22,x30] [784361382495249319777669610078226, 784361382495249319777669610078225, 946151866899527589048455134445598, 946151866899527589048455134445597, 946151867466211566992829672849441, 946151867466211566992829672849440, 784361382495249319777669610078223, 784361382495249319777669610078224, 946151866899527589048455134445596, 946151866899527589048455134445595, 946151867466211566992829672849439, 784361382495249319777669610078241] sub19_2 (by decide +kernel)
  theorem end19_2_36 : Remainder graph19_2.1 s19_2_36 19 reps19_2 := by
    apply split_at [x62]
    have h : ends graph19_2.1 s19_2_36 [x62] = [u19_2_36x0,u19_2_36x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end19_2_36x0,List.forall_mem_cons.mpr ⟨end19_2_36x1,(by simp)⟩⟩
  theorem end19_2_37 : Remainder graph19_2.1 s19_2_37 19 reps19_2 :=
    close reps19_2 [x29,x44,x11,x12,x13,x16,x17,x21,x24,x32,x33,x39,x52] [946151866898420784404032557416461, 946151866898420784404032557416462] sub19_2 (by decide +kernel)
  theorem end19_2_38 : Remainder graph19_2.1 s19_2_38 19 reps19_2 :=
    close reps19_2 [x37,x44,x11,x12,x15,x16,x17,x21,x22,x24,x25,x33,x39,x40,x51,x52] [945993411141219931242840050761777, 784519843920396757026909281845297, 945993406041064129743605100576818, 784519843920396757026909281845298] sub19_2 (by decide +kernel)
  theorem end19_2_39 : Remainder graph19_2.1 s19_2_39 19 reps19_2 :=
    close reps19_2 [x29,x44,x62,x11,x12,x15,x16,x17,x21,x22,x25,x32,x33,x34,x39,x40] [946151866899527589048455134445585, 946151866899527589048455134445586, 946151866899527589048455134445590, 946151866899527589048455134445589] sub19_2 (by decide +kernel)
  theorem end19_2_40 : Remainder graph19_2.1 s19_2_40 19 reps19_2 :=
    close reps19_2 [x29,x44,x62,x12,x13,x15,x16,x17,x21,x22,x24,x25,x32,x33,x34,x40,x51,x52] [946151866899527589048455134445583, 946151866899527589048455134445584, 946151866899527589048455134445587, 946151866899527589048455134445588] sub19_2 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_2_0 : Remainder graph19_2.1 s19_2_41 19 reps19_2 := by
    apply branch19_2_0
    unfold kids19_2_0
    exact List.forall_mem_cons.mpr ⟨end19_2_0,List.forall_mem_cons.mpr ⟨end19_2_1,List.forall_mem_cons.mpr ⟨end19_2_2,List.forall_mem_cons.mpr ⟨end19_2_3,List.forall_mem_cons.mpr ⟨end19_2_4,List.forall_mem_cons.mpr ⟨end19_2_5,(by simp)⟩⟩⟩⟩⟩⟩
  private theorem joined19_2_1 : Remainder graph19_2.1 s19_2_42 19 reps19_2 := by
    apply branch19_2_1
    unfold kids19_2_1
    exact List.forall_mem_cons.mpr ⟨end19_2_7,List.forall_mem_cons.mpr ⟨end19_2_8,List.forall_mem_cons.mpr ⟨end19_2_9,List.forall_mem_cons.mpr ⟨end19_2_10,List.forall_mem_cons.mpr ⟨end19_2_11,(by simp)⟩⟩⟩⟩⟩
  private theorem joined19_2_2 : Remainder graph19_2.1 s19_2_43 19 reps19_2 := by
    apply branch19_2_2
    unfold kids19_2_2
    exact List.forall_mem_cons.mpr ⟨joined19_2_0,List.forall_mem_cons.mpr ⟨end19_2_6,List.forall_mem_cons.mpr ⟨joined19_2_1,(by simp)⟩⟩⟩
  private theorem joined19_2_3 : Remainder graph19_2.1 s19_2_44 19 reps19_2 := by
    apply branch19_2_3
    unfold kids19_2_3
    exact List.forall_mem_cons.mpr ⟨end19_2_12,List.forall_mem_cons.mpr ⟨end19_2_13,List.forall_mem_cons.mpr ⟨end19_2_14,List.forall_mem_cons.mpr ⟨end19_2_15,(by simp)⟩⟩⟩⟩
  private theorem joined19_2_4 : Remainder graph19_2.1 s19_2_45 19 reps19_2 := by
    apply branch19_2_4
    unfold kids19_2_4
    exact List.forall_mem_cons.mpr ⟨end19_2_16,List.forall_mem_cons.mpr ⟨end19_2_17,List.forall_mem_cons.mpr ⟨end19_2_18,List.forall_mem_cons.mpr ⟨end19_2_19,List.forall_mem_cons.mpr ⟨end19_2_20,List.forall_mem_cons.mpr ⟨end19_2_21,(by simp)⟩⟩⟩⟩⟩⟩
  private theorem joined19_2_5 : Remainder graph19_2.1 s19_2_46 19 reps19_2 := by
    apply branch19_2_5
    unfold kids19_2_5
    exact List.forall_mem_cons.mpr ⟨end19_2_22,List.forall_mem_cons.mpr ⟨end19_2_23,(by simp)⟩⟩
  private theorem joined19_2_6 : Remainder graph19_2.1 s19_2_47 19 reps19_2 := by
    apply branch19_2_6
    unfold kids19_2_6
    exact List.forall_mem_cons.mpr ⟨joined19_2_3,List.forall_mem_cons.mpr ⟨joined19_2_4,List.forall_mem_cons.mpr ⟨joined19_2_5,(by simp)⟩⟩⟩
  private theorem joined19_2_7 : Remainder graph19_2.1 s19_2_48 19 reps19_2 := by
    apply branch19_2_7
    unfold kids19_2_7
    exact List.forall_mem_cons.mpr ⟨end19_2_24,List.forall_mem_cons.mpr ⟨end19_2_25,List.forall_mem_cons.mpr ⟨end19_2_26,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_2_8 : Remainder graph19_2.1 s19_2_49 19 reps19_2 := by
    apply branch19_2_8
    unfold kids19_2_8
    exact List.forall_mem_cons.mpr ⟨end19_2_27,List.forall_mem_cons.mpr ⟨end19_2_28,List.forall_mem_cons.mpr ⟨end19_2_29,List.forall_mem_cons.mpr ⟨end19_2_30,List.forall_mem_cons.mpr ⟨end19_2_31,(by simp)⟩⟩⟩⟩⟩
  private theorem joined19_2_9 : Remainder graph19_2.1 s19_2_50 19 reps19_2 := by
    apply branch19_2_9
    unfold kids19_2_9
    exact List.forall_mem_cons.mpr ⟨joined19_2_7,List.forall_mem_cons.mpr ⟨joined19_2_8,(by simp)⟩⟩
  private theorem joined19_2_10 : Remainder graph19_2.1 s19_2_51 19 reps19_2 := by
    apply branch19_2_10
    unfold kids19_2_10
    exact List.forall_mem_cons.mpr ⟨end19_2_32,List.forall_mem_cons.mpr ⟨end19_2_33,(by simp)⟩⟩
  private theorem joined19_2_11 : Remainder graph19_2.1 s19_2_52 19 reps19_2 := by
    apply branch19_2_11
    unfold kids19_2_11
    exact List.forall_mem_cons.mpr ⟨end19_2_34,List.forall_mem_cons.mpr ⟨end19_2_35,(by simp)⟩⟩
  private theorem joined19_2_12 : Remainder graph19_2.1 s19_2_53 19 reps19_2 := by
    apply branch19_2_12
    unfold kids19_2_12
    exact List.forall_mem_cons.mpr ⟨joined19_2_10,List.forall_mem_cons.mpr ⟨joined19_2_11,(by simp)⟩⟩
  private theorem joined19_2_13 : Remainder graph19_2.1 s19_2_54 19 reps19_2 := by
    apply branch19_2_13
    unfold kids19_2_13
    exact List.forall_mem_cons.mpr ⟨end19_2_37,List.forall_mem_cons.mpr ⟨end19_2_38,List.forall_mem_cons.mpr ⟨end19_2_39,List.forall_mem_cons.mpr ⟨end19_2_40,(by simp)⟩⟩⟩⟩
  private theorem joined19_2_14 : Remainder graph19_2.1 s19_2_55 19 reps19_2 := by
    apply branch19_2_14
    unfold kids19_2_14
    exact List.forall_mem_cons.mpr ⟨end19_2_36,List.forall_mem_cons.mpr ⟨joined19_2_13,(by simp)⟩⟩
  private theorem joined19_2_15 : Remainder graph19_2.1 s19_2_56 19 reps19_2 := by
    apply branch19_2_15
    unfold kids19_2_15
    exact List.forall_mem_cons.mpr ⟨joined19_2_2,List.forall_mem_cons.mpr ⟨joined19_2_6,List.forall_mem_cons.mpr ⟨joined19_2_9,List.forall_mem_cons.mpr ⟨joined19_2_12,List.forall_mem_cons.mpr ⟨joined19_2_14,(by simp)⟩⟩⟩⟩⟩
end
theorem checked19_2 : Pack.Checked graph19_2.1 19 reps19_2 :=
  Orchard.Stage.finish joined19_2_15
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases19_2 : List Nat := []
def set19_2_0 : List Pair := (Classify.Pack.Term.reps19_2.drop 0).zip [.s 0x30800030200000709010000002a02060004000000020a2a00a800000106000002340019,.s 0x3000103220600011000000622002c0100000002000128109a00000006011600040204,.s 0x100010003000000010004000401800100010400040148002a000a00840004004a40d6,.s 0x10000000103010201001000000326000001000000020a003000b80000000601300030020b,.s 0x30100020100000102010200260100014a002401800128010a000c008601560002488e,.s 0x100030006000500020000000401260382010000000002013e0000002203040000110f,.s 0x101120000080201000011001009140436000603240120012200900042012402220060094b,.s 0x43000400040212080000060004000402000800000202880006010000560044008f]
def set19_2_8 : List Pair := (Classify.Pack.Term.reps19_2.drop 8).zip [.s 0x10000000000000000010000000201000104000000060006001800000102001201080185,.s 0x100000100000000010002000800420000010201020102010000e4004200260006014007c8,.s 0x3010000420041001203060400003200000200001200000134060600000342004c0806,.s 0x1030002000003020001080142002600000110002000000118000600000046006c0e53,.s 0x1000000000000000100000100000201020000000a0102010800000006000600180393,.s 0x1050105000e0000010601020302024000150045028100980108028500000116009b,.s 0x100090103000000000100010105000001000c04640081020600090081000500640202,.s 0x2000000060004000000060104016802820100010403080300000a00820300006a460d]
def set19_2_16 : List Pair := (Classify.Pack.Term.reps19_2.drop 16).zip [.s 0x205000000000002001001420006000400080044010c0404010001000000051e05de,.s 0x100010000001104020000010a010a01430085010902600551010c01290181001101780511,.s 0x100050003000800040006000000100002000403040064010400010001020100600237,.s 0x20000000800030081000202040400008000340302000005000010002000000012000642cb,.s 0x2000a010a00000200000c0166008000020100040805000104000a00800006016c408b,.s 0x1000480100018608000416030103030003021502c105410010080800a0000501725486,.s 0x1000000000000000100000100010001000100010009000400010001000000160101,.s 0x800050042010c0006001e0302000b00010200033000010010040100010a1103720e09]
def set19_2_24 : List Pair := (Classify.Pack.Term.reps19_2.drop 24).zip [.s 0x804000012018a000200120303040204210204000000a00380002002200504001200ab,.s 0x10a00180083000002040500008200040302040a0118010c00200002000001164642,.s 0x10001000000100040010201800008010200400186010001060000001205d4,.s 0x1010002010100020004010001400006000800640004002001000104003600040350,.s 0x1020001020100020008006600060000000401020142002601000004003601040358,.s 0x20104000402000104000800080363020000200089001001100101002400140012049b,.s 0x100030010408000104000800040250020000200980021000080101002400140012059b,.s 0x5000401040121000001000002020000000022000405040000000600220004020b]
def set19_2_32 : List Pair := (Classify.Pack.Term.reps19_2.drop 32).zip [.s 0x10002001870800080001140404005102020424018002000002012900a10024000e0095,.s 0x13010200000000001009500112000200200986000a011e01000024000000040dd9,.s 0x2000000000001000300020000000201020030000000060002010200000006003001020186,.s 0x100040006000e0024010000030220044203000105026103000005000501440166101d,.s 0x2000000020004010400060002000203000075010000040211010000050004007504160531,.s 0x100050000000e00040004000003030001000100080260001c0001020102000164023c,.s 0x880005010606020000050a00420085011000400501100c05010000024101080417,.s 0x100030004000600040100010003000211000c0045026501000005000502410462000e]
def set19_2_40 : List Pair := (Classify.Pack.Term.reps19_2.drop 40).zip [.s 0x100040000008500440006000c0303000b0241050801700000018204050205033400600013,.s 0x880015050202060000010a00420085051000400501001c05010000024501020417,.s 0x7000601060000000303030080000500040080030a01010000020403020203,.s 0x200000002020000020006000a0005020200360000020003011000000500200351050c0529,.s 0x100000008000000080002002203000300008100010615012000100004060400500100023e,.s 0x48000a0100008202010a0c008604620100090000000100012e0302000a0412018809ca,.s 0x1010100000001100140010001000110014a00220084004400000042001e1949,.s 0x410002000102000302080401100062012001060900001000160040000a001201b21acd]
def set19_2_48 : List Pair := (Classify.Pack.Term.reps19_2.drop 48).zip [.s 0x30200000001100146012000020110014000020186004400000042011819d2,.s 0x200000020000606020124020800210029000101010100008405040325022808080120,.s 0x20000000000010100000001220303001200090001010003a0000200240004000810101011,.s 0x1010a0000000200030203000100050001001500000000000002100182040f,.s 0x100000000020000010602030003000100050001001500000000000002800114010c,.s 0x40001000a0002010602030006042000050300002000000000010403180106032a,.s 0x80001000800200000000106010004000105000021000000000201000102b20032,.s 0x8000000000054054200020800030100020000061104500000000c00000005000101720007]
def set19_2_56 : List Pair := (Classify.Pack.Term.reps19_2.drop 56).zip [.s 0x1008100150500000001000501010002000010045000390082040000090011116c0905,.s 0x20000004501010006000800100401026000210104050102010084004903080268109c0121,.s 0x3001100340542011000020309024202000311005000300504000006080001000402ad,.s 0x3000400010000000400240001032000050304000100990002000100010001003c1022,.s 0x40000c0021020404040002081000420001040509000200100a00410008001101040139,.s 0x30043010000010100050800440104000405100044000201b60000000a0108001e19d6,.s 0x4000500040004010000010001000100010005000100020001000100000034013b,.s 0x5010900300408002200120003030004800005001100810090010106200000010000a8]
def set19_2_64 : List Pair := (Classify.Pack.Term.reps19_2.drop 64).zip [.s 0x80001000800200000060000040104000005020020000400000200010000b20287,.s 0x1010001000000030182000002040106014001000012015401a20182024c0042004200720646,.s 0x1000001000600860006010003040382020300040004036d0106030000240205031000d2,.s 0x80000011500020502080000020102008100080008008100040100000500050136021f,.s 0x200000003000400030002000200060006006c0000010201020218000400060062020a0544,.s 0x20000000a000000000001000a016805040084000401020480012a0104010600660108075b,.s 0x10001010000060022030303030013010c00210024000000000005011500240404,.s 0x10001000601000012030003030013010c00050024000000000005011500240404]
def set19_2_72 : List Pair := (Classify.Pack.Term.reps19_2.drop 72).zip [.s 0xa002300080402000200030203043b0005060100010000000000010104022202bb,.s 0x800400000311020020001002010003100a0005020500200080100000200110021012bf,.s 0xa0003000a000a0022030302020033000006000021000000000600000503000202,.s 0x604000010001600120007020504050201000100010000000000010311012208bd,.s 0x10100000000000102000403010101000000050014028c000800010000001401540385,.s 0x100000000000000020000000100030002000400010009000800010000010101500006,.s 0x5000400040004000a0000020102000001000000010090000000040005000200bc,.s 0x3000200020002000200000000003b0004000001000302000000040100030200be]
def set19_2_80 : List Pair := (Classify.Pack.Term.reps19_2.drop 80).zip [.s 0x1000500040004011000000002000005000000001000060108000000060000021a000a,.s 0x30006000c00060012030602310005000002150005000000000300010403000202,.s 0x30400001000120106010400170005030902010005000000000001000501260b29,.s 0x10002000303000002010200090020003a0001010d00200008000100040105034e122c,.s 0x301020002000000070003000300010005001100000000000001010110041a,.s 0x80000000004040112010800130004030405000015000000000000011001980911,.s 0x80000000004040122010800230004030505000015000000000000011001981111,.s 0x100000100000400050009000000000000000000020202000200e400400024000402020000]
def set19_2_88 : List Pair := (Classify.Pack.Term.reps19_2.drop 88).zip [.s 0x1010000000002010102100000010400220000022600200020013000400122023000120412,.s 0x1001400000000501042000000c090102030220010400050258080a0041002800190108058a,.s 0x41010000000000050000010001001104100001080800010000000100500404,.s 0x50004000400040100000000000200000100000001019a000000040200000201b6,.s 0x800010111050000120800010306000080021100190081029c010500050850002e0c01,.s 0xc000000020010000000010403040202010001050003020001000000110100089e,.s 0x20002000100030001000100010001010000010000000101000017,.s 0x2010000000002000001020100010400620002001500100120001200450024014003120511]
def set19_2_96 : List Pair := (Classify.Pack.Term.reps19_2.drop 96).zip [.s 0x80020000300020000000200020020000000020002000400000500040201240093,.s 0x300010000000800840100000200040006018200040100000001000190000f,.s 0x90000000200020000000000020402010200020000040201160000000200000096009a,.s 0x100009000201030001000a0842040200820020018004000136010408000054012e0852,.s 0x1000000000000000101080040000201020108014a01020108000600000042005c0fdb,.s 0x1000200000000030101100112011201820118011a0082000201060000005401540155,.s 0x20000000001000103020000220020000200000000010000220102004000240022001004c5,.s 0x10000000000000100100110000201020110010201020104000600000042005c09db]
def set19_2_104 : List Pair := (Classify.Pack.Term.reps19_2.drop 104).zip [.s 0x201080008001a0112041001040102056a0002001003120520011a004806280060042602c8,.s 0x101000008000002100101000004060110000000100262002001300040021a0428003a0112,.a 0xb0a14a17268162420157f135059064934670364736470 0x20000000 2 [0x800001378],.s 0x4a001000000002040a018000000062050400000082008001080500054001240ac6,.s 0x300000001000100000000000401040104000000040102011a0000000200000096009a,.s 0x80000020000000800000a0084000000400104000001800000010400060842032e0948,.s 0x2000200030001000100010001000101000001000000010100001b,.s 0x40000010501060000000e000301020481001402010081010801080000005801020095]
def set19_2_112 : List Pair := (Classify.Pack.Term.reps19_2.drop 112).zip [.s 0x2010301010001004a01020002030a0243006d031001140021052400400029031101340aaf,.s 0x10001090000000004040112010900130005002003890118018800000520001d00100911,.s 0x101040000000001000112030001010200001000810018001800000024000c00080383,.s 0x800000002010604000003000200030000000102000108000c0001050400000393,.s 0x80000000a0000000101000000000400020008000004400122000201000800006e048f,.s 0x80009000801010001010204000104004000180082004200b8010201260800016805c0,.a 0xb051aa0726816252014771596f1340593640364936490 0x20000127 1 [0x3040c00002378],.s 0x10000000600040002000600020308028201000104002a030000080082020001284347]
def set19_2_120 : List Pair := (Classify.Pack.Term.reps19_2.drop 120).zip [.s 0x1010000030001030100000116001401a20088011801ea0152019e01280186002200344f9a,.s 0x110000001206120010000800040008050003420008010001000000000006cd,.s 0x80100001b0002000105000000000200120000040805180028000000020406001e0a81,.s 0x400100008051e000003020001020100010605001101100001000000000196068c,.s 0x10100004100020102010005030102008101110080003401460408000900a00438031d,.s 0x800200008000100000304000401040000050201040020000004000302003a0199,.s 0x1000404000a00140100010102020001001100840200010000110011002100360001,.s 0x20000040002000201240301010200600024008000410180011100100200089a0135]
def set19_2_128 : List Pair := (Classify.Pack.Term.reps19_2.drop 128).zip [.s 0x1080001001000110004040401500004002003860122010201000200052200ac08df,.s 0x1000001010001000100000101010001001100840021001200110011002100360b0b,.s 0x2000000050004000100080044002a03000006000203800242010001020300012801ce,.s 0x20000000302000200000c0162004800020004010200840040010201040006016c061e,.s 0x2000101060001000201000044010a02860110018400420026010a00a2000602565559,.s 0x30b0008000100020004050601420030001400100102011001000500000001ba02cd,.s 0x4300100001040000080544010000020006040000000088051000120102093603cf]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_2_0 : good 19 openCases19_2 set19_2_0 = true := by decide +kernel
  private theorem pass19_2_8 : good 19 openCases19_2 set19_2_8 = true := by decide +kernel
  private theorem pass19_2_16 : good 19 openCases19_2 set19_2_16 = true := by decide +kernel
  private theorem pass19_2_24 : good 19 openCases19_2 set19_2_24 = true := by decide +kernel
  private theorem pass19_2_32 : good 19 openCases19_2 set19_2_32 = true := by decide +kernel
  private theorem pass19_2_40 : good 19 openCases19_2 set19_2_40 = true := by decide +kernel
  private theorem pass19_2_48 : good 19 openCases19_2 set19_2_48 = true := by decide +kernel
  private theorem pass19_2_56 : good 19 openCases19_2 set19_2_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_2_64 : good 19 openCases19_2 set19_2_64 = true := by decide +kernel
  private theorem pass19_2_72 : good 19 openCases19_2 set19_2_72 = true := by decide +kernel
  private theorem pass19_2_80 : good 19 openCases19_2 set19_2_80 = true := by decide +kernel
  private theorem pass19_2_88 : good 19 openCases19_2 set19_2_88 = true := by decide +kernel
  private theorem pass19_2_96 : good 19 openCases19_2 set19_2_96 = true := by decide +kernel
  private theorem pass19_2_104 : good 19 openCases19_2 set19_2_104 = true := by decide +kernel
  private theorem pass19_2_112 : good 19 openCases19_2 set19_2_112 = true := by decide +kernel
  private theorem pass19_2_120 : good 19 openCases19_2 set19_2_120 = true := by decide +kernel
  private theorem pass19_2_128 : good 19 openCases19_2 set19_2_128 = true := by decide +kernel
end
def table19_2 := set19_2_0 ++ set19_2_8 ++ set19_2_16 ++ set19_2_24 ++ set19_2_32 ++ set19_2_40 ++ set19_2_48 ++ set19_2_56 ++ set19_2_64 ++ set19_2_72 ++ set19_2_80 ++ set19_2_88 ++ set19_2_96 ++ set19_2_104 ++ set19_2_112 ++ set19_2_120 ++ set19_2_128
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened19_2 : Eliminate 19 Classify.Pack.Term.reps19_2 openCases19_2 := by
  exact Audit.Short.finish table19_2 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass19_2_0 pass19_2_8) pass19_2_16) pass19_2_24) pass19_2_32) pass19_2_40) pass19_2_48) pass19_2_56) pass19_2_64) pass19_2_72) pass19_2_80) pass19_2_88) pass19_2_96) pass19_2_104) pass19_2_112) pass19_2_120) pass19_2_128) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
theorem final19_2 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 19 Classify.Pack.Term.reps19_2 openCases19_2 :=
  fun k hk => screened19_2 k hk K orderedSign
end Audit.Short
namespace Orchard.Orbit
def graph19_3 : Certificate := ([(0,8),(1,9),(2,10),(3,10),(4,11),(5,11),(6,11),(7,11),(10,11)],[10,11,2,3,0,8,1,9,4,5,6,7],598556,384)
end Orchard.Orbit
namespace Orchard.Stage
def s19_3_0 : List Triple := Classify.Keys.row 11 0x9b18b23b07a16a49a58a026127248259
def s19_3_1 : List Triple := Classify.Keys.row 11 0x9b18b23b07a16a49a58a026127245289
def s19_3_2 : List Triple := Classify.Keys.row 11 0x9b18b23b07a16a49a58a026125248279
def s19_3_3 : List Triple := Classify.Keys.row 11 0x9b18b23b07a16a49a58a026125247289
def s19_3_4 : List Triple := Classify.Keys.row 11 0x9b18b23b07a16a49a58a026124259278
def s19_3_5 : List Triple := Classify.Keys.row 11 0x9b18b23b07a16a49a58a026124257289
def s19_3_6 : List Triple := Classify.Keys.row 11 0x9b18b23b07a16a49a58a025124269278
def s19_3_7 : List Triple := Classify.Keys.row 11 0x9b18b23b07a16a49a58a025124268279
def s19_3_8 : List Triple := Classify.Keys.row 11 0x9b18b23b07a16a49a58a025124267289
def s19_3_9 : List Triple := Classify.Keys.row 11 0x9b18b23b07a16a49a58a024125268279
def s19_3_10 : List Triple := Classify.Keys.row 11 0x9b18b23b07a16a49a58a024125267289
def s19_3_11 : List Triple := Classify.Keys.row 11 0x9b18b23b07a16a49a58a012247256289
def s19_3_12 : List Triple := Classify.Keys.row 11 0x9b18b23b07a16a49a58a012246257289
def s19_3_13 : List Triple := Classify.Keys.row 11 0x9b18b23b07a16a49a58a012245267289
def s19_3_14 : List Triple := Classify.Keys.row 10 0x9b18b23b07a16a45a89a015026034
def s19_3_15 : List Triple := Classify.Keys.row 10 0x9b18b23b07a16a45a89a013025046
def s19_3_16 : List Triple := Classify.Keys.row 11 0x9b18b23b01a47a56a89a027126249258
def s19_3_17 : List Triple := Classify.Keys.row 11 0x9b18b23b01a47a56a89a027126248259
def s19_3_18 : List Triple := Classify.Keys.row 11 0x9b18b23b01a47a56a89a027124259268
def s19_3_19 : List Triple := Classify.Keys.row 10 0x9b13b28b07a18a49a56a016025034
def s19_3_20 : List Triple := Classify.Keys.row 10 0x9b13b28b07a18a49a56a016024035
def s19_3_21 : List Triple := Classify.Keys.row 10 0x9b13b28b07a18a49a56a016023045
def s19_3_22 : List Triple := Classify.Keys.row 10 0x9b13b28b07a18a49a56a014026035
def s19_3_23 : List Triple := Classify.Keys.row 10 0x9b13b28b07a18a49a56a012036045
def s19_3_24 : List Triple := Classify.Keys.row 10 0x9b13b28b07a16a49a58a015026034
def s19_3_25 : List Triple := Classify.Keys.row 10 0x9b13b28b07a16a49a58a015024036
def s19_3_26 : List Triple := Classify.Keys.row 10 0x9b13b28b07a16a49a58a015023046
def s19_3_27 : List Triple := Classify.Keys.row 10 0x9b13b28b07a16a49a58a014026035
def s19_3_28 : List Triple := Classify.Keys.row 10 0x9b13b28b07a16a49a58a014025036
def s19_3_29 : List Triple := Classify.Keys.row 10 0x9b13b28b07a16a49a58a014023056
def s19_3_30 : List Triple := Classify.Keys.row 10 0x9b13b28b07a16a49a58a012036045
def s19_3_31 : List Triple := Classify.Keys.row 10 0x9b13b28b07a16a49a58a012035046
def s19_3_32 : List Triple := Classify.Keys.row 10 0x9b13b28b07a16a49a58a012034056
def s19_3_33 : List Triple := Classify.Keys.row 10 0x9b13b28b07a16a45a89a015026034
def s19_3_34 : List Triple := Classify.Keys.row 10 0x9b13b28b07a16a45a89a015024036
def s19_3_35 : List Triple := Classify.Keys.row 10 0x9b13b28b07a16a45a89a015023046
def s19_3_36 : List Triple := Classify.Keys.row 10 0x9b13b28b07a16a45a89a012035046
def s19_3_37 : List Triple := Classify.Keys.row 10 0x9b13b28b01a47a56a89a027036045
def s19_3_38 : List Triple := Classify.Keys.row 10 0x9b13b28b01a47a56a89a023046057
def s19_3_39 : List Triple := Classify.Keys.row 7 0x9b18b23b07a16a49a58a
def s19_3_40 : List Triple := Classify.Keys.row 7 0x9b18b23b07a16a45a89a
def s19_3_41 : List Triple := Classify.Keys.row 7 0x9b18b23b01a47a56a89a
def s19_3_42 : List Triple := Classify.Keys.row 3 0x9b18b23b
def s19_3_43 : List Triple := Classify.Keys.row 7 0x9b13b28b07a18a49a56a
def s19_3_44 : List Triple := Classify.Keys.row 7 0x9b13b28b07a16a49a58a
def s19_3_45 : List Triple := Classify.Keys.row 7 0x9b13b28b07a16a45a89a
def s19_3_46 : List Triple := Classify.Keys.row 7 0x9b13b28b01a47a56a89a
def s19_3_47 : List Triple := Classify.Keys.row 3 0x9b13b28b
def s19_3_48 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids19_3_0 : List (List Triple) := [s19_3_0,s19_3_1,s19_3_2,s19_3_3,s19_3_4,s19_3_5,s19_3_6,s19_3_7,s19_3_8,s19_3_9,s19_3_10,s19_3_11,s19_3_12,s19_3_13]
private def maps19_3_0 : List Nat := [943157223416355246865046330032141,943455494128111568079836091383818,943455494128111568079836091383816,943157223416355246865046330032140,943157223416355246865046330032133,943157223416355246865046330032139,943157223416355246865046330032131,943455494128111568079836091383811,943455494128111568079836091383813,943455494128111568079836091383809,945853601287927069332915422773258,943157223416355246865046330032137,943455494128111568079836091383815,945853601287927069332915422773251,945853601287927069332915422773250,945853601287927069332915422773256,945853601287927069332915422773255,943157223416355246865046330032134,945853601287927069332915422773253,945853601287927069332915422773252,946151871999683390547705184124933,943157223416355246865046330032132,946151871999683390547705184124931,943455494128111568079836091383810,945853601287927069332915422773249,943157223416355246865046330032128]
def kids19_3_1 : List (List Triple) := [s19_3_14,s19_3_15]
private def maps19_3_1 : List Nat := [946151867448502692682068440383489,946151871981974516236943951659009,946151867466211566992829672849409,946151871999683390547705184124929,946151867448502692682068440383488,946151867466211566992829672849408,946151871981974516236943951659008,946151871999683390547705184124928]
def kids19_3_2 : List (List Triple) := [s19_3_16,s19_3_17,s19_3_18]
private def maps19_3_2 : List Nat := [946148086550710722226653269065728,946148086550710722226653269065729,946148159086259899104661449474048,946148159086259899104661449474049,946148086550710722226653269065730,946148159086259899104661449474050,946149251652969375829659666874369,946149251652969375829659666874368,946149251652969375829659666874370,946150489290777206307050366435330,946150489290777206307050366435328,946150489290777206307050366435329,946149469259616906467308086755329,946149469259616906467308086755328,946149469259616906467308086755330,946150706897424736944698786316290,946150706897424736944698786316288,946150706897424736944698786316289,946151799464134213669697003716610,943158388518613900468052727840770,946151799464134213669697003716609,946151799464134213669697003716608,943158388518613900468052727840769,943157223416355246865046330032128]
def kids19_3_3 : List (List Triple) := [s19_3_39,s19_3_40,s19_3_41]
private def maps19_3_3 : List Nat := [946150566359798206739692466208770,943456953906038752749750722101249,943458114474825582797881608634369,946150711430896560499574297591810,943456808834940398989868890718209,943458041939276405919873428226049,943157223398646372554285097566210,943455648266153568945603474751489,943455720801702745827477125726209,943456795234524928320893702504449,943455634665738098276628286537729,943455489594639744520853517631489,943458032872332758809880813764609,943455711734759098717484511264769,943455494128111568079836091383809,946149247119497552270677093122049,946148086550710722226653269065728,946149247119497552270677093122048,946149392190595906026451862028289,946148159086259899104661449474048,946149392190595906026451862028288,946150552759382736070717277995009,946150480223833559192950689497088,946150552759382736070717277995008,946149251652969375829659666874369,946148091084182545785635842818048,946149251652969375829659666874368,946149405791011376695427050242049,946148168153203546218761126412288,946149405791011376695427050242048,946150566359798206739692466208769,946150489290777206307050366435328,946150566359798206739692466208768,946149469259616906467308086755329,946148236155280899545517674201088,946149469259616906467308086755328,946149478326560553577300701216769,946148240688752723100634777387008,946149478326560553577300701216768,946150711430896560499574297591809,946150706897424736944698786316288,946150711430896560499574297591808,946151790397190566559704389255169,946151717861641389681937800757248,946151790397190566559704389255168,946151799464134213669697003716609,946151722395113213237054903943168,946151799464134213669697003716608,945853601270218195022154190307329,946151867466211566992829672849408,943157223398646372554285097566208]
def kids19_3_4 : List (List Triple) := [s19_3_19,s19_3_20,s19_3_21,s19_3_22,s19_3_23]
private def maps19_3_4 : List Nat := [946151799464134213669697003716612,946151871999683390547705184124932,946151799464134213669697003716611,946151871999683390547705184124931,946151799464134213669697003716610,946151799464134213669697003716609,946151799464134213669697003716608,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_3_5 : List (List Triple) := [s19_3_24,s19_3_25,s19_3_26,s19_3_27,s19_3_28,s19_3_29,s19_3_30,s19_3_31,s19_3_32]
private def maps19_3_5 : List Nat := [946151871999683390547705184124936,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_3_6 : List (List Triple) := [s19_3_33,s19_3_34,s19_3_35,s19_3_36]
private def maps19_3_6 : List Nat := [946151867466211566992829672849411,946151871999683390547705184124931,946151867466211566992829672849410,946151867466211566992829672849409,946151867466211566992829672849408,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids19_3_7 : List (List Triple) := [s19_3_37,s19_3_38]
private def maps19_3_7 : List Nat := [946151799464134213669697003716609,946148086550710722226653269065729,946148086550710722226653269065728,946148159086259899104661449474048,946149251652969375829659666874368,946150489290777206307050366435328,946149469259616906467308086755328,946150706897424736944698786316288,946151799464134213669697003716608,946151871999683390547705184124928]
def kids19_3_8 : List (List Triple) := [s19_3_43,s19_3_44,s19_3_45,s19_3_46]
private def maps19_3_8 : List Nat := [946150566359798206739692466208771,943161008847619040875337012625410,943159848278832210827206126092290,946150711430896560499574297591811,943160936312069863997328832217090,943159703207733857067324294709250,943157223398646372554285097566211,943158615174496203904932529717250,943158542638947027023058878742530,943160927245126216887336217755650,943158606107552556794939915255810,943158388500905026157291495374850,943159689607318386398349106495490,943158529038531556354083690528770,943158383967433202598308921622530,946149247119497552270677093122050,946148086550710722226653269065729,946149247119497552270677093122049,946149392190595906026451862028290,946148159086259899104661449474049,946149392190595906026451862028289,946150552759382736070717277995010,946150480223833559192950689497089,946150552759382736070717277995009,946148159086259899104661449474048,946150480223833559192950689497088,946150552759382736070717277995008,946149251652969375829659666874370,946148091084182545785635842818049,946149251652969375829659666874369,946149405791011376695427050242050,946148168153203546218761126412289,946149405791011376695427050242049,946150566359798206739692466208770,946150489290777206307050366435329,946150566359798206739692466208769,946148168153203546218761126412288,946150489290777206307050366435328,946150566359798206739692466208768,946149469259616906467308086755330,946148236155280899545517674201089,946149469259616906467308086755329,946149478326560553577300701216770,946148240688752723100634777387009,946149478326560553577300701216769,946150711430896560499574297591810,946150706897424736944698786316289,946150711430896560499574297591809,946148240688752723100634777387008,946150706897424736944698786316288,946150711430896560499574297591808,946151790397190566559704389255170,946151717861641389681937800757249,946151790397190566559704389255169,946151799464134213669697003716610,946151722395113213237054903943169,946151799464134213669697003716609,946151867466211566992829672849410,946151867466211566992829672849409,943157223398646372554285097566209,946151722395113213237054903943168,946151867466211566992829672849408,943157223398646372554285097566208]
def kids19_3_9 : List (List Triple) := [s19_3_42,s19_3_47]
private def maps19_3_9 : List Nat := [943616570799817218547871230722048,943616570799817218547871230722049,945696310065194078741682899140609,945993415674691754797715562037249,943458114474825582797881608634369,943319465190319559380337166532609,945854766390185722935921820581889,943161008865327915186098245091329,943157223398646372554285097566209,943157223398646372554285097566208]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_3_0L : allSteps graph19_3.1 kids19_3_0 (List.take 13 (starPaths graph19_3.1 s19_3_39 0xba9876543102 10)) (List.take 13 maps19_3_0) = true := by decide +kernel
  private theorem pass19_3_0R : allSteps graph19_3.1 kids19_3_0 (List.drop 13 (starPaths graph19_3.1 s19_3_39 0xba9876543102 10)) (List.drop 13 maps19_3_0) = true := by decide +kernel
  private theorem pass19_3_0 : allSteps graph19_3.1 kids19_3_0 (starPaths graph19_3.1 s19_3_39 0xba9876543102 10) maps19_3_0 = true := divide 13 pass19_3_0L pass19_3_0R
  theorem branch19_3_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_3_0, Remainder graph19_3.1 B m keys) :
      Remainder graph19_3.1 s19_3_39 m keys :=
    reduce 0xba9876543102 10 maps19_3_0 pass19_3_0 h
  private theorem pass19_3_1 : allSteps graph19_3.1 kids19_3_1 (starPaths graph19_3.1 s19_3_40 0xba9876543210 10) maps19_3_1 = true := by decide +kernel
  theorem branch19_3_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_3_1, Remainder graph19_3.1 B m keys) :
      Remainder graph19_3.1 s19_3_40 m keys :=
    reduce 0xba9876543210 10 maps19_3_1 pass19_3_1 h
  private theorem pass19_3_2L : allSteps graph19_3.1 kids19_3_2 (List.take 12 (starPaths graph19_3.1 s19_3_41 0xba9876543102 10)) (List.take 12 maps19_3_2) = true := by decide +kernel
  private theorem pass19_3_2R : allSteps graph19_3.1 kids19_3_2 (List.drop 12 (starPaths graph19_3.1 s19_3_41 0xba9876543102 10)) (List.drop 12 maps19_3_2) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_3_2 : allSteps graph19_3.1 kids19_3_2 (starPaths graph19_3.1 s19_3_41 0xba9876543102 10) maps19_3_2 = true := divide 12 pass19_3_2L pass19_3_2R
  theorem branch19_3_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_3_2, Remainder graph19_3.1 B m keys) :
      Remainder graph19_3.1 s19_3_41 m keys :=
    reduce 0xba9876543102 10 maps19_3_2 pass19_3_2 h
  private theorem pass19_3_3LL : allSteps graph19_3.1 kids19_3_3 (List.take 12 (List.take 25 (starPaths graph19_3.1 s19_3_42 0xb9876543210a 8))) (List.take 12 (List.take 25 maps19_3_3)) = true := by decide +kernel
  private theorem pass19_3_3LR : allSteps graph19_3.1 kids19_3_3 (List.drop 12 (List.take 25 (starPaths graph19_3.1 s19_3_42 0xb9876543210a 8))) (List.drop 12 (List.take 25 maps19_3_3)) = true := by decide +kernel
  private theorem pass19_3_3L : allSteps graph19_3.1 kids19_3_3 (List.take 25 (starPaths graph19_3.1 s19_3_42 0xb9876543210a 8)) (List.take 25 maps19_3_3) = true := divide 12 pass19_3_3LL pass19_3_3LR
  private theorem pass19_3_3RL : allSteps graph19_3.1 kids19_3_3 (List.take 13 (List.drop 25 (starPaths graph19_3.1 s19_3_42 0xb9876543210a 8))) (List.take 13 (List.drop 25 maps19_3_3)) = true := by decide +kernel
  private theorem pass19_3_3RR : allSteps graph19_3.1 kids19_3_3 (List.drop 13 (List.drop 25 (starPaths graph19_3.1 s19_3_42 0xb9876543210a 8))) (List.drop 13 (List.drop 25 maps19_3_3)) = true := by decide +kernel
  private theorem pass19_3_3R : allSteps graph19_3.1 kids19_3_3 (List.drop 25 (starPaths graph19_3.1 s19_3_42 0xb9876543210a 8)) (List.drop 25 maps19_3_3) = true := divide 13 pass19_3_3RL pass19_3_3RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_3_3 : allSteps graph19_3.1 kids19_3_3 (starPaths graph19_3.1 s19_3_42 0xb9876543210a 8) maps19_3_3 = true := divide 25 pass19_3_3L pass19_3_3R
  theorem branch19_3_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_3_3, Remainder graph19_3.1 B m keys) :
      Remainder graph19_3.1 s19_3_42 m keys :=
    reduce 0xb9876543210a 8 maps19_3_3 pass19_3_3 h
  private theorem pass19_3_4 : allSteps graph19_3.1 kids19_3_4 (starPaths graph19_3.1 s19_3_43 0xba9876543210 10) maps19_3_4 = true := by decide +kernel
  theorem branch19_3_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_3_4, Remainder graph19_3.1 B m keys) :
      Remainder graph19_3.1 s19_3_43 m keys :=
    reduce 0xba9876543210 10 maps19_3_4 pass19_3_4 h
  private theorem pass19_3_5 : allSteps graph19_3.1 kids19_3_5 (starPaths graph19_3.1 s19_3_44 0xba9876543210 10) maps19_3_5 = true := by decide +kernel
  theorem branch19_3_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_3_5, Remainder graph19_3.1 B m keys) :
      Remainder graph19_3.1 s19_3_44 m keys :=
    reduce 0xba9876543210 10 maps19_3_5 pass19_3_5 h
  private theorem pass19_3_6 : allSteps graph19_3.1 kids19_3_6 (starPaths graph19_3.1 s19_3_45 0xba9876543210 10) maps19_3_6 = true := by decide +kernel
  theorem branch19_3_6 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_3_6, Remainder graph19_3.1 B m keys) :
      Remainder graph19_3.1 s19_3_45 m keys :=
    reduce 0xba9876543210 10 maps19_3_6 pass19_3_6 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_3_7 : allSteps graph19_3.1 kids19_3_7 (starPaths graph19_3.1 s19_3_46 0xba9876543210 10) maps19_3_7 = true := by decide +kernel
  theorem branch19_3_7 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_3_7, Remainder graph19_3.1 B m keys) :
      Remainder graph19_3.1 s19_3_46 m keys :=
    reduce 0xba9876543210 10 maps19_3_7 pass19_3_7 h
  private theorem pass19_3_8LL : allSteps graph19_3.1 kids19_3_8 (List.take 15 (List.take 31 (starPaths graph19_3.1 s19_3_47 0xb9876543210a 8))) (List.take 15 (List.take 31 maps19_3_8)) = true := by decide +kernel
  private theorem pass19_3_8LRL : allSteps graph19_3.1 kids19_3_8 (List.take 8 (List.drop 15 (List.take 31 (starPaths graph19_3.1 s19_3_47 0xb9876543210a 8)))) (List.take 8 (List.drop 15 (List.take 31 maps19_3_8))) = true := by decide +kernel
  private theorem pass19_3_8LRR : allSteps graph19_3.1 kids19_3_8 (List.drop 8 (List.drop 15 (List.take 31 (starPaths graph19_3.1 s19_3_47 0xb9876543210a 8)))) (List.drop 8 (List.drop 15 (List.take 31 maps19_3_8))) = true := by decide +kernel
  private theorem pass19_3_8LR : allSteps graph19_3.1 kids19_3_8 (List.drop 15 (List.take 31 (starPaths graph19_3.1 s19_3_47 0xb9876543210a 8))) (List.drop 15 (List.take 31 maps19_3_8)) = true := divide 8 pass19_3_8LRL pass19_3_8LRR
  private theorem pass19_3_8L : allSteps graph19_3.1 kids19_3_8 (List.take 31 (starPaths graph19_3.1 s19_3_47 0xb9876543210a 8)) (List.take 31 maps19_3_8) = true := divide 15 pass19_3_8LL pass19_3_8LR
  private theorem pass19_3_8RLL : allSteps graph19_3.1 kids19_3_8 (List.take 8 (List.take 16 (List.drop 31 (starPaths graph19_3.1 s19_3_47 0xb9876543210a 8)))) (List.take 8 (List.take 16 (List.drop 31 maps19_3_8))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_3_8RLR : allSteps graph19_3.1 kids19_3_8 (List.drop 8 (List.take 16 (List.drop 31 (starPaths graph19_3.1 s19_3_47 0xb9876543210a 8)))) (List.drop 8 (List.take 16 (List.drop 31 maps19_3_8))) = true := by decide +kernel
  private theorem pass19_3_8RL : allSteps graph19_3.1 kids19_3_8 (List.take 16 (List.drop 31 (starPaths graph19_3.1 s19_3_47 0xb9876543210a 8))) (List.take 16 (List.drop 31 maps19_3_8)) = true := divide 8 pass19_3_8RLL pass19_3_8RLR
  private theorem pass19_3_8RRL : allSteps graph19_3.1 kids19_3_8 (List.take 8 (List.drop 16 (List.drop 31 (starPaths graph19_3.1 s19_3_47 0xb9876543210a 8)))) (List.take 8 (List.drop 16 (List.drop 31 maps19_3_8))) = true := by decide +kernel
  private theorem pass19_3_8RRR : allSteps graph19_3.1 kids19_3_8 (List.drop 8 (List.drop 16 (List.drop 31 (starPaths graph19_3.1 s19_3_47 0xb9876543210a 8)))) (List.drop 8 (List.drop 16 (List.drop 31 maps19_3_8))) = true := by decide +kernel
  private theorem pass19_3_8RR : allSteps graph19_3.1 kids19_3_8 (List.drop 16 (List.drop 31 (starPaths graph19_3.1 s19_3_47 0xb9876543210a 8))) (List.drop 16 (List.drop 31 maps19_3_8)) = true := divide 8 pass19_3_8RRL pass19_3_8RRR
  private theorem pass19_3_8R : allSteps graph19_3.1 kids19_3_8 (List.drop 31 (starPaths graph19_3.1 s19_3_47 0xb9876543210a 8)) (List.drop 31 maps19_3_8) = true := divide 16 pass19_3_8RL pass19_3_8RR
  private theorem pass19_3_8 : allSteps graph19_3.1 kids19_3_8 (starPaths graph19_3.1 s19_3_47 0xb9876543210a 8) maps19_3_8 = true := divide 31 pass19_3_8L pass19_3_8R
  theorem branch19_3_8 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_3_8, Remainder graph19_3.1 B m keys) :
      Remainder graph19_3.1 s19_3_47 m keys :=
    reduce 0xb9876543210a 8 maps19_3_8 pass19_3_8 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_3_9 : allSteps graph19_3.1 kids19_3_9 (starPaths graph19_3.1 s19_3_48 0xa9876543210b 6) maps19_3_9 = true := by decide +kernel
  theorem branch19_3_9 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_3_9, Remainder graph19_3.1 B m keys) :
      Remainder graph19_3.1 s19_3_48 m keys :=
    reduce 0xa9876543210b 6 maps19_3_9 pass19_3_9 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps19_3 : List Nat := [0x89b56a47a46845937935827826923418a15713612b09a06703b025014,0x89b56a47a46945837835927926823418a15713612b09a06703b025014,0x69a57848945a36835934728b27924618a16713b12509b07a056023014,0x69a58947845a36835734928b27924618a16713b12509b07a056023014,0x68958a49a45736735934828b27924617816a13b12509b07a056023014,0x68959a48a45736735834928b27924617816a13b12509b07a056023014,0x59a57848946a37936834528b26924718a16713b12509b07a056023014,0x78959a46a45836835734928b26924718a16713b12509b07a056023014,0x89a57946845a36735834928b26924717816a13b12509b07a056023014,0x68959a48a45737935834628b26724917816a13b12509b07a056023014,0x89a57946845a36935834728b26724917816a13b12509b07a056023014,0x78959a48a46736835734928b26924516a15813b12709b07a056023014,0x89a67847945a36935734828b25924616a15813b12709b07a056023014,0x89a67947845a36835734928b25924616a15813b12709b07a056023014,0x59a57848946a37936828b26924723518a16714513b09b07a056034012,0x68959a47846a37935828b25724923618a16714513b09b07a056034012,0x68959a48a46737935828b25724923617816a14513b09b07a056034012,0x68959a48a47936735828b25724623917816a14513b09b07a056034012,0x58a57949a46838936728b26924723517816a14513b09b07a056034012,0x67958a49a46838935728b25924723617816a14513b09b07a056034012,0x89a67846945a37935828b25924723616a15714813b09b07a056034012,0x89a67847945a36935828b25924623716a15714813b09b07a056034012,0x68958a49a46737835928b27924523616a15714813b09b07a056034012,0x78958a49a46736835928b26924523716a15714813b09b07a056034012,0x69a58a48946737835928b27924523616815714a13b09b07a056034012,0x89a57946845a37836928b26724923516a15814713b09b07a056034012,0x89a67946845a37835928b25724923616a15814713b09b07a056034012,0x78959a48a46936835728b26724523916a15814713b09b07a056034012,0x68956a49a46745837835928b27923418a15713b12609b07a036025014,0x69a56848946745a37835928b27923418a15713b12609b07a036025014,0x89a67956846a45735934828b24923717815a13b12609b07a036025014,0x89a67956846a45935734828b24723917815a13b12609b07a036025014,0x67859a48946a45737935828b26923418a15613b12709b07a036025014,0x89a56747946845a37835928b26923416a15813b12709b07a036025014,0x89a56747846a45937935828b26923416815a13b12709b07a036025014,0x89a56747946a45837835928b26923416815a13b12709b07a036025014,0x89a67856947945a35734828b24623916a15813b12709b07a036025014,0x59a57848a46938936727926824523b18b16a14713509b07a056034012,0x59a57848a46937936828926724523b18b16a14713509b07a056034012,0x89a57846945a37936826725924823b18b16a14713509b07a056034012,0x89a57946845a37836926725824923b18b16a14713509b07a056034012,0x69a58a47845937936828925724623b18b16714a13509b07a056034012,0x69a58a48945737936827825924623b18b16714a13509b07a056034012,0x68a59a47945837836928925724623b18b16714a13509b07a056034012,0x68a59a48945737836927925824623b18b16714a13509b07a056034012,0x89a57a56946a45837834927926823b18b14713612509b06703502401a,0x89a57a56846a45937934827826923b18b14713612509b06703502401a,0x89a57a56947846a36834927925823b18b14513712609b06703502401a,0x89a67856946a45735834927924823b18b15a13712609b07a036025014,0x89a67956846a45735934827824923b18b15a13712609b07a036025014]
theorem sub19_3 : reps19_3 ⊆ reps19_3 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_3_0 : Remainder graph19_3.1 s19_3_0 19 reps19_3 :=
    close reps19_3 [x0,x3,x4,x13,x14] [] sub19_3 (by decide +kernel)
  theorem end19_3_1 : Remainder graph19_3.1 s19_3_1 19 reps19_3 :=
    close reps19_3 [x3,x0,x4,x13,x14] [] sub19_3 (by decide +kernel)
  theorem end19_3_2 : Remainder graph19_3.1 s19_3_2 19 reps19_3 :=
    close reps19_3 [x0,x3,x4,x13,x16,x60,x52,x56,x48,x38,x39,x45,x46] [946151717843932515371176568291369, 946151717843932515371176568291370, 943455648248444694634842242285610] sub19_3 (by decide +kernel)
  theorem end19_3_3 : Remainder graph19_3.1 s19_3_3 19 reps19_3 :=
    close reps19_3 [x16,x0,x4,x41,x52,x56,x48,x53,x57,x38] [943456808834940398989868890718252] sub19_3 (by decide +kernel)
  theorem end19_3_4 : Remainder graph19_3.1 s19_3_4 19 reps19_3 :=
    close reps19_3 [x0,x3,x14,x16,x60,x41,x53,x57,x38,x39,x40,x45] [946151722377404338926293671477291, 946151722377404338926293671477292, 943158529038531556354083690528812] sub19_3 (by decide +kernel)
  theorem end19_3_5 : Remainder graph19_3.1 s19_3_5 19 reps19_3 :=
    close reps19_3 [x16,x0,x3,x41,x52,x56,x48,x53,x57,x38] [943159689625027260709110338961450] sub19_3 (by decide +kernel)
  theorem end19_3_6 : Remainder graph19_3.1 s19_3_6 19 reps19_3 :=
    close reps19_3 [x0,x3,x14,x60,x41] [] sub19_3 (by decide +kernel)
  theorem end19_3_7 : Remainder graph19_3.1 s19_3_7 19 reps19_3 :=
    close reps19_3 [x0,x3,x14,x60,x41,x48,x38,x51] [946151867448502692682068440383526] sub19_3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_3_8 : Remainder graph19_3.1 s19_3_8 19 reps19_3 :=
    close reps19_3 [x0,x3,x14,x41,x52,x48,x53,x57,x38] [946151867448502692682068440383525] sub19_3 (by decide +kernel)
  theorem end19_3_9 : Remainder graph19_3.1 s19_3_9 19 reps19_3 :=
    close reps19_3 [x0,x4,x13,x60,x41] [] sub19_3 (by decide +kernel)
  theorem end19_3_10 : Remainder graph19_3.1 s19_3_10 19 reps19_3 :=
    close reps19_3 [x0,x4,x13,x41,x52,x56,x48,x53,x38] [943454333559324738035812267327525] sub19_3 (by decide +kernel)
  theorem end19_3_11 : Remainder graph19_3.1 s19_3_11 19 reps19_3 :=
    close reps19_3 [x4,x3,x5,x13,x14,x16,x41,x52,x56,x48,x53] [945851130545783231933734310658091, 946151722395113213237054903943211] sub19_3 (by decide +kernel)
  theorem end19_3_12 : Remainder graph19_3.1 s19_3_12 19 reps19_3 :=
    close reps19_3 [x3,x4,x5,x13,x14,x16,x41,x52,x48,x53,x57] [945851135079255055488851413844009, 946151717861641389681937800757289] sub19_3 (by decide +kernel)
  theorem end19_3_13 : Remainder graph19_3.1 s19_3_13 19 reps19_3 :=
    close reps19_3 [x3,x4,x13,x14,x41,x52,x56,x48,x53,x57] [943454333559324738035812267327526, 946151867466211566992829672849446] sub19_3 (by decide +kernel)
  theorem end19_3_14 : Remainder graph19_3.1 s19_3_14 19 reps19_3 :=
    close reps19_3 [x12,x11,x23,x26,x27,x31,x32,x34,x39,x41,x42,x45] [946151790397190566559704389255216, 946151790397190566559704389255217] sub19_3 (by decide +kernel)
  theorem end19_3_15 : Remainder graph19_3.1 s19_3_15 19 reps19_3 :=
    close reps19_3 [x14,x11,x24,x26,x27,x30,x31,x32,x34,x35,x41,x42,x45] [946151867448502692682068440383527, 946151867448502692682068440383528] sub19_3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_3_16 : Remainder graph19_3.1 s19_3_16 19 reps19_3 :=
    close reps19_3 [x4,x3,x5,x13,x14,x16,x41,x52,x56,x48,x53] [945852141509999884658893729579054, 946148091084182545785635842818094] sub19_3 (by decide +kernel)
  theorem end19_3_17 : Remainder graph19_3.1 s19_3_17 19 reps19_3 :=
    close reps19_3 [x4,x3,x5,x13,x14,x16,x47,x52,x42,x53,x57] [945852141509999884658893729579053, 946148091084182545785635842818093] sub19_3 (by decide +kernel)
  theorem end19_3_18 : Remainder graph19_3.1 s19_3_18 19 reps19_3 :=
    close reps19_3 [x4,x3,x5,x14,x15,x41,x47,x56,x42,x53,x57] [943455489594639744520853517631535, 946148091084182545785635842818095] sub19_3 (by decide +kernel)
  theorem end19_3_19 : Remainder graph19_3.1 s19_3_19 19 reps19_3 :=
    close reps19_3 [x11,x13,x14,x21,x22,x24,x27,x31,x32,x34,x35,x38,x39,x41,x47,x48,x52,x53,x60] [946151717861641389681937800757277, 943157295934195549432293277974556, 943159689607318386398349106495491, 943159617071769209520582517997570] sub19_3 (by decide +kernel)
  theorem end19_3_20 : Remainder graph19_3.1 s19_3_20 19 reps19_3 :=
    close reps19_3 [x11,x13,x21,x23,x24,x27,x30,x32,x34,x35,x38,x39,x47,x48,x52,x53] [943158383967433202598308921622542, 943158383967433202598308921622534, 943158529038531556354083690528783, 946151722395113213237054903943200] sub19_3 (by decide +kernel)
  theorem end19_3_21 : Remainder graph19_3.1 s19_3_21 19 reps19_3 :=
    close reps19_3 [x13,x11,x14,x22,x23,x24,x27,x30,x31,x32,x35,x39,x41,x47,x52,x60] [946151722395113213237054903943174, 946151722395113213237054903943175, 946151717861641389681937800757251, 946151717861641389681937800757250] sub19_3 (by decide +kernel)
  theorem end19_3_22 : Remainder graph19_3.1 s19_3_22 19 reps19_3 :=
    close reps19_3 [x15,x11,x21,x22,x27,x30,x32,x34,x35,x38,x39,x47,x48,x52] [946151799464134213669697003716636, 943158383967433202598308921622535] sub19_3 (by decide +kernel)
  theorem end19_3_23 : Remainder graph19_3.1 s19_3_23 19 reps19_3 :=
    close reps19_3 [x14,x13,x21,x22,x23,x24,x30,x31,x35,x41,x47,x52] [946151722395113213237054903943182, 946151722395113213237054903943183] sub19_3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_3_24 : Remainder graph19_3.1 s19_3_24 19 reps19_3 :=
    close reps19_3 [x11,x13,x17,x21,x22,x23,x27,x31,x32,x34,x35,x38,x39,x41,x45,x48,x52,x53,x60] [943157223398646372554285097566230, 943159689607318386398349106495512, 943158383967433202598308921622533, 943157223398646372554285097566212] sub19_3 (by decide +kernel)
  theorem end19_3_25 : Remainder graph19_3.1 s19_3_25 19 reps19_3 :=
    close reps19_3 [x11,x13,x21,x23,x24,x30,x31,x34,x38,x39,x48,x52] [943158383967433202598308921622544, 943158383967433202598308921622537] sub19_3 (by decide +kernel)
  theorem end19_3_26 : Remainder graph19_3.1 s19_3_26 19 reps19_3 :=
    close reps19_3 [x11,x13,x17,x22,x23,x24,x27,x30,x31,x32,x34,x35,x38,x41,x45,x48,x52,x60] [946151867466211566992829672849413, 946151867466211566992829672849417, 943158383967433202598308921622545, 946151867466211566992829672849419] sub19_3 (by decide +kernel)
  theorem end19_3_27 : Remainder graph19_3.1 s19_3_27 19 reps19_3 :=
    close reps19_3 [x17,x11,x21,x22,x27,x30,x32,x34,x35,x38,x39,x41,x45,x48,x52] [943157223398646372554285097566231, 943158383967433202598308921622539] sub19_3 (by decide +kernel)
  theorem end19_3_28 : Remainder graph19_3.1 s19_3_28 19 reps19_3 :=
    close reps19_3 [x11,x14] [] sub19_3 (by decide +kernel)
  theorem end19_3_29 : Remainder graph19_3.1 s19_3_29 19 reps19_3 :=
    close reps19_3 [x17,x11,x22,x24,x27,x30,x31,x32,x34,x35,x38,x39,x41,x48,x52] [946151871999683390547705184124932, 943158383967433202598308921622555] sub19_3 (by decide +kernel)
  theorem end19_3_30 : Remainder graph19_3.1 s19_3_30 19 reps19_3 :=
    close reps19_3 [x14,x13,x21,x22,x23,x24,x27,x30,x31,x34,x39,x45,x52] [946151717861641389681937800757272, 943157223398646372554285097566227] sub19_3 (by decide +kernel)
  theorem end19_3_31 : Remainder graph19_3.1 s19_3_31 19 reps19_3 :=
    close reps19_3 [x14,x13,x17,x21,x22,x23,x24,x27,x30,x32,x34,x35,x38,x41,x45,x48,x52,x60] [946151867466211566992829672849424, 946151867466211566992829672849425, 943157223398646372554285097566226, 946151867466211566992829672849435] sub19_3 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_3_32 : Remainder graph19_3.1 s19_3_32 19 reps19_3 :=
    close reps19_3 [x14,x13,x17,x21,x22,x23,x24,x27,x31,x32,x34,x35,x38,x39,x41,x48,x52,x53,x60] [946151871999683390547705184124946, 946151871999683390547705184124947, 946151871999683390547705184124950, 946151871999683390547705184124951] sub19_3 (by decide +kernel)
  theorem end19_3_33 : Remainder graph19_3.1 s19_3_33 19 reps19_3 :=
    close reps19_3 [x11,x13,x17,x21,x22,x23,x27,x31,x32,x34,x35,x39,x41,x42,x45,x47,x48] [946151790397190566559704389255198, 946151790397190566559704389255199, 946151790397190566559704389255202, 946151790397190566559704389255203] sub19_3 (by decide +kernel)
  theorem end19_3_34 : Remainder graph19_3.1 s19_3_34 19 reps19_3 :=
    close reps19_3 [x11,x13,x21,x23,x24,x30,x31,x34,x39,x45,x48,x52] [946151867466211566992829672849441, 946151867466211566992829672849444] sub19_3 (by decide +kernel)
  theorem end19_3_35 : Remainder graph19_3.1 s19_3_35 19 reps19_3 :=
    close reps19_3 [x11,x13,x17,x22,x23,x24,x27,x30,x31,x32,x34,x35,x41,x42,x45,x47,x48,x52,x53] [946151867466211566992829672849416, 946151867466211566992829672849418, 946151867466211566992829672849420, 946151867466211566992829672849421] sub19_3 (by decide +kernel)
  theorem end19_3_36 : Remainder graph19_3.1 s19_3_36 19 reps19_3 :=
    close reps19_3 [x13,x14,x21,x22,x23,x24,x27,x30,x32,x34,x35,x41,x42,x45,x48,x52,x53] [946151867466211566992829672849428, 946151867466211566992829672849429, 946151867466211566992829672849433, 946151867466211566992829672849434] sub19_3 (by decide +kernel)
  theorem end19_3_37 : Remainder graph19_3.1 s19_3_37 19 reps19_3 :=
    close reps19_3 [x11,x13,x14,x15,x16,x21,x22,x23,x24,x30,x31,x33,x34,x39,x41,x46,x51] [945695144962935425138676501331968, 945696237529644901863674718732289] sub19_3 (by decide +kernel)
  theorem end19_3_38 : Remainder graph19_3.1 s19_3_38 19 reps19_3 :=
    close reps19_3 [x13,x11,x14,x15,x16,x22,x23,x24] [] sub19_3 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_3_0 : Remainder graph19_3.1 s19_3_39 19 reps19_3 := by
    apply branch19_3_0
    unfold kids19_3_0
    exact List.forall_mem_cons.mpr ⟨end19_3_0,List.forall_mem_cons.mpr ⟨end19_3_1,List.forall_mem_cons.mpr ⟨end19_3_2,List.forall_mem_cons.mpr ⟨end19_3_3,List.forall_mem_cons.mpr ⟨end19_3_4,List.forall_mem_cons.mpr ⟨end19_3_5,List.forall_mem_cons.mpr ⟨end19_3_6,List.forall_mem_cons.mpr ⟨end19_3_7,List.forall_mem_cons.mpr ⟨end19_3_8,List.forall_mem_cons.mpr ⟨end19_3_9,List.forall_mem_cons.mpr ⟨end19_3_10,List.forall_mem_cons.mpr ⟨end19_3_11,List.forall_mem_cons.mpr ⟨end19_3_12,List.forall_mem_cons.mpr ⟨end19_3_13,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined19_3_1 : Remainder graph19_3.1 s19_3_40 19 reps19_3 := by
    apply branch19_3_1
    unfold kids19_3_1
    exact List.forall_mem_cons.mpr ⟨end19_3_14,List.forall_mem_cons.mpr ⟨end19_3_15,(by simp)⟩⟩
  private theorem joined19_3_2 : Remainder graph19_3.1 s19_3_41 19 reps19_3 := by
    apply branch19_3_2
    unfold kids19_3_2
    exact List.forall_mem_cons.mpr ⟨end19_3_16,List.forall_mem_cons.mpr ⟨end19_3_17,List.forall_mem_cons.mpr ⟨end19_3_18,(by simp)⟩⟩⟩
  private theorem joined19_3_3 : Remainder graph19_3.1 s19_3_42 19 reps19_3 := by
    apply branch19_3_3
    unfold kids19_3_3
    exact List.forall_mem_cons.mpr ⟨joined19_3_0,List.forall_mem_cons.mpr ⟨joined19_3_1,List.forall_mem_cons.mpr ⟨joined19_3_2,(by simp)⟩⟩⟩
  private theorem joined19_3_4 : Remainder graph19_3.1 s19_3_43 19 reps19_3 := by
    apply branch19_3_4
    unfold kids19_3_4
    exact List.forall_mem_cons.mpr ⟨end19_3_19,List.forall_mem_cons.mpr ⟨end19_3_20,List.forall_mem_cons.mpr ⟨end19_3_21,List.forall_mem_cons.mpr ⟨end19_3_22,List.forall_mem_cons.mpr ⟨end19_3_23,(by simp)⟩⟩⟩⟩⟩
  private theorem joined19_3_5 : Remainder graph19_3.1 s19_3_44 19 reps19_3 := by
    apply branch19_3_5
    unfold kids19_3_5
    exact List.forall_mem_cons.mpr ⟨end19_3_24,List.forall_mem_cons.mpr ⟨end19_3_25,List.forall_mem_cons.mpr ⟨end19_3_26,List.forall_mem_cons.mpr ⟨end19_3_27,List.forall_mem_cons.mpr ⟨end19_3_28,List.forall_mem_cons.mpr ⟨end19_3_29,List.forall_mem_cons.mpr ⟨end19_3_30,List.forall_mem_cons.mpr ⟨end19_3_31,List.forall_mem_cons.mpr ⟨end19_3_32,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined19_3_6 : Remainder graph19_3.1 s19_3_45 19 reps19_3 := by
    apply branch19_3_6
    unfold kids19_3_6
    exact List.forall_mem_cons.mpr ⟨end19_3_33,List.forall_mem_cons.mpr ⟨end19_3_34,List.forall_mem_cons.mpr ⟨end19_3_35,List.forall_mem_cons.mpr ⟨end19_3_36,(by simp)⟩⟩⟩⟩
  private theorem joined19_3_7 : Remainder graph19_3.1 s19_3_46 19 reps19_3 := by
    apply branch19_3_7
    unfold kids19_3_7
    exact List.forall_mem_cons.mpr ⟨end19_3_37,List.forall_mem_cons.mpr ⟨end19_3_38,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_3_8 : Remainder graph19_3.1 s19_3_47 19 reps19_3 := by
    apply branch19_3_8
    unfold kids19_3_8
    exact List.forall_mem_cons.mpr ⟨joined19_3_4,List.forall_mem_cons.mpr ⟨joined19_3_5,List.forall_mem_cons.mpr ⟨joined19_3_6,List.forall_mem_cons.mpr ⟨joined19_3_7,(by simp)⟩⟩⟩⟩
  private theorem joined19_3_9 : Remainder graph19_3.1 s19_3_48 19 reps19_3 := by
    apply branch19_3_9
    unfold kids19_3_9
    exact List.forall_mem_cons.mpr ⟨joined19_3_3,List.forall_mem_cons.mpr ⟨joined19_3_8,(by simp)⟩⟩
end
theorem checked19_3 : Pack.Checked graph19_3.1 19 reps19_3 :=
  Orchard.Stage.finish joined19_3_9
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases19_3 : List Nat := []
def set19_3_0 : List Pair := (Classify.Pack.Term.reps19_3.drop 0).zip [.s 0x18001804000412060204000a0d000006020108000000000423000000110204,.s 0x18001804000412060204000a0d000006020108000000000413000000210204,.a 0xb0913a071892735836577163460524f51200142314230 0x60040000 14 [0x8302810142000328b,0x8201410200000345a],.s 0x500040100000c000d00040000000102010001020300000071000000080009012a021f,.s 0xa00460041050100100020008500410300030000400220010106000000003a0003,.s 0x90008000200000500060000000005000100010001000002710000000000010100005a,.s 0x100010014000200050704000000100481024000110043004000780101010800300510004c,.a 0xb0913a071892634836456057172435f51200142314230 0xa0020000 7 [0x40300b080101000328b,0x380000159a,0x8410001789]]
def set19_3_8 : List Pair := (Classify.Pack.Term.reps19_3.drop 8).zip [.s 0x20c000802040404000100100080020800000400004000000101000800580538054f,.s 0x5040000020008005502040000000400010202000100000265000000200200012e001e,.s 0x4000000000408000800650011010100000000020004000021000100410020064100260542,.s 0x202080001000100100080000400000200004002010101000003100438010d,.s 0x2000200120000050002040001000400510101020100010a4400010408005901100030,.s 0x2000200100200040002050009028000300001010100410a4001000400003807060173,.s 0x40001000200012010200020602010a00060c10034401140100000208020112007e04b7,.s 0x212002000030300000400100082010c0400050200160040010000220100014c04b8]
def set19_3_16 : List Pair := (Classify.Pack.Term.reps19_3.drop 16).zip [.s 0x100030002000200020006000200020004000401000100000200020000005201b5,.s 0x2000100030003000a0100000003060054000a00000100007a000000000000037001000607,.s 0x20002000300120051000202040152002e03040200010401000002030a0162006a08b2,.s 0x10003000a00110002030201100002030400040022010000020002000001680bbe,.s 0x80000000a000300020602000600040000030000020100000200000502012602b4,.s 0x10401000101040001090363000a0180000000000040002c0036014001020068022a02220200,.s 0x800010010020003020111002203800002000e040802260814014001020002017a0074080d,.s 0x20002020101010002000000060152000800000004010a00000000000a0018017a000a]
def set19_3_24 : List Pair := (Classify.Pack.Term.reps19_3.drop 24).zip [.s 0x10000820012040300030502000600000006040c00020020016004020020011009201092,.s 0x3000200020002000201000000000200020100000200000002010000bd,.s 0xb000800080003000402000082000204000604000000400100000a0042005600b6,.s 0x20002020000080009000002040052000c00000300010200000000000a0028015c030b,.s 0x10000000200020241000100220080001902000042014002040102022100000245001e,.s 0x80000000100242000005210080001102000400002100000500062000000008025a,.s 0x800010108004a00020000000108020003000900110001024400010402006803150462,.s 0x9000a000000060400000002420000000804100000020400000101000101400219]
def set19_3_32 : List Pair := (Classify.Pack.Term.reps19_3.drop 32).zip [.s 0x100820008004000030103050201000021000904210160014104030401002001750266,.s 0x1000002080108000100030010008200050408040200400005010100030051015c0450,.s 0x4001001100402000b0103001300800220050b000901410141010304020440023c0071,.s 0x100000000010000030002000200020001000a000001000105000300000100011d0202,.s 0x800080002040200050001044100000100020300010100000100020041013c016e,.s 0x100000001001200610302020200000100000202040060001800020208005000240838,.s 0x200030002000600040100000200000100000400020000010000080131,.s 0x10001000803000200000e00100008010000020400012000180002000a0550006c013d]
def set19_3_40 : List Pair := (Classify.Pack.Term.reps19_3.drop 40).zip [.s 0x30002000200020002010000020000000201000002000000020100003f,.s 0x1000000020000020000040004001a0100000201000002005000020008001a0122043f,.s 0x1000a00120003010305060506000e0000000001120002017400000008011a01000e07,.s 0x200020010002002040000000c00200100030000000004004000000102003a14a2,.s 0x20800310600001006080036010c00200100030400000106004000000100082e15ab,.s 0x100000001000000030002000200030101000300030103000800030003000801050606,.s 0x100010001000101010001000001000101000300210022001e00030022001d00270606,.a 0xb0918927348253635071706a5f5140612a401a241a240 0x400057ab 1 [0x108050c08100c10004478]]
def set19_3_48 : List Pair := (Classify.Pack.Term.reps19_3.drop 48).zip [.s 0x100080108004600010602000600000101000300030341005800030402005902250543,.s 0x80004000800080004000600020a00000000000400010002010000000104280054024e]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_3_0 : good 19 openCases19_3 set19_3_0 = true := by decide +kernel
  private theorem pass19_3_8 : good 19 openCases19_3 set19_3_8 = true := by decide +kernel
  private theorem pass19_3_16 : good 19 openCases19_3 set19_3_16 = true := by decide +kernel
  private theorem pass19_3_24 : good 19 openCases19_3 set19_3_24 = true := by decide +kernel
  private theorem pass19_3_32 : good 19 openCases19_3 set19_3_32 = true := by decide +kernel
  private theorem pass19_3_40 : good 19 openCases19_3 set19_3_40 = true := by decide +kernel
  private theorem pass19_3_48 : good 19 openCases19_3 set19_3_48 = true := by decide +kernel
end
def table19_3 := set19_3_0 ++ set19_3_8 ++ set19_3_16 ++ set19_3_24 ++ set19_3_32 ++ set19_3_40 ++ set19_3_48
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened19_3 : Eliminate 19 Classify.Pack.Term.reps19_3 openCases19_3 := by
  exact Audit.Short.finish table19_3 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass19_3_0 pass19_3_8) pass19_3_16) pass19_3_24) pass19_3_32) pass19_3_40) pass19_3_48) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
theorem final19_3 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 19 Classify.Pack.Term.reps19_3 openCases19_3 :=
  fun k hk => screened19_3 k hk K orderedSign
end Audit.Short
namespace Orchard.Orbit
def graph19_4 : Certificate := ([(0,9),(1,9),(2,9),(3,10),(4,10),(5,10),(6,11),(7,11),(8,11)],[9,10,11,0,1,2,3,4,5,6,7,8],188604,1296)
end Orchard.Orbit
namespace Orchard.Stage
def s19_4_0 : List Triple := Classify.Keys.row 9 0x39b48957969a0ab18a27a15b24b
def s19_4_1 : List Triple := Classify.Keys.row 9 0x39b48957969a0ab18a27a14b25b
def s19_4_2 : List Triple := Classify.Keys.row 9 0x39b48957969a0ab18a27a12b45b
def s19_4_3 : List Triple := Classify.Keys.row 9 0x39b48957969a0ab12a78a15b24b
def s19_4_4 : List Triple := Classify.Keys.row 9 0x39b45969a7890ab18a27a15b24b
def s19_4_5 : List Triple := Classify.Keys.row 10 0x3894795699ab08a17a26a05b14b23b
def s19_4_6 : List Triple := Classify.Keys.row 10 0x3894795699ab08a17a26a05b13b24b
def s19_4_7 : List Triple := Classify.Keys.row 10 0x3894795699ab08a17a26a05b12b34b
def s19_4_8 : List Triple := Classify.Keys.row 10 0x3894795699ab08a17a26a03b14b25b
def s19_4_9 : List Triple := Classify.Keys.row 10 0x3894795699ab08a17a26a03b12b45b
def s19_4_10 : List Triple := Classify.Keys.row 10 0x3894795699ab08a12a67a178268458
def s19_4_11 : List Triple := Classify.Keys.row 10 0x3894795699ab08a12a67a178258468
def s19_4_12 : List Triple := Classify.Keys.row 10 0x3894596799ab08a17a26a168258478
def s19_4_13 : List Triple := Classify.Keys.row 10 0x3894596799ab08a17a26a128478568
def s19_4_14 : List Triple := Classify.Keys.row 10 0x3894596799ab07a12a68a056146236
def s19_4_15 : List Triple := Classify.Keys.row 10 0x3894596799ab07a12a68a036156246
def s19_4_16 : List Triple := Classify.Keys.row 10 0x3894596799ab07a12a68a026156346
def s19_4_17 : List Triple := Classify.Keys.row 7 0x39b48957969a0ab18a27a
def s19_4_18 : List Triple := Classify.Keys.row 7 0x39b48957969a0ab12a78a
def s19_4_19 : List Triple := Classify.Keys.row 4 0x39b48957969a
def s19_4_20 : List Triple := Classify.Keys.row 7 0x39b45969a7890ab18a27a
def s19_4_21 : List Triple := Classify.Keys.row 4 0x39b45969a789
def s19_4_22 : List Triple := Classify.Keys.row 7 0x3894795699ab08a17a26a
def s19_4_23 : List Triple := Classify.Keys.row 7 0x3894795699ab08a12a67a
def s19_4_24 : List Triple := Classify.Keys.row 4 0x3894795699ab
def s19_4_25 : List Triple := Classify.Keys.row 7 0x3894596799ab08a17a26a
def s19_4_26 : List Triple := Classify.Keys.row 7 0x3894596799ab07a12a68a
def s19_4_27 : List Triple := Classify.Keys.row 4 0x3894596799ab
def s19_4_28 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids19_4_0 : List (List Triple) := [s19_4_0,s19_4_1,s19_4_2]
private def maps19_4_0 : List Nat := [946133298364515481578312911290370,946133298364515481578312911290369,946133298364515481578312911290368]
def kids19_4_1 : List (List Triple) := [s19_4_3]
private def maps19_4_1 : List Nat := [946133298365622286222735488319488,946133298364515481578312911290368]
def kids19_4_2 : List (List Triple) := [s19_4_17,s19_4_18]
private def maps19_4_2 : List Nat := [946151871997400605968583622688769,946151871999614215257428773060609,946133298363339501643613926883328,946133298365553110932459077255168,946151871997400605968583622688768,946151871999614215257428773060608,946133298364515481578312911290369,946133298365622286222735488319488,946133298364515481578312911290368]
def kids19_4_3 : List (List Triple) := [s19_4_4]
private def maps19_4_3 : List Nat := [946151867466211566992829672849408,946133298364515481578312911290368]
def kids19_4_4 : List (List Triple) := [s19_4_20]
private def maps19_4_4 : List Nat := [946133302896811325198489438158848,946133302899024934487334588530688,946151871997400605968583622688768,946151871999614215257428773060608,946133302899094109777610999595008,946133298364515481578312911290368]
def kids19_4_5 : List (List Triple) := [s19_4_5,s19_4_6,s19_4_7,s19_4_8,s19_4_9]
private def maps19_4_5 : List Nat := [946112403024951583987746604351490,946130972408952028958464493518850,946130972408952028958464493518852,946113568128317042297008005070850,946133302615682945515154869075972,946133302615682945515154869075970,946150706896317932300276209287172,946112403024951583987746604351491,946133302615682945515154869075968,946150706896317932300276209287170,946150706896317932300276209287168,946150706896317932300276209287169,946151871999683390547705184124930,946130972408952028958464493518849,946112403024951583987746604351488]
def kids19_4_6 : List (List Triple) := [s19_4_10,s19_4_11]
private def maps19_4_6 : List Nat := [946150706896317932300276209287169,946151871998576585903282607095809,946150706897424736944698786316289,946150706897424736944698786316288,946151871999683390547705184124929,946150706896317932300276209287168]
def kids19_4_7 : List (List Triple) := [s19_4_22,s19_4_23]
private def maps19_4_7 : List Nat := [946130972408952028958464493518849,946133302613469336226309718704129,946151871997400605968583622688769,946130972411165638247309643890689,946133302615682945515154869075969,946151871999614215257428773060609,946130972411234813537586054955009,946112403027303543857144580538368,946130972411234813537586054955008,946133302615752120805431280140289,946113568129562197521983407915008,946133302615752120805431280140288,946150706896317932300276209287169,946150706897424736944698786316288,946112403024951583987746604351488]
def kids19_4_8 : List (List Triple) := [s19_4_12,s19_4_13]
private def maps19_4_8 : List Nat := [946151867466211566992829672849409,946150706896317932300276209287169,946150706896317932300276209287168,946150711429789755855151720562688,946151867466211566992829672849408,946151871999683390547705184124928]
def kids19_4_9 : List (List Triple) := [s19_4_14,s19_4_15,s19_4_16]
private def maps19_4_9 : List Nat := [946151867465104762348407095820290,946151871998576585903282607095810,946151867466211566992829672849410,946151871999683390547705184124930,946151867466211566992829672849409,946151867465104762348407095820289,946151867465104762348407095820288,946151867466211566992829672849408,946151871998576585903282607095808,946151871999683390547705184124928]
def kids19_4_10 : List (List Triple) := [s19_4_25,s19_4_26]
private def maps19_4_10 : List Nat := [946150711428613775920452736155649,946151871997400605968583622688769,946150711430827385209297886527489,946151871999614215257428773060609,946150711430896560499574297591809,946150711428613775920452736155648,946150711430827385209297886527488,946151867465104762348407095820289,946151871997400605968583622688768,946151871999614215257428773060608,946150711430896560499574297591808,946150706896317932300276209287168]
def kids19_4_11 : List (List Triple) := [s19_4_19,s19_4_21,s19_4_24,s19_4_27]
private def maps19_4_11 : List Nat := [946130972411234813537586054955011,946133293548808473695695357083651,946151862649397754465789541613571,946113563879432362939317815083009,946150702080610924417658655080449,946151862649397754465789541613569,946130981478178460647321978011651,946133302615752120805431280140291,946151871716341401575525464670211,946113572946376010049053738139649,946150711147554571527394578137089,946151871716341401575525464670209,946130981761520449619501697466371,946112412660931168911255041998850,946112403310645532829339399487488,946130981761520449619501697466370,946130972411234813537586054955008,946112412377589179939075322544128,946130981478178460647321978011648,946133302899094109777610999595011,946113573229717999021233457594370,946113563879432362939317815083008,946133302899094109777610999595010,946133293548808473695695357083648,946113572946376010049053738139648,946133302615752120805431280140288,869990015425969226935033047318531,946150711430896560499574297591810,946150702080610924417658655080448,869990015425969226935033047318530,946151862649397754465789541613568,946150711147554571527394578137088,946151871716341401575525464670208,946113573229717999021233457594369,946150711430896560499574297591809,870010910764287969300623955099649,946112412660931168911255041998848,946130981761520449619501697466368,946113573229717999021233457594368,946133302899094109777610999595008,946150711430896560499574297591808,870010910764287969300623955099648]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_4_0 : allSteps graph19_4.1 kids19_4_0 (starPaths graph19_4.1 s19_4_17 0xa9876543210b 8) maps19_4_0 = true := by decide +kernel
  theorem branch19_4_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_4_0, Remainder graph19_4.1 B m keys) :
      Remainder graph19_4.1 s19_4_17 m keys :=
    reduce 0xa9876543210b 8 maps19_4_0 pass19_4_0 h
  private theorem pass19_4_1 : allSteps graph19_4.1 kids19_4_1 (starPaths graph19_4.1 s19_4_18 0xa9876543210b 8) maps19_4_1 = true := by decide +kernel
  theorem branch19_4_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_4_1, Remainder graph19_4.1 B m keys) :
      Remainder graph19_4.1 s19_4_18 m keys :=
    reduce 0xa9876543210b 8 maps19_4_1 pass19_4_1 h
  private theorem pass19_4_2 : allSteps graph19_4.1 kids19_4_2 (starPaths graph19_4.1 s19_4_19 0xb9876543210a 8) maps19_4_2 = true := by decide +kernel
  theorem branch19_4_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_4_2, Remainder graph19_4.1 B m keys) :
      Remainder graph19_4.1 s19_4_19 m keys :=
    reduce 0xb9876543210a 8 maps19_4_2 pass19_4_2 h
  private theorem pass19_4_3 : allSteps graph19_4.1 kids19_4_3 (starPaths graph19_4.1 s19_4_20 0xa9876543210b 8) maps19_4_3 = true := by decide +kernel
  theorem branch19_4_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_4_3, Remainder graph19_4.1 B m keys) :
      Remainder graph19_4.1 s19_4_20 m keys :=
    reduce 0xa9876543210b 8 maps19_4_3 pass19_4_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_4_4 : allSteps graph19_4.1 kids19_4_4 (starPaths graph19_4.1 s19_4_21 0xb9876543210a 8) maps19_4_4 = true := by decide +kernel
  theorem branch19_4_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_4_4, Remainder graph19_4.1 B m keys) :
      Remainder graph19_4.1 s19_4_21 m keys :=
    reduce 0xb9876543210a 8 maps19_4_4 pass19_4_4 h
  private theorem pass19_4_5 : allSteps graph19_4.1 kids19_4_5 (starPaths graph19_4.1 s19_4_22 0xa9876543210b 8) maps19_4_5 = true := by decide +kernel
  theorem branch19_4_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_4_5, Remainder graph19_4.1 B m keys) :
      Remainder graph19_4.1 s19_4_22 m keys :=
    reduce 0xa9876543210b 8 maps19_4_5 pass19_4_5 h
  private theorem pass19_4_6 : allSteps graph19_4.1 kids19_4_6 (starPaths graph19_4.1 s19_4_23 0xba9765432108 10) maps19_4_6 = true := by decide +kernel
  theorem branch19_4_6 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_4_6, Remainder graph19_4.1 B m keys) :
      Remainder graph19_4.1 s19_4_23 m keys :=
    reduce 0xba9765432108 10 maps19_4_6 pass19_4_6 h
  private theorem pass19_4_7 : allSteps graph19_4.1 kids19_4_7 (starPaths graph19_4.1 s19_4_24 0xb9876543210a 8) maps19_4_7 = true := by decide +kernel
  theorem branch19_4_7 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_4_7, Remainder graph19_4.1 B m keys) :
      Remainder graph19_4.1 s19_4_24 m keys :=
    reduce 0xb9876543210a 8 maps19_4_7 pass19_4_7 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_4_8 : allSteps graph19_4.1 kids19_4_8 (starPaths graph19_4.1 s19_4_25 0xba9765432108 10) maps19_4_8 = true := by decide +kernel
  theorem branch19_4_8 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_4_8, Remainder graph19_4.1 B m keys) :
      Remainder graph19_4.1 s19_4_25 m keys :=
    reduce 0xba9765432108 10 maps19_4_8 pass19_4_8 h
  private theorem pass19_4_9 : allSteps graph19_4.1 kids19_4_9 (starPaths graph19_4.1 s19_4_26 0xba9875432106 10) maps19_4_9 = true := by decide +kernel
  theorem branch19_4_9 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_4_9, Remainder graph19_4.1 B m keys) :
      Remainder graph19_4.1 s19_4_26 m keys :=
    reduce 0xba9875432106 10 maps19_4_9 pass19_4_9 h
  private theorem pass19_4_10 : allSteps graph19_4.1 kids19_4_10 (starPaths graph19_4.1 s19_4_27 0xb9876543210a 8) maps19_4_10 = true := by decide +kernel
  theorem branch19_4_10 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_4_10, Remainder graph19_4.1 B m keys) :
      Remainder graph19_4.1 s19_4_27 m keys :=
    reduce 0xb9876543210a 8 maps19_4_10 pass19_4_10 h
  private theorem pass19_4_11LL : allSteps graph19_4.1 kids19_4_11 (List.take 10 (List.take 21 (starPaths graph19_4.1 s19_4_28 0xba8765432109 8))) (List.take 10 (List.take 21 maps19_4_11)) = true := by decide +kernel
  private theorem pass19_4_11LR : allSteps graph19_4.1 kids19_4_11 (List.drop 10 (List.take 21 (starPaths graph19_4.1 s19_4_28 0xba8765432109 8))) (List.drop 10 (List.take 21 maps19_4_11)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_4_11L : allSteps graph19_4.1 kids19_4_11 (List.take 21 (starPaths graph19_4.1 s19_4_28 0xba8765432109 8)) (List.take 21 maps19_4_11) = true := divide 10 pass19_4_11LL pass19_4_11LR
  private theorem pass19_4_11RL : allSteps graph19_4.1 kids19_4_11 (List.take 10 (List.drop 21 (starPaths graph19_4.1 s19_4_28 0xba8765432109 8))) (List.take 10 (List.drop 21 maps19_4_11)) = true := by decide +kernel
  private theorem pass19_4_11RR : allSteps graph19_4.1 kids19_4_11 (List.drop 10 (List.drop 21 (starPaths graph19_4.1 s19_4_28 0xba8765432109 8))) (List.drop 10 (List.drop 21 maps19_4_11)) = true := by decide +kernel
  private theorem pass19_4_11R : allSteps graph19_4.1 kids19_4_11 (List.drop 21 (starPaths graph19_4.1 s19_4_28 0xba8765432109 8)) (List.drop 21 maps19_4_11) = true := divide 10 pass19_4_11RL pass19_4_11RR
  private theorem pass19_4_11 : allSteps graph19_4.1 kids19_4_11 (starPaths graph19_4.1 s19_4_28 0xba8765432109 8) maps19_4_11 = true := divide 21 pass19_4_11L pass19_4_11R
  theorem branch19_4_11 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_4_11, Remainder graph19_4.1 B m keys) :
      Remainder graph19_4.1 s19_4_28 m keys :=
    reduce 0xba8765432109 8 maps19_4_11 pass19_4_11 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps19_4 : List Nat := [0x78969a46845939b35727a25624b2381ab15814713608a06705b034012,0x69a58947945639b3782ab25724823617a16814b13508a06705b034012,0x69a67857948939b34527a25624b23818a15b1461370ab058047036012,0x69a57948945639b3782ab25824723617a16814b13508a06705b034012,0x69a57949b46838935b34727a25823618a16714512b0ab078056024013,0x69a57949b46838935634727a25823b1ab17814512608a06705b024013,0x69a59b48945737936827a25824623b18a16714b1350ab078056034012,0x69a59b48945737935834627a26823b18a16714b1250ab078056024013,0x69a59b47946838935734b27a25823618a16714512b0ab078056024013,0x69a59b47945838935734627a26823b18a16714b1250ab078056024013,0x79a68946745939b35826a25b24823718a15714b1360ab078056034012,0x79a58946945739b36826a25b24823718a16714b1350ab078056034012,0x79a67856948939b34526a25724b23818a15b1461370ab058047036012,0x79a68949b45637835926a25824723b1ab15714813608a06705b034012,0x79a68949b45736735934826a25823b18a15b1461270ab078056024013,0x79a67856949b38934528a25724623b16a15b1481370ab058047036012,0x9ab68967a45937935834b25724823618a15614712b07805b04602a013,0x9ab67857946938934527a25624823b16a15814b13708a05b047036012,0x9ab67858946937934527a25624823b16a15714b13808a05b047036012,0x9ab68947945637835926a25724823b17a15814b13608a06705b034012,0x9ab68947845937935634b26a25723817a15814612b08a06705b024013,0x9ab68947845937935834626a25723b17a15614b12808a06705b024013,0x9ab68947945837835934626a25723b17a15614b12808a06705b024013,0x9ab56948945737935834627826a23b17a16814b12508a06705b024013,0x9ab56947945838935734627826a23b17a16814b12508a06705b024013,0x9ab58947945637836926a25724823b17a16814b13508a06705b034012,0x9ab58947945636935734827826a23b17a16814b12508a06705b024013,0x9ab57948945637836926a25824723b17a16814b13508a06705b034012]
theorem sub19_4 : reps19_4 ⊆ reps19_4 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_4_0 : Remainder graph19_4.1 s19_4_0 19 reps19_4 :=
    close reps19_4 [x11,x13,x16,x0,x12,x23,x26,x1,x21,x38,x40,x3,x30,x47,x4,x31,x56,x6,x33,x7,x34,x2] [946151871998438235322729781280771, 946150706897424736944698786316299, 946151871999683390547705184124930, 946113568695139370821935369289740, 946113573228611194376810880565259, 946150711430896560499574297591820, 946151866899527589048455134445577, 946151871716272226285249053605893, 789132501346004485026601395929091, 789153391299718632197999766110219, 946133293546525689116573795647493, 789134813133292508958502277971979, 941398161681976084872456467447811, 941397006212238251679103740592139, 870008594162538092702819485483017, 870028323831845028160706491465733, 941359863478694671290342170738699, 869991181094981033842767151792133] sub19_4 (by decide +kernel)
  theorem end19_4_1 : Remainder graph19_4.1 s19_4_1 19 reps19_4 :=
    close reps19_4 [x11,x14,x16,x22,x26,x38,x40,x47,x56,x2] [946151867464966411767854270005249, 946151862366055765493594722664454, 946133297797831503633938372886534, 946113563879432362939317815083023, 946151862366055765493594722664455, 941379593146825626821711099117574, 941398166779779926502241112997894, 789132501346004485026601395929089, 941398161680869280228017788223489, 789134817947754361624354539798534, 789153391582922270593731713138694, 870008589629066269081989382668295] sub19_4 (by decide +kernel)
end
private def u19_4_2x0 := Classify.Keys.row 10 0x39b48957969a0ab18a27a12b45b015
private def u19_4_2x1 := Classify.Keys.row 10 0x39b48957969a0ab18a27a12b45b135
private def u19_4_2x2 := Classify.Keys.row 10 0x39b48957969a0ab18a27a12b45b156
private def u19_4_3x0 := Classify.Keys.row 10 0x39b48957969a0ab12a78a15b24b018
private def u19_4_3x1 := Classify.Keys.row 10 0x39b48957969a0ab12a78a15b24b138
private def u19_4_3x2 := Classify.Keys.row 10 0x39b48957969a0ab12a78a15b24b168
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end19_4_2x0 : Remainder graph19_4.1 u19_4_2x0 19 reps19_4 :=
    close reps19_4 [x13,x16,x12,x23,x47,x31,x1,x3,x6,x7,x2,x22,x26,x21,x56] [941379593145718822177287519387656, 789153391300756261552161027883022, 789115088279623406101216848642048, 789153391299718632197999766110218, 941379593145787997467580036333572, 789115083461633613631231396282381] sub19_4 (by decide +kernel)
  private theorem end19_4_2x1 : Remainder graph19_4.1 u19_4_2x1 19 reps19_4 :=
    close reps19_4 [x13,x16,x0,x23,x47,x4,x21,x22,x26,x1,x30,x33,x34,x2,x56] [946151866899527589048455134445576, 946151871716341401575525464670212, 789152231015380595774732608585728, 789152230731969431508153309708301, 784381107913457966650836589314062, 789134813133292508958502277971978] sub19_4 (by decide +kernel)
  private theorem end19_4_2x2 : Remainder graph19_4.1 u19_4_2x2 19 reps19_4 :=
    close reps19_4 [x13,x16,x0,x23,x47,x4,x22,x24,x26,x1,x39,x51,x52,x5,x56] [946133293264359680079077961105416, 784399686083204503823635015630862, 941398166780886731146664692727816, 941398166782062711081395888898052, 946133293547701669051272780054532, 789134813131009724379362601566222] sub19_4 (by decide +kernel)
  theorem end19_4_2 : Remainder graph19_4.1 s19_4_2 19 reps19_4 := by
    apply split_at [x14]
    have h : ends graph19_4.1 s19_4_2 [x14] = [u19_4_2x0,u19_4_2x1,u19_4_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end19_4_2x0,List.forall_mem_cons.mpr ⟨end19_4_2x1,List.forall_mem_cons.mpr ⟨end19_4_2x2,(by simp)⟩⟩⟩
  private theorem end19_4_3x0 : Remainder graph19_4.1 u19_4_3x0 19 reps19_4 :=
    close reps19_4 [x13,x16,x12,x26,x47,x34,x1,x3,x4,x6,x2,x23,x25,x21,x38] [941397006213275881033265002364942, 789134817947754361624354539798536, 941379588330150164875242915053568, 941397006212238251679103740592138, 941359858659598074184164375871501, 789134817947823536914647056744452] sub19_4 (by decide +kernel)
  private theorem end19_4_3x1 : Remainder graph19_4.1 u19_4_3x1 19 reps19_4 :=
    close reps19_4 [x13,x16,x0,x26,x47,x7,x21,x23,x25,x1,x30,x31,x33,x2,x38] [789153391584098250528462909308932, 789153391582922270593731713138696, 869990020527370183733442312142856, 860520913396741766252025433079822, 869991181096157013777466136199172, 941359863476411886711202494332942] sub19_4 (by decide +kernel)
  private theorem end19_4_3x2 : Remainder graph19_4.1 u19_4_3x2 19 reps19_4 :=
    close reps19_4 [x13,x16,x0,x26,x47,x7,x23,x24,x25,x1,x38,x39,x40,x45,x51,x5] [941398166498789897399494593282048, 941397005929933892061086289297421, 870008594162538092702819485483016, 870028323831914203450982902530052, 860483770659877771929962925047822, 941359863478694671290342170738698] sub19_4 (by decide +kernel)
  theorem end19_4_3 : Remainder graph19_4.1 s19_4_3 19 reps19_4 := by
    apply split_at [x17]
    have h : ends graph19_4.1 s19_4_3 [x17] = [u19_4_3x0,u19_4_3x1,u19_4_3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end19_4_3x0,List.forall_mem_cons.mpr ⟨end19_4_3x1,List.forall_mem_cons.mpr ⟨end19_4_3x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_4_4 : Remainder graph19_4.1 s19_4_4 19 reps19_4 :=
    close reps19_4 [x11,x13,x16,x0,x12,x23,x26,x1,x21,x40,x41,x3,x30,x46,x47,x4,x31,x6,x33,x7,x34,x2] [946151871999614215257428773060608, 946150711147485396237118167072781, 946133298363339501643613926883328, 946150706897424736944698786316298, 946113563877149578360196253646861, 946113573228611194376810880565258, 860501183727434830798261595455496, 860520913396810941546425012502532, 860482610092266921828884422115336, 870028323548572214474681021104142, 860483770661053751872908246171652, 869991176279343201242181681020942, 784381107631291957621587091488776, 946150711147554571527394578137102, 784399681266459866590964264828936, 784399686083273679118034595053572, 946113563878325558294895238053902, 784381107914633946593781910437892] sub19_4 (by decide +kernel)
  theorem end19_4_5 : Remainder graph19_4.1 s19_4_5 19 reps19_4 :=
    close reps19_4 [x0,x1,x2,x3,x5,x11,x12,x14,x15,x22,x23,x25,x30,x31,x32,x38,x39,x46,x51] [946150711146447766882972001107995, 946150711430896560499574297591825, 946151871999683390547705184124952, 941397001679804057478405593284635, 789134822200166980848037537087515, 870029484400701033494991627091992] sub19_4 (by decide +kernel)
  theorem end19_4_6 : Remainder graph19_4.1 s19_4_6 19 reps19_4 :=
    close reps19_4 [x0,x1,x2,x3,x5,x11,x13,x14,x15,x21,x23,x25,x30,x31,x32,x38,x39,x46] [946151871716341401575525464670231, 870028323830807398806560325500951] sub19_4 (by decide +kernel)
  theorem end19_4_7 : Remainder graph19_4.1 s19_4_7 19 reps19_4 :=
    close reps19_4 [x0,x1,x2,x3,x5,x12,x13,x14,x15,x21,x22,x23,x25,x31,x32,x39,x46] [784378786775884306562821149278229, 789152226480801967509463826546709] sub19_4 (by decide +kernel)
  theorem end19_4_8 : Remainder graph19_4.1 s19_4_8 19 reps19_4 :=
    close reps19_4 [x0,x1,x3,x4,x5,x11,x12,x14,x15,x21,x22,x25,x30,x31,x32,x38,x39,x46,x51] [946151862366055765493594722664473, 946150706329633954355901670883353, 946113568695001020241382543474713, 946150701797268935445463836131346, 946151862366055765493594722664474, 941359862910903888701546061692953, 941397001678628077543674397114393, 789132491993436064291347161530393, 941398166779779926502241112997913, 789134822200166980848037537087513, 789153391584167425818740326760473, 870029474767073408300727658610714] sub19_4 (by decide +kernel)
  theorem end19_4_9 : Remainder graph19_4.1 s19_4_9 19 reps19_4 :=
    close reps19_4 [x0,x1,x3,x4,x5,x12,x13,x14,x15,x21,x22,x23,x25,x30,x31,x32,x39,x46,x51] [789134822200166980848037537087510, 789132491993436064291347161530390, 784378786775884306562821149278230, 789132491993436064291347161530387, 784381116982615223119511524835350, 789134822200166980848037537087507] sub19_4 (by decide +kernel)
  theorem end19_4_10 : Remainder graph19_4.1 s19_4_10 19 reps19_4 :=
    close reps19_4 [x15,x39,x5,x25,x46,x6,x13,x14,x20,x0,x22,x23,x29,x44,x50,x10] [860503504579383717260776839118870, 860483770093193793985605495226389, 860501174377080019421964488491030, 789113922610542423903205326716948, 860482604993148749745661278240789, 789115087711694272861772042600468] sub19_4 (by decide +kernel)
  theorem end19_4_11 : Remainder graph19_4.1 s19_4_11 19 reps19_4 :=
    close reps19_4 [x15,x24,x25,x46,x13,x14,x20,x22,x38,x3,x50,x10] [941379597398131441339122991300630, 941379597398200616629400408752149, 941379597398131441339122991300627, 941379597398200616629400408752148] sub19_4 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end19_4_12 : Remainder graph19_4.1 s19_4_12 19 reps19_4 :=
    close reps19_4 [x39,x45,x25,x46,x11,x13,x14,x0,x22,x29,x44,x10] [946133302615682945515154869075987, 946133302899024934487334588530708, 946133302615682945515154869075990, 946133302899024934487334588530709] sub19_4 (by decide +kernel)
  theorem end19_4_13 : Remainder graph19_4.1 s19_4_13 19 reps19_4 :=
    close reps19_4 [x15,x39,x5,x25,x46,x6,x13,x14,x20,x0,x22,x23,x29,x44,x50,x10] [870010905949756941344461065043990, 869991176279204850661628855205909, 870008593876913319147396042620950, 784360221925355685085116146515988, 869990024776254863152995134373909, 784361377961777496222809198297108] sub19_4 (by decide +kernel)
  theorem end19_4_14 : Remainder graph19_4.1 s19_4_14 19 reps19_4 :=
    close reps19_4 [x0,x1,x2,x3,x7,x12,x14,x16,x17,x22,x23,x25,x26,x30,x31,x33,x40] [946133302899024934487334588530704, 869991176279343201242181681020944] sub19_4 (by decide +kernel)
  theorem end19_4_15 : Remainder graph19_4.1 s19_4_15 19 reps19_4 :=
    close reps19_4 [x0,x1,x3,x4,x7,x12,x13,x16,x17,x21,x23,x25,x26] [] sub19_4 (by decide +kernel)
  theorem end19_4_16 : Remainder graph19_4.1 s19_4_16 19 reps19_4 :=
    close reps19_4 [x2,x0,x3,x4,x7,x12,x13,x16,x17,x21,x22,x23,x26,x31,x46] [860520908863269942697166023999508, 869991176280450005886604258050068] sub19_4 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_4_0 : Remainder graph19_4.1 s19_4_17 19 reps19_4 := by
    apply branch19_4_0
    unfold kids19_4_0
    exact List.forall_mem_cons.mpr ⟨end19_4_0,List.forall_mem_cons.mpr ⟨end19_4_1,List.forall_mem_cons.mpr ⟨end19_4_2,(by simp)⟩⟩⟩
  private theorem joined19_4_1 : Remainder graph19_4.1 s19_4_18 19 reps19_4 := by
    apply branch19_4_1
    unfold kids19_4_1
    exact List.forall_mem_cons.mpr ⟨end19_4_3,(by simp)⟩
  private theorem joined19_4_2 : Remainder graph19_4.1 s19_4_19 19 reps19_4 := by
    apply branch19_4_2
    unfold kids19_4_2
    exact List.forall_mem_cons.mpr ⟨joined19_4_0,List.forall_mem_cons.mpr ⟨joined19_4_1,(by simp)⟩⟩
  private theorem joined19_4_3 : Remainder graph19_4.1 s19_4_20 19 reps19_4 := by
    apply branch19_4_3
    unfold kids19_4_3
    exact List.forall_mem_cons.mpr ⟨end19_4_4,(by simp)⟩
  private theorem joined19_4_4 : Remainder graph19_4.1 s19_4_21 19 reps19_4 := by
    apply branch19_4_4
    unfold kids19_4_4
    exact List.forall_mem_cons.mpr ⟨joined19_4_3,(by simp)⟩
  private theorem joined19_4_5 : Remainder graph19_4.1 s19_4_22 19 reps19_4 := by
    apply branch19_4_5
    unfold kids19_4_5
    exact List.forall_mem_cons.mpr ⟨end19_4_5,List.forall_mem_cons.mpr ⟨end19_4_6,List.forall_mem_cons.mpr ⟨end19_4_7,List.forall_mem_cons.mpr ⟨end19_4_8,List.forall_mem_cons.mpr ⟨end19_4_9,(by simp)⟩⟩⟩⟩⟩
  private theorem joined19_4_6 : Remainder graph19_4.1 s19_4_23 19 reps19_4 := by
    apply branch19_4_6
    unfold kids19_4_6
    exact List.forall_mem_cons.mpr ⟨end19_4_10,List.forall_mem_cons.mpr ⟨end19_4_11,(by simp)⟩⟩
  private theorem joined19_4_7 : Remainder graph19_4.1 s19_4_24 19 reps19_4 := by
    apply branch19_4_7
    unfold kids19_4_7
    exact List.forall_mem_cons.mpr ⟨joined19_4_5,List.forall_mem_cons.mpr ⟨joined19_4_6,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_4_8 : Remainder graph19_4.1 s19_4_25 19 reps19_4 := by
    apply branch19_4_8
    unfold kids19_4_8
    exact List.forall_mem_cons.mpr ⟨end19_4_12,List.forall_mem_cons.mpr ⟨end19_4_13,(by simp)⟩⟩
  private theorem joined19_4_9 : Remainder graph19_4.1 s19_4_26 19 reps19_4 := by
    apply branch19_4_9
    unfold kids19_4_9
    exact List.forall_mem_cons.mpr ⟨end19_4_14,List.forall_mem_cons.mpr ⟨end19_4_15,List.forall_mem_cons.mpr ⟨end19_4_16,(by simp)⟩⟩⟩
  private theorem joined19_4_10 : Remainder graph19_4.1 s19_4_27 19 reps19_4 := by
    apply branch19_4_10
    unfold kids19_4_10
    exact List.forall_mem_cons.mpr ⟨joined19_4_8,List.forall_mem_cons.mpr ⟨joined19_4_9,(by simp)⟩⟩
  private theorem joined19_4_11 : Remainder graph19_4.1 s19_4_28 19 reps19_4 := by
    apply branch19_4_11
    unfold kids19_4_11
    exact List.forall_mem_cons.mpr ⟨joined19_4_2,List.forall_mem_cons.mpr ⟨joined19_4_4,List.forall_mem_cons.mpr ⟨joined19_4_7,List.forall_mem_cons.mpr ⟨joined19_4_10,(by simp)⟩⟩⟩⟩
end
theorem checked19_4 : Pack.Checked graph19_4.1 19 reps19_4 :=
  Orchard.Stage.finish joined19_4_11
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases19_4 : List Nat := [0x79a67856949b38934528a25724623b16a15b1481370ab058047036012,0x9ab67858946937934527a25624823b16a15714b13808a05b047036012,0x9ab58947945636935734827826a23b17a16814b12508a06705b024013]
def set19_4_0 : List Pair := (Classify.Pack.Term.reps19_4.drop 0).zip [.s 0x40002008000040100010001000100000800020080000843df,.a 0xb0514a081794758816247062562345f51300123412340 0x40002ab9 1 [0x10607080c080c0000439b],.s 0x100000000000000010000000100000001000000000000060018000000060012000c0202,.s 0x2000002000000000600120012000001000000010000000012000000060400,.s 0x10000000001020000010000090000010400110000000000090009011c0108,.s 0x1000000040108000000010000000000050201000a000002010000001e000a,.a 0xab01893748807257164560524f5130b14230123412340 0x40000ab9 2 [0x141000127a],.a 0xab01893748807267164560534f5120b14230132413240 0x20000ab9 1 [0xc2000127a]]
def set19_4_8 : List Pair := (Classify.Pack.Term.reps19_4.drop 8).zip [.s 0x2000100010001000100010001010000010001000101000081,.s 0x100000040000040000001000000000010000000004000005000209001a0005,.s 0x8008001000100000400020080000401000002010000100185,.s 0x9000000020000000000020108000005060000000600000002040201020419,.s 0x1200000000000000010000090a0000000c000000000002010400000900000201040202,.s 0x20100010000800100000400040100000800020080000843c7,.s 0x40006000000060003030300800009008002010100010100000001010e0100,.k]
def set19_4_16 : List Pair := (Classify.Pack.Term.reps19_4.drop 16).zip [.s 0x20102000100020004000001000001010200010005000500000192,.s 0x10000000000000000010000000201000104000000060006001800000102001201080185,.k,.s 0x10300480000000c024801440006030003040104000e03000108010201920a15,.s 0x2000100010001000100010001010000010001000101000081,.s 0x400410014040000060138000004090004040101040004014204100368010102140108,.s 0x200000100000100030004000100050004010000010000010100040119,.s 0xc000c0014000c00160404061200110001010101000001010000100041000108040016]
def set19_4_24 : List Pair := (Classify.Pack.Term.reps19_4.drop 24).zip [.s 0x1000403050004020c0110000c02220010000101400000004100080051035800410812021c,.a 0xa0817936478162470625f64505b013b14230123412340 0x200223b6 2 [0xc00001589],.k,.s 0x20200000000040004005200020100000001000000001000520002008609df]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_4_0 : good 19 openCases19_4 set19_4_0 = true := by decide +kernel
  private theorem pass19_4_8 : good 19 openCases19_4 set19_4_8 = true := by decide +kernel
  private theorem pass19_4_16 : good 19 openCases19_4 set19_4_16 = true := by decide +kernel
  private theorem pass19_4_24 : good 19 openCases19_4 set19_4_24 = true := by decide +kernel
end
def table19_4 := set19_4_0 ++ set19_4_8 ++ set19_4_16 ++ set19_4_24
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened19_4 : Eliminate 19 Classify.Pack.Term.reps19_4 openCases19_4 := by
  exact Audit.Short.finish table19_4 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass19_4_0 pass19_4_8) pass19_4_16) pass19_4_24) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained19_4 : List Nat := [0x79a67856949b38934528a25724623b16a15b1481370ab058047036012,0x9ab67858946937934527a25624823b16a15714b13808a05b047036012]
theorem final19_4 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 19 Classify.Pack.Term.reps19_4 retained19_4 :=
  finish19 _ _ _ screened19_4 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph19_5 : Certificate := ([(0,9),(1,10),(2,10),(3,10),(4,11),(5,11),(6,11),(7,11),(8,11)],[10,11,0,9,1,2,3,4,5,6,7,8],423820,1440)
end Orchard.Orbit
namespace Orchard.Stage
def s19_5_0 : List Triple := Classify.Keys.row 9 0xab19b23b49a58a67a289379569
def s19_5_1 : List Triple := Classify.Keys.row 6 0xab19b23b49a58a67a
def s19_5_2 : List Triple := Classify.Keys.row 3 0xab19b23b
def s19_5_3 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids19_5_0 : List (List Triple) := [s19_5_0]
private def maps19_5_0 : List Nat := [946091304816120697410874543177728,946092465384907527459005429710848,946109946452259155058976908115968,946129748657184442697228101091328,946113428158619645261351626211328,946133230363544932899602819186688,946150711430896560499574297591808,946133230345836058588841586720768]
def kids19_5_1 : List (List Triple) := [s19_5_1]
private def maps19_5_1 : List Nat := [946072658646510416278199912890368,946128365948278258394967346249728,946130687085851918483256586272768,946072803717608770103794743902208,946128511019376612220562177261568,946130977228048626064626186190848,946073964286395600213773159497728,946133153294523932466960719413248,946133298365622286222735488319488,946148240688752723100634777387008,946151722395113213237054903943168,946151867466211566992829672849408,946130981761520449619501697466368,946133302899094109777610999595008,946091304798411823100113310711808]
def kids19_5_2 : List (List Triple) := [s19_5_2]
private def maps19_5_2 : List Nat := [943299658149211369435404286967808,943299658148104564790981709938688,943299658112686816169459303989248,946151871963158837281760201146368,946151871998576585903282607095808,946070178819714057380230766788608]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_5_0 : allSteps graph19_5.1 kids19_5_0 (starPaths graph19_5.1 s19_5_1 0xba8765432109 10) maps19_5_0 = true := by decide +kernel
  theorem branch19_5_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_5_0, Remainder graph19_5.1 B m keys) :
      Remainder graph19_5.1 s19_5_1 m keys :=
    reduce 0xba8765432109 10 maps19_5_0 pass19_5_0 h
  private theorem pass19_5_1 : allSteps graph19_5.1 kids19_5_1 (starPaths graph19_5.1 s19_5_2 0xb9876543210a 8) maps19_5_1 = true := by decide +kernel
  theorem branch19_5_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_5_1, Remainder graph19_5.1 B m keys) :
      Remainder graph19_5.1 s19_5_2 m keys :=
    reduce 0xb9876543210a 8 maps19_5_1 pass19_5_1 h
  private theorem pass19_5_2 : allSteps graph19_5.1 kids19_5_2 (starPaths graph19_5.1 s19_5_3 0xa9876543210b 6) maps19_5_2 = true := by decide +kernel
  theorem branch19_5_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_5_2, Remainder graph19_5.1 B m keys) :
      Remainder graph19_5.1 s19_5_3 m keys :=
    reduce 0xa9876543210b 6 maps19_5_2 pass19_5_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps19_5 : List Nat := [0x79a68a58946745a35734926924823b19b1561381270ab078036025014,0x79a58a46a45938936726925724823b19b1681471350ab078056034012,0x69a57a48a45938936727925824623b19b1681471350ab078056034012,0x68a59a56747a46938934527924823b19b1581371260ab078036025014,0x68a57a56949a46738934527924823b19b1581371260ab078036025014,0x68a67959a47a45835734928924623b19b1561381270ab078036025014,0x79a68a56746945a35934828924723b19b1581371260ab078036025014,0x68a67957a49a45835934728924623b19b1561381270ab078036025014,0x68a67957a49a45635934828924723b19b1581371260ab078036025014]
theorem sub19_5 : reps19_5 ⊆ reps19_5 := fun _ h => h
private def u19_5_0x0 := Classify.Keys.row 10 0x0ab19b23b49a58a67a289379569026
private def u19_5_0x1 := Classify.Keys.row 10 0x0ab19b23b49a58a67a289379569126
private def u19_5_0x2 := Classify.Keys.row 10 0x0ab19b23b49a58a67a289379569246
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end19_5_0x0 : Remainder graph19_5.1 u19_5_0x0 19 reps19_5 :=
    close reps19_5 [x23,x25,x11,x32,x52,x15,x2,x4,x6,x7,x0,x31,x34,x12,x56] [946093698471534660201943792877576, 946150480206124684882189457031169, 946093698471534660201943792877575, 946073891733137549021138276057093, 946093684871119189532968604663814, 946108482140860146764608295927808] sub19_5 (by decide +kernel)
  private theorem end19_5_0x1 : Remainder graph19_5.1 u19_5_0x1 19 reps19_5 :=
    close reps19_5 [x23,x25,x1,x32,x52,x5,x12,x14,x16,x17,x0,x31,x34,x2,x56] [946133302899094109777610999595012, 946151790379481692248943156789250, 946149478326560553577300701216775, 946071561528620241748929296990208, 946133298365622286222735488319491, 946148240688752723100634777387013] sub19_5 (by decide +kernel)
  private theorem end19_5_0x2 : Remainder graph19_5.1 u19_5_0x2 19 reps19_5 :=
    close reps19_5 [x23,x25,x1,x32,x52,x5,x30,x31,x34,x2,x38,x40,x41,x3,x56] [946151799446425339358935771250692, 946151722377404338926293671477251, 946149478326560553577300701216776, 946149247119497552270677093122054, 946133148761052108911843616227330, 946113414558204174592376437997569] sub19_5 (by decide +kernel)
  theorem end19_5_0 : Remainder graph19_5.1 s19_5_0 19 reps19_5 := by
    apply split_at [x24]
    have h : ends graph19_5.1 s19_5_0 [x24] = [u19_5_0x0,u19_5_0x1,u19_5_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end19_5_0x0,List.forall_mem_cons.mpr ⟨end19_5_0x1,List.forall_mem_cons.mpr ⟨end19_5_0x2,(by simp)⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_5_0 : Remainder graph19_5.1 s19_5_1 19 reps19_5 := by
    apply branch19_5_0
    unfold kids19_5_0
    exact List.forall_mem_cons.mpr ⟨end19_5_0,(by simp)⟩
  private theorem joined19_5_1 : Remainder graph19_5.1 s19_5_2 19 reps19_5 := by
    apply branch19_5_1
    unfold kids19_5_1
    exact List.forall_mem_cons.mpr ⟨joined19_5_0,(by simp)⟩
  private theorem joined19_5_2 : Remainder graph19_5.1 s19_5_3 19 reps19_5 := by
    apply branch19_5_2
    unfold kids19_5_2
    exact List.forall_mem_cons.mpr ⟨joined19_5_1,(by simp)⟩
end
theorem checked19_5 : Pack.Checked graph19_5.1 19 reps19_5 :=
  Orchard.Stage.finish joined19_5_2
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases19_5 : List Nat := []
def set19_5_0 : List Pair := (Classify.Pack.Term.reps19_5.drop 0).zip [.s 0xc0000040500000000000100000000040200010001000000010201000d0201,.s 0x11000001000010000000000200010000080000030800100008031b,.s 0x100000000401140000000003040010000400000200010000040511,.s 0x100000000000000010000000100000000000100040004000000010001000d0101,.s 0x20000000100000010000000000002001002000000010100010001010d,.s 0x1404020000000000010000000000010201011000000402000101080108,.s 0x400000000000000010000000100000000000204010001000000020401000d0101,.s 0x2604030003050200020000000000020321010100000001010103210012]
def set19_5_8 : List Pair := (Classify.Pack.Term.reps19_5.drop 8).zip [.s 0x400000005000000010000000002020001000100000001020000100107]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_5_0 : good 19 openCases19_5 set19_5_0 = true := by decide +kernel
  private theorem pass19_5_8 : good 19 openCases19_5 set19_5_8 = true := by decide +kernel
end
def table19_5 := set19_5_0 ++ set19_5_8
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened19_5 : Eliminate 19 Classify.Pack.Term.reps19_5 openCases19_5 := by
  exact Audit.Short.finish table19_5 (Audit.Short.merge pass19_5_0 pass19_5_8) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
theorem final19_5 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 19 Classify.Pack.Term.reps19_5 openCases19_5 :=
  fun k hk => screened19_5 k hk K orderedSign
end Audit.Short
namespace Orchard.Orbit
def graph19_6 : Certificate := ([(0,9),(1,10),(2,11),(3,11),(4,11),(5,11),(6,11),(7,11),(8,11)],[11,0,9,1,10,2,3,4,5,6,7,8],1182252,40320)
end Orchard.Orbit
namespace Orchard.Stage
def s19_6_0 : List Triple := Classify.Keys.row 9 0xab19b018027036045126135147
def s19_6_1 : List Triple := Classify.Keys.row 6 0xab19b018027036045
def s19_6_2 : List Triple := Classify.Keys.row 2 0xab19b
def s19_6_3 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids19_6_0 : List (List Triple) := [s19_6_0]
private def maps19_6_0 : List Nat := [946151635409122598777639439433728,946151639942594422332514950709248,946151708228013764627827339296768,946151785580376754032664258019328,946151721828429235292680365539328,946151799180792224697517284261888,946151867466211566992829672849408,946145518533720295808049688608768]
def kids19_6_1 : List (List Triple) := [s19_6_1]
private def maps19_6_1 : List Nat := [946088728281161727305097993781248,946091049418735387393387233804288,946109618519324668097768418705408,946088746415049021528933593776128,946091067552622681617222833799168,946109636653211962321604018700288,946088818950598198410807244750848,946091285159270212254871253680128,946109854259859492959252438581248,946092300656958688547227371307008,946092445728057042303002140213248,946112175397433153051648741081088,946129438858137249959855211675648,946129583929235603715629980581888,946130744498022433759895396548608,946088728387414973240033751072768,946091049524988633328322991095808,946109618625577914032704175996928,946088746521302267463869351067648,946091067658875927552158591090688,946109636759465208256539775991808,946088819056851444345743002042368,946091285265523458189807010971648,946109854366112738894188195872768,946092300763211934482163128598528,946092445834310288237937897504768,946112175503686398986584498372608,946129438964390495894790968967168,946129584035488849650565737873408,946130744604275679694831153840128,946088728670756962278183161561088,946091049808330622366472401584128,946109618908919903070853586485248,946088747938012212395131592245248,946091069075585872483420832268288,946109638176175153187802017169408,946088820473561389277005243219968,946091286682233403121069252149248,946109855782822683825450437050368,946092302179921879413425369776128,946092447251020233169200138682368,946112176920396343917846739550208,946129440381100440826053210144768,946129585452198794581827979051008,946130746020985624626093395017728,946088751338116080122848864370688,946091072475689740211138104393728,946109641576279020915519289294848,946088752471484036015961695059968,946091073609057696104250935083008,946109642709646976808632119984128,946088829540505036456817919787008,946091304816120697410874543177728,946109873916709978115255728078848,946092311246865526593238046343168,946092465384907527459005429710848,946112195054283638207652030578688,946129449448044088005865886711808,946129603586086088871633270079488,946130764154872918915898686046208,946088896409214433948443695382528,946091362617886447792507704311808,946109931718475728496888889212928,946088897542582389841556526071808,946091363751254403685620535001088,946109932851843684390001719902208,946088902076054213400539099824128,946091377351669874354595723214848,946109946452259155058976908115968,946092601389062234174607646261248,946092610456005881284600260722688,946112412660931168911255041998848,946129739590240795587235486629888,946129748657184442697228101091328,946130981761520449619501697466368,946093538684361754194842237534208,946093683755460107950617006440448,946113413424836218699263607308288,946093539817729710087955068223488,946093684888828063843729837129728,946113414558204174592376437997568,946093544351201533646937641975808,946093698489243534512705025343488,946113428158619645261351626211328,946093761957849064284586061856768,946093771024792711394578676318208,946113573229717999021233457594368,946133221296601285789610204725248,946133230363544932899602819186688,946133302899094109777610999595008,946149245986129596377564262432768,946149391057227950133339031339008,946150551626014780177604447305728,946149247119497552270677093122048,946149392190595906026451862028288,946150552759382736070717277995008,946149251652969375829659666874368,946149405791011376695427050242048,946150566359798206739692466208768,946149469259616906467308086755328,946149478326560553577300701216768,946150711430896560499574297591808,946151790397190566559704389255168,946151799464134213669697003716608,946145445714829129957861788745728]
def kids19_6_2 : List (List Triple) := [s19_6_2]
private def maps19_6_2 : List Nat := [900516450392131052750890829611008,892786598731404853321359419670528]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_6_0 : allSteps graph19_6.1 kids19_6_0 (starPaths graph19_6.1 s19_6_1 0xba9876543201 10) maps19_6_0 = true := by decide +kernel
  theorem branch19_6_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_6_0, Remainder graph19_6.1 B m keys) :
      Remainder graph19_6.1 s19_6_1 m keys :=
    reduce 0xba9876543201 10 maps19_6_0 pass19_6_0 h
  private theorem pass19_6_1LLL : allSteps graph19_6.1 kids19_6_1 (List.take 13 (List.take 26 (List.take 52 (starPaths graph19_6.1 s19_6_2 0xba9876543210 10)))) (List.take 13 (List.take 26 (List.take 52 maps19_6_1))) = true := by decide +kernel
  private theorem pass19_6_1LLR : allSteps graph19_6.1 kids19_6_1 (List.drop 13 (List.take 26 (List.take 52 (starPaths graph19_6.1 s19_6_2 0xba9876543210 10)))) (List.drop 13 (List.take 26 (List.take 52 maps19_6_1))) = true := by decide +kernel
  private theorem pass19_6_1LL : allSteps graph19_6.1 kids19_6_1 (List.take 26 (List.take 52 (starPaths graph19_6.1 s19_6_2 0xba9876543210 10))) (List.take 26 (List.take 52 maps19_6_1)) = true := divide 13 pass19_6_1LLL pass19_6_1LLR
  private theorem pass19_6_1LRL : allSteps graph19_6.1 kids19_6_1 (List.take 13 (List.drop 26 (List.take 52 (starPaths graph19_6.1 s19_6_2 0xba9876543210 10)))) (List.take 13 (List.drop 26 (List.take 52 maps19_6_1))) = true := by decide +kernel
  private theorem pass19_6_1LRR : allSteps graph19_6.1 kids19_6_1 (List.drop 13 (List.drop 26 (List.take 52 (starPaths graph19_6.1 s19_6_2 0xba9876543210 10)))) (List.drop 13 (List.drop 26 (List.take 52 maps19_6_1))) = true := by decide +kernel
  private theorem pass19_6_1LR : allSteps graph19_6.1 kids19_6_1 (List.drop 26 (List.take 52 (starPaths graph19_6.1 s19_6_2 0xba9876543210 10))) (List.drop 26 (List.take 52 maps19_6_1)) = true := divide 13 pass19_6_1LRL pass19_6_1LRR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_6_1L : allSteps graph19_6.1 kids19_6_1 (List.take 52 (starPaths graph19_6.1 s19_6_2 0xba9876543210 10)) (List.take 52 maps19_6_1) = true := divide 26 pass19_6_1LL pass19_6_1LR
  private theorem pass19_6_1RLL : allSteps graph19_6.1 kids19_6_1 (List.take 13 (List.take 26 (List.drop 52 (starPaths graph19_6.1 s19_6_2 0xba9876543210 10)))) (List.take 13 (List.take 26 (List.drop 52 maps19_6_1))) = true := by decide +kernel
  private theorem pass19_6_1RLR : allSteps graph19_6.1 kids19_6_1 (List.drop 13 (List.take 26 (List.drop 52 (starPaths graph19_6.1 s19_6_2 0xba9876543210 10)))) (List.drop 13 (List.take 26 (List.drop 52 maps19_6_1))) = true := by decide +kernel
  private theorem pass19_6_1RL : allSteps graph19_6.1 kids19_6_1 (List.take 26 (List.drop 52 (starPaths graph19_6.1 s19_6_2 0xba9876543210 10))) (List.take 26 (List.drop 52 maps19_6_1)) = true := divide 13 pass19_6_1RLL pass19_6_1RLR
  private theorem pass19_6_1RRL : allSteps graph19_6.1 kids19_6_1 (List.take 13 (List.drop 26 (List.drop 52 (starPaths graph19_6.1 s19_6_2 0xba9876543210 10)))) (List.take 13 (List.drop 26 (List.drop 52 maps19_6_1))) = true := by decide +kernel
  private theorem pass19_6_1RRR : allSteps graph19_6.1 kids19_6_1 (List.drop 13 (List.drop 26 (List.drop 52 (starPaths graph19_6.1 s19_6_2 0xba9876543210 10)))) (List.drop 13 (List.drop 26 (List.drop 52 maps19_6_1))) = true := by decide +kernel
  private theorem pass19_6_1RR : allSteps graph19_6.1 kids19_6_1 (List.drop 26 (List.drop 52 (starPaths graph19_6.1 s19_6_2 0xba9876543210 10))) (List.drop 26 (List.drop 52 maps19_6_1)) = true := divide 13 pass19_6_1RRL pass19_6_1RRR
  private theorem pass19_6_1R : allSteps graph19_6.1 kids19_6_1 (List.drop 52 (starPaths graph19_6.1 s19_6_2 0xba9876543210 10)) (List.drop 52 maps19_6_1) = true := divide 26 pass19_6_1RL pass19_6_1RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass19_6_1 : allSteps graph19_6.1 kids19_6_1 (starPaths graph19_6.1 s19_6_2 0xba9876543210 10) maps19_6_1 = true := divide 52 pass19_6_1L pass19_6_1R
  theorem branch19_6_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_6_1, Remainder graph19_6.1 B m keys) :
      Remainder graph19_6.1 s19_6_2 m keys :=
    reduce 0xba9876543210 10 maps19_6_1 pass19_6_1 h
  private theorem pass19_6_2 : allSteps graph19_6.1 kids19_6_2 (starPaths graph19_6.1 s19_6_3 0xa9876543210b 4) maps19_6_2 = true := by decide +kernel
  theorem branch19_6_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids19_6_2, Remainder graph19_6.1 B m keys) :
      Remainder graph19_6.1 s19_6_3 m keys :=
    reduce 0xa9876543210b 4 maps19_6_2 pass19_6_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps19_6 : List Nat := [0x67959a46a45838937a28a25724923619b1681471350ab078056034012,0x67a58946945a38a37929a25724823619b1681471350ab078056034012]
theorem sub19_6 : reps19_6 ⊆ reps19_6 := fun _ h => h
set_option maxHeartbeats 4000000 in
theorem end19_6_0 : Remainder graph19_6.1 s19_6_0 19 reps19_6 :=
  close reps19_6 [x23,x21,x22,x26,x27,x30,x33,x34,x35,x39,x41,x42,x45,x46,x47,x48,x51,x52,x53,x56,x57,x60] [897601266618029854491423848153088, 946031570604878959687483233927168, 897603330959217134008240874078208, 946034113563812236567050488905729, 946034113563812236567050488905728, 946031570604878959687483233927169, 946033020129367918289296434659328, 897606125348747875175719852720128, 946029254036194871840793474367488, 946028160601750553760948493221889, 897598617335015215849947586510848, 946030703560683830640515748200449, 897604674867979703523992293490688, 946028160601750553760948493221888, 897599559942977028908867350315008, 946029254036194871840793474367489, 946030703560683830640515748200448, 946033020129367918289296434659329] sub19_6 (by decide +kernel)
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined19_6_0 : Remainder graph19_6.1 s19_6_1 19 reps19_6 := by
    apply branch19_6_0
    unfold kids19_6_0
    exact List.forall_mem_cons.mpr ⟨end19_6_0,(by simp)⟩
  private theorem joined19_6_1 : Remainder graph19_6.1 s19_6_2 19 reps19_6 := by
    apply branch19_6_1
    unfold kids19_6_1
    exact List.forall_mem_cons.mpr ⟨joined19_6_0,(by simp)⟩
  private theorem joined19_6_2 : Remainder graph19_6.1 s19_6_3 19 reps19_6 := by
    apply branch19_6_2
    unfold kids19_6_2
    exact List.forall_mem_cons.mpr ⟨joined19_6_1,(by simp)⟩
end
theorem checked19_6 : Pack.Checked graph19_6.1 19 reps19_6 :=
  Orchard.Stage.finish joined19_6_2
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases19_6 : List Nat := []
def set19_6_0 : List Pair := (Classify.Pack.Term.reps19_6.drop 0).zip [.s 0x9000000000000010000000004000004040002010a00000008051000020204,.s 0x10000020010000001000002000800000008001001000617]
set_option maxHeartbeats 4000000 in
private theorem pass19_6_0 : good 19 openCases19_6 set19_6_0 = true := by decide +kernel
def table19_6 := set19_6_0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened19_6 : Eliminate 19 Classify.Pack.Term.reps19_6 openCases19_6 := by
  exact Audit.Short.finish table19_6 pass19_6_0 (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
theorem final19_6 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 19 Classify.Pack.Term.reps19_6 openCases19_6 :=
  fun k hk => screened19_6 k hk K orderedSign
end Audit.Short
namespace Classify.Site
open Classify.Twelve Classify.Pack.Term
theorem index19_2 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xfe004010000000003e007004000000000e0070070000000009e0060080400000016007006010000000 0) : Pack.Match xs 19 reps19_2 :=
  by_index hp hu he Orchard.Stage.checked19_2 (by decide +kernel)
theorem index19_3 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xfe004010000000003e007004000000000e0070070000000009e0060080400000016007006010000000 1) : Pack.Match xs 19 reps19_3 :=
  by_index hp hu he Orchard.Stage.checked19_3 (by decide +kernel)
theorem index19_4 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xfe004010000000003e007004000000000e0070070000000009e0060080400000016007006010000000 2) : Pack.Match xs 19 reps19_4 :=
  by_index hp hu he Orchard.Stage.checked19_4 (by decide +kernel)
theorem index19_5 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xfe004010000000003e007004000000000e0070070000000009e0060080400000016007006010000000 3) : Pack.Match xs 19 reps19_5 :=
  by_index hp hu he Orchard.Stage.checked19_5 (by decide +kernel)
theorem index19_6 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0xfe004010000000003e007004000000000e0070070000000009e0060080400000016007006010000000 4) : Pack.Match xs 19 reps19_6 :=
  by_index hp hu he Orchard.Stage.checked19_6 (by decide +kernel)
end Classify.Site
namespace Classify.Site
open Lean.Grind Classify.Twelve Classify.Pack.Term
set_option maxHeartbeats 5000000 in
theorem group19_2_7 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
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
    (∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 5 ∧
      ∀ i j : V, i < j → ((0xfe004010000000003e007004000000000e0070070000000009e0060080400000016007006010000000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
        (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) →
    ∃ r ∈ ([0x79a67856949b38934528a25724623b16a15b1481370ab058047036012,0x9ab67858946937934527a25624823b16a15714b13808a05b047036012] : List Nat), ∃ f : V → V, Function.Injective f ∧
    ∀ a : Nat, a < 19 →
      let d := fun b : Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
      E (d 8) (d 4) (d 0) := by
  intro V₀ p np D E T size shape U disj code
  have hp := to_packing p shape disj
  obtain ⟨u,hu,b,hb,he⟩ := code
  have h : Survives p 19 [0x79a67856949b38934528a25724623b16a15b1481370ab058047036012,0x9ab67858946937934527a25624823b16a15714b13808a05b047036012] := by
    have range : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
    rcases range with rfl|rfl|rfl|rfl|rfl
    · exact result np shape size (index19_2 hp hu he) (Audit.Short.final19_2 K) (by decide +kernel)
    · exact result np shape size (index19_3 hp hu he) (Audit.Short.final19_3 K) (by decide +kernel)
    · exact result np shape size (index19_4 hp hu he) (Audit.Short.final19_4 K) (by decide +kernel)
    · exact result np shape size (index19_5 hp hu he) (Audit.Short.final19_5 K) (by decide +kernel)
    · exact result np shape size (index19_6 hp hu he) (Audit.Short.final19_6 K) (by decide +kernel)
  exact h
end Classify.Site

theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H4_R1.H4 :=
  Classify.Site.group19_2_7 ℝ
