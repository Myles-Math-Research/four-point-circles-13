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
  -- Level 18, row 4668, extra triple (0, 8, 11)
  (0x8b,(0x67959b48945637a35834b28a26b2471ab16815712309a036025014,0xb1a26a0928948678163560345f3120715240142514250,0x20000000,1,[])),
  -- Level 18, row 4669, extra triple (7, 8, 11)
  (0x78b,(0x67958949b45637a35b34828a26b2471ab16815712309a036025014,0xb1a26a0928958678163460345f3120715240142514250,0x20000000,1,[])),
  -- Level 18, row 4674, extra triple (0, 7, 11)
  (0x7b,(0x69b5895674ab46837835b27924523a19a14713612b08a034026015,0xb1235a081992758837467145640352f36100152615260,0x20000000,1,[])),
  -- Level 18, row 4694, extra triple (0, 7, 11)
  (0x7b,(0x9ab78956746845b36b35825924723a16914a13712b08a034026015,0xb1236a08148354640372f3710f7560916250152615260,0x20830000,1,[0xc00001789])),
  -- Level 18, row 4715, extra triple (0, 7, 11)
  (0x7b,(0x89a59b56747846b3ab35826924523717914a13612b06803402a015,0x917268063572356613b4b123af34014a1520152a152a0,0x20000000,1,[])),
  -- Level 18, row 5234, extra triple (1, 9, 11)
  (0x19b,(0x78968a47b45936735829a25724623b17a15613406905b04803a012,0xa031790645804350125bb234772536f24601345634561,0x20000000,1,[])),
  -- Level 18, row 5247, extra triple (1, 9, 11)
  (0x19b,(0x68a67958947b37834527a25624923b15714613a09a05b048036012,0xa09139245880437715b4b052356234f46100123612360,0x20040000,1,[0x800001679])),
  -- Level 18, row 8313, extra triple (0, 10, 11)
  (0xab,(0x67859a47945838b36928a25624b23719b16a157134089046035012,0xb1924a1628908368456760425f4130715230123512350,0x20000000,1,[])),
  -- Level 18, row 8322, extra triple (7, 10, 11)
  (0x7ab,(0x67957848a45939a36828b25a24623719b16a147135089056034012,0xb1928a1625908458365760524f5130714230123412340,0x20000000,1,[]))]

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
  -- packing 18, line 5236
  ((0x78956947b46837a35829a26724523b16a15713408a05b049036012,0xa0816904568354660372715b441352f3b200125b125b0,0x80020000,1,[0x440000137a]),
    [(6,(Poly.num (1))), (1,((Poly.num (3)).combine (X.mulConst (4))))]),
  -- packing 18, line 8265
  ((0x69a58a57947b46839b37834528b27a236167149125089056024013,0xb2839a27589081483746f716060523512340132413240,0x60000000,2,[0x240000169a]),
    [(2,(Poly.num (1))), (1,((Poly.num (-1)).combine (X.mulConst (2))))])]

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
def graph18_32 : Certificate := ([(0,7),(0,8),(0,11),(1,8),(2,9),(3,9),(4,10),(5,10),(6,11),(8,11),(9,11),(10,11)],[6,11,0,1,7,8,9,10,2,3,4,5],2090892,16)
end Orchard.Orbit
namespace Orchard.Stage
def s18_32_0 : List Triple := Classify.Keys.row 8 0x17b25b34b06a169268367456
def s18_32_1 : List Triple := Classify.Keys.row 8 0x17b25b34b06a169268356467
def s18_32_2 : List Triple := Classify.Keys.row 8 0x17b25b34b06a169267356468
def s18_32_3 : List Triple := Classify.Keys.row 8 0x17b25b34b06a169246356678
def s18_32_4 : List Triple := Classify.Keys.row 8 0x17b25b34b06a169236468567
def s18_32_5 : List Triple := Classify.Keys.row 8 0x17b25b34b06a169236456678
def s18_32_6 : List Triple := Classify.Keys.row 8 0x17b25b34b06a156268367469
def s18_32_7 : List Triple := Classify.Keys.row 8 0x17b25b34b06a156267368469
def s18_32_8 : List Triple := Classify.Keys.row 8 0x17b25b34b06a156246368679
def s18_32_9 : List Triple := Classify.Keys.row 8 0x17b25b34b06a156246367689
def s18_32_10 : List Triple := Classify.Keys.row 8 0x17b25b34b06a156236469678
def s18_32_11 : List Triple := Classify.Keys.row 8 0x17b25b34b06a156236468679
def s18_32_12 : List Triple := Classify.Keys.row 8 0x17b25b34b06a156236467689
def s18_32_13 : List Triple := Classify.Keys.row 8 0x17b25b34b06a136268469567
def s18_32_14 : List Triple := Classify.Keys.row 8 0x17b25b34b06a136268467569
def s18_32_15 : List Triple := Classify.Keys.row 8 0x17b25b34b06a136268456679
def s18_32_16 : List Triple := Classify.Keys.row 8 0x17b25b34b06a136267469568
def s18_32_17 : List Triple := Classify.Keys.row 8 0x17b25b34b06a136267468569
def s18_32_18 : List Triple := Classify.Keys.row 8 0x17b25b34b06a136246569678
def s18_32_19 : List Triple := Classify.Keys.row 8 0x17b25b34b06a136246568679
def s18_32_20 : List Triple := Classify.Keys.row 8 0x17b25b34b06a136246567689
def s18_32_21 : List Triple := Classify.Keys.row 8 0x17b25b34b05616a268367469
def s18_32_22 : List Triple := Classify.Keys.row 8 0x17b25b34b05616a267368469
def s18_32_23 : List Triple := Classify.Keys.row 8 0x17b25b34b05616a246368679
def s18_32_24 : List Triple := Classify.Keys.row 8 0x17b25b34b05616a236469678
def s18_32_25 : List Triple := Classify.Keys.row 8 0x17b25b34b05616a236468679
def s18_32_26 : List Triple := Classify.Keys.row 8 0x17b25b34b05616926a368467
def s18_32_27 : List Triple := Classify.Keys.row 8 0x17b25b34b05616926a367468
def s18_32_28 : List Triple := Classify.Keys.row 8 0x17b25b34b05616926836a467
def s18_32_29 : List Triple := Classify.Keys.row 8 0x17b25b34b05616926736a468
def s18_32_30 : List Triple := Classify.Keys.row 8 0x17b25b34b05616924636a678
def s18_32_31 : List Triple := Classify.Keys.row 8 0x17b25b34b05616924636867a
def s18_32_32 : List Triple := Classify.Keys.row 8 0x17b25b34b05614626836769a
def s18_32_33 : List Triple := Classify.Keys.row 8 0x17b25b34b05614626736869a
def s18_32_34 : List Triple := Classify.Keys.row 8 0x17b25b34b05614623667869a
def s18_32_35 : List Triple := Classify.Keys.row 8 0x17b25b34b05613626a469678
def s18_32_36 : List Triple := Classify.Keys.row 8 0x17b25b34b05613626846769a
def s18_32_37 : List Triple := Classify.Keys.row 8 0x17b25b34b05613626746869a
def s18_32_38 : List Triple := Classify.Keys.row 8 0x17b25b34b05613624667869a
def s18_32_39 : List Triple := Classify.Keys.row 8 0x17b25b34b05612636a469678
def s18_32_40 : List Triple := Classify.Keys.row 8 0x17b25b34b05612636846769a
def s18_32_41 : List Triple := Classify.Keys.row 8 0x17b25b34b05612636746869a
def s18_32_42 : List Triple := Classify.Keys.row 8 0x17b25b34b01626a356469678
def s18_32_43 : List Triple := Classify.Keys.row 8 0x17b25b34b01624635667869a
def s18_32_44 : List Triple := Classify.Keys.row 8 0x17b25b34b01623645667869a
def s18_32_45 : List Triple := Classify.Keys.row 8 0x17b23b45b06a169268356467
def s18_32_46 : List Triple := Classify.Keys.row 8 0x17b23b45b06a169267356468
def s18_32_47 : List Triple := Classify.Keys.row 8 0x17b23b45b06a169256346678
def s18_32_48 : List Triple := Classify.Keys.row 8 0x17b23b45b06a156268367469
def s18_32_49 : List Triple := Classify.Keys.row 8 0x17b23b45b06a156268346679
def s18_32_50 : List Triple := Classify.Keys.row 8 0x17b23b45b06a156267346689
def s18_32_51 : List Triple := Classify.Keys.row 8 0x17b23b45b06a136268469567
def s18_32_52 : List Triple := Classify.Keys.row 8 0x17b23b45b06a136267469568
def s18_32_53 : List Triple := Classify.Keys.row 8 0x17b23b45b06a136256469678
def s18_32_54 : List Triple := Classify.Keys.row 8 0x17b23b45b06a136256468679
def s18_32_55 : List Triple := Classify.Keys.row 8 0x17b23b45b06a136256467689
def s18_32_56 : List Triple := Classify.Keys.row 8 0x17b23b45b05616a268367469
def s18_32_57 : List Triple := Classify.Keys.row 8 0x17b23b45b05616a268346679
def s18_32_58 : List Triple := Classify.Keys.row 8 0x17b23b45b05616926a368467
def s18_32_59 : List Triple := Classify.Keys.row 8 0x17b23b45b05616926a367468
def s18_32_60 : List Triple := Classify.Keys.row 8 0x17b23b45b05616926a346678
def s18_32_61 : List Triple := Classify.Keys.row 8 0x17b23b45b05616926834667a
def s18_32_62 : List Triple := Classify.Keys.row 8 0x17b23b45b05614626836769a
def s18_32_63 : List Triple := Classify.Keys.row 8 0x17b23b45b05613626a469678
def s18_32_64 : List Triple := Classify.Keys.row 8 0x17b23b45b05613626846769a
def s18_32_65 : List Triple := Classify.Keys.row 8 0x17b23b45b05613626746869a
def s18_32_66 : List Triple := Classify.Keys.row 8 0x17b23b45b05613624667869a
def s18_32_67 : List Triple := Classify.Keys.row 8 0x17b23b45b01626a356469678
def s18_32_68 : List Triple := Classify.Keys.row 8 0x17b23b45b01625634667869a
def s18_32_69 : List Triple := Classify.Keys.row 8 0x15b27b34b06a169268367456
def s18_32_70 : List Triple := Classify.Keys.row 8 0x15b27b34b06a169268356467
def s18_32_71 : List Triple := Classify.Keys.row 8 0x15b27b34b06a169256368467
def s18_32_72 : List Triple := Classify.Keys.row 8 0x15b27b34b06a169256367468
def s18_32_73 : List Triple := Classify.Keys.row 8 0x15b27b34b06a169246368567
def s18_32_74 : List Triple := Classify.Keys.row 8 0x15b27b34b06a169246367568
def s18_32_75 : List Triple := Classify.Keys.row 8 0x15b27b34b06a169246356678
def s18_32_76 : List Triple := Classify.Keys.row 8 0x15b27b34b06a169236468567
def s18_32_77 : List Triple := Classify.Keys.row 8 0x15b27b34b06a169236467568
def s18_32_78 : List Triple := Classify.Keys.row 8 0x15b27b34b06a169236456678
def s18_32_79 : List Triple := Classify.Keys.row 8 0x15b27b34b06a167268356469
def s18_32_80 : List Triple := Classify.Keys.row 8 0x15b27b34b06a167256368469
def s18_32_81 : List Triple := Classify.Keys.row 8 0x15b27b34b06a167246368569
def s18_32_82 : List Triple := Classify.Keys.row 8 0x15b27b34b06a167246356689
def s18_32_83 : List Triple := Classify.Keys.row 8 0x15b27b34b06a167236469568
def s18_32_84 : List Triple := Classify.Keys.row 8 0x15b27b34b06a167236468569
def s18_32_85 : List Triple := Classify.Keys.row 8 0x15b27b34b06a167236456689
def s18_32_86 : List Triple := Classify.Keys.row 8 0x15b27b34b06a146268367569
def s18_32_87 : List Triple := Classify.Keys.row 8 0x15b27b34b06a146268356679
def s18_32_88 : List Triple := Classify.Keys.row 8 0x15b27b34b06a146256368679
def s18_32_89 : List Triple := Classify.Keys.row 8 0x15b27b34b06a146256367689
def s18_32_90 : List Triple := Classify.Keys.row 8 0x15b27b34b06a146236569678
def s18_32_91 : List Triple := Classify.Keys.row 8 0x15b27b34b06a146236568679
def s18_32_92 : List Triple := Classify.Keys.row 8 0x15b27b34b06a146236567689
def s18_32_93 : List Triple := Classify.Keys.row 8 0x15b27b34b06a136268469567
def s18_32_94 : List Triple := Classify.Keys.row 8 0x15b27b34b06a136268467569
def s18_32_95 : List Triple := Classify.Keys.row 8 0x15b27b34b06a136268456679
def s18_32_96 : List Triple := Classify.Keys.row 8 0x15b27b34b06a136256469678
def s18_32_97 : List Triple := Classify.Keys.row 8 0x15b27b34b06a136256468679
def s18_32_98 : List Triple := Classify.Keys.row 8 0x15b27b34b06a136256467689
def s18_32_99 : List Triple := Classify.Keys.row 8 0x15b27b34b06a136246569678
def s18_32_100 : List Triple := Classify.Keys.row 8 0x15b27b34b06a136246568679
def s18_32_101 : List Triple := Classify.Keys.row 8 0x15b27b34b06a136246567689
def s18_32_102 : List Triple := Classify.Keys.row 8 0x15b27b34b06a126368469567
def s18_32_103 : List Triple := Classify.Keys.row 8 0x15b27b34b06a126368467569
def s18_32_104 : List Triple := Classify.Keys.row 8 0x15b27b34b06a126368456679
def s18_32_105 : List Triple := Classify.Keys.row 8 0x15b27b34b06a126367469568
def s18_32_106 : List Triple := Classify.Keys.row 8 0x15b27b34b06a126367468569
def s18_32_107 : List Triple := Classify.Keys.row 8 0x15b27b34b06a126356469678
def s18_32_108 : List Triple := Classify.Keys.row 8 0x15b27b34b06a126356468679
def s18_32_109 : List Triple := Classify.Keys.row 8 0x15b27b34b06916a268367456
def s18_32_110 : List Triple := Classify.Keys.row 8 0x15b27b34b06916a268356467
def s18_32_111 : List Triple := Classify.Keys.row 8 0x15b27b34b06916a256368467
def s18_32_112 : List Triple := Classify.Keys.row 8 0x15b27b34b06916a256367468
def s18_32_113 : List Triple := Classify.Keys.row 8 0x15b27b34b06916a246368567
def s18_32_114 : List Triple := Classify.Keys.row 8 0x15b27b34b06916a246367568
def s18_32_115 : List Triple := Classify.Keys.row 8 0x15b27b34b06916a246356678
def s18_32_116 : List Triple := Classify.Keys.row 8 0x15b27b34b06916a236468567
def s18_32_117 : List Triple := Classify.Keys.row 8 0x15b27b34b06916a236467568
def s18_32_118 : List Triple := Classify.Keys.row 8 0x15b27b34b06916a236456678
def s18_32_119 : List Triple := Classify.Keys.row 8 0x15b27b34b06916726a368456
def s18_32_120 : List Triple := Classify.Keys.row 8 0x15b27b34b06916726a356468
def s18_32_121 : List Triple := Classify.Keys.row 8 0x15b27b34b06916726836a456
def s18_32_122 : List Triple := Classify.Keys.row 8 0x15b27b34b06916725636a468
def s18_32_123 : List Triple := Classify.Keys.row 8 0x15b27b34b06916724636a568
def s18_32_124 : List Triple := Classify.Keys.row 8 0x15b27b34b06916724635668a
def s18_32_125 : List Triple := Classify.Keys.row 8 0x15b27b34b06916723645668a
def s18_32_126 : List Triple := Classify.Keys.row 8 0x15b27b34b06914626a368567
def s18_32_127 : List Triple := Classify.Keys.row 8 0x15b27b34b06914626a367568
def s18_32_128 : List Triple := Classify.Keys.row 8 0x15b27b34b06914626a356678
def s18_32_129 : List Triple := Classify.Keys.row 8 0x15b27b34b06914626836a567
def s18_32_130 : List Triple := Classify.Keys.row 8 0x15b27b34b06914626835667a
def s18_32_131 : List Triple := Classify.Keys.row 8 0x15b27b34b06914625636a678
def s18_32_132 : List Triple := Classify.Keys.row 8 0x15b27b34b06914625636867a
def s18_32_133 : List Triple := Classify.Keys.row 8 0x15b27b34b06914625636768a
def s18_32_134 : List Triple := Classify.Keys.row 8 0x15b27b34b06914623656867a
def s18_32_135 : List Triple := Classify.Keys.row 8 0x15b27b34b06914623656768a
def s18_32_136 : List Triple := Classify.Keys.row 8 0x15b27b34b06913626a468567
def s18_32_137 : List Triple := Classify.Keys.row 8 0x15b27b34b06913626a467568
def s18_32_138 : List Triple := Classify.Keys.row 8 0x15b27b34b06913626a456678
def s18_32_139 : List Triple := Classify.Keys.row 8 0x15b27b34b06913626845667a
def s18_32_140 : List Triple := Classify.Keys.row 8 0x15b27b34b06913625646867a
def s18_32_141 : List Triple := Classify.Keys.row 8 0x15b27b34b06913625646768a
def s18_32_142 : List Triple := Classify.Keys.row 8 0x15b27b34b06913624656867a
def s18_32_143 : List Triple := Classify.Keys.row 8 0x15b27b34b06913624656768a
def s18_32_144 : List Triple := Classify.Keys.row 8 0x15b27b34b06912636a468567
def s18_32_145 : List Triple := Classify.Keys.row 8 0x15b27b34b06912636a467568
def s18_32_146 : List Triple := Classify.Keys.row 8 0x15b27b34b06912636a456678
def s18_32_147 : List Triple := Classify.Keys.row 8 0x15b27b34b06912636845667a
def s18_32_148 : List Triple := Classify.Keys.row 8 0x15b27b34b06912635646867a
def s18_32_149 : List Triple := Classify.Keys.row 8 0x15b27b34b05616a268367469
def s18_32_150 : List Triple := Classify.Keys.row 8 0x15b27b34b05616a246368679
def s18_32_151 : List Triple := Classify.Keys.row 8 0x15b27b34b05616a236469678
def s18_32_152 : List Triple := Classify.Keys.row 8 0x15b27b34b05616a236468679
def s18_32_153 : List Triple := Classify.Keys.row 8 0x15b27b34b05616926a368467
def s18_32_154 : List Triple := Classify.Keys.row 8 0x15b27b34b05616926a367468
def s18_32_155 : List Triple := Classify.Keys.row 8 0x15b27b34b05616926836a467
def s18_32_156 : List Triple := Classify.Keys.row 8 0x15b27b34b05616924636a678
def s18_32_157 : List Triple := Classify.Keys.row 8 0x15b27b34b05616924636867a
def s18_32_158 : List Triple := Classify.Keys.row 8 0x15b27b34b05616923646867a
def s18_32_159 : List Triple := Classify.Keys.row 8 0x15b27b34b05616726a368469
def s18_32_160 : List Triple := Classify.Keys.row 8 0x15b27b34b05616726836a469
def s18_32_161 : List Triple := Classify.Keys.row 8 0x15b27b34b05616724636869a
def s18_32_162 : List Triple := Classify.Keys.row 8 0x15b27b34b05616723646869a
def s18_32_163 : List Triple := Classify.Keys.row 8 0x15b27b34b05614626a368679
def s18_32_164 : List Triple := Classify.Keys.row 8 0x15b27b34b05614626836769a
def s18_32_165 : List Triple := Classify.Keys.row 8 0x15b27b34b05614623667869a
def s18_32_166 : List Triple := Classify.Keys.row 8 0x15b27b34b05613626a469678
def s18_32_167 : List Triple := Classify.Keys.row 8 0x15b27b34b05613626a468679
def s18_32_168 : List Triple := Classify.Keys.row 8 0x15b27b34b05613626846769a
def s18_32_169 : List Triple := Classify.Keys.row 8 0x15b27b34b05613624667869a
def s18_32_170 : List Triple := Classify.Keys.row 8 0x15b27b34b05612636a469678
def s18_32_171 : List Triple := Classify.Keys.row 8 0x15b27b34b05612636a468679
def s18_32_172 : List Triple := Classify.Keys.row 8 0x15b27b34b05612636846967a
def s18_32_173 : List Triple := Classify.Keys.row 8 0x15b27b34b05612636846769a
def s18_32_174 : List Triple := Classify.Keys.row 8 0x15b27b34b05612636746869a
def s18_32_175 : List Triple := Classify.Keys.row 8 0x15b27b34b04616a256368679
def s18_32_176 : List Triple := Classify.Keys.row 8 0x15b27b34b04616a236569678
def s18_32_177 : List Triple := Classify.Keys.row 8 0x15b27b34b04616a236568679
def s18_32_178 : List Triple := Classify.Keys.row 8 0x15b27b34b04616926a368567
def s18_32_179 : List Triple := Classify.Keys.row 8 0x15b27b34b04616926a367568
def s18_32_180 : List Triple := Classify.Keys.row 8 0x15b27b34b04616926a356678
def s18_32_181 : List Triple := Classify.Keys.row 8 0x15b27b34b04616925636a678
def s18_32_182 : List Triple := Classify.Keys.row 8 0x15b27b34b04616925636867a
def s18_32_183 : List Triple := Classify.Keys.row 8 0x15b27b34b04616923656867a
def s18_32_184 : List Triple := Classify.Keys.row 8 0x15b27b34b04616726a368569
def s18_32_185 : List Triple := Classify.Keys.row 8 0x15b27b34b04616725636869a
def s18_32_186 : List Triple := Classify.Keys.row 8 0x15b27b34b04616723656869a
def s18_32_187 : List Triple := Classify.Keys.row 8 0x15b27b34b04613626a569678
def s18_32_188 : List Triple := Classify.Keys.row 8 0x15b27b34b04613626a568679
def s18_32_189 : List Triple := Classify.Keys.row 8 0x15b27b34b04613625667869a
def s18_32_190 : List Triple := Classify.Keys.row 8 0x15b27b34b04612636a569678
def s18_32_191 : List Triple := Classify.Keys.row 8 0x15b27b34b04612636a568679
def s18_32_192 : List Triple := Classify.Keys.row 8 0x15b27b34b04612636856769a
def s18_32_193 : List Triple := Classify.Keys.row 8 0x15b27b34b04612636756869a
def s18_32_194 : List Triple := Classify.Keys.row 8 0x15b27b34b04612635667869a
def s18_32_195 : List Triple := Classify.Keys.row 8 0x15b27b34b03616a256469678
def s18_32_196 : List Triple := Classify.Keys.row 8 0x15b27b34b03616a256468679
def s18_32_197 : List Triple := Classify.Keys.row 8 0x15b27b34b03616a246569678
def s18_32_198 : List Triple := Classify.Keys.row 8 0x15b27b34b03616a246568679
def s18_32_199 : List Triple := Classify.Keys.row 8 0x15b27b34b03616926a468567
def s18_32_200 : List Triple := Classify.Keys.row 8 0x15b27b34b03616926a467568
def s18_32_201 : List Triple := Classify.Keys.row 8 0x15b27b34b03616926a456678
def s18_32_202 : List Triple := Classify.Keys.row 8 0x15b27b34b03616925646867a
def s18_32_203 : List Triple := Classify.Keys.row 8 0x15b27b34b03616924656867a
def s18_32_204 : List Triple := Classify.Keys.row 8 0x15b27b34b03616726a469568
def s18_32_205 : List Triple := Classify.Keys.row 8 0x15b27b34b03616726a468569
def s18_32_206 : List Triple := Classify.Keys.row 8 0x15b27b34b03616725646869a
def s18_32_207 : List Triple := Classify.Keys.row 8 0x15b27b34b03616724656869a
def s18_32_208 : List Triple := Classify.Keys.row 8 0x15b27b34b03614626a569678
def s18_32_209 : List Triple := Classify.Keys.row 8 0x15b27b34b03614626a568679
def s18_32_210 : List Triple := Classify.Keys.row 8 0x15b27b34b03614625667869a
def s18_32_211 : List Triple := Classify.Keys.row 8 0x15b27b34b03612646956867a
def s18_32_212 : List Triple := Classify.Keys.row 8 0x15b27b34b03612646856769a
def s18_32_213 : List Triple := Classify.Keys.row 8 0x15b27b34b03612646756869a
def s18_32_214 : List Triple := Classify.Keys.row 8 0x15b27b34b03612645667869a
def s18_32_215 : List Triple := Classify.Keys.row 8 0x15b27b34b02616a367469568
def s18_32_216 : List Triple := Classify.Keys.row 8 0x15b27b34b02616a356469678
def s18_32_217 : List Triple := Classify.Keys.row 8 0x15b27b34b02616936a467568
def s18_32_218 : List Triple := Classify.Keys.row 8 0x15b27b34b02616936a456678
def s18_32_219 : List Triple := Classify.Keys.row 8 0x15b27b34b02616736a469568
def s18_32_220 : List Triple := Classify.Keys.row 8 0x15b27b34b02614636a569678
def s18_32_221 : List Triple := Classify.Keys.row 8 0x15b27b34b02614636756869a
def s18_32_222 : List Triple := Classify.Keys.row 8 0x15b27b34b02614635667869a
def s18_32_223 : List Triple := Classify.Keys.row 8 0x15b27b34b02613646756869a
def s18_32_224 : List Triple := Classify.Keys.row 8 0x15b27b34b02613645667869a
def s18_32_225 : List Triple := Classify.Keys.row 8 0x15b27b34b01626a356469678
def s18_32_226 : List Triple := Classify.Keys.row 8 0x15b27b34b01625636a469678
def s18_32_227 : List Triple := Classify.Keys.row 8 0x15b27b34b01624635667869a
def s18_32_228 : List Triple := Classify.Keys.row 8 0x15b27b34b01623645667869a
def s18_32_229 : List Triple := Classify.Keys.row 7 0x15b23b47b09a179489569
def s18_32_230 : List Triple := Classify.Keys.row 7 0x15b23b47b09a179469589
def s18_32_231 : List Triple := Classify.Keys.row 7 0x15b23b47b09a179459689
def s18_32_232 : List Triple := Classify.Keys.row 7 0x15b23b47b09a169489579
def s18_32_233 : List Triple := Classify.Keys.row 7 0x15b23b47b09a169459789
def s18_32_234 : List Triple := Classify.Keys.row 7 0x15b23b47b09a149589679
def s18_32_235 : List Triple := Classify.Keys.row 7 0x15b23b47b09a149579689
def s18_32_236 : List Triple := Classify.Keys.row 7 0x15b23b47b09a149569789
def s18_32_237 : List Triple := Classify.Keys.row 7 0x15b23b47b06919a489579
def s18_32_238 : List Triple := Classify.Keys.row 7 0x15b23b47b06919a459789
def s18_32_239 : List Triple := Classify.Keys.row 7 0x15b23b47b06914958979a
def s18_32_240 : List Triple := Classify.Keys.row 7 0x15b23b47b05919a489679
def s18_32_241 : List Triple := Classify.Keys.row 7 0x15b23b47b05919a469789
def s18_32_242 : List Triple := Classify.Keys.row 7 0x15b23b47b05917948969a
def s18_32_243 : List Triple := Classify.Keys.row 7 0x15b23b47b05914969a789
def s18_32_244 : List Triple := Classify.Keys.row 7 0x15b23b47b04919a589679
def s18_32_245 : List Triple := Classify.Keys.row 7 0x15b23b47b04919a569789
def s18_32_246 : List Triple := Classify.Keys.row 7 0x15b23b47b04917958969a
def s18_32_247 : List Triple := Classify.Keys.row 7 0x15b23b47b01945969a789
def s18_32_248 : List Triple := Classify.Keys.row 3 0x17b25b34b
def s18_32_249 : List Triple := Classify.Keys.row 3 0x17b23b45b
def s18_32_250 : List Triple := Classify.Keys.row 3 0x15b27b34b
def s18_32_251 : List Triple := Classify.Keys.row 3 0x15b23b47b
def s18_32_252 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_32_0 : List (List Triple) := [s18_32_0,s18_32_1,s18_32_2,s18_32_3,s18_32_4,s18_32_5,s18_32_6,s18_32_7,s18_32_8,s18_32_9,s18_32_10,s18_32_11,s18_32_12,s18_32_13,s18_32_14,s18_32_15,s18_32_16,s18_32_17,s18_32_18,s18_32_19,s18_32_20,s18_32_21,s18_32_22,s18_32_23,s18_32_24,s18_32_25,s18_32_26,s18_32_27,s18_32_28,s18_32_29,s18_32_30,s18_32_31,s18_32_32,s18_32_33,s18_32_34,s18_32_35,s18_32_36,s18_32_37,s18_32_38,s18_32_39,s18_32_40,s18_32_41,s18_32_42,s18_32_43,s18_32_44]
private def sub18_32_0b1 : List Triple := Classify.Keys.row 4 0x17b25b34b016
private def maps18_32_0b1 : List Nat := [941232283497132837717706570334252,945985988034898764347446919036933,941232288048313535583343314075653,945985988034898764347446919036962,945985983483718066481810175295498,945985983483718066481810175295522,945985983483718066481810175295512,945985988034898764347446919036938,945985988034898764347446919036952,941232283497132837717706570334251,945985988034898764347446919036931,941232288048313535583343314075651,945985988034898764347446919036966,945985988034898764347446919036946,941232288048313535583343314075686,941232288048313535583343314075678,941232288048313535583343314075666,945985988034898764347446919036958,946151867448502692682068440383530,945985983483718066481810175295526,945985983483718066481810175295506,941232288048313535583343314075682,941232283497132837717706570334218,945985983483718066481810175295523,945985988034898764347446919036967,941232283497132837717706570334246,941232283497132837717706570334238,941232283497132837717706570334242,941232283497132837717706570334232,941232283497132837717706570334243,941232283497132837717706570334247,941232283497132837717706570334226,945985983483718066481810175295518,941232288048313535583343314075690,941232288048313535583343314075658,945985983483718066481810175295527,945985988034898764347446919036963,941232288048313535583343314075672,941232288048313535583343314075687,941232288048313535583343314075683]
private def sub18_32_0b2 : List Triple := Classify.Keys.row 4 0x17b25b34b026
private def maps18_32_0b2 : List Nat := [941398167461917463917964835422242,945985988034898764347446919036928,941232288048313535583343314075652,941398167461917463917964835422240,945985983483718066481810175295495,941398167461917463917964835422241,945985983483718066481810175295510,945985988034898764347446919036934,945985988034898764347446919036949,941398167461917463917964835422246,945985988034898764347446919036929,941232288048313535583343314075650,941398167461917463917964835422244,945985988034898764347446919036942,941398167461917463917964835422245,941232288048313535583343314075677,941232288048313535583343314075665,945985988034898764347446919036956,941398167461917463917964835422243,941398167461917463917964835422248,945985988034898764347446919036941,941398167461917463917964835422249,941232288048313535583343314075675,941232283497132837717706570334224,945985983483718066481810175295514,941398167461917463917964835422247,945985983483718066481810175295496,941398167461917463917964835422231,945985988034898764347446919036943,941398167461917463917964835422233,941398167461917463917964835422232,941398167461917463917964835422229,941398167461917463917964835422230,941232283497132837717706570334227,941398167461917463917964835422239,941398167461917463917964835422238,941232288048313535583343314075659,941398167461917463917964835422234,941398167461917463917964835422236,941232288048313535583343314075673,941398167461917463917964835422235,941398167461917463917964835422237]
private def sub18_32_0b3 : List Triple := Classify.Keys.row 4 0x17b25b34b036
private def maps18_32_0b3 : List Nat := [941398172013098161783601579163682,945985983483718066481810175295488,941232283497132837717706570334212,941398172013098161783601579163681,945985983483718066481810175295494,941398172013098161783601579163680,945985983483718066481810175295509,945985988034898764347446919036935,945985988034898764347446919036950,941398172013098161783601579163688,945985983483718066481810175295501,941398172013098161783601579163689,941232283497132837717706570334235,941232288048313535583343314075664,945985988034898764347446919036954,941398172013098161783601579163687,941398172013098161783601579163686,945985983483718066481810175295489,941232283497132837717706570334210,941398172013098161783601579163684,945985983483718066481810175295502,941398172013098161783601579163685,941232283497132837717706570334237,941232283497132837717706570334225,945985983483718066481810175295516,941398172013098161783601579163683,945985988034898764347446919036936,941398172013098161783601579163671,945985983483718066481810175295503,941398172013098161783601579163673,941398172013098161783601579163672,941398172013098161783601579163670,941398172013098161783601579163669,941232288048313535583343314075667,941398172013098161783601579163679,941398172013098161783601579163678,941232283497132837717706570334219,941398172013098161783601579163676,941398172013098161783601579163674,941232283497132837717706570334233,941398172013098161783601579163677,941398172013098161783601579163675]
private def sub18_32_0b4 : List Triple := Classify.Keys.row 4 0x17b25b34b046
private def maps18_32_0b4 : List Nat := [946151867448502692682068440383526,945985988034898764347446919036930,941232288048313535583343314075649,946151867448502692682068440383525,945985988034898764347446919036945,946151867448502692682068440383524,941232288048313535583343314075676,941232288048313535583343314075662,945985988034898764347446919036957,946151867448502692682068440383523,946151867448502692682068440383529,945985983483718066481810175295504,946151867448502692682068440383528,941232283497132837717706570334234,941232288048313535583343314075661,945985988034898764347446919036955,946151867448502692682068440383527,946151867448502692682068440383522,945985988034898764347446919036932,941232288048313535583343314075648,946151867448502692682068440383520,941232283497132837717706570334215,946151867448502692682068440383521,941232283497132837717706570334230,941232288048313535583343314075654,941232288048313535583343314075669,945985988034898764347446919036939,945985988034898764347446919036953,945985983483718066481810175295507,946151867448502692682068440383515,946151867448502692682068440383519,946151867448502692682068440383514,946151867448502692682068440383518,946151867448502692682068440383517,946151867448502692682068440383516,941232288048313535583343314075663,946151867448502692682068440383513,946151867448502692682068440383512,941232283497132837717706570334216,946151867448502692682068440383509,946151867448502692682068440383511,946151867448502692682068440383510]
private def sub18_32_0b5 : List Triple := Classify.Keys.row 4 0x17b25b34b056
private def maps18_32_0b5 : List Nat := [945985983483718066481810175295529,945985988034898764347446919036944,941232288048313535583343314075688,941232288048313535583343314075674,941232283497132837717706570334221,945985983483718066481810175295515,946151871999683390547705184124967,946151871999683390547705184124966,945985983483718066481810175295490,941232283497132837717706570334209,945985983483718066481810175295525,945985983483718066481810175295505,941232283497132837717706570334244,941232283497132837717706570334236,941232283497132837717706570334222,945985983483718066481810175295517,946151871999683390547705184124963,946151871999683390547705184124962,945985983483718066481810175295492,941232283497132837717706570334208,941232288048313535583343314075681,941232283497132837717706570334214,941232283497132837717706570334240,941232283497132837717706570334229,941232288048313535583343314075655,941232288048313535583343314075670,945985983483718066481810175295499,945985983483718066481810175295513,945985988034898764347446919036947,941232288048313535583343314075679,946151871999683390547705184124958,946151871999683390547705184124957,946151871999683390547705184124956,946151871999683390547705184124955,946151871999683390547705184124954,941232283497132837717706570334223,946151871999683390547705184124953,946151871999683390547705184124952,941232288048313535583343314075656,941232288048313535583343314075671,946151871999683390547705184124950,946151871999683390547705184124949]
private def sub18_32_0b9 : List Triple := Classify.Keys.row 4 0x17b25b34b069
private def maps18_32_0b9 : List Nat := [941398167461917463917964835422217,941398167461917463917964835422216,941398167461917463917964835422220,941398167461917463917964835422219,941398167461917463917964835422218,941398167461917463917964835422214,941398167461917463917964835422215,941398172013098161783601579163657,941398172013098161783601579163656,941398172013098161783601579163660,941398172013098161783601579163659,941398172013098161783601579163658,941398172013098161783601579163655,941398172013098161783601579163654,945985988034898764347446919036940,941398167461917463917964835422223,941398167461917463917964835422228,941398167461917463917964835422221,941398167461917463917964835422227,941398167461917463917964835422224,941398167461917463917964835422226,941398167461917463917964835422222,941398167461917463917964835422225,945985983483718066481810175295500,941398172013098161783601579163663,941398172013098161783601579163668,941398172013098161783601579163667,941398172013098161783601579163666,941398172013098161783601579163662,941398172013098161783601579163665,941398172013098161783601579163661,941398172013098161783601579163664,941398172013098161783601579163653,941398167461917463917964835422208,941398172013098161783601579163648,941398172013098161783601579163651,941398167461917463917964835422209,941398167461917463917964835422210,941398172013098161783601579163649,941398167461917463917964835422212,941398172013098161783601579163650,941398172013098161783601579163652]
private def sub18_32_0b10 : List Triple := Classify.Keys.row 4 0x17b25b34b06a
private def maps18_32_0b10 : List Nat := [946151867448502692682068440383508,946151867448502692682068440383507,946151867448502692682068440383506,941232288048313535583343314075660,946151867448502692682068440383504,946151867448502692682068440383505,946151867448502692682068440383503,946151867448502692682068440383501,946151867448502692682068440383502,941232288048313535583343314075668,946151871999683390547705184124947,946151871999683390547705184124946,941232283497132837717706570334220,946151871999683390547705184124945,946151871999683390547705184124944,946151871999683390547705184124943,946151871999683390547705184124942,946151871999683390547705184124941,946151867448502692682068440383500,946151867448502692682068440383499,946151867448502692682068440383498,946151867448502692682068440383497,946151867448502692682068440383494,946151867448502692682068440383496,946151867448502692682068440383495,946151871999683390547705184124940,946151871999683390547705184124939,946151871999683390547705184124938,941232288048313535583343314075657,946151871999683390547705184124936,946151871999683390547705184124935,946151871999683390547705184124934,946151867448502692682068440383493,946151867448502692682068440383492,946151871999683390547705184124932,946151867448502692682068440383491,946151867448502692682068440383490,946151867448502692682068440383489,946151871999683390547705184124930,946151867448502692682068440383488,946151871999683390547705184124929,946151871999683390547705184124928]
private def first18_32_0 : List (List Triple) := [sub18_32_0b1,sub18_32_0b2,sub18_32_0b3,sub18_32_0b4,sub18_32_0b5,sub18_32_0b9,sub18_32_0b10]
private def id18_32_0 : List Nat := [946151871999683390547705184124928,946151871999683390547705184124929,946151871999683390547705184124930,946151871999683390547705184124931,946151871999683390547705184124932,946151871999683390547705184124933,946151871999683390547705184124934]
def kids18_32_1 : List (List Triple) := [s18_32_45,s18_32_46,s18_32_47,s18_32_48,s18_32_49,s18_32_50,s18_32_51,s18_32_52,s18_32_53,s18_32_54,s18_32_55,s18_32_56,s18_32_57,s18_32_58,s18_32_59,s18_32_60,s18_32_61,s18_32_62,s18_32_63,s18_32_64,s18_32_65,s18_32_66,s18_32_67,s18_32_68]
private def sub18_32_1b1 : List Triple := Classify.Keys.row 4 0x17b23b45b016
private def maps18_32_1b1 : List Nat := [946151867466211566992829672849431,945985983501426940792571407761410,941232288030604661272566038396930,945985988034898764347446919036949,945985983501426940792571407761416,941232288048313535583343314075669,941232283514841712028483846012943,941232288030604661272566038396936,945985988017189890036685686571023,946151867448502692682068440383510,941232283497132837717706570334231,945985988034898764347446919036930,941232288048313535583343314075650,945985983501426940792571407761429,945985988034898764347446919036936,941232283514841712028483846012949,941232288048313535583343314075663,941232283497132837717706570334216,945985983483718066481810175295503,946151871981974516236943951659030,945985988017189890036685686571029,945985983483718066481810175295496,945985983483718066481810175295509,945985988017189890036685686571016,945985983483718066481810175295506,945985988017189890036685686571026,941232288030604661272566038396949,941232283497132837717706570334223,941232283497132837717706570334229,941232288030604661272566038396943,941232283497132837717706570334226,941232288030604661272566038396946,941232288048313535583343314075656,945985988034898764347446919036943,946151867466211566992829672849430,941232283514841712028483846012936,945985983501426940792571407761423,941232288048313535583343314075670,945985983501426940792571407761426,945985988034898764347446919036946,941232283514841712028483846012946,941232288048313535583343314075666]
private def sub18_32_1b2 : List Triple := Classify.Keys.row 4 0x17b23b45b026
private def maps18_32_1b2 : List Nat := [941398167461917463917964835422225,945985983501426940792571407761411,941398171995389287472824303484945,945985983501426940792571407761419,945985988034898764347446919036931,945985988034898764347446919036939,941398167461917463917964835422229,945985988034898764347446919036928,941232288048313535583343314075649,941398167461917463917964835422227,945985983501426940792571407761414,941398167461917463917964835422228,941232283514841712028483846012942,941232288030604661272566038396935,945985988017189890036685686571021,941398167461917463917964835422226,941398171995389287472824303484949,945985983501426940792571407761408,941232283514841712028483846012929,941398171995389287472824303484947,945985988034898764347446919036934,941398171995389287472824303484948,941232288048313535583343314075662,941232283497132837717706570334215,945985983483718066481810175295501,941398171995389287472824303484946,945985988034898764347446919036932,941398167461917463917964835422220,945985983501426940792571407761412,941398171995389287472824303484940,941398167461917463917964835422219,941398171995389287472824303484939,941232288048313535583343314075657,941398167461917463917964835422224,941398167461917463917964835422223,941232283514841712028483846012937,941398171995389287472824303484944,941398171995389287472824303484943,941398167461917463917964835422221,941398171995389287472824303484941,941398167461917463917964835422222,941398171995389287472824303484942]
private def sub18_32_1b3 : List Triple := Classify.Keys.row 4 0x17b23b45b036
private def maps18_32_1b3 : List Nat := [941398167479626338228742111100945,945985983483718066481810175295491,941398172013098161783601579163665,945985983483718066481810175295499,945985988017189890036685686571011,945985988017189890036685686571019,941398167479626338228742111100949,945985988017189890036685686571008,941232288030604661272566038396929,941398167479626338228742111100947,945985983483718066481810175295494,941398167479626338228742111100948,941232283497132837717706570334222,941232288048313535583343314075655,945985988034898764347446919036941,941398167479626338228742111100946,941398172013098161783601579163669,945985983483718066481810175295488,941232283497132837717706570334209,941398172013098161783601579163667,945985988017189890036685686571014,941398172013098161783601579163668,941232288030604661272566038396942,941232283514841712028483846012935,945985983501426940792571407761421,941398172013098161783601579163666,945985988017189890036685686571012,941398167479626338228742111100940,945985983483718066481810175295492,941398172013098161783601579163660,941398167479626338228742111100939,941398172013098161783601579163659,941232288030604661272566038396937,941398167479626338228742111100944,941398167479626338228742111100943,941232283497132837717706570334217,941398172013098161783601579163664,941398172013098161783601579163663,941398167479626338228742111100941,941398172013098161783601579163661,941398167479626338228742111100942,941398172013098161783601579163662]
private def sub18_32_1b4 : List Triple := Classify.Keys.row 4 0x17b23b45b046
private def maps18_32_1b4 : List Nat := [946151867448502692682068440383509,945985988034898764347446919036929,941232288048313535583343314075648,946151867448502692682068440383508,945985983501426940792571407761415,946151867448502692682068440383507,941232283514841712028483846012941,941232288030604661272566038396934,945985988017189890036685686571022,946151867448502692682068440383506,946151867466211566992829672849429,945985988017189890036685686571009,941232288030604661272566038396928,946151867466211566992829672849428,945985983483718066481810175295495,946151867466211566992829672849427,941232283497132837717706570334221,941232288048313535583343314075654,945985988034898764347446919036942,946151867466211566992829672849426,946151867448502692682068440383505,941232288030604661272566038396931,946151867466211566992829672849425,941232288030604661272566038396939,941232288048313535583343314075651,941232288048313535583343314075659,945985988034898764347446919036937,946151867448502692682068440383504,946151867448502692682068440383503,945985988017189890036685686571017,946151867448502692682068440383502,946151867466211566992829672849424,946151867448502692682068440383501,946151867466211566992829672849423,946151867466211566992829672849422,946151867466211566992829672849421,941232288048313535583343314075652,946151867448502692682068440383500,941232288030604661272566038396932,946151867448502692682068440383499,946151867466211566992829672849420,946151867466211566992829672849419]
private def sub18_32_1b5 : List Triple := Classify.Keys.row 4 0x17b23b45b056
private def maps18_32_1b5 : List Nat := [946151871981974516236943951659029,945985983501426940792571407761409,941232283514841712028483846012928,946151871981974516236943951659028,945985988034898764347446919036935,946151871981974516236943951659027,941232288048313535583343314075661,941232283497132837717706570334214,945985983483718066481810175295502,946151871981974516236943951659026,946151871999683390547705184124949,945985983483718066481810175295489,941232283497132837717706570334208,945985983483718066481810175295508,945985988017189890036685686571015,941232283497132837717706570334227,941232288030604661272566038396941,941232283514841712028483846012934,945985983501426940792571407761422,946151871999683390547705184124946,946151871981974516236943951659025,941232283497132837717706570334211,941232283497132837717706570334225,941232283497132837717706570334219,941232283514841712028483846012931,941232283514841712028483846012939,945985983501426940792571407761417,946151871981974516236943951659024,946151871981974516236943951659023,945985983483718066481810175295497,946151871981974516236943951659022,941232283497132837717706570334224,946151871981974516236943951659021,946151871999683390547705184124943,946151871999683390547705184124942,946151871999683390547705184124941,941232283514841712028483846012932,946151871981974516236943951659020,941232283497132837717706570334212,946151871981974516236943951659019,941232283497132837717706570334220,946151871999683390547705184124939]
private def sub18_32_1b9 : List Triple := Classify.Keys.row 4 0x17b23b45b069
private def maps18_32_1b9 : List Nat := [941398167461917463917964835422213,941398167461917463917964835422212,941398171995389287472824303484933,941398171995389287472824303484932,941398167461917463917964835422211,941398171995389287472824303484931,941398167479626338228742111100933,941398167479626338228742111100932,941398172013098161783601579163653,941398172013098161783601579163652,941398167479626338228742111100931,941398172013098161783601579163651,941398167461917463917964835422218,941398167461917463917964835422217,941398167461917463917964835422216,941398167479626338228742111100938,941398167461917463917964835422214,941398167479626338228742111100937,941398167461917463917964835422215,941398167479626338228742111100936,941398167479626338228742111100934,941398167479626338228742111100935,941398171995389287472824303484938,941398171995389287472824303484937,941398171995389287472824303484936,941398172013098161783601579163658,941398171995389287472824303484934,941398172013098161783601579163657,941398171995389287472824303484935,941398172013098161783601579163656,941398172013098161783601579163654,941398172013098161783601579163655,941398171995389287472824303484930,941398167461917463917964835422208,941398167461917463917964835422209,941398172013098161783601579163650,941398171995389287472824303484928,941398171995389287472824303484929,941398167479626338228742111100928,941398172013098161783601579163648,941398167479626338228742111100929,941398172013098161783601579163649]
private def sub18_32_1b10 : List Triple := Classify.Keys.row 4 0x17b23b45b06a
private def maps18_32_1b10 : List Nat := [946151867448502692682068440383498,946151867448502692682068440383497,946151867448502692682068440383496,946151871981974516236943951659018,946151871981974516236943951659017,946151871981974516236943951659016,946151867448502692682068440383495,946151871981974516236943951659015,946151867448502692682068440383494,946151871981974516236943951659014,946151867466211566992829672849418,946151867466211566992829672849417,946151867466211566992829672849416,941232283497132837717706570334218,946151871999683390547705184124937,946151871999683390547705184124936,946151867466211566992829672849415,946151871999683390547705184124935,946151867466211566992829672849414,946151871999683390547705184124934,946151867448502692682068440383493,946151867448502692682068440383492,946151867466211566992829672849413,946151867448502692682068440383491,946151867466211566992829672849412,946151867466211566992829672849411,946151871981974516236943951659013,946151871981974516236943951659012,941232283497132837717706570334213,946151871981974516236943951659011,946151871999683390547705184124932,946151871999683390547705184124931,946151867466211566992829672849410,946151867448502692682068440383489,946151867448502692682068440383488,946151867448502692682068440383490,946151871981974516236943951659009,946151871981974516236943951659008,946151867466211566992829672849409,946151871999683390547705184124929,946151867466211566992829672849408,946151871999683390547705184124928]
private def first18_32_1 : List (List Triple) := [sub18_32_1b1,sub18_32_1b2,sub18_32_1b3,sub18_32_1b4,sub18_32_1b5,sub18_32_1b9,sub18_32_1b10]
private def id18_32_1 : List Nat := [946151871999683390547705184124928,946151871999683390547705184124929,946151871999683390547705184124930,946151871999683390547705184124931,946151871999683390547705184124932,946151871999683390547705184124933,946151871999683390547705184124934]
def kids18_32_2 : List (List Triple) := [s18_32_69,s18_32_70,s18_32_71,s18_32_72,s18_32_73,s18_32_74,s18_32_75,s18_32_76,s18_32_77,s18_32_78,s18_32_79,s18_32_80,s18_32_81,s18_32_82,s18_32_83,s18_32_84,s18_32_85,s18_32_86,s18_32_87,s18_32_88,s18_32_89,s18_32_90,s18_32_91,s18_32_92,s18_32_93,s18_32_94,s18_32_95,s18_32_96,s18_32_97,s18_32_98,s18_32_99,s18_32_100,s18_32_101,s18_32_102,s18_32_103,s18_32_104,s18_32_105,s18_32_106,s18_32_107,s18_32_108,s18_32_109,s18_32_110,s18_32_111,s18_32_112,s18_32_113,s18_32_114,s18_32_115,s18_32_116,s18_32_117,s18_32_118,s18_32_119,s18_32_120,s18_32_121,s18_32_122,s18_32_123,s18_32_124,s18_32_125,s18_32_126,s18_32_127,s18_32_128,s18_32_129,s18_32_130,s18_32_131,s18_32_132,s18_32_133,s18_32_134,s18_32_135,s18_32_136,s18_32_137,s18_32_138,s18_32_139,s18_32_140,s18_32_141,s18_32_142,s18_32_143,s18_32_144,s18_32_145,s18_32_146,s18_32_147,s18_32_148,s18_32_149,s18_32_150,s18_32_151,s18_32_152,s18_32_153,s18_32_154,s18_32_155,s18_32_156,s18_32_157,s18_32_158,s18_32_159,s18_32_160,s18_32_161,s18_32_162,s18_32_163,s18_32_164,s18_32_165,s18_32_166,s18_32_167,s18_32_168,s18_32_169,s18_32_170,s18_32_171,s18_32_172,s18_32_173,s18_32_174,s18_32_175,s18_32_176,s18_32_177,s18_32_178,s18_32_179,s18_32_180,s18_32_181,s18_32_182,s18_32_183,s18_32_184,s18_32_185,s18_32_186,s18_32_187,s18_32_188,s18_32_189,s18_32_190,s18_32_191,s18_32_192,s18_32_193,s18_32_194,s18_32_195,s18_32_196,s18_32_197,s18_32_198,s18_32_199,s18_32_200,s18_32_201,s18_32_202,s18_32_203,s18_32_204,s18_32_205,s18_32_206,s18_32_207,s18_32_208,s18_32_209,s18_32_210,s18_32_211,s18_32_212,s18_32_213,s18_32_214,s18_32_215,s18_32_216,s18_32_217,s18_32_218,s18_32_219,s18_32_220,s18_32_221,s18_32_222,s18_32_223,s18_32_224,s18_32_225,s18_32_226,s18_32_227,s18_32_228]
private def sub18_32_2b1 : List Triple := Classify.Keys.row 4 0x15b27b34b016
private def maps18_32_2b1 : List Nat := [941232283497132837717706570334367,941232283497132837717706570334257,941232283497132837717706570334217,941232283497132837717706570334363,941232283497132837717706570334277,941232283497132837717706570334353,941232283497132837717706570334340,941232283497132837717706570334285,941232283497132837717706570334357,941232283497132837717706570334366,941232283497132837717706570334254,941232283497132837717706570334214,941232283497132837717706570334361,941232283497132837717706570334267,941232283497132837717706570334333,941232283497132837717706570334319,941232283497132837717706570334246,941232283497132837717706570334355,941232283497132837717706570334364,941232283497132837717706570334349,941232283497132837717706570334270,941232283497132837717706570334328,941232283497132837717706570334320,941232283497132837717706570334235,941232283497132837717706570334334,941232283497132837717706570334365,941232283497132837717706570334308,941232283497132837717706570334295,941232283497132837717706570334304,941232283497132837717706570334290,941232283497132837717706570334305,941232283497132837717706570334309,941232283497132837717706570334238,941232283497132837717706570334336,946151871999683390547705184125084,941232283497132837717706570334229,941232283497132837717706570334347,941232283497132837717706570334359,941232283497132837717706570334315,941232283497132837717706570334326,941232283497132837717706570334329]
private def sub18_32_2b2 : List Triple := Classify.Keys.row 4 0x15b27b34b026
private def maps18_32_2b2 : List Nat := [946151871999683390547705184125083,941232283497132837717706570334256,941232283497132837717706570334216,941232283497132837717706570334362,941232283497132837717706570334276,941232283497132837717706570334352,941232283497132837717706570334339,941232283497132837717706570334284,941232283497132837717706570334356,946151871999683390547705184125081,941232283497132837717706570334253,941232283497132837717706570334213,941232283497132837717706570334360,941232283497132837717706570334266,941232283497132837717706570334332,941232283497132837717706570334318,941232283497132837717706570334244,941232283497132837717706570334354,946151871999683390547705184125079,941232283497132837717706570334346,941232283497132837717706570334262,941232283497132837717706570334325,941232283497132837717706570334222,941232283497132837717706570334343,941232283497132837717706570334358,941232283497132837717706570334281,941232283497132837717706570334342,941232283497132837717706570334273,941232283497132837717706570334322,946151871999683390547705184125077,946151871999683390547705184125076,941232283497132837717706570334350,941232283497132837717706570334239,941232283497132837717706570334337,946151871999683390547705184125075,941232283497132837717706570334230,941232283497132837717706570334348,946151871999683390547705184125074,941232283497132837717706570334316,941232283497132837717706570334327,941232283497132837717706570334330]
private def sub18_32_2b3 : List Triple := Classify.Keys.row 4 0x15b27b34b036
private def maps18_32_2b3 : List Nat := [946151871999683390547705184125073,941232283497132837717706570334255,941232283497132837717706570334215,946151871999683390547705184125072,941232283497132837717706570334275,941232283497132837717706570334351,941232283497132837717706570334338,941232283497132837717706570334283,946151871999683390547705184125070,946151871999683390547705184125069,941232283497132837717706570334251,941232283497132837717706570334211,941232283497132837717706570334313,941232283497132837717706570334293,941232283497132837717706570334245,946151871999683390547705184125068,946151871999683390547705184125067,946151871999683390547705184125066,941232283497132837717706570334259,941232283497132837717706570334345,941232283497132837717706570334261,941232283497132837717706570334301,941232283497132837717706570334223,941232283497132837717706570334344,946151871999683390547705184125063,941232283497132837717706570334287,946151871999683390547705184125062,941232283497132837717706570334279,941232283497132837717706570334341,941232283497132837717706570334297,946151871999683390547705184125060,946151871999683390547705184125059,946151871999683390547705184125058,941232283497132837717706570334247,946151871999683390547705184125057,946151871999683390547705184125056,941232283497132837717706570334236,941232283497132837717706570334335,946151871999683390547705184125054,941232283497132837717706570334291,941232283497132837717706570334306,941232283497132837717706570334310]
private def sub18_32_2b4 : List Triple := Classify.Keys.row 4 0x15b27b34b046
private def maps18_32_2b4 : List Nat := [946151871999683390547705184125053,941232283497132837717706570334252,941232283497132837717706570334212,946151871999683390547705184125052,941232283497132837717706570334265,941232283497132837717706570334331,941232283497132837717706570334317,941232283497132837717706570334241,946151871999683390547705184125050,946151871999683390547705184125049,946151871999683390547705184125048,941232283497132837717706570334250,941232283497132837717706570334210,941232283497132837717706570334312,941232283497132837717706570334292,941232283497132837717706570334242,946151871999683390547705184125047,946151871999683390547705184125046,946151871999683390547705184125045,941232283497132837717706570334258,941232283497132837717706570334324,941232283497132837717706570334219,941232283497132837717706570334300,941232283497132837717706570334298,941232283497132837717706570334220,941232283497132837717706570334323,941232283497132837717706570334286,946151871999683390547705184125042,941232283497132837717706570334271,941232283497132837717706570334321,946151871999683390547705184125040,941232283497132837717706570334296,941232283497132837717706570334311,946151871999683390547705184125039,946151871999683390547705184125038,946151871999683390547705184125037,941232283497132837717706570334243,946151871999683390547705184125036,946151871999683390547705184125035,941232283497132837717706570334227,941232283497132837717706570334314,941232283497132837717706570334289,941232283497132837717706570334302]
private def sub18_32_2b5 : List Triple := Classify.Keys.row 4 0x15b27b34b056
private def maps18_32_2b5 : List Nat := [946151871999683390547705184125033,941232283497132837717706570334268,946151871999683390547705184125032,946151871999683390547705184125031,941232283497132837717706570334232,946151871999683390547705184125030,946151871999683390547705184125029,946151871999683390547705184125028,941232283497132837717706570334249,941232283497132837717706570334209,941232283497132837717706570334307,941232283497132837717706570334294,941232283497132837717706570334233,946151871999683390547705184125026,946151871999683390547705184125025,946151871999683390547705184125024,941232283497132837717706570334248,941232283497132837717706570334208,941232283497132837717706570334303,941232283497132837717706570334288,941232283497132837717706570334225,946151871999683390547705184125022,946151871999683390547705184125021,941232283497132837717706570334260,946151871999683390547705184125020,941232283497132837717706570334218,941232283497132837717706570334299,946151871999683390547705184125018,941232283497132837717706570334278,946151871999683390547705184125017,941232283497132837717706570334269,946151871999683390547705184125016,946151871999683390547705184125015,946151871999683390547705184125014,946151871999683390547705184125013,946151871999683390547705184125012,941232283497132837717706570334234,946151871999683390547705184125011,946151871999683390547705184125010,941232283497132837717706570334226,946151871999683390547705184125009,946151871999683390547705184125008]
private def sub18_32_2b9 : List Triple := Classify.Keys.row 4 0x15b27b34b069
private def maps18_32_2b9 : List Nat := [941232283497132837717706570334282,946151871999683390547705184125007,941232283497132837717706570334274,946151871999683390547705184125006,946151871999683390547705184125005,946151871999683390547705184125004,946151871999683390547705184125003,946151871999683390547705184125002,946151871999683390547705184125001,941232283497132837717706570334280,946151871999683390547705184124999,946151871999683390547705184124998,946151871999683390547705184124997,946151871999683390547705184124996,946151871999683390547705184124995,946151871999683390547705184124994,946151871999683390547705184124993,941232283497132837717706570334272,946151871999683390547705184124991,946151871999683390547705184124990,946151871999683390547705184124989,946151871999683390547705184124988,946151871999683390547705184124987,946151871999683390547705184124986,946151871999683390547705184124985,941232283497132837717706570334264,941232283497132837717706570334263,946151871999683390547705184124982,946151871999683390547705184124981,946151871999683390547705184124980,946151871999683390547705184124979,946151871999683390547705184124978,946151871999683390547705184124977,946151871999683390547705184124976,946151871999683390547705184124975,946151871999683390547705184124974,946151871999683390547705184124973,946151871999683390547705184124972,946151871999683390547705184124971,946151871999683390547705184124970,946151871999683390547705184124969,946151871999683390547705184124968]
private def sub18_32_2b10 : List Triple := Classify.Keys.row 4 0x15b27b34b06a
private def maps18_32_2b10 : List Nat := [941232283497132837717706570334240,946151871999683390547705184124967,946151871999683390547705184124966,941232283497132837717706570334231,946151871999683390547705184124965,946151871999683390547705184124964,946151871999683390547705184124963,946151871999683390547705184124962,946151871999683390547705184124961,946151871999683390547705184124960,946151871999683390547705184124959,946151871999683390547705184124958,941232283497132837717706570334237,946151871999683390547705184124956,946151871999683390547705184124955,946151871999683390547705184124954,946151871999683390547705184124953,946151871999683390547705184124952,946151871999683390547705184124951,946151871999683390547705184124950,946151871999683390547705184124949,941232283497132837717706570334228,946151871999683390547705184124947,946151871999683390547705184124946,946151871999683390547705184124945,941232283497132837717706570334224,946151871999683390547705184124943,946151871999683390547705184124942,941232283497132837717706570334221,946151871999683390547705184124940,946151871999683390547705184124939,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
private def first18_32_2 : List (List Triple) := [sub18_32_2b1,sub18_32_2b2,sub18_32_2b3,sub18_32_2b4,sub18_32_2b5,sub18_32_2b9,sub18_32_2b10]
private def id18_32_2 : List Nat := [946151871999683390547705184124928,946151871999683390547705184124929,946151871999683390547705184124930,946151871999683390547705184124931,946151871999683390547705184124932,946151871999683390547705184124933,946151871999683390547705184124934]
def kids18_32_3 : List (List Triple) := [s18_32_229,s18_32_230,s18_32_231,s18_32_232,s18_32_233,s18_32_234,s18_32_235,s18_32_236,s18_32_237,s18_32_238,s18_32_239,s18_32_240,s18_32_241,s18_32_242,s18_32_243,s18_32_244,s18_32_245,s18_32_246,s18_32_247]
private def maps18_32_3 : List Nat := [945985983501426940792571407761412,945985983501426940792571407761417,945985983483718066481810175295506,945985983501426940792571407761415,945985983501426940792571407761424,945985983501426940792571407761420,945985983501426940792571407761422,945985983501426940792571407761413,945985983501426940792571407761423,945985983501426940792571407761409,945985983483718066481810175295505,946151871981974516236943951659024,945985983501426940792571407761418,946151871981974516236943951659023,945985983501426940792571407761411,945985983501426940792571407761416,946151871981974516236943951659022,945985983501426940792571407761419,945985983501426940792571407761408,945985983483718066481810175295501,946151871981974516236943951659020,946151871981974516236943951659019,945985983501426940792571407761414,946151871981974516236943951659018,945985983501426940792571407761410,946151871981974516236943951659017,946151871981974516236943951659016,946151871981974516236943951659015,946151871981974516236943951659014,946151871981974516236943951659013,946151871981974516236943951659012,946151871981974516236943951659011,946151871981974516236943951659010,946151871981974516236943951659009,946151871981974516236943951659008]
def kids18_32_4 : List (List Triple) := [s18_32_248,s18_32_249,s18_32_250,s18_32_251]
private def maps18_32_4 : List Nat := [941398167461917463917964835422210,941398171995389287472824303484930,941398171995389287472824303484931,941398167479626338228742111100930,941398172013098161783601579163650,941398172013098161783601579163651,946151867466211566992829672849411,946151867448502692682068440383490,946151867466211566992829672849410,945985983483718066481810175295491,946151871981974516236943951659010,941232283497132837717706570334210,941232283497132837717706570334209,946151867466211566992829672849408,941232283497132837717706570334208]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_0b1LL : allSteps graph18_32.1 kids18_32_0 (List.take 10 (List.take 20 (starPaths graph18_32.1 sub18_32_0b1 0xba9875432106 10))) (List.take 10 (List.take 20 maps18_32_0b1)) = true := by decide +kernel
  private theorem pass18_32_0b1LR : allSteps graph18_32.1 kids18_32_0 (List.drop 10 (List.take 20 (starPaths graph18_32.1 sub18_32_0b1 0xba9875432106 10))) (List.drop 10 (List.take 20 maps18_32_0b1)) = true := by decide +kernel
  private theorem pass18_32_0b1L : allSteps graph18_32.1 kids18_32_0 (List.take 20 (starPaths graph18_32.1 sub18_32_0b1 0xba9875432106 10)) (List.take 20 maps18_32_0b1) = true := divide 10 pass18_32_0b1LL pass18_32_0b1LR
  private theorem pass18_32_0b1RL : allSteps graph18_32.1 kids18_32_0 (List.take 10 (List.drop 20 (starPaths graph18_32.1 sub18_32_0b1 0xba9875432106 10))) (List.take 10 (List.drop 20 maps18_32_0b1)) = true := by decide +kernel
  private theorem pass18_32_0b1RR : allSteps graph18_32.1 kids18_32_0 (List.drop 10 (List.drop 20 (starPaths graph18_32.1 sub18_32_0b1 0xba9875432106 10))) (List.drop 10 (List.drop 20 maps18_32_0b1)) = true := by decide +kernel
  private theorem pass18_32_0b1R : allSteps graph18_32.1 kids18_32_0 (List.drop 20 (starPaths graph18_32.1 sub18_32_0b1 0xba9875432106 10)) (List.drop 20 maps18_32_0b1) = true := divide 10 pass18_32_0b1RL pass18_32_0b1RR
  private theorem pass18_32_0b1 : allSteps graph18_32.1 kids18_32_0 (starPaths graph18_32.1 sub18_32_0b1 0xba9875432106 10) maps18_32_0b1 = true := divide 20 pass18_32_0b1L pass18_32_0b1R
  private theorem pass18_32_0b2LL : allSteps graph18_32.1 kids18_32_0 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_0b2 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_0b2)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_0b2LR : allSteps graph18_32.1 kids18_32_0 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_0b2 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_0b2)) = true := by decide +kernel
  private theorem pass18_32_0b2L : allSteps graph18_32.1 kids18_32_0 (List.take 21 (starPaths graph18_32.1 sub18_32_0b2 0xba9875432106 10)) (List.take 21 maps18_32_0b2) = true := divide 10 pass18_32_0b2LL pass18_32_0b2LR
  private theorem pass18_32_0b2RL : allSteps graph18_32.1 kids18_32_0 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b2 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_0b2)) = true := by decide +kernel
  private theorem pass18_32_0b2RR : allSteps graph18_32.1 kids18_32_0 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b2 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_0b2)) = true := by decide +kernel
  private theorem pass18_32_0b2R : allSteps graph18_32.1 kids18_32_0 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b2 0xba9875432106 10)) (List.drop 21 maps18_32_0b2) = true := divide 10 pass18_32_0b2RL pass18_32_0b2RR
  private theorem pass18_32_0b2 : allSteps graph18_32.1 kids18_32_0 (starPaths graph18_32.1 sub18_32_0b2 0xba9875432106 10) maps18_32_0b2 = true := divide 21 pass18_32_0b2L pass18_32_0b2R
  private theorem pass18_32_0b3LL : allSteps graph18_32.1 kids18_32_0 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_0b3 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_0b3)) = true := by decide +kernel
  private theorem pass18_32_0b3LR : allSteps graph18_32.1 kids18_32_0 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_0b3 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_0b3)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_0b3L : allSteps graph18_32.1 kids18_32_0 (List.take 21 (starPaths graph18_32.1 sub18_32_0b3 0xba9875432106 10)) (List.take 21 maps18_32_0b3) = true := divide 10 pass18_32_0b3LL pass18_32_0b3LR
  private theorem pass18_32_0b3RL : allSteps graph18_32.1 kids18_32_0 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b3 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_0b3)) = true := by decide +kernel
  private theorem pass18_32_0b3RR : allSteps graph18_32.1 kids18_32_0 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b3 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_0b3)) = true := by decide +kernel
  private theorem pass18_32_0b3R : allSteps graph18_32.1 kids18_32_0 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b3 0xba9875432106 10)) (List.drop 21 maps18_32_0b3) = true := divide 10 pass18_32_0b3RL pass18_32_0b3RR
  private theorem pass18_32_0b3 : allSteps graph18_32.1 kids18_32_0 (starPaths graph18_32.1 sub18_32_0b3 0xba9875432106 10) maps18_32_0b3 = true := divide 21 pass18_32_0b3L pass18_32_0b3R
  private theorem pass18_32_0b4LL : allSteps graph18_32.1 kids18_32_0 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_0b4 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_0b4)) = true := by decide +kernel
  private theorem pass18_32_0b4LR : allSteps graph18_32.1 kids18_32_0 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_0b4 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_0b4)) = true := by decide +kernel
  private theorem pass18_32_0b4L : allSteps graph18_32.1 kids18_32_0 (List.take 21 (starPaths graph18_32.1 sub18_32_0b4 0xba9875432106 10)) (List.take 21 maps18_32_0b4) = true := divide 10 pass18_32_0b4LL pass18_32_0b4LR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_0b4RL : allSteps graph18_32.1 kids18_32_0 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b4 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_0b4)) = true := by decide +kernel
  private theorem pass18_32_0b4RR : allSteps graph18_32.1 kids18_32_0 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b4 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_0b4)) = true := by decide +kernel
  private theorem pass18_32_0b4R : allSteps graph18_32.1 kids18_32_0 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b4 0xba9875432106 10)) (List.drop 21 maps18_32_0b4) = true := divide 10 pass18_32_0b4RL pass18_32_0b4RR
  private theorem pass18_32_0b4 : allSteps graph18_32.1 kids18_32_0 (starPaths graph18_32.1 sub18_32_0b4 0xba9875432106 10) maps18_32_0b4 = true := divide 21 pass18_32_0b4L pass18_32_0b4R
  private theorem pass18_32_0b5LL : allSteps graph18_32.1 kids18_32_0 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_0b5 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_0b5)) = true := by decide +kernel
  private theorem pass18_32_0b5LR : allSteps graph18_32.1 kids18_32_0 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_0b5 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_0b5)) = true := by decide +kernel
  private theorem pass18_32_0b5L : allSteps graph18_32.1 kids18_32_0 (List.take 21 (starPaths graph18_32.1 sub18_32_0b5 0xba9875432106 10)) (List.take 21 maps18_32_0b5) = true := divide 10 pass18_32_0b5LL pass18_32_0b5LR
  private theorem pass18_32_0b5RL : allSteps graph18_32.1 kids18_32_0 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b5 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_0b5)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_0b5RR : allSteps graph18_32.1 kids18_32_0 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b5 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_0b5)) = true := by decide +kernel
  private theorem pass18_32_0b5R : allSteps graph18_32.1 kids18_32_0 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b5 0xba9875432106 10)) (List.drop 21 maps18_32_0b5) = true := divide 10 pass18_32_0b5RL pass18_32_0b5RR
  private theorem pass18_32_0b5 : allSteps graph18_32.1 kids18_32_0 (starPaths graph18_32.1 sub18_32_0b5 0xba9875432106 10) maps18_32_0b5 = true := divide 21 pass18_32_0b5L pass18_32_0b5R
  private theorem pass18_32_0b9LL : allSteps graph18_32.1 kids18_32_0 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_0b9 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_0b9)) = true := by decide +kernel
  private theorem pass18_32_0b9LR : allSteps graph18_32.1 kids18_32_0 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_0b9 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_0b9)) = true := by decide +kernel
  private theorem pass18_32_0b9L : allSteps graph18_32.1 kids18_32_0 (List.take 21 (starPaths graph18_32.1 sub18_32_0b9 0xba9875432106 10)) (List.take 21 maps18_32_0b9) = true := divide 10 pass18_32_0b9LL pass18_32_0b9LR
  private theorem pass18_32_0b9RL : allSteps graph18_32.1 kids18_32_0 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b9 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_0b9)) = true := by decide +kernel
  private theorem pass18_32_0b9RR : allSteps graph18_32.1 kids18_32_0 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b9 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_0b9)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_0b9R : allSteps graph18_32.1 kids18_32_0 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b9 0xba9875432106 10)) (List.drop 21 maps18_32_0b9) = true := divide 10 pass18_32_0b9RL pass18_32_0b9RR
  private theorem pass18_32_0b9 : allSteps graph18_32.1 kids18_32_0 (starPaths graph18_32.1 sub18_32_0b9 0xba9875432106 10) maps18_32_0b9 = true := divide 21 pass18_32_0b9L pass18_32_0b9R
  private theorem pass18_32_0b10LL : allSteps graph18_32.1 kids18_32_0 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_0b10 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_0b10)) = true := by decide +kernel
  private theorem pass18_32_0b10LR : allSteps graph18_32.1 kids18_32_0 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_0b10 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_0b10)) = true := by decide +kernel
  private theorem pass18_32_0b10L : allSteps graph18_32.1 kids18_32_0 (List.take 21 (starPaths graph18_32.1 sub18_32_0b10 0xba9875432106 10)) (List.take 21 maps18_32_0b10) = true := divide 10 pass18_32_0b10LL pass18_32_0b10LR
  private theorem pass18_32_0b10RL : allSteps graph18_32.1 kids18_32_0 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b10 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_0b10)) = true := by decide +kernel
  private theorem pass18_32_0b10RR : allSteps graph18_32.1 kids18_32_0 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b10 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_0b10)) = true := by decide +kernel
  private theorem pass18_32_0b10R : allSteps graph18_32.1 kids18_32_0 (List.drop 21 (starPaths graph18_32.1 sub18_32_0b10 0xba9875432106 10)) (List.drop 21 maps18_32_0b10) = true := divide 10 pass18_32_0b10RL pass18_32_0b10RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_0b10 : allSteps graph18_32.1 kids18_32_0 (starPaths graph18_32.1 sub18_32_0b10 0xba9875432106 10) maps18_32_0b10 = true := divide 21 pass18_32_0b10L pass18_32_0b10R
  private theorem front18_32_0 : allSteps graph18_32.1 first18_32_0 (starPaths graph18_32.1 s18_32_248 0xba9875432106 1) id18_32_0 = true := by decide +kernel
  theorem branch18_32_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_32_0, Remainder graph18_32.1 B m keys) :
      Remainder graph18_32.1 s18_32_248 m keys :=
    by apply reduce 0xba9875432106 1 id18_32_0 front18_32_0
       unfold first18_32_0
       exact List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_0b1 pass18_32_0b1 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_0b2 pass18_32_0b2 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_0b3 pass18_32_0b3 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_0b4 pass18_32_0b4 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_0b5 pass18_32_0b5 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_0b9 pass18_32_0b9 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_0b10 pass18_32_0b10 h,(by simp)⟩⟩⟩⟩⟩⟩⟩
  private theorem pass18_32_1b1LL : allSteps graph18_32.1 kids18_32_1 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_1b1 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_1b1)) = true := by decide +kernel
  private theorem pass18_32_1b1LR : allSteps graph18_32.1 kids18_32_1 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_1b1 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_1b1)) = true := by decide +kernel
  private theorem pass18_32_1b1L : allSteps graph18_32.1 kids18_32_1 (List.take 21 (starPaths graph18_32.1 sub18_32_1b1 0xba9875432106 10)) (List.take 21 maps18_32_1b1) = true := divide 10 pass18_32_1b1LL pass18_32_1b1LR
  private theorem pass18_32_1b1RL : allSteps graph18_32.1 kids18_32_1 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b1 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_1b1)) = true := by decide +kernel
  private theorem pass18_32_1b1RR : allSteps graph18_32.1 kids18_32_1 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b1 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_1b1)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_1b1R : allSteps graph18_32.1 kids18_32_1 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b1 0xba9875432106 10)) (List.drop 21 maps18_32_1b1) = true := divide 10 pass18_32_1b1RL pass18_32_1b1RR
  private theorem pass18_32_1b1 : allSteps graph18_32.1 kids18_32_1 (starPaths graph18_32.1 sub18_32_1b1 0xba9875432106 10) maps18_32_1b1 = true := divide 21 pass18_32_1b1L pass18_32_1b1R
  private theorem pass18_32_1b2LL : allSteps graph18_32.1 kids18_32_1 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_1b2 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_1b2)) = true := by decide +kernel
  private theorem pass18_32_1b2LR : allSteps graph18_32.1 kids18_32_1 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_1b2 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_1b2)) = true := by decide +kernel
  private theorem pass18_32_1b2L : allSteps graph18_32.1 kids18_32_1 (List.take 21 (starPaths graph18_32.1 sub18_32_1b2 0xba9875432106 10)) (List.take 21 maps18_32_1b2) = true := divide 10 pass18_32_1b2LL pass18_32_1b2LR
  private theorem pass18_32_1b2RL : allSteps graph18_32.1 kids18_32_1 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b2 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_1b2)) = true := by decide +kernel
  private theorem pass18_32_1b2RR : allSteps graph18_32.1 kids18_32_1 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b2 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_1b2)) = true := by decide +kernel
  private theorem pass18_32_1b2R : allSteps graph18_32.1 kids18_32_1 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b2 0xba9875432106 10)) (List.drop 21 maps18_32_1b2) = true := divide 10 pass18_32_1b2RL pass18_32_1b2RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_1b2 : allSteps graph18_32.1 kids18_32_1 (starPaths graph18_32.1 sub18_32_1b2 0xba9875432106 10) maps18_32_1b2 = true := divide 21 pass18_32_1b2L pass18_32_1b2R
  private theorem pass18_32_1b3LL : allSteps graph18_32.1 kids18_32_1 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_1b3 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_1b3)) = true := by decide +kernel
  private theorem pass18_32_1b3LR : allSteps graph18_32.1 kids18_32_1 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_1b3 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_1b3)) = true := by decide +kernel
  private theorem pass18_32_1b3L : allSteps graph18_32.1 kids18_32_1 (List.take 21 (starPaths graph18_32.1 sub18_32_1b3 0xba9875432106 10)) (List.take 21 maps18_32_1b3) = true := divide 10 pass18_32_1b3LL pass18_32_1b3LR
  private theorem pass18_32_1b3RL : allSteps graph18_32.1 kids18_32_1 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b3 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_1b3)) = true := by decide +kernel
  private theorem pass18_32_1b3RR : allSteps graph18_32.1 kids18_32_1 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b3 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_1b3)) = true := by decide +kernel
  private theorem pass18_32_1b3R : allSteps graph18_32.1 kids18_32_1 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b3 0xba9875432106 10)) (List.drop 21 maps18_32_1b3) = true := divide 10 pass18_32_1b3RL pass18_32_1b3RR
  private theorem pass18_32_1b3 : allSteps graph18_32.1 kids18_32_1 (starPaths graph18_32.1 sub18_32_1b3 0xba9875432106 10) maps18_32_1b3 = true := divide 21 pass18_32_1b3L pass18_32_1b3R
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_1b4LL : allSteps graph18_32.1 kids18_32_1 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_1b4 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_1b4)) = true := by decide +kernel
  private theorem pass18_32_1b4LR : allSteps graph18_32.1 kids18_32_1 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_1b4 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_1b4)) = true := by decide +kernel
  private theorem pass18_32_1b4L : allSteps graph18_32.1 kids18_32_1 (List.take 21 (starPaths graph18_32.1 sub18_32_1b4 0xba9875432106 10)) (List.take 21 maps18_32_1b4) = true := divide 10 pass18_32_1b4LL pass18_32_1b4LR
  private theorem pass18_32_1b4RL : allSteps graph18_32.1 kids18_32_1 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b4 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_1b4)) = true := by decide +kernel
  private theorem pass18_32_1b4RR : allSteps graph18_32.1 kids18_32_1 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b4 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_1b4)) = true := by decide +kernel
  private theorem pass18_32_1b4R : allSteps graph18_32.1 kids18_32_1 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b4 0xba9875432106 10)) (List.drop 21 maps18_32_1b4) = true := divide 10 pass18_32_1b4RL pass18_32_1b4RR
  private theorem pass18_32_1b4 : allSteps graph18_32.1 kids18_32_1 (starPaths graph18_32.1 sub18_32_1b4 0xba9875432106 10) maps18_32_1b4 = true := divide 21 pass18_32_1b4L pass18_32_1b4R
  private theorem pass18_32_1b5LL : allSteps graph18_32.1 kids18_32_1 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_1b5 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_1b5)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_1b5LR : allSteps graph18_32.1 kids18_32_1 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_1b5 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_1b5)) = true := by decide +kernel
  private theorem pass18_32_1b5L : allSteps graph18_32.1 kids18_32_1 (List.take 21 (starPaths graph18_32.1 sub18_32_1b5 0xba9875432106 10)) (List.take 21 maps18_32_1b5) = true := divide 10 pass18_32_1b5LL pass18_32_1b5LR
  private theorem pass18_32_1b5RL : allSteps graph18_32.1 kids18_32_1 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b5 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_1b5)) = true := by decide +kernel
  private theorem pass18_32_1b5RR : allSteps graph18_32.1 kids18_32_1 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b5 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_1b5)) = true := by decide +kernel
  private theorem pass18_32_1b5R : allSteps graph18_32.1 kids18_32_1 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b5 0xba9875432106 10)) (List.drop 21 maps18_32_1b5) = true := divide 10 pass18_32_1b5RL pass18_32_1b5RR
  private theorem pass18_32_1b5 : allSteps graph18_32.1 kids18_32_1 (starPaths graph18_32.1 sub18_32_1b5 0xba9875432106 10) maps18_32_1b5 = true := divide 21 pass18_32_1b5L pass18_32_1b5R
  private theorem pass18_32_1b9LL : allSteps graph18_32.1 kids18_32_1 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_1b9 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_1b9)) = true := by decide +kernel
  private theorem pass18_32_1b9LR : allSteps graph18_32.1 kids18_32_1 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_1b9 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_1b9)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_1b9L : allSteps graph18_32.1 kids18_32_1 (List.take 21 (starPaths graph18_32.1 sub18_32_1b9 0xba9875432106 10)) (List.take 21 maps18_32_1b9) = true := divide 10 pass18_32_1b9LL pass18_32_1b9LR
  private theorem pass18_32_1b9RL : allSteps graph18_32.1 kids18_32_1 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b9 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_1b9)) = true := by decide +kernel
  private theorem pass18_32_1b9RR : allSteps graph18_32.1 kids18_32_1 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b9 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_1b9)) = true := by decide +kernel
  private theorem pass18_32_1b9R : allSteps graph18_32.1 kids18_32_1 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b9 0xba9875432106 10)) (List.drop 21 maps18_32_1b9) = true := divide 10 pass18_32_1b9RL pass18_32_1b9RR
  private theorem pass18_32_1b9 : allSteps graph18_32.1 kids18_32_1 (starPaths graph18_32.1 sub18_32_1b9 0xba9875432106 10) maps18_32_1b9 = true := divide 21 pass18_32_1b9L pass18_32_1b9R
  private theorem pass18_32_1b10LL : allSteps graph18_32.1 kids18_32_1 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_1b10 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_1b10)) = true := by decide +kernel
  private theorem pass18_32_1b10LR : allSteps graph18_32.1 kids18_32_1 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_1b10 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_1b10)) = true := by decide +kernel
  private theorem pass18_32_1b10L : allSteps graph18_32.1 kids18_32_1 (List.take 21 (starPaths graph18_32.1 sub18_32_1b10 0xba9875432106 10)) (List.take 21 maps18_32_1b10) = true := divide 10 pass18_32_1b10LL pass18_32_1b10LR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_1b10RL : allSteps graph18_32.1 kids18_32_1 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b10 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_1b10)) = true := by decide +kernel
  private theorem pass18_32_1b10RR : allSteps graph18_32.1 kids18_32_1 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b10 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_1b10)) = true := by decide +kernel
  private theorem pass18_32_1b10R : allSteps graph18_32.1 kids18_32_1 (List.drop 21 (starPaths graph18_32.1 sub18_32_1b10 0xba9875432106 10)) (List.drop 21 maps18_32_1b10) = true := divide 10 pass18_32_1b10RL pass18_32_1b10RR
  private theorem pass18_32_1b10 : allSteps graph18_32.1 kids18_32_1 (starPaths graph18_32.1 sub18_32_1b10 0xba9875432106 10) maps18_32_1b10 = true := divide 21 pass18_32_1b10L pass18_32_1b10R
  private theorem front18_32_1 : allSteps graph18_32.1 first18_32_1 (starPaths graph18_32.1 s18_32_249 0xba9875432106 1) id18_32_1 = true := by decide +kernel
  theorem branch18_32_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_32_1, Remainder graph18_32.1 B m keys) :
      Remainder graph18_32.1 s18_32_249 m keys :=
    by apply reduce 0xba9875432106 1 id18_32_1 front18_32_1
       unfold first18_32_1
       exact List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_1b1 pass18_32_1b1 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_1b2 pass18_32_1b2 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_1b3 pass18_32_1b3 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_1b4 pass18_32_1b4 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_1b5 pass18_32_1b5 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_1b9 pass18_32_1b9 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_1b10 pass18_32_1b10 h,(by simp)⟩⟩⟩⟩⟩⟩⟩
  private theorem pass18_32_2b1LL : allSteps graph18_32.1 kids18_32_2 (List.take 10 (List.take 20 (starPaths graph18_32.1 sub18_32_2b1 0xba9875432106 10))) (List.take 10 (List.take 20 maps18_32_2b1)) = true := by decide +kernel
  private theorem pass18_32_2b1LR : allSteps graph18_32.1 kids18_32_2 (List.drop 10 (List.take 20 (starPaths graph18_32.1 sub18_32_2b1 0xba9875432106 10))) (List.drop 10 (List.take 20 maps18_32_2b1)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_2b1L : allSteps graph18_32.1 kids18_32_2 (List.take 20 (starPaths graph18_32.1 sub18_32_2b1 0xba9875432106 10)) (List.take 20 maps18_32_2b1) = true := divide 10 pass18_32_2b1LL pass18_32_2b1LR
  private theorem pass18_32_2b1RL : allSteps graph18_32.1 kids18_32_2 (List.take 10 (List.drop 20 (starPaths graph18_32.1 sub18_32_2b1 0xba9875432106 10))) (List.take 10 (List.drop 20 maps18_32_2b1)) = true := by decide +kernel
  private theorem pass18_32_2b1RR : allSteps graph18_32.1 kids18_32_2 (List.drop 10 (List.drop 20 (starPaths graph18_32.1 sub18_32_2b1 0xba9875432106 10))) (List.drop 10 (List.drop 20 maps18_32_2b1)) = true := by decide +kernel
  private theorem pass18_32_2b1R : allSteps graph18_32.1 kids18_32_2 (List.drop 20 (starPaths graph18_32.1 sub18_32_2b1 0xba9875432106 10)) (List.drop 20 maps18_32_2b1) = true := divide 10 pass18_32_2b1RL pass18_32_2b1RR
  private theorem pass18_32_2b1 : allSteps graph18_32.1 kids18_32_2 (starPaths graph18_32.1 sub18_32_2b1 0xba9875432106 10) maps18_32_2b1 = true := divide 20 pass18_32_2b1L pass18_32_2b1R
  private theorem pass18_32_2b2LL : allSteps graph18_32.1 kids18_32_2 (List.take 10 (List.take 20 (starPaths graph18_32.1 sub18_32_2b2 0xba9875432106 10))) (List.take 10 (List.take 20 maps18_32_2b2)) = true := by decide +kernel
  private theorem pass18_32_2b2LR : allSteps graph18_32.1 kids18_32_2 (List.drop 10 (List.take 20 (starPaths graph18_32.1 sub18_32_2b2 0xba9875432106 10))) (List.drop 10 (List.take 20 maps18_32_2b2)) = true := by decide +kernel
  private theorem pass18_32_2b2L : allSteps graph18_32.1 kids18_32_2 (List.take 20 (starPaths graph18_32.1 sub18_32_2b2 0xba9875432106 10)) (List.take 20 maps18_32_2b2) = true := divide 10 pass18_32_2b2LL pass18_32_2b2LR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_2b2RL : allSteps graph18_32.1 kids18_32_2 (List.take 10 (List.drop 20 (starPaths graph18_32.1 sub18_32_2b2 0xba9875432106 10))) (List.take 10 (List.drop 20 maps18_32_2b2)) = true := by decide +kernel
  private theorem pass18_32_2b2RR : allSteps graph18_32.1 kids18_32_2 (List.drop 10 (List.drop 20 (starPaths graph18_32.1 sub18_32_2b2 0xba9875432106 10))) (List.drop 10 (List.drop 20 maps18_32_2b2)) = true := by decide +kernel
  private theorem pass18_32_2b2R : allSteps graph18_32.1 kids18_32_2 (List.drop 20 (starPaths graph18_32.1 sub18_32_2b2 0xba9875432106 10)) (List.drop 20 maps18_32_2b2) = true := divide 10 pass18_32_2b2RL pass18_32_2b2RR
  private theorem pass18_32_2b2 : allSteps graph18_32.1 kids18_32_2 (starPaths graph18_32.1 sub18_32_2b2 0xba9875432106 10) maps18_32_2b2 = true := divide 20 pass18_32_2b2L pass18_32_2b2R
  private theorem pass18_32_2b3LL : allSteps graph18_32.1 kids18_32_2 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_2b3 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_2b3)) = true := by decide +kernel
  private theorem pass18_32_2b3LR : allSteps graph18_32.1 kids18_32_2 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_2b3 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_2b3)) = true := by decide +kernel
  private theorem pass18_32_2b3L : allSteps graph18_32.1 kids18_32_2 (List.take 21 (starPaths graph18_32.1 sub18_32_2b3 0xba9875432106 10)) (List.take 21 maps18_32_2b3) = true := divide 10 pass18_32_2b3LL pass18_32_2b3LR
  private theorem pass18_32_2b3RL : allSteps graph18_32.1 kids18_32_2 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_2b3 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_2b3)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_2b3RR : allSteps graph18_32.1 kids18_32_2 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_2b3 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_2b3)) = true := by decide +kernel
  private theorem pass18_32_2b3R : allSteps graph18_32.1 kids18_32_2 (List.drop 21 (starPaths graph18_32.1 sub18_32_2b3 0xba9875432106 10)) (List.drop 21 maps18_32_2b3) = true := divide 10 pass18_32_2b3RL pass18_32_2b3RR
  private theorem pass18_32_2b3 : allSteps graph18_32.1 kids18_32_2 (starPaths graph18_32.1 sub18_32_2b3 0xba9875432106 10) maps18_32_2b3 = true := divide 21 pass18_32_2b3L pass18_32_2b3R
  private theorem pass18_32_2b4LL : allSteps graph18_32.1 kids18_32_2 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_2b4 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_2b4)) = true := by decide +kernel
  private theorem pass18_32_2b4LR : allSteps graph18_32.1 kids18_32_2 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_2b4 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_2b4)) = true := by decide +kernel
  private theorem pass18_32_2b4L : allSteps graph18_32.1 kids18_32_2 (List.take 21 (starPaths graph18_32.1 sub18_32_2b4 0xba9875432106 10)) (List.take 21 maps18_32_2b4) = true := divide 10 pass18_32_2b4LL pass18_32_2b4LR
  private theorem pass18_32_2b4RL : allSteps graph18_32.1 kids18_32_2 (List.take 11 (List.drop 21 (starPaths graph18_32.1 sub18_32_2b4 0xba9875432106 10))) (List.take 11 (List.drop 21 maps18_32_2b4)) = true := by decide +kernel
  private theorem pass18_32_2b4RR : allSteps graph18_32.1 kids18_32_2 (List.drop 11 (List.drop 21 (starPaths graph18_32.1 sub18_32_2b4 0xba9875432106 10))) (List.drop 11 (List.drop 21 maps18_32_2b4)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_2b4R : allSteps graph18_32.1 kids18_32_2 (List.drop 21 (starPaths graph18_32.1 sub18_32_2b4 0xba9875432106 10)) (List.drop 21 maps18_32_2b4) = true := divide 11 pass18_32_2b4RL pass18_32_2b4RR
  private theorem pass18_32_2b4 : allSteps graph18_32.1 kids18_32_2 (starPaths graph18_32.1 sub18_32_2b4 0xba9875432106 10) maps18_32_2b4 = true := divide 21 pass18_32_2b4L pass18_32_2b4R
  private theorem pass18_32_2b5LL : allSteps graph18_32.1 kids18_32_2 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_2b5 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_2b5)) = true := by decide +kernel
  private theorem pass18_32_2b5LR : allSteps graph18_32.1 kids18_32_2 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_2b5 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_2b5)) = true := by decide +kernel
  private theorem pass18_32_2b5L : allSteps graph18_32.1 kids18_32_2 (List.take 21 (starPaths graph18_32.1 sub18_32_2b5 0xba9875432106 10)) (List.take 21 maps18_32_2b5) = true := divide 10 pass18_32_2b5LL pass18_32_2b5LR
  private theorem pass18_32_2b5RL : allSteps graph18_32.1 kids18_32_2 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_2b5 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_2b5)) = true := by decide +kernel
  private theorem pass18_32_2b5RR : allSteps graph18_32.1 kids18_32_2 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_2b5 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_2b5)) = true := by decide +kernel
  private theorem pass18_32_2b5R : allSteps graph18_32.1 kids18_32_2 (List.drop 21 (starPaths graph18_32.1 sub18_32_2b5 0xba9875432106 10)) (List.drop 21 maps18_32_2b5) = true := divide 10 pass18_32_2b5RL pass18_32_2b5RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_2b5 : allSteps graph18_32.1 kids18_32_2 (starPaths graph18_32.1 sub18_32_2b5 0xba9875432106 10) maps18_32_2b5 = true := divide 21 pass18_32_2b5L pass18_32_2b5R
  private theorem pass18_32_2b9LL : allSteps graph18_32.1 kids18_32_2 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_2b9 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_2b9)) = true := by decide +kernel
  private theorem pass18_32_2b9LR : allSteps graph18_32.1 kids18_32_2 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_2b9 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_2b9)) = true := by decide +kernel
  private theorem pass18_32_2b9L : allSteps graph18_32.1 kids18_32_2 (List.take 21 (starPaths graph18_32.1 sub18_32_2b9 0xba9875432106 10)) (List.take 21 maps18_32_2b9) = true := divide 10 pass18_32_2b9LL pass18_32_2b9LR
  private theorem pass18_32_2b9RL : allSteps graph18_32.1 kids18_32_2 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_2b9 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_2b9)) = true := by decide +kernel
  private theorem pass18_32_2b9RR : allSteps graph18_32.1 kids18_32_2 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_2b9 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_2b9)) = true := by decide +kernel
  private theorem pass18_32_2b9R : allSteps graph18_32.1 kids18_32_2 (List.drop 21 (starPaths graph18_32.1 sub18_32_2b9 0xba9875432106 10)) (List.drop 21 maps18_32_2b9) = true := divide 10 pass18_32_2b9RL pass18_32_2b9RR
  private theorem pass18_32_2b9 : allSteps graph18_32.1 kids18_32_2 (starPaths graph18_32.1 sub18_32_2b9 0xba9875432106 10) maps18_32_2b9 = true := divide 21 pass18_32_2b9L pass18_32_2b9R
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_2b10LL : allSteps graph18_32.1 kids18_32_2 (List.take 10 (List.take 21 (starPaths graph18_32.1 sub18_32_2b10 0xba9875432106 10))) (List.take 10 (List.take 21 maps18_32_2b10)) = true := by decide +kernel
  private theorem pass18_32_2b10LR : allSteps graph18_32.1 kids18_32_2 (List.drop 10 (List.take 21 (starPaths graph18_32.1 sub18_32_2b10 0xba9875432106 10))) (List.drop 10 (List.take 21 maps18_32_2b10)) = true := by decide +kernel
  private theorem pass18_32_2b10L : allSteps graph18_32.1 kids18_32_2 (List.take 21 (starPaths graph18_32.1 sub18_32_2b10 0xba9875432106 10)) (List.take 21 maps18_32_2b10) = true := divide 10 pass18_32_2b10LL pass18_32_2b10LR
  private theorem pass18_32_2b10RL : allSteps graph18_32.1 kids18_32_2 (List.take 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_2b10 0xba9875432106 10))) (List.take 10 (List.drop 21 maps18_32_2b10)) = true := by decide +kernel
  private theorem pass18_32_2b10RR : allSteps graph18_32.1 kids18_32_2 (List.drop 10 (List.drop 21 (starPaths graph18_32.1 sub18_32_2b10 0xba9875432106 10))) (List.drop 10 (List.drop 21 maps18_32_2b10)) = true := by decide +kernel
  private theorem pass18_32_2b10R : allSteps graph18_32.1 kids18_32_2 (List.drop 21 (starPaths graph18_32.1 sub18_32_2b10 0xba9875432106 10)) (List.drop 21 maps18_32_2b10) = true := divide 10 pass18_32_2b10RL pass18_32_2b10RR
  private theorem pass18_32_2b10 : allSteps graph18_32.1 kids18_32_2 (starPaths graph18_32.1 sub18_32_2b10 0xba9875432106 10) maps18_32_2b10 = true := divide 21 pass18_32_2b10L pass18_32_2b10R
  private theorem front18_32_2 : allSteps graph18_32.1 first18_32_2 (starPaths graph18_32.1 s18_32_250 0xba9875432106 1) id18_32_2 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch18_32_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_32_2, Remainder graph18_32.1 B m keys) :
      Remainder graph18_32.1 s18_32_250 m keys :=
    by apply reduce 0xba9875432106 1 id18_32_2 front18_32_2
       unfold first18_32_2
       exact List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_2b1 pass18_32_2b1 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_2b2 pass18_32_2b2 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_2b3 pass18_32_2b3 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_2b4 pass18_32_2b4 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_2b5 pass18_32_2b5 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_2b9 pass18_32_2b9 h,List.forall_mem_cons.mpr ⟨reduce 0xba9875432106 10 maps18_32_2b10 pass18_32_2b10 h,(by simp)⟩⟩⟩⟩⟩⟩⟩
  private theorem pass18_32_3LL : allSteps graph18_32.1 kids18_32_3 (List.take 8 (List.take 17 (starPaths graph18_32.1 s18_32_251 0xba8765432109 8))) (List.take 8 (List.take 17 maps18_32_3)) = true := by decide +kernel
  private theorem pass18_32_3LR : allSteps graph18_32.1 kids18_32_3 (List.drop 8 (List.take 17 (starPaths graph18_32.1 s18_32_251 0xba8765432109 8))) (List.drop 8 (List.take 17 maps18_32_3)) = true := by decide +kernel
  private theorem pass18_32_3L : allSteps graph18_32.1 kids18_32_3 (List.take 17 (starPaths graph18_32.1 s18_32_251 0xba8765432109 8)) (List.take 17 maps18_32_3) = true := divide 8 pass18_32_3LL pass18_32_3LR
  private theorem pass18_32_3RL : allSteps graph18_32.1 kids18_32_3 (List.take 9 (List.drop 17 (starPaths graph18_32.1 s18_32_251 0xba8765432109 8))) (List.take 9 (List.drop 17 maps18_32_3)) = true := by decide +kernel
  private theorem pass18_32_3RR : allSteps graph18_32.1 kids18_32_3 (List.drop 9 (List.drop 17 (starPaths graph18_32.1 s18_32_251 0xba8765432109 8))) (List.drop 9 (List.drop 17 maps18_32_3)) = true := by decide +kernel
  private theorem pass18_32_3R : allSteps graph18_32.1 kids18_32_3 (List.drop 17 (starPaths graph18_32.1 s18_32_251 0xba8765432109 8)) (List.drop 17 maps18_32_3) = true := divide 9 pass18_32_3RL pass18_32_3RR
  private theorem pass18_32_3 : allSteps graph18_32.1 kids18_32_3 (starPaths graph18_32.1 s18_32_251 0xba8765432109 8) maps18_32_3 = true := divide 17 pass18_32_3L pass18_32_3R
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem branch18_32_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_32_3, Remainder graph18_32.1 B m keys) :
      Remainder graph18_32.1 s18_32_251 m keys :=
    reduce 0xba8765432109 8 maps18_32_3 pass18_32_3 h
  private theorem pass18_32_4 : allSteps graph18_32.1 kids18_32_4 (starPaths graph18_32.1 s18_32_252 0xa9876543210b 6) maps18_32_4 = true := by decide +kernel
  theorem branch18_32_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_32_4, Remainder graph18_32.1 B m keys) :
      Remainder graph18_32.1 s18_32_252 m keys :=
    reduce 0xa9876543210b 6 maps18_32_4 pass18_32_4 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_32 : List Nat := [0x78a69a58947946835734b26725b23817b14513612a05603a024019,0x78a69a58947946837b34526725b23815714b13612a05603a024019,0x78a69a57948946735834b26825b23717b14513612a05603a024019,0x78a69a58947945b36734826825723b17b14613512a05603a024019,0x78a69a57948947b36834526725823b15b14613712a05603a024019,0x78a69a57948947b35834626825b23716714513b12a05603a024019,0x78969a47b46845936735828a25723b17a15b13412605603a024019,0x78969a57b46845935834728a26723b17a14b13612505603a024019,0x78a69a58947946836735b25724b23817b15613412a04503a026019,0x78a69a58947946837b35625724b23816715b13412a04503a026019,0x78969a46745836835734b28a27b25617a15b14912305903a024016,0x78969a46845736735834b28a27b25617a15b14912305903a024016,0x78969a56746845b35834728a27b23617a14913b12505903a024016,0x78969a56846745b35734828a27b23617a14913b12505903a024016,0x78a69a56848945737b34626725b23817914b13512a05903a024016,0x78a69a57b48945636834726725823b17914b13512a05903a024016,0x78a68956747945835b34627b26a23819a14b13712505903a024016,0x78a68956747945837b34626a25b23819a14b13512705903a024016,0x78a67956848945735b34627b26a23819a14b13712505903a024016,0x78a67956848945b35734627b26a23819a14713b12505903a024016,0x78a67956848945737b34626a25b23819a14b13512705903a024016,0x78a68947945636735b34827b26a25819a15714b12305903a024016,0x78a68957b47945636734826a25823b19a14b13512705903a024016,0x78a67948945636835734b27b26a25819a15b14712305903a024016,0x78a67948945636835b34727b26a25819a15714b12305903a024016,0x78a67957b48945636834726a25823b19a14b13512705903a024016,0x78967a56846945735b34828a27b23619a14b13712505903a024016,0x78967a56846945b35734828a27b23619a14713b12505903a024016,0x78967a56846945737b34828a25b23619a14b13512705903a024016,0x78967a46945836835734b28a27b25619a15b14712305903a024016,0x78967a46945836835b34728a27b25619a15714b12305903a024016,0x78967a57b46945836834728a25623b19a14b13512705903a024016,0x89a57847946836735b27a25624b23817b16914513a06a059034012,0x89a67847945637b35827a25b24823616915714b13a06a059034012,0x89a67847945837b35627a25b24623816915714b13a06a059034012,0x89a67846945737b35827a25b24823617915614b13a06a059034012,0x79a68946745837835b28a25724b23617b15614913a06a059034012,0x79a68947b45837835628a25724623b16715b14913a06a059034012,0x79a56848946737835b28a25724b23617b16914513a06a059034012,0x79a57848946736835b28a25624b23717b16914513a06a059034012,0x79a57848945637b36828a26724b23516915b14713a06a059034012,0x79a67848945637b35828a25724b23616915b14713a06a059034012,0x79a56848946737835b28a27b24523616915714b13a06a059034012,0x79a67848945637b35828a25b24723616915714b13a06a059034012,0x89a67947b45836835727825b24623a17a15614913b06a059034012,0x89a56747945837b36827825b24623a17a16914b13506a059034012,0x78a68947945b36735827b25624823a19a15714613b06a059034012,0x78a68947945637b35826725b24823a19a15714b13606a059034012,0x78a67948945637b35826825724b23a19a15b14713606a059034012,0x78a67948945637b35826825b24723a19a15714b13606a059034012,0x78a67948945736835b27b25824623a19a15614b13706a059034012,0x78a67948945b36835727b25824623a19a15614713b06a059034012,0x67957848945638a37b27a26824b23519a15b14713606a059034012,0x78956746945838a37b27a26824b23519a15b14713606a059034012,0x78957b46945838a36727a26824b23519a15614713b06a059034012,0x68957847945638a37b27a25b24823619a16714b13506a059034012,0x78956846945738a37b27a25b24823619a16714b13506a059034012,0x78956847b46938a35727a25b24823619a16714513b06a059034012,0x68957847945b38a36727a25624823b19a17b14613506a059034012,0x67957848947b38a35627a26824523b19a15b14613706a059034012,0x67957848945b37a36828a25624723b19a17b14613506a059034012,0x78957b46945837a36828a25624723b19a16714b13506a059034012,0x67957848945b37a36828a27b24623519a15614713b06a059034012,0x78957b46945837a36828a26724b23519a15614713b06a059034012,0x78969a56845737b34828a26724b23517a15b14913605904603a012,0x78969a56847b35734828a26724523b17a15b14913605904603a012,0x78969a47b45836835728a26725b23417a15614913b05904603a012,0x78969a57b45836834728a26724b23517a15614913b05904603a012,0x89a67847945837b35626a25724b23817a16915b13405904603a012,0x89a67857b47935634826a25824b23717a16914513b05904603a012,0x78a68947945836735b26a25724b23819a17b15613405904603a012,0x78a68947945b36735826a25724823b19a17b15613405904603a012,0x78a68947945837b35626a25724b23819a16715b13405904603a012,0x78a68956747935834b26a25b24823719a17b14513605904603a012,0x78a68956747935b34826a25824b23719a17b14513605904603a012,0x78a68957b47935634826a25824b23719a16714513b05904603a012,0x78a67956848935734b26a25b24723819a17b14513605904603a012,0x78a67956848935b34726a25724b23819a17b14513605904603a012,0x78a67956848935734b27b26a24523819a15b14713605904603a012,0x78a67956848937b34526a25724b23819a15b14713605904603a012,0x78a67956848935b34727b26a24523819a15714b13605904603a012,0x78a67956848937b34526a25b24723819a15714b13605904603a012,0x78a67948945736835b26a25824b23719a17b15613405904603a012,0x78a67948945b36835726a25824723b19a17b15613405904603a012,0x78a67948945736835b27b26a25823419a15614b13705904603a012,0x78a67957b48936834526a25824723b19a15614b13705904603a012,0x78a67948945b36835727b26a25823419a15614713b05904603a012,0x78a67957b48936834526a25824b23719a15614713b05904603a012,0x89a67857947b35634827a25824623b16a15b14913706904503a012,0x89a67857947b35834627a25624823b16a15b14913706904503a012,0x79a58956747836834b28a27b24623516a15b14913706904503a012,0x79a67858947b35634828a25724623b16a15b14913706904503a012,0x79a56848946737835b28a25724b23617b16a15913406904503a012,0x79a57848946736835b28a25624b23717b16a15913406904503a012,0x79a57b56848937834628a26724b23516a15914713b06904503a012,0x79a67857b48935834628a25624b23716a15914713b06904503a012,0x89a67857b47935634826a25824b23717a15914613b06904503a012,0x67a58947946837835b28a25724b23619a17b15613406904503a012,0x78a58947946836735b26a25724b23819a17b15613406904503a012,0x78a58947946837b35626a25724b23819a16715b13406904503a012,0x78a58956747936834b27b26a24823519a15b14613706904503a012,0x78a57948946736835b26a25824b23719a17b15613406904503a012,0x67a57956848937834b28a27b24623519a15b14713606904503a012,0x78968a56947b35734827a25824623b16715b14913a09a045036012,0x78956946845738a36734b27b26a25817a15b14912309a035024016,0x78a68957947b45636734826a25823b15b14913a12709a035024016,0x78a68957946737b35634826a25824b15b14913a12709a045023016,0x68957947845b38a36727a25824623b17b16a14913509a056034012,0x78a68957946735834b27b25624823a16a15b14913709a045036012,0x68957946745838a37b27826a24b23517a15b14913609a056034012,0x67958946845738a37b27826a24b23517a15b14913609a056034012,0x67958947b46838a35727826a24523b17a15b14913609a056034012,0x67958947845b37a36828a25724623b17b16a14913509a056034012,0x67958947845b37a36828a27b24623516a15714913b09a056034012,0x78968a46945737b35826725b24823a17a15914b13609a056034012,0x78968a46945737b35827a25b24823616715914b13a09a056034012,0x78967a56846945737b34828a25b23615914b13a12709a035024016,0x78957b56846937a34828a26724b23516a15914713b09a045036012,0x78967a57b46945836834728a25623b15914b13a12709a035024016,0x78957b46945837a36828a26724b23516a15914713b09a056034012,0x78957b46945838a36727a26824b23516a15914713b09a056034012,0x78a68956747935834b26a25b24823717b15914613a09a045036012,0x78a68947945b36735826a25724823b17b15914613a09a056034012,0x68957847945b38a36727b26a24823517a15914613b09a056034012,0x78a68957b47945636734826a25823b15914b13a12709a035024016,0x78a68956747935b34826a25824b23717b15914613a09a045036012,0x78a68956747945837b34626a25b23815914b13a12709a035024016,0x68967a47945837835b28a25724b23617b15914613a09a056034012,0x78a68947945836735b26a25724b23817b15914613a09a056034012,0x68957b47945837836a28a26724b23517a15914613b09a056034012,0x68957b47945838a36727826a24b23517a15914613b09a056034012,0x68a67948945737835b27a25824b23617b15914613a09a056034012,0x78a67948945736835b26a25824b23717b15914613a09a056034012,0x78a67948945b36835726a25824723b17b15914613a09a056034012,0x67957848945b37a36828a27b24623516a15914713b09a056034012,0x78a67948945b36835727b25824623a16a15914713b09a056034012,0x68a67948945737835b27b25824623a17a15914b13609a056034012,0x68a67948945737b35827825b24623a17a15914b13609a056034012,0x78a67948945736835b27b25824623a16a15914b13709a056034012,0x78a67956848935734b26a25b24723817b15914613a09a045036012,0x68a67957848935b34727a25624b23817b15914613a09a045036012,0x78a67956848935b34726a25724b23817b15914613a09a045036012,0x67956848947b38a35727826a25b23417a15914613b09a045036012,0x67957b56848938a34727826a24b23517a15914613b09a045036012,0x78a67956848945737b34626a25b23815914b13a12709a035024016,0x78a67957b48945636834726a25823b15914b13a12709a035024016,0x67a58947946837835b28a25724b23617b16914513a09a056034012,0x78a58947946836735b26a25724b23817b16914513a09a056034012,0x68a57948946737835b27a25824b23617b16914513a09a056034012,0x78a57948946736835b26a25824b23717b16914513a09a056034012,0x78967a46845937b35828a25724b23616915b14713a09a056034012,0x78967a46845937b35828a25b24723616915714b13a09a056034012,0x78968a46745937b35827a25b24823616915714b13a09a056034012,0x67a58947946837835b28a27b24523616915714b13a09a056034012,0x78a58947946836735b27b26a24523816915714b13a09a056034012,0x67a57956848937834b28a27b24623516915b14713a09a045036012,0x68a57948947b36735827825b24623a17a16914513b09a056034012,0x57956848946738a37b27826a24b23517a16915b13409a045036012,0x58956747946838a37b27826a24b23517a16915b13409a045036012,0x78957b46845938a36726a25824723b17a16914b13509a056034012,0x58957b47946838a36727826a24523b17a16914b13509a056034012,0x58957b47946838a36727826a24b23517a16914513b09a056034012,0x67857948947b36a35828a25b24623717a16914513b09a056034012,0x58957b47946837836a28a26724523b17a16914b13509a056034012,0x58957b47946837836a28a26724b23517a16914513b09a056034012,0x68967a47845937b35828a25724b23617915b14613a09a056034012,0x78a68947b45936735826a25724823b17915b14613a09a056034012,0x78a56948946736835734b27b26a25817915b13a12409a045023016,0x78a58946945737b36826725b24823a17916a14b13509a056034012,0x78a58947b46936835726725b24823a17916a14513b09a056034012,0x78a56948946737b35826825724b23a17916a15b13409a045036012,0x68957846745938a37b27a25b24823617916a14b13509a056034012,0x67858946945738a37b27a25b24823617916a14b13509a056034012,0x67858947b46938a35727a25b24823617916a14513b09a056034012,0x67858947b46938a35727a25624823b17916a15b13409a045036012,0x68957b47845938a36727a25824623b17916a14b13509a056034012,0x67856948947b38a35727a25824623b17916a15b13409a045036012,0x58956747846938a37b27a26824b23517916a15b13409a045036012,0x58957b47846938a36727a26824523b17916a14b13509a056034012,0x58957b47846938a36727a26824b23517916a14513b09a056034012,0x57856948946738a37b27a26824b23517916a15b13409a045036012,0x67856948947b37a35828a25724623b17916a15b13409a045036012,0x58957b47846937a36828a26724523b17916a14b13509a056034012,0x58957b47846937a36828a26724b23517916a14513b09a056034012]
theorem sub18_32 : reps18_32 ⊆ reps18_32 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_0 : Remainder graph18_32.1 s18_32_0 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12,x13,x22,x25,x31,x34,x40,x41,x46,x57,x60] [941232288030604661272566038397055, 941398171995389287472824303485020] sub18_32 (by decide +kernel)
  theorem end18_32_1 : Remainder graph18_32.1 s18_32_1 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x13,x21,x25,x33,x34,x38,x41,x46,x57,x60] [946151871981974516236943951659047, 945985988017189890036685686571148] sub18_32 (by decide +kernel)
  theorem end18_32_2 : Remainder graph18_32.1 s18_32_2 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x13,x21,x26,x33,x38,x40,x46,x47,x57,x60] [946151871981974516236943951659040, 941398167479626338228742111101021] sub18_32 (by decide +kernel)
  theorem end18_32_3 : Remainder graph18_32.1 s18_32_3 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x4,x11,x12] [] sub18_32 (by decide +kernel)
  theorem end18_32_4 : Remainder graph18_32.1 s18_32_4 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x4,x11,x12,x13,x22,x25,x26,x31,x33,x40,x47,x57,x60] [946151867466211566992829672849446, 945985983501426940792571407761539] sub18_32 (by decide +kernel)
  theorem end18_32_5 : Remainder graph18_32.1 s18_32_5 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x4,x11,x12,x13] [] sub18_32 (by decide +kernel)
  theorem end18_32_6 : Remainder graph18_32.1 s18_32_6 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x3,x11,x12,x13,x25,x31,x40,x46,x60] [941232288030604661272566038397056] sub18_32 (by decide +kernel)
  theorem end18_32_7 : Remainder graph18_32.1 s18_32_7 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x3,x11,x12,x13,x26,x31,x40,x47,x57] [941232288030604661272566038396998] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_8 : Remainder graph18_32.1 s18_32_8 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x4,x11,x12,x13] [] sub18_32 (by decide +kernel)
  theorem end18_32_9 : Remainder graph18_32.1 s18_32_9 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x4,x11,x12,x13] [] sub18_32 (by decide +kernel)
  theorem end18_32_10 : Remainder graph18_32.1 s18_32_10 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x4,x11,x12,x13] [] sub18_32 (by decide +kernel)
  theorem end18_32_11 : Remainder graph18_32.1 s18_32_11 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x4,x11,x12,x13,x25,x31,x33,x34,x38,x60] [945985983501426940792571407761556] sub18_32 (by decide +kernel)
  theorem end18_32_12 : Remainder graph18_32.1 s18_32_12 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x4,x11,x12,x13,x25,x31,x33,x34,x38,x57] [946151871981974516236943951659044] sub18_32 (by decide +kernel)
  theorem end18_32_13 : Remainder graph18_32.1 s18_32_13 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x13,x14,x21,x34,x40,x47,x57] [941232288048313535583343314075721] sub18_32 (by decide +kernel)
  theorem end18_32_14 : Remainder graph18_32.1 s18_32_14 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x13,x14,x18,x21,x22,x25,x31,x33,x34,x38,x41,x46,x56,x57] [941398167479626338228742111101026, 941232283514841712028483846013002] sub18_32 (by decide +kernel)
  theorem end18_32_15 : Remainder graph18_32.1 s18_32_15 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x13,x14,x18,x25,x31,x33,x34,x40,x47] [941398167479626338228742111101025] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_16 : Remainder graph18_32.1 s18_32_16 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x13,x14,x21,x33,x40,x46,x60] [941232288048313535583343314075769] sub18_32 (by decide +kernel)
  theorem end18_32_17 : Remainder graph18_32.1 s18_32_17 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x13,x14,x18,x21,x22,x26,x31,x33,x34,x38,x40,x46,x56,x60] [941398167479626338228742111101029, 941232283514841712028483846013053] sub18_32 (by decide +kernel)
  theorem end18_32_18 : Remainder graph18_32.1 s18_32_18 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x4,x11,x13,x18,x21,x25,x26,x33,x34] [] sub18_32 (by decide +kernel)
  theorem end18_32_19 : Remainder graph18_32.1 s18_32_19 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x4,x11,x13,x14,x18,x21,x25,x26,x33,x34] [] sub18_32 (by decide +kernel)
  theorem end18_32_20 : Remainder graph18_32.1 s18_32_20 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x4,x11,x13,x14,x18,x21,x25,x26,x33,x34] [] sub18_32 (by decide +kernel)
  theorem end18_32_21 : Remainder graph18_32.1 s18_32_21 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x8,x11,x13,x25,x31,x40,x46,x60] [941232288030604661272566038397060] sub18_32 (by decide +kernel)
  theorem end18_32_22 : Remainder graph18_32.1 s18_32_22 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x8,x11,x13,x26,x31,x40,x47,x57] [941232288030604661272566038397010] sub18_32 (by decide +kernel)
  theorem end18_32_23 : Remainder graph18_32.1 s18_32_23 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x8,x11,x12,x13] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_24 : Remainder graph18_32.1 s18_32_24 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11] [] sub18_32 (by decide +kernel)
  theorem end18_32_25 : Remainder graph18_32.1 s18_32_25 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x12,x13,x14,x25,x31,x33,x34,x38,x60] [945985983501426940792571407761554] sub18_32 (by decide +kernel)
  theorem end18_32_26 : Remainder graph18_32.1 s18_32_26 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12,x13,x25,x33,x38,x46,x60] [945985988034898764347446919037067] sub18_32 (by decide +kernel)
  theorem end18_32_27 : Remainder graph18_32.1 s18_32_27 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12,x13,x25,x34,x38,x47,x57] [945985988034898764347446919037004] sub18_32 (by decide +kernel)
  theorem end18_32_28 : Remainder graph18_32.1 s18_32_28 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x12,x13,x14,x21,x22,x25,x31,x33,x38,x41,x46,x56,x60] [946151871981974516236943951659157, 945985988017189890036685686571149] sub18_32 (by decide +kernel)
  theorem end18_32_29 : Remainder graph18_32.1 s18_32_29 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x12,x13,x14,x21,x22,x26,x31,x33,x38,x40,x47,x56,x57] [946151871981974516236943951659155, 945985988017189890036685686571085] sub18_32 (by decide +kernel)
  theorem end18_32_30 : Remainder graph18_32.1 s18_32_30 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x12,x25] [] sub18_32 (by decide +kernel)
  theorem end18_32_31 : Remainder graph18_32.1 s18_32_31 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x8,x11,x12,x13,x25,x33] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_32 : Remainder graph18_32.1 s18_32_32 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x8,x11,x12,x14,x18,x21] [] sub18_32 (by decide +kernel)
  theorem end18_32_33 : Remainder graph18_32.1 s18_32_33 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x8,x11,x12,x14,x18,x21] [] sub18_32 (by decide +kernel)
  theorem end18_32_34 : Remainder graph18_32.1 s18_32_34 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x12,x18,x25] [] sub18_32 (by decide +kernel)
  theorem end18_32_35 : Remainder graph18_32.1 s18_32_35 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11] [] sub18_32 (by decide +kernel)
  theorem end18_32_36 : Remainder graph18_32.1 s18_32_36 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x13,x14,x18,x21,x25,x31,x33,x34,x38,x41,x46,x56] [941398167479626338228742111100936, 946151871999683390547705184124930] sub18_32 (by decide +kernel)
  theorem end18_32_37 : Remainder graph18_32.1 s18_32_37 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x13,x14,x18,x21,x26,x31,x33,x34,x38,x40,x47,x56] [945985983483718066481810175295488, 946151871999683390547705184124928] sub18_32 (by decide +kernel)
  theorem end18_32_38 : Remainder graph18_32.1 s18_32_38 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x13,x18] [] sub18_32 (by decide +kernel)
  theorem end18_32_39 : Remainder graph18_32.1 s18_32_39 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x12,x13,x18] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_40 : Remainder graph18_32.1 s18_32_40 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x3,x12,x13,x18] [] sub18_32 (by decide +kernel)
  theorem end18_32_41 : Remainder graph18_32.1 s18_32_41 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x3,x12,x13,x18] [] sub18_32 (by decide +kernel)
  theorem end18_32_42 : Remainder graph18_32.1 s18_32_42 18 reps18_32 :=
    close reps18_32 [x1,x2,x3,x4,x8,x11,x12,x13,x14,x18,x25] [] sub18_32 (by decide +kernel)
  theorem end18_32_43 : Remainder graph18_32.1 s18_32_43 18 reps18_32 :=
    close reps18_32 [x1,x2,x3,x4,x8] [] sub18_32 (by decide +kernel)
  theorem end18_32_44 : Remainder graph18_32.1 s18_32_44 18 reps18_32 :=
    close reps18_32 [x1,x2,x3,x4,x8,x11,x12,x13,x14,x25] [] sub18_32 (by decide +kernel)
  theorem end18_32_45 : Remainder graph18_32.1 s18_32_45 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x13,x14] [] sub18_32 (by decide +kernel)
  theorem end18_32_46 : Remainder graph18_32.1 s18_32_46 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x13,x14] [] sub18_32 (by decide +kernel)
  theorem end18_32_47 : Remainder graph18_32.1 s18_32_47 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x4,x11,x12,x13] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_48 : Remainder graph18_32.1 s18_32_48 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12,x13,x23,x25,x31,x34,x40,x46,x47,x57,x60] [941232288048313535583343314075719, 941232288030604661272566038397050] sub18_32 (by decide +kernel)
  theorem end18_32_49 : Remainder graph18_32.1 s18_32_49 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x13,x18,x23,x25,x31,x33,x34,x40,x47,x60] [941232288030604661272566038397035, 946151867448502692682068440383548] sub18_32 (by decide +kernel)
  theorem end18_32_50 : Remainder graph18_32.1 s18_32_50 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x13,x18,x23,x26,x31,x33,x34,x40,x46,x57] [941232288048313535583343314075706, 946151867448502692682068440383546] sub18_32 (by decide +kernel)
  theorem end18_32_51 : Remainder graph18_32.1 s18_32_51 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x13,x14] [] sub18_32 (by decide +kernel)
  theorem end18_32_52 : Remainder graph18_32.1 s18_32_52 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x13,x14] [] sub18_32 (by decide +kernel)
  theorem end18_32_53 : Remainder graph18_32.1 s18_32_53 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x4,x11,x13] [] sub18_32 (by decide +kernel)
  theorem end18_32_54 : Remainder graph18_32.1 s18_32_54 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x4,x11,x13,x14] [] sub18_32 (by decide +kernel)
  theorem end18_32_55 : Remainder graph18_32.1 s18_32_55 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x4,x11,x13,x14] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_56 : Remainder graph18_32.1 s18_32_56 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12,x13,x23,x25,x31,x34,x40,x46,x47,x57,x60] [941232288030604661272566038397061, 941232288048313535583343314075731] sub18_32 (by decide +kernel)
  theorem end18_32_57 : Remainder graph18_32.1 s18_32_57 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x12,x13,x14,x23,x25,x31,x33,x34,x40,x47,x60] [946151871981974516236943951659120, 941232288030604661272566038397040] sub18_32 (by decide +kernel)
  theorem end18_32_58 : Remainder graph18_32.1 s18_32_58 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x8,x11,x12,x13,x14] [] sub18_32 (by decide +kernel)
  theorem end18_32_59 : Remainder graph18_32.1 s18_32_59 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x8,x11,x12,x13,x14] [] sub18_32 (by decide +kernel)
  theorem end18_32_60 : Remainder graph18_32.1 s18_32_60 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x8,x11,x12,x13] [] sub18_32 (by decide +kernel)
  theorem end18_32_61 : Remainder graph18_32.1 s18_32_61 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x12,x13,x14] [] sub18_32 (by decide +kernel)
  theorem end18_32_62 : Remainder graph18_32.1 s18_32_62 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12,x18,x22,x23,x30,x31,x40,x41,x46,x47,x56] [946151871999683390547705184124931, 941232283497132837717706570334211] sub18_32 (by decide +kernel)
  theorem end18_32_63 : Remainder graph18_32.1 s18_32_63 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x8,x11,x13] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_64 : Remainder graph18_32.1 s18_32_64 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x13,x14] [] sub18_32 (by decide +kernel)
  theorem end18_32_65 : Remainder graph18_32.1 s18_32_65 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x13,x14] [] sub18_32 (by decide +kernel)
  theorem end18_32_66 : Remainder graph18_32.1 s18_32_66 18 reps18_32 :=
    close reps18_32 [x1,x0,x2,x3,x8,x11,x13] [] sub18_32 (by decide +kernel)
  theorem end18_32_67 : Remainder graph18_32.1 s18_32_67 18 reps18_32 :=
    close reps18_32 [x1,x2,x3,x4,x8,x11,x12,x14,x18,x25] [] sub18_32 (by decide +kernel)
  theorem end18_32_68 : Remainder graph18_32.1 s18_32_68 18 reps18_32 :=
    close reps18_32 [x1,x2,x3,x4,x8,x11,x12,x13,x14,x25] [] sub18_32 (by decide +kernel)
  theorem end18_32_69 : Remainder graph18_32.1 s18_32_69 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12,x13,x16,x21,x31,x34,x40,x41,x46,x57,x60] [941232288030604661272566038397093, 946151871981974516236943951659048] sub18_32 (by decide +kernel)
  theorem end18_32_70 : Remainder graph18_32.1 s18_32_70 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x13,x16,x21,x22,x33,x34,x38,x41,x46,x57,x60] [946151867448502692682068440383533, 941398171995389287472824303485022] sub18_32 (by decide +kernel)
  theorem end18_32_71 : Remainder graph18_32.1 s18_32_71 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12,x13,x22,x31] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_72 : Remainder graph18_32.1 s18_32_72 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12,x13,x21,x22,x31] [] sub18_32 (by decide +kernel)
  theorem end18_32_73 : Remainder graph18_32.1 s18_32_73 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12,x13,x21,x23,x31] [] sub18_32 (by decide +kernel)
  theorem end18_32_74 : Remainder graph18_32.1 s18_32_74 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12,x13,x21,x23,x31] [] sub18_32 (by decide +kernel)
  theorem end18_32_75 : Remainder graph18_32.1 s18_32_75 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x13,x21,x23,x33,x34,x38,x41,x46,x57,x60] [946151867448502692682068440383522, 941398171995389287472824303485023] sub18_32 (by decide +kernel)
  theorem end18_32_76 : Remainder graph18_32.1 s18_32_76 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x13,x16,x22,x23,x26,x31,x33,x47,x57] [946151867466211566992829672849450] sub18_32 (by decide +kernel)
  theorem end18_32_77 : Remainder graph18_32.1 s18_32_77 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x13,x16,x26,x31,x34] [] sub18_32 (by decide +kernel)
  theorem end18_32_78 : Remainder graph18_32.1 s18_32_78 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x13,x16,x22,x23,x26,x31,x33,x34,x41,x46,x47,x57,x60] [946151871981974516236943951659049, 946151867448502692682068440383531, 946151867448502692682068440383521] sub18_32 (by decide +kernel)
  theorem end18_32_79 : Remainder graph18_32.1 s18_32_79 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x13,x23] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_80 : Remainder graph18_32.1 s18_32_80 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x3,x11,x12,x13,x26,x31,x40,x47,x57] [941232288030604661272566038397000] sub18_32 (by decide +kernel)
  theorem end18_32_81 : Remainder graph18_32.1 s18_32_81 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x3,x11,x12,x13] [] sub18_32 (by decide +kernel)
  theorem end18_32_82 : Remainder graph18_32.1 s18_32_82 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x13] [] sub18_32 (by decide +kernel)
  theorem end18_32_83 : Remainder graph18_32.1 s18_32_83 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x13] [] sub18_32 (by decide +kernel)
  theorem end18_32_84 : Remainder graph18_32.1 s18_32_84 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x13,x18,x26,x31,x33,x34,x38,x56] [946151867448502692682068440383544] sub18_32 (by decide +kernel)
  theorem end18_32_85 : Remainder graph18_32.1 s18_32_85 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x13,x18,x23,x26,x31,x33,x34,x40,x46,x57] [941232288048313535583343314075703, 946151867448502692682068440383543] sub18_32 (by decide +kernel)
  theorem end18_32_86 : Remainder graph18_32.1 s18_32_86 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x3,x11,x12,x16,x21,x23] [] sub18_32 (by decide +kernel)
  theorem end18_32_87 : Remainder graph18_32.1 s18_32_87 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x16,x22] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_88 : Remainder graph18_32.1 s18_32_88 18 reps18_32 :=
    close reps18_32 [x16,x0,x1,x2,x3,x4,x11,x12,x18,x21,x22,x26,x31,x33,x38,x47,x56] [946151867466211566992829672849458] sub18_32 (by decide +kernel)
  theorem end18_32_89 : Remainder graph18_32.1 s18_32_89 18 reps18_32 :=
    close reps18_32 [x16,x0,x1,x2,x3,x4,x11,x12,x21,x22,x26,x31,x34] [] sub18_32 (by decide +kernel)
  theorem end18_32_90 : Remainder graph18_32.1 s18_32_90 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x16,x18,x22,x23,x26,x31,x33,x34,x38,x41,x57,x60] [946151867448502692682068440383523, 941232283514841712028483846012949] sub18_32 (by decide +kernel)
  theorem end18_32_91 : Remainder graph18_32.1 s18_32_91 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x16,x18,x22,x23,x26,x34] [] sub18_32 (by decide +kernel)
  theorem end18_32_92 : Remainder graph18_32.1 s18_32_92 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x12,x16,x18,x22,x23,x26,x31,x33,x34,x38,x40,x57] [941232288048313535583343314075695] sub18_32 (by decide +kernel)
  theorem end18_32_93 : Remainder graph18_32.1 s18_32_93 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x13,x16,x21,x22,x23,x31,x33,x40,x60] [941232288030604661272566038397037] sub18_32 (by decide +kernel)
  theorem end18_32_94 : Remainder graph18_32.1 s18_32_94 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x13,x16,x23] [] sub18_32 (by decide +kernel)
  theorem end18_32_95 : Remainder graph18_32.1 s18_32_95 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x13,x16,x18,x21,x22] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_96 : Remainder graph18_32.1 s18_32_96 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x13,x16,x21,x22,x26,x31,x33,x34,x38,x46,x47,x57,x60] [941398171995389287472824303485024, 941232288048313535583343314075665, 941232288048313535583343314075774, 941232288030604661272566038397034] sub18_32 (by decide +kernel)
  theorem end18_32_97 : Remainder graph18_32.1 s18_32_97 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x13,x16,x18,x21,x22,x26,x31,x33,x34,x38,x46,x60] [941232283497132837717706570334316] sub18_32 (by decide +kernel)
  theorem end18_32_98 : Remainder graph18_32.1 s18_32_98 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x13,x16,x22,x26,x31,x33,x34,x38] [] sub18_32 (by decide +kernel)
  theorem end18_32_99 : Remainder graph18_32.1 s18_32_99 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x13,x18,x21,x23,x31,x33,x34,x41,x57] [941232283514841712028483846012944] sub18_32 (by decide +kernel)
  theorem end18_32_100 : Remainder graph18_32.1 s18_32_100 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x13,x16,x18,x21,x23] [] sub18_32 (by decide +kernel)
  theorem end18_32_101 : Remainder graph18_32.1 s18_32_101 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x11,x13,x16,x18,x21,x23,x31,x33,x38] [] sub18_32 (by decide +kernel)
  theorem end18_32_102 : Remainder graph18_32.1 s18_32_102 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x3,x12,x13,x16,x18,x21,x22,x23,x26,x31,x33,x38,x56] [946151871981974516236943951659061] sub18_32 (by decide +kernel)
  theorem end18_32_103 : Remainder graph18_32.1 s18_32_103 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x3,x12,x13] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_104 : Remainder graph18_32.1 s18_32_104 18 reps18_32 :=
    close reps18_32 [x22,x0,x1,x2,x3,x4,x12,x13,x16,x18,x21,x23,x26,x31,x33,x40,x41,x46,x47,x56,x60] [946151871981974516236943951659060, 946151871981974516236943951659056, 941232288048313535583343314075819, 946151867448502692682068440383537] sub18_32 (by decide +kernel)
  theorem end18_32_105 : Remainder graph18_32.1 s18_32_105 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x3,x12,x13,x16,x18,x21,x22,x23,x26,x31,x34] [] sub18_32 (by decide +kernel)
  theorem end18_32_106 : Remainder graph18_32.1 s18_32_106 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x3,x12,x13,x18,x21,x22,x23] [] sub18_32 (by decide +kernel)
  theorem end18_32_107 : Remainder graph18_32.1 s18_32_107 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x12,x13,x16,x18,x21,x22,x23,x26,x33,x34] [] sub18_32 (by decide +kernel)
  theorem end18_32_108 : Remainder graph18_32.1 s18_32_108 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x4,x12,x13,x16,x18,x21,x22,x23,x26,x33,x34,x38,x60] [945985983483718066481810175295644] sub18_32 (by decide +kernel)
  theorem end18_32_109 : Remainder graph18_32.1 s18_32_109 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x16,x22] [] sub18_32 (by decide +kernel)
  theorem end18_32_110 : Remainder graph18_32.1 s18_32_110 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x3,x11,x12,x13,x16,x21,x22] [] sub18_32 (by decide +kernel)
  theorem end18_32_111 : Remainder graph18_32.1 s18_32_111 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x3,x11,x12,x13,x16,x21,x22,x33,x38,x46,x60] [941232283514841712028483846013064] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_112 : Remainder graph18_32.1 s18_32_112 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x3,x11,x12,x16,x21,x22,x31] [] sub18_32 (by decide +kernel)
  theorem end18_32_113 : Remainder graph18_32.1 s18_32_113 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x12,x13,x16,x21,x23,x26,x31,x33,x38,x40,x47,x57,x60] [941232288048313535583343314075785, 946151871999683390547705184125018] sub18_32 (by decide +kernel)
  theorem end18_32_114 : Remainder graph18_32.1 s18_32_114 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x12,x16,x23,x26,x31] [] sub18_32 (by decide +kernel)
  theorem end18_32_115 : Remainder graph18_32.1 s18_32_115 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x12,x13,x16,x21,x23,x26,x33] [] sub18_32 (by decide +kernel)
  theorem end18_32_116 : Remainder graph18_32.1 s18_32_116 18 reps18_32 :=
    close reps18_32 [x9,x0,x1,x2,x3,x11,x12,x13,x16,x22,x23,x31] [] sub18_32 (by decide +kernel)
  theorem end18_32_117 : Remainder graph18_32.1 s18_32_117 18 reps18_32 :=
    close reps18_32 [x9,x0,x1,x2,x3,x11,x12,x13,x16,x22,x23] [] sub18_32 (by decide +kernel)
  theorem end18_32_118 : Remainder graph18_32.1 s18_32_118 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11] [] sub18_32 (by decide +kernel)
  theorem end18_32_119 : Remainder graph18_32.1 s18_32_119 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x13,x18,x22,x23,x31,x33,x40,x46,x47,x56,x60] [941398172013098161783601579163705, 941232288048313535583343314075763] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_120 : Remainder graph18_32.1 s18_32_120 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x3,x11,x12,x18,x22] [] sub18_32 (by decide +kernel)
  theorem end18_32_121 : Remainder graph18_32.1 s18_32_121 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x13,x18,x22,x23] [] sub18_32 (by decide +kernel)
  theorem end18_32_122 : Remainder graph18_32.1 s18_32_122 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x3,x11,x12,x13,x18,x21,x22,x26,x31,x33,x38,x40,x47,x56,x57] [945985988017189890036685686571083, 946151871981974516236943951659107] sub18_32 (by decide +kernel)
  theorem end18_32_123 : Remainder graph18_32.1 s18_32_123 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x18,x23] [] sub18_32 (by decide +kernel)
  theorem end18_32_124 : Remainder graph18_32.1 s18_32_124 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x12,x18,x26] [] sub18_32 (by decide +kernel)
  theorem end18_32_125 : Remainder graph18_32.1 s18_32_125 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x12] [] sub18_32 (by decide +kernel)
  theorem end18_32_126 : Remainder graph18_32.1 s18_32_126 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x12,x16,x18,x21,x22,x23,x33,x38,x40,x47,x56,x60] [941232288048313535583343314075762, 946151871999683390547705184125028] sub18_32 (by decide +kernel)
  theorem end18_32_127 : Remainder graph18_32.1 s18_32_127 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x12,x16,x23] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_128 : Remainder graph18_32.1 s18_32_128 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x12,x18,x21,x22] [] sub18_32 (by decide +kernel)
  theorem end18_32_129 : Remainder graph18_32.1 s18_32_129 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x16,x23] [] sub18_32 (by decide +kernel)
  theorem end18_32_130 : Remainder graph18_32.1 s18_32_130 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x12,x18,x21] [] sub18_32 (by decide +kernel)
  theorem end18_32_131 : Remainder graph18_32.1 s18_32_131 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x16,x26,x33] [] sub18_32 (by decide +kernel)
  theorem end18_32_132 : Remainder graph18_32.1 s18_32_132 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x12,x16,x18,x21,x26,x33] [] sub18_32 (by decide +kernel)
  theorem end18_32_133 : Remainder graph18_32.1 s18_32_133 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x12,x16,x26] [] sub18_32 (by decide +kernel)
  theorem end18_32_134 : Remainder graph18_32.1 s18_32_134 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x12,x18,x22,x23] [] sub18_32 (by decide +kernel)
  theorem end18_32_135 : Remainder graph18_32.1 s18_32_135 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x12,x18,x22,x23] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_136 : Remainder graph18_32.1 s18_32_136 18 reps18_32 :=
    close reps18_32 [x9,x0,x1,x2,x3,x11,x13,x16,x18,x21,x22,x23,x31] [] sub18_32 (by decide +kernel)
  theorem end18_32_137 : Remainder graph18_32.1 s18_32_137 18 reps18_32 :=
    close reps18_32 [x9,x0,x1,x2,x3,x11,x13,x16,x21,x22,x23,x33,x46,x60] [945985988017189890036685686571137] sub18_32 (by decide +kernel)
  theorem end18_32_138 : Remainder graph18_32.1 s18_32_138 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11] [] sub18_32 (by decide +kernel)
  theorem end18_32_139 : Remainder graph18_32.1 s18_32_139 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x16,x21] [] sub18_32 (by decide +kernel)
  theorem end18_32_140 : Remainder graph18_32.1 s18_32_140 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x3,x11,x13,x16,x18,x21,x22,x26,x31,x33,x34] [] sub18_32 (by decide +kernel)
  theorem end18_32_141 : Remainder graph18_32.1 s18_32_141 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x3,x11,x13,x16,x21,x22,x26] [] sub18_32 (by decide +kernel)
  theorem end18_32_142 : Remainder graph18_32.1 s18_32_142 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x13,x16,x18,x21,x23,x26,x31,x33,x38,x40,x41,x46,x60] [941398172013098161783601579163692, 946151871999683390547705184125030] sub18_32 (by decide +kernel)
  theorem end18_32_143 : Remainder graph18_32.1 s18_32_143 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x11,x13,x16,x18,x21,x23,x26,x31] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_144 : Remainder graph18_32.1 s18_32_144 18 reps18_32 :=
    close reps18_32 [x9,x0,x1,x2,x3,x12,x13,x16,x18,x21,x22,x23,x40,x47,x56] [941398171995389287472824303484982] sub18_32 (by decide +kernel)
  theorem end18_32_145 : Remainder graph18_32.1 s18_32_145 18 reps18_32 :=
    close reps18_32 [x9,x0,x1,x2,x3,x12,x13,x16,x18,x21,x22,x23,x33,x41,x46,x56,x60] [945985988017189890036685686571138, 941398171995389287472824303484991] sub18_32 (by decide +kernel)
  theorem end18_32_146 : Remainder graph18_32.1 s18_32_146 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x12,x13,x18,x21,x22,x23] [] sub18_32 (by decide +kernel)
  theorem end18_32_147 : Remainder graph18_32.1 s18_32_147 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x4,x12,x13,x16,x18,x21,x23,x40,x46,x60] [941232288048313535583343314075800] sub18_32 (by decide +kernel)
  theorem end18_32_148 : Remainder graph18_32.1 s18_32_148 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x3,x12,x13,x16,x18,x21,x22] [] sub18_32 (by decide +kernel)
  theorem end18_32_149 : Remainder graph18_32.1 s18_32_149 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x8,x11,x13,x23] [] sub18_32 (by decide +kernel)
  theorem end18_32_150 : Remainder graph18_32.1 s18_32_150 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x8,x11,x12,x13] [] sub18_32 (by decide +kernel)
  theorem end18_32_151 : Remainder graph18_32.1 s18_32_151 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_152 : Remainder graph18_32.1 s18_32_152 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x12,x13,x16] [] sub18_32 (by decide +kernel)
  theorem end18_32_153 : Remainder graph18_32.1 s18_32_153 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12,x13,x23,x31] [] sub18_32 (by decide +kernel)
  theorem end18_32_154 : Remainder graph18_32.1 s18_32_154 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12] [] sub18_32 (by decide +kernel)
  theorem end18_32_155 : Remainder graph18_32.1 s18_32_155 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x12,x13,x16,x21,x22,x23,x31,x33,x38,x41,x46,x56,x60] [945985988017189890036685686571151, 941398171995389287472824303485045] sub18_32 (by decide +kernel)
  theorem end18_32_156 : Remainder graph18_32.1 s18_32_156 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x12,x23,x31] [] sub18_32 (by decide +kernel)
  theorem end18_32_157 : Remainder graph18_32.1 s18_32_157 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x8,x11,x12,x13,x23,x31] [] sub18_32 (by decide +kernel)
  theorem end18_32_158 : Remainder graph18_32.1 s18_32_158 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x12,x13,x16,x23,x31,x34,x38,x56] [946151871981974516236943951659158] sub18_32 (by decide +kernel)
  theorem end18_32_159 : Remainder graph18_32.1 s18_32_159 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x8,x11,x13] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_160 : Remainder graph18_32.1 s18_32_160 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x12,x13] [] sub18_32 (by decide +kernel)
  theorem end18_32_161 : Remainder graph18_32.1 s18_32_161 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x8,x11,x12] [] sub18_32 (by decide +kernel)
  theorem end18_32_162 : Remainder graph18_32.1 s18_32_162 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x12,x18] [] sub18_32 (by decide +kernel)
  theorem end18_32_163 : Remainder graph18_32.1 s18_32_163 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x8,x11,x12,x16,x18,x21,x22,x23,x31,x38,x40,x47,x56,x60] [941232288048313535583343314075816, 946151867466211566992829672849492] sub18_32 (by decide +kernel)
  theorem end18_32_164 : Remainder graph18_32.1 s18_32_164 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x8,x11,x12,x16,x23] [] sub18_32 (by decide +kernel)
  theorem end18_32_165 : Remainder graph18_32.1 s18_32_165 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x12,x18,x23,x31] [] sub18_32 (by decide +kernel)
  theorem end18_32_166 : Remainder graph18_32.1 s18_32_166 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11] [] sub18_32 (by decide +kernel)
  theorem end18_32_167 : Remainder graph18_32.1 s18_32_167 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x13,x16,x18,x21,x22,x31,x47,x56] [946151867466211566992829672849488] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_168 : Remainder graph18_32.1 s18_32_168 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x13,x16,x23] [] sub18_32 (by decide +kernel)
  theorem end18_32_169 : Remainder graph18_32.1 s18_32_169 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x11,x13,x18] [] sub18_32 (by decide +kernel)
  theorem end18_32_170 : Remainder graph18_32.1 s18_32_170 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x12,x13,x18] [] sub18_32 (by decide +kernel)
  theorem end18_32_171 : Remainder graph18_32.1 s18_32_171 18 reps18_32 :=
    close reps18_32 [x2,x0,x1,x3,x8,x12,x13,x16,x18,x21,x22,x23,x26,x31,x33,x38,x47,x56] [946151871981974516236943951659118, 946151867448502692682068440383569] sub18_32 (by decide +kernel)
  theorem end18_32_172 : Remainder graph18_32.1 s18_32_172 18 reps18_32 :=
    close reps18_32 [x3,x0,x1,x2,x8,x12,x13,x16,x18,x22,x23,x26,x31,x40,x47] [941398172013098161783601579163790] sub18_32 (by decide +kernel)
  theorem end18_32_173 : Remainder graph18_32.1 s18_32_173 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x3,x12,x13] [] sub18_32 (by decide +kernel)
  theorem end18_32_174 : Remainder graph18_32.1 s18_32_174 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x3,x12,x13,x18] [] sub18_32 (by decide +kernel)
  theorem end18_32_175 : Remainder graph18_32.1 s18_32_175 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x8,x11,x12,x13,x16,x21,x22,x33,x38,x46,x47,x56,x60] [946151867466211566992829672849546, 941232283514841712028483846013066] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_176 : Remainder graph18_32.1 s18_32_176 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x8,x11,x12,x13,x16,x22,x23,x26,x31,x33,x34,x38,x41,x57] [946151867448502692682068440383660, 941232283497132837717706570334231, 941232283514841712028483846012952] sub18_32 (by decide +kernel)
  theorem end18_32_177 : Remainder graph18_32.1 s18_32_177 18 reps18_32 :=
    close reps18_32 [x11,x0,x1,x2,x4,x8,x12,x13,x16,x22,x23,x26,x31,x34] [] sub18_32 (by decide +kernel)
  theorem end18_32_178 : Remainder graph18_32.1 s18_32_178 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12,x13,x16,x21,x23,x31] [] sub18_32 (by decide +kernel)
  theorem end18_32_179 : Remainder graph18_32.1 s18_32_179 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12,x13,x16,x21,x22,x31,x41,x46,x56] [946151867466211566992829672849562] sub18_32 (by decide +kernel)
  theorem end18_32_180 : Remainder graph18_32.1 s18_32_180 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x8,x11,x12,x13,x16,x21,x23,x33,x34,x38,x41,x57] [941232283514841712028483846012958] sub18_32 (by decide +kernel)
  theorem end18_32_181 : Remainder graph18_32.1 s18_32_181 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x8,x11,x12,x13,x16,x21,x26,x31,x38,x40,x41,x57,x60] [946151871981974516236943951659076, 941232283497132837717706570334237] sub18_32 (by decide +kernel)
  theorem end18_32_182 : Remainder graph18_32.1 s18_32_182 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x8,x11,x12,x13,x16,x21,x26,x31] [] sub18_32 (by decide +kernel)
  theorem end18_32_183 : Remainder graph18_32.1 s18_32_183 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12,x13,x16,x22,x23,x26,x31,x33,x34,x38,x41,x46,x56] [946151867466211566992829672849561, 946151867448502692682068440383639] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_184 : Remainder graph18_32.1 s18_32_184 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x8,x11,x12,x13,x18,x21] [] sub18_32 (by decide +kernel)
  theorem end18_32_185 : Remainder graph18_32.1 s18_32_185 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x8,x11,x12,x13,x18,x21] [] sub18_32 (by decide +kernel)
  theorem end18_32_186 : Remainder graph18_32.1 s18_32_186 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x11,x12,x18,x23] [] sub18_32 (by decide +kernel)
  theorem end18_32_187 : Remainder graph18_32.1 s18_32_187 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x8,x11,x13,x16,x18,x21,x22,x31,x33,x38,x40,x60] [941232283497132837717706570334375] sub18_32 (by decide +kernel)
  theorem end18_32_188 : Remainder graph18_32.1 s18_32_188 18 reps18_32 :=
    close reps18_32 [x11,x0,x1,x2,x4,x8,x13,x16,x18,x21,x22,x31,x33,x38,x40,x41,x56,x60] [946151871999683390547705184125006, 945985988017189890036685686571172, 941232288030604661272566038397108, 941232288030604661272566038397098] sub18_32 (by decide +kernel)
  theorem end18_32_189 : Remainder graph18_32.1 s18_32_189 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x8,x11,x13,x16,x18,x21,x22,x26,x31,x33,x34,x38,x41] [941232283497132837717706570334218] sub18_32 (by decide +kernel)
  theorem end18_32_190 : Remainder graph18_32.1 s18_32_190 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x8,x12,x13,x16,x18,x21,x22] [] sub18_32 (by decide +kernel)
  theorem end18_32_191 : Remainder graph18_32.1 s18_32_191 18 reps18_32 :=
    close reps18_32 [x12,x0,x1,x2,x4,x8,x13,x16,x18,x21,x22,x23,x26,x31,x33,x38,x40,x41,x56,x60] [946151871981974516236943951659087, 945985988017189890036685686571169, 941232288030604661272566038397105] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_192 : Remainder graph18_32.1 s18_32_192 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x4,x12,x13,x16,x18,x21,x22,x23,x26,x31,x33] [] sub18_32 (by decide +kernel)
  theorem end18_32_193 : Remainder graph18_32.1 s18_32_193 18 reps18_32 :=
    close reps18_32 [x8,x0,x1,x2,x4,x12,x13,x16,x18,x21,x22,x31,x34,x38,x41,x46,x56] [946151867448502692682068440383489, 946151871981974516236943951659072] sub18_32 (by decide +kernel)
  theorem end18_32_194 : Remainder graph18_32.1 s18_32_194 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x2,x8,x12,x13,x16,x18,x21,x22,x23,x26,x33,x34] [] sub18_32 (by decide +kernel)
  theorem end18_32_195 : Remainder graph18_32.1 s18_32_195 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x3,x8,x11,x12,x13,x16,x21,x22,x31,x33,x34,x38,x46,x47,x57,x60] [941232288048313535583343314075668, 941232288048313535583343314075792, 941398171995389287472824303484997] sub18_32 (by decide +kernel)
  theorem end18_32_196 : Remainder graph18_32.1 s18_32_196 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x3,x8,x11,x12,x13,x16,x21,x22,x31] [] sub18_32 (by decide +kernel)
  theorem end18_32_197 : Remainder graph18_32.1 s18_32_197 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x3,x8,x11,x12,x13,x16,x21,x23,x26,x31,x33,x34,x38,x41,x57] [941398172013098161783601579163810, 941232283514841712028483846012946] sub18_32 (by decide +kernel)
  theorem end18_32_198 : Remainder graph18_32.1 s18_32_198 18 reps18_32 :=
    close reps18_32 [x9,x0,x1,x3,x4,x11,x12,x13,x16,x21,x23,x26,x34] [] sub18_32 (by decide +kernel)
  theorem end18_32_199 : Remainder graph18_32.1 s18_32_199 18 reps18_32 :=
    close reps18_32 [x9,x0,x1,x3,x4,x11,x12,x13,x16,x21,x22,x23,x31] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_200 : Remainder graph18_32.1 s18_32_200 18 reps18_32 :=
    close reps18_32 [x9,x0,x1,x3,x4,x11,x12,x13,x16,x21,x22,x31,x34,x38,x56] [941398172013098161783601579163817] sub18_32 (by decide +kernel)
  theorem end18_32_201 : Remainder graph18_32.1 s18_32_201 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x3,x8,x11,x12,x13,x16,x21,x22,x23,x31,x33,x34,x40,x41,x46,x47,x57,x60] [941398172013098161783601579163821, 941232288048313535583343314075676, 941232288048313535583343314075764, 941232283514841712028483846012954] sub18_32 (by decide +kernel)
  theorem end18_32_202 : Remainder graph18_32.1 s18_32_202 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x3,x8,x11,x12,x13,x16,x21,x22,x26,x31,x33,x34] [] sub18_32 (by decide +kernel)
  theorem end18_32_203 : Remainder graph18_32.1 s18_32_203 18 reps18_32 :=
    close reps18_32 [x13,x0,x1,x3,x4,x8,x11,x12,x16,x21,x23,x26,x31,x33,x34,x41,x46] [946151871999683390547705184125083] sub18_32 (by decide +kernel)
  theorem end18_32_204 : Remainder graph18_32.1 s18_32_204 18 reps18_32 :=
    close reps18_32 [x9,x0,x1,x3,x4,x11,x12,x13,x18] [] sub18_32 (by decide +kernel)
  theorem end18_32_205 : Remainder graph18_32.1 s18_32_205 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x3,x8,x11,x12,x13,x18,x21,x22] [] sub18_32 (by decide +kernel)
  theorem end18_32_206 : Remainder graph18_32.1 s18_32_206 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x3,x8,x11,x12,x13,x18,x21,x26,x31,x33,x34,x38,x40,x47,x56] [946151871981974516236943951659017, 941398172013098161783601579163653] sub18_32 (by decide +kernel)
  theorem end18_32_207 : Remainder graph18_32.1 s18_32_207 18 reps18_32 :=
    close reps18_32 [x9,x0,x1,x3,x4,x11,x13,x18] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_208 : Remainder graph18_32.1 s18_32_208 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x3,x8,x11,x12,x16,x18,x21,x22,x31,x33,x34,x38,x60] [941232283497132837717706570334312] sub18_32 (by decide +kernel)
  theorem end18_32_209 : Remainder graph18_32.1 s18_32_209 18 reps18_32 :=
    close reps18_32 [x9,x0,x1,x3,x4,x11,x12,x16,x18] [] sub18_32 (by decide +kernel)
  theorem end18_32_210 : Remainder graph18_32.1 s18_32_210 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x3,x8,x11,x16,x22,x26,x31,x33,x34,x38,x40,x41,x47] [941232288048313535583343314075662, 941232283497132837717706570334219] sub18_32 (by decide +kernel)
  theorem end18_32_211 : Remainder graph18_32.1 s18_32_211 18 reps18_32 :=
    close reps18_32 [x12,x0,x1,x3,x4,x8,x13,x16,x18,x21,x22,x31,x33,x34,x38,x40,x46,x56,x60] [941398171995389287472824303485015, 945985988017189890036685686571187, 941232288030604661272566038397086, 945985988017189890036685686571128] sub18_32 (by decide +kernel)
  theorem end18_32_212 : Remainder graph18_32.1 s18_32_212 18 reps18_32 :=
    close reps18_32 [x9,x0,x1,x3,x4,x12,x13,x16,x18,x21,x22,x23,x26,x31,x34] [] sub18_32 (by decide +kernel)
  theorem end18_32_213 : Remainder graph18_32.1 s18_32_213 18 reps18_32 :=
    close reps18_32 [x9,x0,x1,x3,x4,x12,x13,x16,x18,x21,x22,x23,x26,x31,x33,x34,x38,x41,x56] [941398171995389287472824303484995] sub18_32 (by decide +kernel)
  theorem end18_32_214 : Remainder graph18_32.1 s18_32_214 18 reps18_32 :=
    close reps18_32 [x4,x0,x1,x3,x8,x12,x13,x16,x18,x21,x22,x23,x26,x31,x33,x34] [] sub18_32 (by decide +kernel)
  theorem end18_32_215 : Remainder graph18_32.1 s18_32_215 18 reps18_32 :=
    close reps18_32 [x3,x0,x2,x4,x8,x11,x12,x13,x16,x21,x22,x23,x26,x31,x34] [] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_216 : Remainder graph18_32.1 s18_32_216 18 reps18_32 :=
    close reps18_32 [x2,x0,x3,x4,x8,x11,x12,x13,x16,x21,x22,x23,x26,x33] [] sub18_32 (by decide +kernel)
  theorem end18_32_217 : Remainder graph18_32.1 s18_32_217 18 reps18_32 :=
    close reps18_32 [x2,x0,x3,x4,x8,x11,x12,x13,x16,x21,x22,x23,x26,x33,x41,x46,x56] [946151871981974516236943951659165, 941398171995389287472824303485111, 941398171995389287472824303485047] sub18_32 (by decide +kernel)
  theorem end18_32_218 : Remainder graph18_32.1 s18_32_218 18 reps18_32 :=
    close reps18_32 [x2,x0,x3,x4,x8,x11,x12,x13,x16,x21,x22,x23] [] sub18_32 (by decide +kernel)
  theorem end18_32_219 : Remainder graph18_32.1 s18_32_219 18 reps18_32 :=
    close reps18_32 [x2,x0,x3,x8,x11,x12,x13,x18] [] sub18_32 (by decide +kernel)
  theorem end18_32_220 : Remainder graph18_32.1 s18_32_220 18 reps18_32 :=
    close reps18_32 [x2,x0,x3,x4,x8,x11,x16,x21,x22,x23,x26,x33] [] sub18_32 (by decide +kernel)
  theorem end18_32_221 : Remainder graph18_32.1 s18_32_221 18 reps18_32 :=
    close reps18_32 [x3,x0,x2,x4,x8,x11,x12,x16,x22,x23,x26,x34] [] sub18_32 (by decide +kernel)
  theorem end18_32_222 : Remainder graph18_32.1 s18_32_222 18 reps18_32 :=
    close reps18_32 [x2,x0,x3,x4,x8,x11,x12,x16,x21,x22,x23] [] sub18_32 (by decide +kernel)
  theorem end18_32_223 : Remainder graph18_32.1 s18_32_223 18 reps18_32 :=
    close reps18_32 [x2,x0,x3,x4,x8,x11,x13,x16,x21,x22,x23,x26,x31,x33,x38,x41,x46,x56] [941398172013098161783601579163714, 945985983483718066481810175295554] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_224 : Remainder graph18_32.1 s18_32_224 18 reps18_32 :=
    close reps18_32 [x2,x0,x3,x4,x8,x11,x16,x21,x22,x23,x33] [] sub18_32 (by decide +kernel)
  theorem end18_32_225 : Remainder graph18_32.1 s18_32_225 18 reps18_32 :=
    close reps18_32 [x2,x1,x3,x4,x8,x11,x12,x13,x16,x18,x23,x33] [] sub18_32 (by decide +kernel)
  theorem end18_32_226 : Remainder graph18_32.1 s18_32_226 18 reps18_32 :=
    close reps18_32 [x2,x1,x3,x8,x11,x12,x13,x18] [] sub18_32 (by decide +kernel)
  theorem end18_32_227 : Remainder graph18_32.1 s18_32_227 18 reps18_32 :=
    close reps18_32 [x2,x1,x3,x4,x8,x11,x12,x13,x18] [] sub18_32 (by decide +kernel)
  theorem end18_32_228 : Remainder graph18_32.1 s18_32_228 18 reps18_32 :=
    close reps18_32 [x2,x1,x3,x4,x8,x11,x12,x13,x16,x18,x23,x31,x33] [] sub18_32 (by decide +kernel)
  theorem end18_32_229 : Remainder graph18_32.1 s18_32_229 18 reps18_32 :=
    close reps18_32 [x4,x0,x3,x1,x2,x13,x19,x11,x12,x38,x22,x30,x46,x47,x23,x56,x58,x25,x33,x61,x26,x34] [946151867448502692682068440383670, 946151867448502692682068440383666, 946151867466211566992829672849586, 946151867466211566992829672849590, 946151871999683390547705184125109, 946151871999683390547705184125104, 946151871981974516236943951659184, 946151871981974516236943951659189] sub18_32 (by decide +kernel)
  theorem end18_32_230 : Remainder graph18_32.1 s18_32_230 18 reps18_32 :=
    close reps18_32 [x41,x0,x3,x4,x1,x2,x13,x19,x11,x12,x38,x46,x23,x31,x56,x58,x25,x33,x61] [946151871999683390547705184125102, 941398172013098161783601579163771, 946151871981974516236943951659182, 941398171995389287472824303485051] sub18_32 (by decide +kernel)
  theorem end18_32_231 : Remainder graph18_32.1 s18_32_231 18 reps18_32 :=
    close reps18_32 [x41,x0,x3,x4,x1,x2,x13,x19,x11,x12,x22,x30,x46,x47,x23,x31,x56,x58,x25,x33,x61,x28,x36] [946151871999683390547705184125094, 946151867466211566992829672849583, 946151871981974516236943951659174, 946151867448502692682068440383663] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_232 : Remainder graph18_32.1 s18_32_232 18 reps18_32 :=
    close reps18_32 [x0,x3,x4,x1,x2,x13,x16,x19,x11,x38,x22,x30,x47,x23,x31,x56,x58,x25,x33,x61,x28,x36] [946151867466211566992829672849568, 946151867466211566992829672849571, 946151867448502692682068440383651, 946151867448502692682068440383648, 941398172013098161783601579163782, 941398172013098161783601579163761, 941398171995389287472824303485041, 941398171995389287472824303485062] sub18_32 (by decide +kernel)
  theorem end18_32_233 : Remainder graph18_32.1 s18_32_233 18 reps18_32 :=
    close reps18_32 [x0,x3,x4,x1,x2,x13,x16,x19,x11,x41,x22,x30,x46,x47,x58,x25,x33,x61,x28,x36] [946151867466211566992829672849567, 946151867448502692682068440383647, 941398172013098161783601579163783, 941398171995389287472824303485063] sub18_32 (by decide +kernel)
  theorem end18_32_234 : Remainder graph18_32.1 s18_32_234 18 reps18_32 :=
    close reps18_32 [x46,x0,x3,x4,x1,x2,x16,x19,x11,x12,x38,x41,x22,x30,x23,x31,x56,x61,x26,x34,x28,x36] [946151871981974516236943951659119, 946151867448502692682068440383633, 946151871999683390547705184125039, 946151867466211566992829672849553] sub18_32 (by decide +kernel)
  theorem end18_32_235 : Remainder graph18_32.1 s18_32_235 18 reps18_32 :=
    close reps18_32 [x0,x3,x4,x1,x2,x16,x19,x11,x12,x38,x41,x22,x30,x47,x23,x31,x56,x58,x25,x33,x61,x28,x36] [946151871999683390547705184125033, 945985983483718066481810175295577, 946151867448502692682068440383612, 945985983501426940792571407761496, 946151867466211566992829672849532, 945985983483718066481810175295576, 946151871981974516236943951659113, 945985983501426940792571407761497] sub18_32 (by decide +kernel)
  theorem end18_32_236 : Remainder graph18_32.1 s18_32_236 18 reps18_32 :=
    close reps18_32 [x46,x0,x3,x4,x1,x2,x16,x19,x11,x12,x38,x41,x22,x30,x47,x58,x61,x26,x34] [946151871981974516236943951659111, 946151867448502692682068440383606, 946151871999683390547705184125031, 946151867466211566992829672849526] sub18_32 (by decide +kernel)
  theorem end18_32_237 : Remainder graph18_32.1 s18_32_237 18 reps18_32 :=
    close reps18_32 [x9,x0,x3,x4,x13,x16,x11,x12,x38,x22,x30,x47,x23,x31,x56,x58,x25,x33,x61] [945985983501426940792571407761445, 941398171995389287472824303484990, 945985983483718066481810175295525, 941398172013098161783601579163710] sub18_32 (by decide +kernel)
  theorem end18_32_238 : Remainder graph18_32.1 s18_32_238 18 reps18_32 :=
    close reps18_32 [x4,x0,x3,x9,x16,x11,x12,x41,x22,x30,x46,x47,x58,x61] [941398172013098161783601579163699, 941398172013098161783601579163694, 941398171995389287472824303484974, 941398171995389287472824303484979] sub18_32 (by decide +kernel)
  theorem end18_32_239 : Remainder graph18_32.1 s18_32_239 18 reps18_32 :=
    close reps18_32 [x0,x3,x4,x9,x1,x16,x19,x11,x12,x38,x41,x22,x30,x46,x23,x31,x56,x61,x28,x36] [946151871999683390547705184125019, 946151871981974516236943951659099, 945985988017189890036685686571030, 945985988034898764347446919036950] sub18_32 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_32_240 : Remainder graph18_32.1 s18_32_240 18 reps18_32 :=
    close reps18_32 [x16,x0,x3,x9,x1,x2,x13,x11,x12,x38,x22,x30,x46,x47,x23,x31,x56,x58,x61,x26,x34,x28,x36] [946151871981974516236943951659067, 941398172013098161783601579163675, 946151871999683390547705184124987, 941398171995389287472824303484955] sub18_32 (by decide +kernel)
  theorem end18_32_241 : Remainder graph18_32.1 s18_32_241 18 reps18_32 :=
    close reps18_32 [x3,x0,x9,x1,x2,x13,x16,x11,x12,x38,x41,x22,x46,x47,x23,x31,x58,x61,x26,x34] [941398171995389287472824303485014, 941398172013098161783601579163734, 941398172013098161783601579163667, 941398171995389287472824303484947] sub18_32 (by decide +kernel)
  theorem end18_32_242 : Remainder graph18_32.1 s18_32_242 18 reps18_32 :=
    close reps18_32 [x9,x0,x3,x1,x2,x13,x19,x11,x12,x38,x22,x30,x46,x47,x23,x56,x58,x25,x33,x61,x26,x34] [941232283497132837717706570334220, 941232283514841712028483846012941, 941232283497132837717706570334221, 941232283514841712028483846012940, 941398171995389287472824303484941, 941398171995389287472824303484940, 941398172013098161783601579163660, 941398172013098161783601579163661] sub18_32 (by decide +kernel)
  theorem end18_32_243 : Remainder graph18_32.1 s18_32_243 18 reps18_32 :=
    close reps18_32 [x61,x0,x3,x9,x1,x2,x16,x19,x11,x12,x38,x41,x22,x30,x46,x47,x58,x25,x33] [946151871999683390547705184124993, 945985983483718066481810175295492, 946151871981974516236943951659073, 945985983501426940792571407761412] sub18_32 (by decide +kernel)
  theorem end18_32_244 : Remainder graph18_32.1 s18_32_244 18 reps18_32 :=
    close reps18_32 [x16,x0,x4,x9,x13,x38,x41,x46,x56,x26,x34,x28,x36] [946151867448502692682068440383573, 946151867466211566992829672849433, 946151867466211566992829672849493, 946151867448502692682068440383513] sub18_32 (by decide +kernel)
  theorem end18_32_245 : Remainder graph18_32.1 s18_32_245 18 reps18_32 :=
    close reps18_32 [x4,x0,x9,x13,x16,x38,x41,x22,x30,x46,x58,x61,x26,x34] [946151867448502692682068440383549, 946151867466211566992829672849439, 946151867466211566992829672849469, 946151867448502692682068440383519] sub18_32 (by decide +kernel)
  theorem end18_32_246 : Remainder graph18_32.1 s18_32_246 18 reps18_32 :=
    close reps18_32 [x4,x0,x9,x1,x2,x13,x19,x11,x12,x38,x41,x46,x56,x58,x25,x33,x61,x26,x34] [946151867466211566992829672849423, 945985988034898764347446919036943, 946151867448502692682068440383503, 945985988017189890036685686571023] sub18_32 (by decide +kernel)
  theorem end18_32_247 : Remainder graph18_32.1 s18_32_247 18 reps18_32 :=
    close reps18_32 [x9,x3,x4,x13,x16,x19,x11,x12,x41,x46,x47,x58,x25,x33,x61] [946151871981974516236943951659014, 946151867448502692682068440383495, 946151871999683390547705184124934, 946151867466211566992829672849415] sub18_32 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_32_0 : Remainder graph18_32.1 s18_32_248 18 reps18_32 := by
    apply branch18_32_0
    unfold kids18_32_0
    exact List.forall_mem_cons.mpr ⟨end18_32_0,List.forall_mem_cons.mpr ⟨end18_32_1,List.forall_mem_cons.mpr ⟨end18_32_2,List.forall_mem_cons.mpr ⟨end18_32_3,List.forall_mem_cons.mpr ⟨end18_32_4,List.forall_mem_cons.mpr ⟨end18_32_5,List.forall_mem_cons.mpr ⟨end18_32_6,List.forall_mem_cons.mpr ⟨end18_32_7,List.forall_mem_cons.mpr ⟨end18_32_8,List.forall_mem_cons.mpr ⟨end18_32_9,List.forall_mem_cons.mpr ⟨end18_32_10,List.forall_mem_cons.mpr ⟨end18_32_11,List.forall_mem_cons.mpr ⟨end18_32_12,List.forall_mem_cons.mpr ⟨end18_32_13,List.forall_mem_cons.mpr ⟨end18_32_14,List.forall_mem_cons.mpr ⟨end18_32_15,List.forall_mem_cons.mpr ⟨end18_32_16,List.forall_mem_cons.mpr ⟨end18_32_17,List.forall_mem_cons.mpr ⟨end18_32_18,List.forall_mem_cons.mpr ⟨end18_32_19,List.forall_mem_cons.mpr ⟨end18_32_20,List.forall_mem_cons.mpr ⟨end18_32_21,List.forall_mem_cons.mpr ⟨end18_32_22,List.forall_mem_cons.mpr ⟨end18_32_23,List.forall_mem_cons.mpr ⟨end18_32_24,List.forall_mem_cons.mpr ⟨end18_32_25,List.forall_mem_cons.mpr ⟨end18_32_26,List.forall_mem_cons.mpr ⟨end18_32_27,List.forall_mem_cons.mpr ⟨end18_32_28,List.forall_mem_cons.mpr ⟨end18_32_29,List.forall_mem_cons.mpr ⟨end18_32_30,List.forall_mem_cons.mpr ⟨end18_32_31,List.forall_mem_cons.mpr ⟨end18_32_32,List.forall_mem_cons.mpr ⟨end18_32_33,List.forall_mem_cons.mpr ⟨end18_32_34,List.forall_mem_cons.mpr ⟨end18_32_35,List.forall_mem_cons.mpr ⟨end18_32_36,List.forall_mem_cons.mpr ⟨end18_32_37,List.forall_mem_cons.mpr ⟨end18_32_38,List.forall_mem_cons.mpr ⟨end18_32_39,List.forall_mem_cons.mpr ⟨end18_32_40,List.forall_mem_cons.mpr ⟨end18_32_41,List.forall_mem_cons.mpr ⟨end18_32_42,List.forall_mem_cons.mpr ⟨end18_32_43,List.forall_mem_cons.mpr ⟨end18_32_44,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_32_1 : Remainder graph18_32.1 s18_32_249 18 reps18_32 := by
    apply branch18_32_1
    unfold kids18_32_1
    exact List.forall_mem_cons.mpr ⟨end18_32_45,List.forall_mem_cons.mpr ⟨end18_32_46,List.forall_mem_cons.mpr ⟨end18_32_47,List.forall_mem_cons.mpr ⟨end18_32_48,List.forall_mem_cons.mpr ⟨end18_32_49,List.forall_mem_cons.mpr ⟨end18_32_50,List.forall_mem_cons.mpr ⟨end18_32_51,List.forall_mem_cons.mpr ⟨end18_32_52,List.forall_mem_cons.mpr ⟨end18_32_53,List.forall_mem_cons.mpr ⟨end18_32_54,List.forall_mem_cons.mpr ⟨end18_32_55,List.forall_mem_cons.mpr ⟨end18_32_56,List.forall_mem_cons.mpr ⟨end18_32_57,List.forall_mem_cons.mpr ⟨end18_32_58,List.forall_mem_cons.mpr ⟨end18_32_59,List.forall_mem_cons.mpr ⟨end18_32_60,List.forall_mem_cons.mpr ⟨end18_32_61,List.forall_mem_cons.mpr ⟨end18_32_62,List.forall_mem_cons.mpr ⟨end18_32_63,List.forall_mem_cons.mpr ⟨end18_32_64,List.forall_mem_cons.mpr ⟨end18_32_65,List.forall_mem_cons.mpr ⟨end18_32_66,List.forall_mem_cons.mpr ⟨end18_32_67,List.forall_mem_cons.mpr ⟨end18_32_68,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_32_2 : Remainder graph18_32.1 s18_32_250 18 reps18_32 := by
    apply branch18_32_2
    unfold kids18_32_2
    exact List.forall_mem_cons.mpr ⟨end18_32_69,List.forall_mem_cons.mpr ⟨end18_32_70,List.forall_mem_cons.mpr ⟨end18_32_71,List.forall_mem_cons.mpr ⟨end18_32_72,List.forall_mem_cons.mpr ⟨end18_32_73,List.forall_mem_cons.mpr ⟨end18_32_74,List.forall_mem_cons.mpr ⟨end18_32_75,List.forall_mem_cons.mpr ⟨end18_32_76,List.forall_mem_cons.mpr ⟨end18_32_77,List.forall_mem_cons.mpr ⟨end18_32_78,List.forall_mem_cons.mpr ⟨end18_32_79,List.forall_mem_cons.mpr ⟨end18_32_80,List.forall_mem_cons.mpr ⟨end18_32_81,List.forall_mem_cons.mpr ⟨end18_32_82,List.forall_mem_cons.mpr ⟨end18_32_83,List.forall_mem_cons.mpr ⟨end18_32_84,List.forall_mem_cons.mpr ⟨end18_32_85,List.forall_mem_cons.mpr ⟨end18_32_86,List.forall_mem_cons.mpr ⟨end18_32_87,List.forall_mem_cons.mpr ⟨end18_32_88,List.forall_mem_cons.mpr ⟨end18_32_89,List.forall_mem_cons.mpr ⟨end18_32_90,List.forall_mem_cons.mpr ⟨end18_32_91,List.forall_mem_cons.mpr ⟨end18_32_92,List.forall_mem_cons.mpr ⟨end18_32_93,List.forall_mem_cons.mpr ⟨end18_32_94,List.forall_mem_cons.mpr ⟨end18_32_95,List.forall_mem_cons.mpr ⟨end18_32_96,List.forall_mem_cons.mpr ⟨end18_32_97,List.forall_mem_cons.mpr ⟨end18_32_98,List.forall_mem_cons.mpr ⟨end18_32_99,List.forall_mem_cons.mpr ⟨end18_32_100,List.forall_mem_cons.mpr ⟨end18_32_101,List.forall_mem_cons.mpr ⟨end18_32_102,List.forall_mem_cons.mpr ⟨end18_32_103,List.forall_mem_cons.mpr ⟨end18_32_104,List.forall_mem_cons.mpr ⟨end18_32_105,List.forall_mem_cons.mpr ⟨end18_32_106,List.forall_mem_cons.mpr ⟨end18_32_107,List.forall_mem_cons.mpr ⟨end18_32_108,List.forall_mem_cons.mpr ⟨end18_32_109,List.forall_mem_cons.mpr ⟨end18_32_110,List.forall_mem_cons.mpr ⟨end18_32_111,List.forall_mem_cons.mpr ⟨end18_32_112,List.forall_mem_cons.mpr ⟨end18_32_113,List.forall_mem_cons.mpr ⟨end18_32_114,List.forall_mem_cons.mpr ⟨end18_32_115,List.forall_mem_cons.mpr ⟨end18_32_116,List.forall_mem_cons.mpr ⟨end18_32_117,List.forall_mem_cons.mpr ⟨end18_32_118,List.forall_mem_cons.mpr ⟨end18_32_119,List.forall_mem_cons.mpr ⟨end18_32_120,List.forall_mem_cons.mpr ⟨end18_32_121,List.forall_mem_cons.mpr ⟨end18_32_122,List.forall_mem_cons.mpr ⟨end18_32_123,List.forall_mem_cons.mpr ⟨end18_32_124,List.forall_mem_cons.mpr ⟨end18_32_125,List.forall_mem_cons.mpr ⟨end18_32_126,List.forall_mem_cons.mpr ⟨end18_32_127,List.forall_mem_cons.mpr ⟨end18_32_128,List.forall_mem_cons.mpr ⟨end18_32_129,List.forall_mem_cons.mpr ⟨end18_32_130,List.forall_mem_cons.mpr ⟨end18_32_131,List.forall_mem_cons.mpr ⟨end18_32_132,List.forall_mem_cons.mpr ⟨end18_32_133,List.forall_mem_cons.mpr ⟨end18_32_134,List.forall_mem_cons.mpr ⟨end18_32_135,List.forall_mem_cons.mpr ⟨end18_32_136,List.forall_mem_cons.mpr ⟨end18_32_137,List.forall_mem_cons.mpr ⟨end18_32_138,List.forall_mem_cons.mpr ⟨end18_32_139,List.forall_mem_cons.mpr ⟨end18_32_140,List.forall_mem_cons.mpr ⟨end18_32_141,List.forall_mem_cons.mpr ⟨end18_32_142,List.forall_mem_cons.mpr ⟨end18_32_143,List.forall_mem_cons.mpr ⟨end18_32_144,List.forall_mem_cons.mpr ⟨end18_32_145,List.forall_mem_cons.mpr ⟨end18_32_146,List.forall_mem_cons.mpr ⟨end18_32_147,List.forall_mem_cons.mpr ⟨end18_32_148,List.forall_mem_cons.mpr ⟨end18_32_149,List.forall_mem_cons.mpr ⟨end18_32_150,List.forall_mem_cons.mpr ⟨end18_32_151,List.forall_mem_cons.mpr ⟨end18_32_152,List.forall_mem_cons.mpr ⟨end18_32_153,List.forall_mem_cons.mpr ⟨end18_32_154,List.forall_mem_cons.mpr ⟨end18_32_155,List.forall_mem_cons.mpr ⟨end18_32_156,List.forall_mem_cons.mpr ⟨end18_32_157,List.forall_mem_cons.mpr ⟨end18_32_158,List.forall_mem_cons.mpr ⟨end18_32_159,List.forall_mem_cons.mpr ⟨end18_32_160,List.forall_mem_cons.mpr ⟨end18_32_161,List.forall_mem_cons.mpr ⟨end18_32_162,List.forall_mem_cons.mpr ⟨end18_32_163,List.forall_mem_cons.mpr ⟨end18_32_164,List.forall_mem_cons.mpr ⟨end18_32_165,List.forall_mem_cons.mpr ⟨end18_32_166,List.forall_mem_cons.mpr ⟨end18_32_167,List.forall_mem_cons.mpr ⟨end18_32_168,List.forall_mem_cons.mpr ⟨end18_32_169,List.forall_mem_cons.mpr ⟨end18_32_170,List.forall_mem_cons.mpr ⟨end18_32_171,List.forall_mem_cons.mpr ⟨end18_32_172,List.forall_mem_cons.mpr ⟨end18_32_173,List.forall_mem_cons.mpr ⟨end18_32_174,List.forall_mem_cons.mpr ⟨end18_32_175,List.forall_mem_cons.mpr ⟨end18_32_176,List.forall_mem_cons.mpr ⟨end18_32_177,List.forall_mem_cons.mpr ⟨end18_32_178,List.forall_mem_cons.mpr ⟨end18_32_179,List.forall_mem_cons.mpr ⟨end18_32_180,List.forall_mem_cons.mpr ⟨end18_32_181,List.forall_mem_cons.mpr ⟨end18_32_182,List.forall_mem_cons.mpr ⟨end18_32_183,List.forall_mem_cons.mpr ⟨end18_32_184,List.forall_mem_cons.mpr ⟨end18_32_185,List.forall_mem_cons.mpr ⟨end18_32_186,List.forall_mem_cons.mpr ⟨end18_32_187,List.forall_mem_cons.mpr ⟨end18_32_188,List.forall_mem_cons.mpr ⟨end18_32_189,List.forall_mem_cons.mpr ⟨end18_32_190,List.forall_mem_cons.mpr ⟨end18_32_191,List.forall_mem_cons.mpr ⟨end18_32_192,List.forall_mem_cons.mpr ⟨end18_32_193,List.forall_mem_cons.mpr ⟨end18_32_194,List.forall_mem_cons.mpr ⟨end18_32_195,List.forall_mem_cons.mpr ⟨end18_32_196,List.forall_mem_cons.mpr ⟨end18_32_197,List.forall_mem_cons.mpr ⟨end18_32_198,List.forall_mem_cons.mpr ⟨end18_32_199,List.forall_mem_cons.mpr ⟨end18_32_200,List.forall_mem_cons.mpr ⟨end18_32_201,List.forall_mem_cons.mpr ⟨end18_32_202,List.forall_mem_cons.mpr ⟨end18_32_203,List.forall_mem_cons.mpr ⟨end18_32_204,List.forall_mem_cons.mpr ⟨end18_32_205,List.forall_mem_cons.mpr ⟨end18_32_206,List.forall_mem_cons.mpr ⟨end18_32_207,List.forall_mem_cons.mpr ⟨end18_32_208,List.forall_mem_cons.mpr ⟨end18_32_209,List.forall_mem_cons.mpr ⟨end18_32_210,List.forall_mem_cons.mpr ⟨end18_32_211,List.forall_mem_cons.mpr ⟨end18_32_212,List.forall_mem_cons.mpr ⟨end18_32_213,List.forall_mem_cons.mpr ⟨end18_32_214,List.forall_mem_cons.mpr ⟨end18_32_215,List.forall_mem_cons.mpr ⟨end18_32_216,List.forall_mem_cons.mpr ⟨end18_32_217,List.forall_mem_cons.mpr ⟨end18_32_218,List.forall_mem_cons.mpr ⟨end18_32_219,List.forall_mem_cons.mpr ⟨end18_32_220,List.forall_mem_cons.mpr ⟨end18_32_221,List.forall_mem_cons.mpr ⟨end18_32_222,List.forall_mem_cons.mpr ⟨end18_32_223,List.forall_mem_cons.mpr ⟨end18_32_224,List.forall_mem_cons.mpr ⟨end18_32_225,List.forall_mem_cons.mpr ⟨end18_32_226,List.forall_mem_cons.mpr ⟨end18_32_227,List.forall_mem_cons.mpr ⟨end18_32_228,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_32_3 : Remainder graph18_32.1 s18_32_251 18 reps18_32 := by
    apply branch18_32_3
    unfold kids18_32_3
    exact List.forall_mem_cons.mpr ⟨end18_32_229,List.forall_mem_cons.mpr ⟨end18_32_230,List.forall_mem_cons.mpr ⟨end18_32_231,List.forall_mem_cons.mpr ⟨end18_32_232,List.forall_mem_cons.mpr ⟨end18_32_233,List.forall_mem_cons.mpr ⟨end18_32_234,List.forall_mem_cons.mpr ⟨end18_32_235,List.forall_mem_cons.mpr ⟨end18_32_236,List.forall_mem_cons.mpr ⟨end18_32_237,List.forall_mem_cons.mpr ⟨end18_32_238,List.forall_mem_cons.mpr ⟨end18_32_239,List.forall_mem_cons.mpr ⟨end18_32_240,List.forall_mem_cons.mpr ⟨end18_32_241,List.forall_mem_cons.mpr ⟨end18_32_242,List.forall_mem_cons.mpr ⟨end18_32_243,List.forall_mem_cons.mpr ⟨end18_32_244,List.forall_mem_cons.mpr ⟨end18_32_245,List.forall_mem_cons.mpr ⟨end18_32_246,List.forall_mem_cons.mpr ⟨end18_32_247,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_32_4 : Remainder graph18_32.1 s18_32_252 18 reps18_32 := by
    apply branch18_32_4
    unfold kids18_32_4
    exact List.forall_mem_cons.mpr ⟨joined18_32_0,List.forall_mem_cons.mpr ⟨joined18_32_1,List.forall_mem_cons.mpr ⟨joined18_32_2,List.forall_mem_cons.mpr ⟨joined18_32_3,(by simp)⟩⟩⟩⟩
end
theorem checked18_32 : Pack.Checked graph18_32.1 18 reps18_32 :=
  Orchard.Stage.finish joined18_32_4
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_32LLL : passes 18 (((reps18_32.take 92).take 46).take 23) = true := by decide +kernel
  private theorem good18_32LLR : passes 18 (((reps18_32.take 92).take 46).drop 23) = true := by decide +kernel
  private theorem good18_32LL : passes 18 ((reps18_32.take 92).take 46) = true := divide 23 good18_32LLL good18_32LLR
  private theorem good18_32LRL : passes 18 (((reps18_32.take 92).drop 46).take 23) = true := by decide +kernel
  private theorem good18_32LRR : passes 18 (((reps18_32.take 92).drop 46).drop 23) = true := by decide +kernel
  private theorem good18_32LR : passes 18 ((reps18_32.take 92).drop 46) = true := divide 23 good18_32LRL good18_32LRR
  private theorem good18_32L : passes 18 (reps18_32.take 92) = true := divide 46 good18_32LL good18_32LR
  private theorem good18_32RLL : passes 18 (((reps18_32.drop 92).take 46).take 23) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_32RLR : passes 18 (((reps18_32.drop 92).take 46).drop 23) = true := by decide +kernel
  private theorem good18_32RL : passes 18 ((reps18_32.drop 92).take 46) = true := divide 23 good18_32RLL good18_32RLR
  private theorem good18_32RRL : passes 18 (((reps18_32.drop 92).drop 46).take 23) = true := by decide +kernel
  private theorem good18_32RRR : passes 18 (((reps18_32.drop 92).drop 46).drop 23) = true := by decide +kernel
  private theorem good18_32RR : passes 18 ((reps18_32.drop 92).drop 46) = true := divide 23 good18_32RRL good18_32RRR
  private theorem good18_32R : passes 18 (reps18_32.drop 92) = true := divide 46 good18_32RL good18_32RR
  private theorem good18_32 : passes 18 reps18_32 = true := divide 92 good18_32L good18_32R
end
theorem valid18_32 : ∀ k ∈ reps18_32, Packing (Keys.row 18 k) := sound good18_32
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_32 : List Nat := []
def set18_32_0 : List Pair := (Classify.Pack.Term.reps18_32.drop 0).zip [.s 0x802000800000010005400040011000b00110210030302030305100001020039011e000a,.s 0x908030005025400140005002300200001060000130203020008180003000108810c5a,.a 0xa03129014882635024562375bb1734f74601364536451 0xa0040192 7 [0x111c0a0501b1001060190c05820006579,0x210c0202020040240000469a],.s 0x6000100000001000001070012000a011300000000020b010c1009010b1009010c0a0a,.s 0x3000100010000000500030002010a0012030000060004031e1018010b000900010c0c,.s 0x30007000406050000012200230120000005180112001200001819001a080811010a0c,.a 0xa03179014583546024565b172b2347f73601263426341 0x180020000 168 [0x91040081e1810de08094782012200000528a,0x431040163c1000269a,0x1ed020012800002789],.s 0x30002000c000c0001050404060110003205010020040303010115040300290189120a]
def set18_32_8 : List Pair := (Classify.Pack.Term.reps18_32.drop 8).zip [.a 0xa031290147823460264524b57b1735f73601345634561 0x60040192 7 [0x14300c2024000810004589,0x1430082000269a],.s 0x4000602000003000a002102270006050600010300001400010009080102410018,.s 0x10a0240000c06050001010500090008047804050305084404980103005006a9232c,.a 0xa0317905148354601624625737b245f4b301235b235b1 0xc0000162 30 [0x270605008034080540000428a,0x9e080880000269a,0x260803000002789],.s 0x1002440000000500000004000000030409080000010303052a0800001000010069,.s 0x5000000050003000600030003040100030000030300130000010001000401,.s 0x600030004002403000029022b0011030405020011033108010401080101330508,.s 0x500020009010500000003053200220102000103240403039b08110020100101910160]
def set18_32_16 : List Pair := (Classify.Pack.Term.reps18_32.drop 16).zip [.a 0xa031990547823450162463475f4b10b27351253725371 0x20000164 1 [0xc0000126a,0x80000178a],.s 0x604000004000400030028004100030a08010100030701010100030040013a010c,.a 0xa0319905488235660134f02414b157b27351253725371 0x40040000 2 [0xc20001679,0x100000178a],.s 0x600060000000400010001002b00010053121001010203000300030003114000ba0100,.s 0x140009000c09000005002900000001030000000203001200050c00000001830505,.a 0xa031990547825340162467345715b2f5b301234b234b1 0x40060164 1 [0x6200c3000226a,0x1c00001689,0x83000178a],.s 0x50000000300080009040400120001000300050002000300a3045404011001012a0208,.s 0x24000200000200120900190000000010400009010100000001045a000210410202016c]
def set18_32_24 : List Pair := (Classify.Pack.Term.reps18_32.drop 24).zip [.a 0xa0319905488253660145f0241571b37b2341234b234b1 0x20040000 4 [0xc0000126a,0x81000178a],.a 0xa0319905488253660145f02414b173b23571273527351 0x40000163 20 [0x1800001679,0xc0000178a],.s 0x2800101241100800280003100208000003001000000003030115110001002001300468,.s 0x1200480008000109060402080300010448000102000003102b0401002001b80003,.s 0xa0000004900090003000000000003004004020003012309030403014000220202,.s 0x60000000c06050009000500090009065800000300000006d90000080002000101,.s 0x10101020000020000010000000101080000004800480161000000190030003102030941,.s 0x5000a0003004d000806060833000b005000050403000301a00d350402014101190200]
def set18_32_32 : List Pair := (Classify.Pack.Term.reps18_32.drop 32).zip [.a 0xa061390516012341457b7368562584f5b302384b384b2 0x60020125 14 [0x20402430341000327a,0x3400001479,0x200000189a],.s 0xa0000000800090002000203000800001a0000060200060100000200000116024d,.s 0x2000000010203000400040066000001000002010200080100000a01a805ce,.s 0x103080008000a00030201010000020814004a0028000a00020138013204220136088b,.s 0xc04090049010800230011010006060010100003020016180810280422002000181891,.s 0x600030000000a003a00060002017a00020304000401040108010202020024048a,.s 0x200470011021006090003090802700002044e000204000036012009120118080810df,.a 0xa06139051683657625747b123b2435f51400123412340 0x20040126 1 [0x3080c10002489,0xc0000179a]]
def set18_32_40 : List Pair := (Classify.Pack.Term.reps18_32.drop 40).zip [.a 0xa0613905168365767245714b3b1524f52300123412340 0xc0040000 7 [0xa0603308088080340000428a,0x140c08e100981000379a],.s 0x30109022100020402000000040102001c042400040108000000000028039a008e,.s 0x1004700100211050b0000090200000100044e04080236000000300910001a09361155,.s 0x30109000300020402000000060100001a002c000c0100000000000420039a0005,.s 0x1000a0002000205000006050401060010010001080008000400100008031609c3,.s 0x600000302030003020021002800160022212800120310011001120100000201a80586,.s 0x202000a00030009020000040220002400000000060200020002000005280002008e,.s 0x90003024901030003030100220002100c0008040a04560002007601080452003000c7]
def set18_32_48 : List Pair := (Classify.Pack.Term.reps18_32.drop 48).zip [.s 0x2200010000010100000003110a001a00000010000200000002017e100000080004044a,.s 0x208000a01310002000305060006082e0000000001000100011600000018018c0701,.s 0x102000201010002000200060006002e0100000201020100012e0002001a01b80300,.s 0x50003000b00010002001000020606002a100000040024015801020002040201b8018d,.s 0x1004200000101080100000800010000001110000200000002003e003200080004040e,.s 0x30041000000010002000009520012000001080104000000740104090a00400012284e,.a 0xa0619905468264561573714b5f5230b13240123412340 0x200006a8 1 [0xc1000127a,0x80000138a],.s 0xa000000080002030300020012040600080000050400120100000200000116044d]
def set18_32_56 : List Pair := (Classify.Pack.Term.reps18_32.drop 56).zip [.s 0x9010000490028020000030004000210420008041005320002010404280042013004cf,.s 0x301440002004108020001004000060012054005100032010601000d220000018e2148,.s 0x200030041000102010042060c0066004e0100040200060000013a032a014801820006,.a 0xa06199054882657713b4b152361435f52400123412340 0x1c0000000 343 [0x1104080220808039580000327a,0xf7908019e20802db40000338a,0x7bc04021140403be80c0329808000f400005679],.s 0x1000a0049000102030102040e00420444010004060006007a01220138044a00b80045,.s 0x30003000a000802130502000600060074000400120230000200a80212040004100080,.a 0xa06199054883657714b2b134561524f52300123412340 0xa0060127 21 [0x32040280000228a,0xa0c04c2000237a,0x140c03820002679],.s 0x5000a0000000901530450020201000400008a02060404047801000038004005880447]
def set18_32_64 : List Pair := (Classify.Pack.Term.reps18_32.drop 64).zip [.s 0x1010110004a0100030005020802000600100204000600100076002008320502016800c2,.s 0x1000206000300010206001200440230000201060004014604220102013601500982,.s 0x2010303000a01000302040b014203500502028e012e025e005000040030010601301e93,.s 0x30103000a000000020403011201300502028e002e0148005000020006002e01601795,.s 0x1000005010802030009002b0100040000040906000002700302011a0632002200480687,.s 0x20006000600000000000e0008026a00060c0c00000004032205000120020000200144,.a 0xa031990547823450124624b57b1735f73601345634561 0x20000123 1 [0xc00001689],.s 0x90003000a00000102060200000002000a0002024001aa04000006010804ca]
def set18_32_72 : List Pair := (Classify.Pack.Term.reps18_32.drop 72).zip [.s 0x100000000030009010002020002000000100220000201080010000a0008048d,.s 0x20201000002010600030040000203220002010000020210000c0022002c004021ce,.a 0xa03199054782534012462374bb1735f75601364536451 0x40000124 2 [0x80000126a,0x1400001689],.s 0x200050000020501060040030a0002050001000006001a050400060234004022c5,.a 0xa031990548823566041334b57b1725f72401204520451 0x40020000 4 [0x80000126a,0xa081400002679],.s 0x40101000004000500210002010003000300000200060208093c0010003401000346,.s 0x10400000104010000050006000600020082150000400300031205140020001011300344,.s 0x30012000600050005012800480a4a0300061401040006005204000a0200060040210a]
def set18_32_80 : List Pair := (Classify.Pack.Term.reps18_32.drop 80).zip [.a 0xa03199054882356604133475b715b2f52401204b204b1 0x400a0000 4 [0x82000126a,0x140000178a],.a 0xa03199054882356604133457b71524f5b201204b204b1 0x20040129 2 [0x3040c0000226a],.s 0x1000800010100030300000500000600000000000a003a010a0400003a00000200,.s 0x2400020001000010090019104000000100000001020000000200380002003810482141,.a 0xa03199054882536604155b374b1427f42301203720371 0x60040129 4 [0x200000178a],.a 0xa03199054882536604155347bb1423f47201203720371 0x40060129 1 [0x808100000278a],.a 0xa0319905488253660415573b4714b2f42301203b203b1 0xa0020129 42 [0x8040a40000226a,0x2400001679],.s 0x10005000401000031000003000002050200000036010e05040200003a00000389]
def set18_32_88 : List Pair := (Classify.Pack.Term.reps18_32.drop 88).zip [.s 0x6000400020025000a00000006003800060000010001000c00030003aa00000300,.a 0xa031690614012451375b7b48662534f583023b483b482 0xa0040123 7 [0x100c0442000227a,0xa1406c302e08034100b1002400006579,0xa0c02c2000289a],.s 0x100002000209020200010600060062048c0122010001000000090000ba01281713,.s 0x6000400020025020c00000102003800060000010001000904030000ba00000109,.s 0x400030511021106210003000000100002000e00020002002a182c041000001010008f,.s 0x8000400100261050800030100020600020408000204200000050a0014011c0038109a,.s 0x10000005200040a04002a08100b10000008020904000c00680000021401160030004b,.s 0x103010001010403040127010a02600100011a0126012401760006033000ae0138161f]
def set18_32_96 : List Pair := (Classify.Pack.Term.reps18_32.drop 96).zip [.s 0x1030700010100020101080102010a0100085001240030025200060030009c00380f43,.s 0x14000110111060300030902001000020104084200020132093804260024014012df,.s 0xa00020240001004030003000a0064000200140402000201000522001201340140028a,.s 0x3000202000302000900020048026e0004001e01100152030201040116003a0040268d,.s 0x300000223080100030200000600120012018800000100002600560814088e01000200,.s 0x1001000010500010000000100010000000000000a0032048c040000ba00000303,.a 0xa03199064883756714b2b153461324f35200124512450 0xe0000127 8 [0x16020200102700000328a,0x214202541025400003579,0x108201d8102800000367a],.s 0x2010000010101000200040006005a0004010e0104000800000002018a017c06c9]
def set18_32_104 : List Pair := (Classify.Pack.Term.reps18_32.drop 104).zip [.s 0x90000010800000404011103010001000000010014040408800001000800a90408,.s 0x500000000000100050006001200030003000100050000110001530000030001890200,.s 0xc0004000100090020080c00000200000503030800000000030000033902020003,.s 0x200010002000000010143030401000072000000000312010200380002003801380f4a,.s 0x300080001000700070000000000020a12001801020000080403560002022a02720406,.a 0xa091791457827457b346b152460513f52300123412340 0x20060129 1 [0x3040c0000238a],.s 0x8004800000119090303020500000201121004002600140c40000208000528018a0945,.s 0x10143000300430d0102120300040000380002002600040166002a084a006a11340987]
def set18_32_112 : List Pair := (Classify.Pack.Term.reps18_32.drop 112).zip [.s 0x101010043000105030002040201060106010000060012002a012e00400128099e0341,.s 0x20001030200020302014003260006006a010e03280156010401000002013800ba1750,.s 0x1000b03010000050e001400000100000200040112010a0002050000ac050e,.a 0xb1425a0913915468243571645f5601f62300123412340 0x80830000 2 [0x1001080040227a,0x818230822021101046100704060601c2040837b,0x3021481040268a,0x4820e410002789],.s 0x900120042000808250001100309020100004500010006002008330001038901380002,.a 0xa0916915468345660372714b5b1324f35200124512450 0x100020000 42 [0x184401ce18091080538202ac0000528a,0xc2200870c0258404041000437a,0xc2180c70807782055c00004789],.s 0x24000400021004000814060831000204030105000000030900040100010089023a016c,.s 0xa0008000800020540030200000400008a0220040004000100000a004205be1053]
def set18_32_120 : List Pair := (Classify.Pack.Term.reps18_32.drop 120).zip [.s 0x5000a0401000b00020073030206060400008c0204000004720100000a056004b80849,.s 0x1100010001080001000000010001000000000c080000320000000000ba04040303,.s 0x6000000000002000a0012000a00460012010200020000000011000000030000820088,.a 0xa091791547824577b236b134560514f52300123412340 0xe0040000 7 [0x48302c01019c201ac0000426a,0x4830124200e81000338a,0x782008c10002689],.s 0x60009050802010027000a0042000a000104030405014001270102012103a80306,.s 0x510010700040103012400020b0001020704000e0820001e0100000202b8153803ce,.s 0x140000000408000006042100020002080008000200010001000003033000aa0502,.s 0x22000000101401001211020604001208580300000000000020000000020912185e]
def set18_32_128 : List Pair := (Classify.Pack.Term.reps18_32.drop 128).zip [.s 0x20001020000080013014200040112000c0306000600060148010a027201aa0d2f,.s 0x10003090008010100100123020203060412010e00060420015c0114004a015200bc0541,.s 0x103090000021100120011060002020412011800000004003201140008007001820041,.s 0x1410008010200080011100206000010000c030204160024014010220128003808c3,.s 0x22000000000001100a00021102020001020858000400000006000800000212018a05ce,.s 0x2200020008000210020209114604060054010200020402010601480102023a01b605ef,.s 0x90109000200030040020200060000000202020424050601000048004201920142,.s 0x500040508000200280119000605000100100000040420015601000002002a10be0201]
def set18_32_136 : List Pair := (Classify.Pack.Term.reps18_32.drop 136).zip [.s 0x3000200020002000300020006002a0100000200020002012800020002013a008d,.s 0x200062110b010303000702000a0010102e0100000a046400100104100a015803360081,.s 0x3000100080103000b0302000e061200020110000004080104005e0002022a01b201cd,.s 0x6030301000003000500170046030600e01012030a0012013611400100010201160b6c,.s 0x200010006000000060004000800460302040c000400040128000000020100007a00ce,.s 0x600000006000000060082000a0046001214140300000000001100000003020500080b,.s 0x2014301000000080a0343000a085200000004030800600110000001420012007a0961,.s 0x2000001004202400d0102130324081001001110012a0040000000060460008800480143]
def set18_32_144 : List Pair := (Classify.Pack.Term.reps18_32.drop 144).zip [.s 0x140008000c0800000400290000010102000c000205000000000000009901830505,.a 0xa09139154882536601451274bb2357f73400243524350 0xa0020163 7 [0x4040280000226a,0xd0c00820260402800004679,0x200000178a],.s 0x301430300030000000002080200260102005a000400360120004808400000008200ca,.s 0x600020301020201020001004801660100101e00060116010e10400102013801ba0621,.s 0x8004100000051060a00110c0002120010010003020006002a004008080050080c0883,.s 0x1200430301020201020001000010240100015a00060022012a01400802001801ba0003,.s 0x8004200080001000305020100010000060400000608060120000a056801a81351,.s 0x21030310020009000001020006000009400144140c003e00000018000005120012010b]
def set18_32_152 : List Pair := (Classify.Pack.Term.reps18_32.drop 152).zip [.s 0x80243000800080202050203040806000e0400020601040110000a057800b80bcd,.s 0x10141000101020002000208020006011a0002002e010c01000148084a005800ba0246,.s 0x300030002000002080002000600120020001400080212010001100002020800a80103,.s 0x100100110014209020012040203020120080209220004029a01480440013a005a0dcf,.s 0x102400302030200020102002200160022010008020160011a0110082a007201ba0582,.a 0xa091791648827567b346b152450423f41300123612360 0x20040000 2 [0xc00001579],.s 0x1000400800002000000a0000400000000a06000100000001080502050a00340465,.s 0xa0040000006000043060c004204460006030000000500000600000100101c090a]
def set18_32_160 : List Pair := (Classify.Pack.Term.reps18_32.drop 160).zip [.a 0xa09179164782746736b5f6051b1423513240123412340 0x80020000 4 [0x1c0000126a,0x200000138a,0x40404c10002589],.s 0x1030300510203000005010014001000120082051004400132001404000032040e0944,.s 0x100010140000302000100040400040046000200100064003e00020448015a000000cd,.s 0x200300084002000912007003100040080c0010072002000010080c06220130000618df,.s 0x303000000100510002203020604001200820020000001020014000000020816115c,.s 0x10020120100010008020111020214010400100000030408300120000a007a00be13d6,.s 0x2000300000109020001400204000c000200020004010e004801080278010405e8,.s 0x6004500110224060800310014030908100019060b03111040043a080002000c5b044f]
def set18_32_168 : List Pair := (Classify.Pack.Term.reps18_32.drop 168).zip [.s 0x90049000a03000001050e001004000008001605400010003404000100001400cd,.s 0x400010011020a012304020002000a000806040100000c01020008025a018804ca,.s 0x102000201010001000a0002010a023000060010012200200300012e0060012801160e47,.s 0x100000000030002000200000040000201000002012200080040000204ce,.s 0x2000800410120000200010042000404000018050404000102000a050a005800b809a3,.s 0x44000200000a0000230046000600420040030001000102010009080040018a0d6c,.s 0x1000000030040030100010004000000420002001004620002008c04000002005a00c8,.s 0x200030048001306020003040e044400760004040401000002018e002a0170112204c5]
def set18_32_176 : List Pair := (Classify.Pack.Term.reps18_32.drop 176).zip [.s 0x410041000306000300000c004200400002000a0900000211b80c00002000000485,.s 0x5000000000084109030003000209000002100400020422000201220c020422016004cb,.s 0x20300001200120000004102000400003800100400020000100008002800500000008f,.s 0x3030012000000120541024206060012008201100040010200140120000204020928,.s 0x420041004100410c0003030c00000000121012000a0c000012103a0c00012200000001,.s 0x30100410101000202420002010a015000080006022a0820010001200a6200aa00581017,.s 0x2003000a0000410041014203100016080c00100a0407220010000406080152002214df,.s 0x2100030a01005000020002001205140002008c0c1405400836000404020102013a0081]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_0 : good 18 openCases18_32 set18_32_0 = true := by decide +kernel
  private theorem pass18_32_8 : good 18 openCases18_32 set18_32_8 = true := by decide +kernel
  private theorem pass18_32_16 : good 18 openCases18_32 set18_32_16 = true := by decide +kernel
  private theorem pass18_32_24 : good 18 openCases18_32 set18_32_24 = true := by decide +kernel
  private theorem pass18_32_32 : good 18 openCases18_32 set18_32_32 = true := by decide +kernel
  private theorem pass18_32_40 : good 18 openCases18_32 set18_32_40 = true := by decide +kernel
  private theorem pass18_32_48 : good 18 openCases18_32 set18_32_48 = true := by decide +kernel
  private theorem pass18_32_56 : good 18 openCases18_32 set18_32_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_64 : good 18 openCases18_32 set18_32_64 = true := by decide +kernel
  private theorem pass18_32_72 : good 18 openCases18_32 set18_32_72 = true := by decide +kernel
  private theorem pass18_32_80 : good 18 openCases18_32 set18_32_80 = true := by decide +kernel
  private theorem pass18_32_88 : good 18 openCases18_32 set18_32_88 = true := by decide +kernel
  private theorem pass18_32_96 : good 18 openCases18_32 set18_32_96 = true := by decide +kernel
  private theorem pass18_32_104 : good 18 openCases18_32 set18_32_104 = true := by decide +kernel
  private theorem pass18_32_112 : good 18 openCases18_32 set18_32_112 = true := by decide +kernel
  private theorem pass18_32_120 : good 18 openCases18_32 set18_32_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_32_128 : good 18 openCases18_32 set18_32_128 = true := by decide +kernel
  private theorem pass18_32_136 : good 18 openCases18_32 set18_32_136 = true := by decide +kernel
  private theorem pass18_32_144 : good 18 openCases18_32 set18_32_144 = true := by decide +kernel
  private theorem pass18_32_152 : good 18 openCases18_32 set18_32_152 = true := by decide +kernel
  private theorem pass18_32_160 : good 18 openCases18_32 set18_32_160 = true := by decide +kernel
  private theorem pass18_32_168 : good 18 openCases18_32 set18_32_168 = true := by decide +kernel
  private theorem pass18_32_176 : good 18 openCases18_32 set18_32_176 = true := by decide +kernel
end
def table18_32 := set18_32_0 ++ set18_32_8 ++ set18_32_16 ++ set18_32_24 ++ set18_32_32 ++ set18_32_40 ++ set18_32_48 ++ set18_32_56 ++ set18_32_64 ++ set18_32_72 ++ set18_32_80 ++ set18_32_88 ++ set18_32_96 ++ set18_32_104 ++ set18_32_112 ++ set18_32_120 ++ set18_32_128 ++ set18_32_136 ++ set18_32_144 ++ set18_32_152 ++ set18_32_160 ++ set18_32_168 ++ set18_32_176
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_32 : Eliminate 18 Classify.Pack.Term.reps18_32 openCases18_32 := by
  exact Audit.Short.finish table18_32 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_32_0 pass18_32_8) pass18_32_16) pass18_32_24) pass18_32_32) pass18_32_40) pass18_32_48) pass18_32_56) pass18_32_64) pass18_32_72) pass18_32_80) pass18_32_88) pass18_32_96) pass18_32_104) pass18_32_112) pass18_32_120) pass18_32_128) pass18_32_136) pass18_32_144) pass18_32_152) pass18_32_160) pass18_32_168) pass18_32_176) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_32 : List Nat := []
theorem final18_32 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_32 retained18_32 :=
  finish18 _ _ _ screened18_32 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_33 : Certificate := ([(0,7),(0,8),(0,11),(1,9),(2,9),(3,9),(4,10),(5,10),(6,10),(7,8),(7,11),(8,11)],[9,10,1,2,3,4,5,6,0,7,8,11],2466636,1728)
end Orchard.Orbit
namespace Orchard.Stage
def s18_33_0 : List Triple := Classify.Keys.row 7 0x9a49b589679016025034
def s18_33_1 : List Triple := Classify.Keys.row 7 0x9a49b589679016023045
def s18_33_2 : List Triple := Classify.Keys.row 4 0x9a49b589679
def s18_33_3 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_33_0 : List (List Triple) := [s18_33_0,s18_33_1]
private def maps18_33_0 : List Nat := [621693895764163405400168429518849,946133230327020379633657836208129,946151871963158837281760201146369,621693895799581154021690835468289,946133230362438128255180242157569,946151871998576585903282607095809,621693895800687958666113412497409,946151871962052032637337565134848,946151871979760906948098738618368,946133230363544932899602819186689,946151871963158837281760201146368,946151871998576585903282607095808,702822373326567481367874360311809,946151871981974516236943951659008,621638115925739293605601336885248]
def kids18_33_1 : List (List Triple) := [s18_33_2]
private def maps18_33_1 : List Nat := [53786354362924291671574268264448,945994499476684428087999534071808,53786426898473468549340856762368,946143052281398673791356173139968,945994572012233604965766122569728,946143124816947850669122761637888,53786358896396115226691371450368,945994504010156251643116637257728,53786435965417115659333471223808,946143056814870497346473276325888,945994581079177252075758737031168,946143133883891497779115376099328,53786503967494468982466140356608,945994649081254605398891406163968,53786508500966292537341651632128,946143201885968851102248045232128,945994653614726428953766917439488,946143206419440674657123556507648,946151717861641389681937800757248,946151790397190566559704389255168,946151722395113213237054903943168,946151867466211566992829672849408,946151799464134213669697003716608,621638115925739293605601336885248]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_33_0 : allSteps graph18_33.1 kids18_33_0 (starPaths graph18_33.1 s18_33_2 0xba9876543210 8) maps18_33_0 = true := by decide +kernel
  theorem branch18_33_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_33_0, Remainder graph18_33.1 B m keys) :
      Remainder graph18_33.1 s18_33_2 m keys :=
    reduce 0xba9876543210 8 maps18_33_0 pass18_33_0 h
  private theorem pass18_33_1L : allSteps graph18_33.1 kids18_33_1 (List.take 12 (starPaths graph18_33.1 s18_33_3 0xba8765432109 8)) (List.take 12 maps18_33_1) = true := by decide +kernel
  private theorem pass18_33_1R : allSteps graph18_33.1 kids18_33_1 (List.drop 12 (starPaths graph18_33.1 s18_33_3 0xba8765432109 8)) (List.drop 12 maps18_33_1) = true := by decide +kernel
  private theorem pass18_33_1 : allSteps graph18_33.1 kids18_33_1 (starPaths graph18_33.1 s18_33_3 0xba8765432109 8) maps18_33_1 = true := divide 12 pass18_33_1L pass18_33_1R
  theorem branch18_33_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_33_1, Remainder graph18_33.1 B m keys) :
      Remainder graph18_33.1 s18_33_3 m keys :=
    reduce 0xba8765432109 8 maps18_33_1 pass18_33_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_33 : List Nat := [0x89a59b47946b36735827a25624823b1ab16815713406904503a012,0x79a59b48946b36735828a25624723b1ab16815713406904503a012,0x69b57948945b38a36727a25824623b1ab16814713509a056034012,0x67959b48945637a35834b28a26b2471ab16815712309a036025014,0x67958949b45637a35b34828a26b2471ab16815712309a036025014]
theorem sub18_33 : reps18_33 ⊆ reps18_33 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_33_0 : Remainder graph18_33.1 s18_33_0 18 reps18_33 :=
    close reps18_33 [x38,x39,x40,x41,x13,x45,x46,x50,x14,x52,x55,x24,x58,x16,x25,x61,x17,x26,x65,x20,x29,x11] [945994503973631698377171654279169, 945993266069014772842642704826368, 621693823265138781788346823999491, 946133153276815058156199486947331, 946151867446289083393223227342851, 946151871962052032637337565134852, 946143201848337493191880426242049, 946123394845344896176102505299968, 702813712277582979743323030929409, 621684073865194518296719991881728] sub18_33 (by decide +kernel)
  theorem end18_33_1 : Remainder graph18_33.1 s18_33_1 18 reps18_33 :=
    close reps18_33 [x39,x40,x41,x13,x22,x45,x46,x50,x14,x23,x52,x55,x24,x58,x61,x17,x65,x20] [946133148723420751001475997237250, 946133148741129625312237170720770, 621693827760979247433096308195330, 621693827778688121743857481678850] sub18_33 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_33_0 : Remainder graph18_33.1 s18_33_2 18 reps18_33 := by
    apply branch18_33_0
    unfold kids18_33_0
    exact List.forall_mem_cons.mpr ⟨end18_33_0,List.forall_mem_cons.mpr ⟨end18_33_1,(by simp)⟩⟩
  private theorem joined18_33_1 : Remainder graph18_33.1 s18_33_3 18 reps18_33 := by
    apply branch18_33_1
    unfold kids18_33_1
    exact List.forall_mem_cons.mpr ⟨joined18_33_0,(by simp)⟩
end
theorem checked18_33 : Pack.Checked graph18_33.1 18 reps18_33 :=
  Orchard.Stage.finish joined18_33_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_33 : passes 18 reps18_33 = true := by decide +kernel
theorem valid18_33 : ∀ k ∈ reps18_33, Packing (Keys.row 18 k) := sound good18_33
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_33 : List Nat := [0x67959b48945637a35834b28a26b2471ab16815712309a036025014,0x67958949b45637a35b34828a26b2471ab16815712309a036025014]
def set18_33_0 : List Pair := (Classify.Pack.Term.reps18_33.drop 0).zip [.a 0xb1a23a032790647715366812582435f34100124512450 0x400027a9 2 [0x140000146b],.a 0xb1a23a0328906488163562573f3410715240124512450 0x400028a9 2 [0x140000146b],.a 0xb1a23a092794857816257143660524f51300123412340 0x600009a8 1 [0x8201c10100000338a,0xc5020402c30102000445b,0x8201c10100000369b],.k,.k]
set_option maxHeartbeats 4000000 in
private theorem pass18_33_0 : good 18 openCases18_33 set18_33_0 = true := by decide +kernel
def table18_33 := set18_33_0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_33 : Eliminate 18 Classify.Pack.Term.reps18_33 openCases18_33 := by
  exact Audit.Short.finish table18_33 pass18_33_0 (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_33 : List Nat := []
theorem final18_33 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_33 retained18_33 :=
  finish18 _ _ _ screened18_33 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_34 : Certificate := ([(0,7),(0,9),(0,11),(1,8),(2,8),(3,9),(4,9),(5,10),(6,10),(7,10),(7,11),(8,11)],[0,9,3,4,7,8,10,11,1,2,5,6],1391724,48)
end Orchard.Orbit
namespace Orchard.Stage
def s18_34_0 : List Triple := Classify.Keys.row 4 0x1a026038045
def s18_34_1 : List Triple := Classify.Keys.row 8 0x1a02603405819b29a579689
def s18_34_2 : List Triple := Classify.Keys.row 8 0x1a02603405819b29a569789
def s18_34_3 : List Triple := Classify.Keys.row 8 0x1a02603405819b27956989a
def s18_34_4 : List Triple := Classify.Keys.row 8 0x1a02603405819b25967989a
def s18_34_5 : List Triple := Classify.Keys.row 8 0x1a02603405817929b56989a
def s18_34_6 : List Triple := Classify.Keys.row 8 0x1a02603405817929a59b689
def s18_34_7 : List Triple := Classify.Keys.row 8 0x1a02603405817925969b89a
def s18_34_8 : List Triple := Classify.Keys.row 8 0x1a0260340581792596899ab
def s18_34_9 : List Triple := Classify.Keys.row 8 0x1a0260340581692597899ab
def s18_34_10 : List Triple := Classify.Keys.row 8 0x1a02603405815929b67989a
def s18_34_11 : List Triple := Classify.Keys.row 8 0x1a02603405815929a69b789
def s18_34_12 : List Triple := Classify.Keys.row 8 0x1a02603405815927969b89a
def s18_34_13 : List Triple := Classify.Keys.row 8 0x1a0260340581295697899ab
def s18_34_14 : List Triple := Classify.Keys.row 7 0x1a02403805648a589678
def s18_34_15 : List Triple := Classify.Keys.row 7 0x1a02403805646857889a
def s18_34_16 : List Triple := Classify.Keys.row 8 0x1a02403605819b29a579689
def s18_34_17 : List Triple := Classify.Keys.row 8 0x1a02403605819b29a569789
def s18_34_18 : List Triple := Classify.Keys.row 8 0x1a02403605819b27956989a
def s18_34_19 : List Triple := Classify.Keys.row 8 0x1a02403605819b26957989a
def s18_34_20 : List Triple := Classify.Keys.row 8 0x1a02403605819b25967989a
def s18_34_21 : List Triple := Classify.Keys.row 8 0x1a02403605817929b56989a
def s18_34_22 : List Triple := Classify.Keys.row 8 0x1a02403605817929a59b689
def s18_34_23 : List Triple := Classify.Keys.row 8 0x1a02403605817926959b89a
def s18_34_24 : List Triple := Classify.Keys.row 8 0x1a02403605817925969b89a
def s18_34_25 : List Triple := Classify.Keys.row 8 0x1a0240360581792596899ab
def s18_34_26 : List Triple := Classify.Keys.row 8 0x1a0240360581692597899ab
def s18_34_27 : List Triple := Classify.Keys.row 8 0x1a02403605815929b67989a
def s18_34_28 : List Triple := Classify.Keys.row 8 0x1a02403605815929a69b789
def s18_34_29 : List Triple := Classify.Keys.row 8 0x1a02403605815927969b89a
def s18_34_30 : List Triple := Classify.Keys.row 8 0x1a0240360581592697899ab
def s18_34_31 : List Triple := Classify.Keys.row 8 0x1a0240360581295697899ab
def s18_34_32 : List Triple := Classify.Keys.row 8 0x1602503a04819b29a589679
def s18_34_33 : List Triple := Classify.Keys.row 8 0x1602503a04819b29a579689
def s18_34_34 : List Triple := Classify.Keys.row 8 0x1602503a04819b29a569789
def s18_34_35 : List Triple := Classify.Keys.row 8 0x1602503a04819b27956989a
def s18_34_36 : List Triple := Classify.Keys.row 8 0x1602503a04819b26957989a
def s18_34_37 : List Triple := Classify.Keys.row 8 0x1602503a04819a27959b689
def s18_34_38 : List Triple := Classify.Keys.row 8 0x1602503a04819a27958969b
def s18_34_39 : List Triple := Classify.Keys.row 8 0x1602503a04819a26959b789
def s18_34_40 : List Triple := Classify.Keys.row 8 0x1602503a04817926959b89a
def s18_34_41 : List Triple := Classify.Keys.row 8 0x1602503a0481592697899ab
def s18_34_42 : List Triple := Classify.Keys.row 8 0x1602503a0481295697899ab
def s18_34_43 : List Triple := Classify.Keys.row 8 0x1602503408a19b29a589679
def s18_34_44 : List Triple := Classify.Keys.row 8 0x1602503408a19b29a579689
def s18_34_45 : List Triple := Classify.Keys.row 8 0x1602503408a19b29a569789
def s18_34_46 : List Triple := Classify.Keys.row 8 0x1602503408a19a27959b689
def s18_34_47 : List Triple := Classify.Keys.row 8 0x1602503408a19a27958969b
def s18_34_48 : List Triple := Classify.Keys.row 8 0x1602503408a19a26959b789
def s18_34_49 : List Triple := Classify.Keys.row 8 0x1602503408a1592697899ab
def s18_34_50 : List Triple := Classify.Keys.row 8 0x1602503408a1295697899ab
def s18_34_51 : List Triple := Classify.Keys.row 8 0x1602403508a19b29a589679
def s18_34_52 : List Triple := Classify.Keys.row 8 0x1602403508a19b29a579689
def s18_34_53 : List Triple := Classify.Keys.row 8 0x1602403508a19b29a569789
def s18_34_54 : List Triple := Classify.Keys.row 8 0x1602403508a19a29b579689
def s18_34_55 : List Triple := Classify.Keys.row 8 0x1602403508a19a29b569789
def s18_34_56 : List Triple := Classify.Keys.row 8 0x1602403508a19a27959b689
def s18_34_57 : List Triple := Classify.Keys.row 8 0x1602403508a19a27958969b
def s18_34_58 : List Triple := Classify.Keys.row 8 0x1602403508a19a26959b789
def s18_34_59 : List Triple := Classify.Keys.row 8 0x1602403508a19a25969b789
def s18_34_60 : List Triple := Classify.Keys.row 8 0x1602403508a17929a58969b
def s18_34_61 : List Triple := Classify.Keys.row 8 0x1602403508a1792695899ab
def s18_34_62 : List Triple := Classify.Keys.row 8 0x1602403508a1592697899ab
def s18_34_63 : List Triple := Classify.Keys.row 8 0x1602403508a1295697899ab
def s18_34_64 : List Triple := Classify.Keys.row 7 0x1402305608a378468589
def s18_34_65 : List Triple := Classify.Keys.row 7 0x1402305608a368458789
def s18_34_66 : List Triple := Classify.Keys.row 7 0x1402305608a348589678
def s18_34_67 : List Triple := Classify.Keys.row 8 0x1203a04805619b29a589679
def s18_34_68 : List Triple := Classify.Keys.row 8 0x1203a04805619b26957989a
def s18_34_69 : List Triple := Classify.Keys.row 8 0x1203a04805619a27959b689
def s18_34_70 : List Triple := Classify.Keys.row 8 0x1203a04805619a26959b789
def s18_34_71 : List Triple := Classify.Keys.row 8 0x1203a04805617926959b89a
def s18_34_72 : List Triple := Classify.Keys.row 8 0x1203a0480561692597899ab
def s18_34_73 : List Triple := Classify.Keys.row 8 0x1203405608a19b29a589679
def s18_34_74 : List Triple := Classify.Keys.row 8 0x1203405608a19a27959b689
def s18_34_75 : List Triple := Classify.Keys.row 8 0x1203405608a19a26959b789
def s18_34_76 : List Triple := Classify.Keys.row 8 0x1203405608a1692597899ab
def s18_34_77 : List Triple := Classify.Keys.row 4 0x1a026034058
def s18_34_78 : List Triple := Classify.Keys.row 4 0x1a024038056
def s18_34_79 : List Triple := Classify.Keys.row 4 0x1a024036058
def s18_34_80 : List Triple := Classify.Keys.row 4 0x1602503a048
def s18_34_81 : List Triple := Classify.Keys.row 4 0x1602503408a
def s18_34_82 : List Triple := Classify.Keys.row 4 0x1602403508a
def s18_34_83 : List Triple := Classify.Keys.row 4 0x1402305608a
def s18_34_84 : List Triple := Classify.Keys.row 4 0x1203a048056
def s18_34_85 : List Triple := Classify.Keys.row 4 0x1203405608a
def s18_34_86 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_34_0 : List (List Triple) := [s18_34_1,s18_34_2,s18_34_3,s18_34_4,s18_34_5,s18_34_6,s18_34_7,s18_34_8,s18_34_9,s18_34_10,s18_34_11,s18_34_12,s18_34_13]
private def maps18_34_0 : List Nat := [611536350274696503686065500192780,611536350558038492658245219647489,611536350558038492658245219647490,611536350558038492658245219647492,611536350558038492658245219647498,611536350274696503686065500192779,946151871716341401575525464670218,611536350274696503686065500192777,611536350274696503686065500192776,611536350558038492658245219647494,611536350558038492658245219647495,611536350558038492658245219647491,946151871716341401575525464670215,946151871716341401575525464670214,611536350274696503686065500192773,946151871716341401575525464670212,946151871716341401575525464670211,946151871716341401575525464670210,946151871716341401575525464670209,611536350274696503686065500192768]
def kids18_34_1 : List (List Triple) := [s18_34_14,s18_34_15]
private def maps18_34_1 : List Nat := [946151799464134213669697003716609,946151871999683390547705184124929,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_34_2 : List (List Triple) := [s18_34_16,s18_34_17,s18_34_18,s18_34_19,s18_34_20,s18_34_21,s18_34_22,s18_34_23,s18_34_24,s18_34_25,s18_34_26,s18_34_27,s18_34_28,s18_34_29,s18_34_30,s18_34_31]
private def maps18_34_2 : List Nat := [611536350274696503686065500192783,611536350274696503686065500192769,611536350274696503686065500192770,611536350274696503686065500192773,611536350274696503686065500192782,611536350274696503686065500192780,611536350274696503686065500192781,946151871999683390547705184124940,611536350274696503686065500192779,611536350274696503686065500192778,611536350274696503686065500192776,611536350274696503686065500192777,611536350274696503686065500192772,946151871999683390547705184124937,946151871999683390547705184124936,611536350274696503686065500192775,611536350274696503686065500192774,946151871999683390547705184124933,946151871999683390547705184124932,611536350274696503686065500192771,946151871999683390547705184124930,946151871999683390547705184124929,611536350274696503686065500192768]
def kids18_34_3 : List (List Triple) := [s18_34_32,s18_34_33,s18_34_34,s18_34_35,s18_34_36,s18_34_37,s18_34_38,s18_34_39,s18_34_40,s18_34_41,s18_34_42]
private def maps18_34_3 : List Nat := [611536277738040522163634742755338,611536350274696503686065500192770,611536350274696503686065500192771,611536277738040522163634742755330,611536277738040522163634742755331,611536277738040522163634742755337,611536277738040522163634742755335,946151799463027409025274426687496,946151799463027409025274426687495,946151799463027409025274426687492,611536350274696503686065500192775,611536350274696503686065500192776,946151799463027409025274426687493,946151799463027409025274426687494,946151799463027409025274426687491,946151871999683390547705184124935,611536350274696503686065500192774,611536277738040522163634742755333,946151799463027409025274426687490,946151799463027409025274426687488,946151799463027409025274426687489,611536350274696503686065500192772,946151871999683390547705184124931,946151871999683390547705184124930,611536350274696503686065500192769,611536277738040522163634742755328]
def kids18_34_4 : List (List Triple) := [s18_34_43,s18_34_44,s18_34_45,s18_34_46,s18_34_47,s18_34_48,s18_34_49,s18_34_50]
private def maps18_34_4 : List Nat := [611536277738040522163634742755335,611536350558038492658245219647490,611536278021382511135814462210050,611536277738040522163634742755334,611536278021382511135814462210053,946151799463027409025274426687493,611536350558038492658245219647493,946151799463027409025274426687491,946151799463027409025274426687492,946151871716341401575525464670213,611536350274696503686065500192772,611536277738040522163634742755331,946151799463027409025274426687490,946151799463027409025274426687488,946151799463027409025274426687489,946151871716341401575525464670210,611536350274696503686065500192769,611536277738040522163634742755328]
def kids18_34_5 : List (List Triple) := [s18_34_51,s18_34_52,s18_34_53,s18_34_54,s18_34_55,s18_34_56,s18_34_57,s18_34_58,s18_34_59,s18_34_60,s18_34_61,s18_34_62,s18_34_63]
private def maps18_34_5 : List Nat := [611536277738040522163634742755340,611536277738040522163634742755332,611536277738040522163634742755330,611536277738040522163634742755339,611536277738040522163634742755335,611536277738040522163634742755338,611536277738040522163634742755336,946151871999683390547705184124938,611536277738040522163634742755337,611536277738040522163634742755334,946151871999683390547705184124936,946151871999683390547705184124935,946151871999683390547705184124934,611536277738040522163634742755333,946151871999683390547705184124932,611536277738040522163634742755331,611536277738040522163634742755329,946151871999683390547705184124930,946151871999683390547705184124929,611536277738040522163634742755328]
def kids18_34_6 : List (List Triple) := [s18_34_64,s18_34_65,s18_34_66]
private def maps18_34_6 : List Nat := [946151799464134213669697003716610,946151871715234596931102887641090,946151799464134213669697003716609,946151799179685420053094707232768,946151799179685420053094707232769,946151871715234596931102887641088,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_34_7 : List (List Triple) := [s18_34_67,s18_34_68,s18_34_69,s18_34_70,s18_34_71,s18_34_72]
private def maps18_34_7 : List Nat := [946151799464134213669697003716613,611536277738040522163634742755331,946151799463027409025274426687492,946151799463027409025274426687491,946151799463027409025274426687489,611536277738040522163634742755333,611536350273589699041385229058051,946151871998576585903282607095812,946151871998576585903282607095811,946151871998576585903282607095809,611536277739147326808315013890051,946151799464134213669697003716612,611536350274696503686065500192771,611536350274696503686065500192772,946151799463027409025274426687490,946151871998576585903282607095810,946151799464134213669697003716611,946151871999683390547705184124931,946151799464134213669697003716610,611536277738040522163634742755330,946151799463027409025274426687488,946151871998576585903282607095808,946151799464134213669697003716609,611536350274696503686065500192769,946151799464134213669697003716608,611536277738040522163634742755328]
def kids18_34_8 : List (List Triple) := [s18_34_73,s18_34_74,s18_34_75,s18_34_76]
private def maps18_34_8 : List Nat := [946151799464134213669697003716611,611536278021382511135814462210050,946151799463027409025274426687490,611536277738040522163634742755331,611536350556931688013564948512770,946151871998576585903282607095810,611536278022489315780494733344770,611536350558038492658245219647490,946151799463027409025274426687489,946151871998576585903282607095809,946151799464134213669697003716610,946151871716341401575525464670210,946151799464134213669697003716609,611536277738040522163634742755329,946151799463027409025274426687488,946151871998576585903282607095808,946151799464134213669697003716608,611536277738040522163634742755328]
def kids18_34_9 : List (List Triple) := [s18_34_0,s18_34_77,s18_34_78,s18_34_79,s18_34_80,s18_34_81,s18_34_82,s18_34_83,s18_34_84,s18_34_85]
private def maps18_34_9 : List Nat := [611536277738040522163634742755337,611536350274696503686065500192775,611536277739147326808315013890050,611536350558038492658245219647495,611536350274696503686065500192770,946151871716341401575525464670216,611536278022489315780494733344770,611536350558038492658245219647490,611536277738040522163634742755336,946151871716341401575525464670215,946151799179685420053094707232774,611536277739147326808315013890048,946151871715234596931102887641094,611536350274696503686065500192768,946151799179685420053094707232771,946151871715234596931102887641091,946151871715234596931102887641090,946151799179685420053094707232775,946151799463027409025274426687494,611536278022489315780494733344768,946151871998576585903282607095814,611536350558038492658245219647488,946151799463027409025274426687491,946151871998576585903282607095811,946151871998576585903282607095810,946151799180792224697517284261894,611536277738040522163634742755328,946151799464134213669697003716614,611536278021382511135814462210048,946151799464134213669697003716613,946151799180792224697517284261892,946151799464134213669697003716612,946151799463027409025274426687489,946151799179685420053094707232768,946151799463027409025274426687488,946151871716341401575525464670214,611536350273589699041385229058048,611536277738040522163634742755334,611536350556931688013564948512768,611536277738040522163634742755333,946151871716341401575525464670212,611536277738040522163634742755332,946151871998576585903282607095809,946151871715234596931102887641088,946151871998576585903282607095808,946151799180792224697517284261891,946151871716341401575525464670211,946151871716341401575525464670210,946151799464134213669697003716611,611536350274696503686065500192771,946151799464134213669697003716610,946151799464134213669697003716609,946151799180792224697517284261888,946151799464134213669697003716608,611536350274696503686065500192769,946151871716341401575525464670208,946151871999683390547705184124928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_34_0L : allSteps graph18_34.1 kids18_34_0 (List.take 10 (starPaths graph18_34.1 s18_34_77 0xba8765432109 8)) (List.take 10 maps18_34_0) = true := by decide +kernel
  private theorem pass18_34_0R : allSteps graph18_34.1 kids18_34_0 (List.drop 10 (starPaths graph18_34.1 s18_34_77 0xba8765432109 8)) (List.drop 10 maps18_34_0) = true := by decide +kernel
  private theorem pass18_34_0 : allSteps graph18_34.1 kids18_34_0 (starPaths graph18_34.1 s18_34_77 0xba8765432109 8) maps18_34_0 = true := divide 10 pass18_34_0L pass18_34_0R
  theorem branch18_34_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_34_0, Remainder graph18_34.1 B m keys) :
      Remainder graph18_34.1 s18_34_77 m keys :=
    reduce 0xba8765432109 8 maps18_34_0 pass18_34_0 h
  private theorem pass18_34_1 : allSteps graph18_34.1 kids18_34_1 (starPaths graph18_34.1 s18_34_78 0xba9765432108 8) maps18_34_1 = true := by decide +kernel
  theorem branch18_34_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_34_1, Remainder graph18_34.1 B m keys) :
      Remainder graph18_34.1 s18_34_78 m keys :=
    reduce 0xba9765432108 8 maps18_34_1 pass18_34_1 h
  private theorem pass18_34_2L : allSteps graph18_34.1 kids18_34_2 (List.take 11 (starPaths graph18_34.1 s18_34_79 0xba8765432109 8)) (List.take 11 maps18_34_2) = true := by decide +kernel
  private theorem pass18_34_2R : allSteps graph18_34.1 kids18_34_2 (List.drop 11 (starPaths graph18_34.1 s18_34_79 0xba8765432109 8)) (List.drop 11 maps18_34_2) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_34_2 : allSteps graph18_34.1 kids18_34_2 (starPaths graph18_34.1 s18_34_79 0xba8765432109 8) maps18_34_2 = true := divide 11 pass18_34_2L pass18_34_2R
  theorem branch18_34_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_34_2, Remainder graph18_34.1 B m keys) :
      Remainder graph18_34.1 s18_34_79 m keys :=
    reduce 0xba8765432109 8 maps18_34_2 pass18_34_2 h
  private theorem pass18_34_3L : allSteps graph18_34.1 kids18_34_3 (List.take 13 (starPaths graph18_34.1 s18_34_80 0xba8765432109 8)) (List.take 13 maps18_34_3) = true := by decide +kernel
  private theorem pass18_34_3R : allSteps graph18_34.1 kids18_34_3 (List.drop 13 (starPaths graph18_34.1 s18_34_80 0xba8765432109 8)) (List.drop 13 maps18_34_3) = true := by decide +kernel
  private theorem pass18_34_3 : allSteps graph18_34.1 kids18_34_3 (starPaths graph18_34.1 s18_34_80 0xba8765432109 8) maps18_34_3 = true := divide 13 pass18_34_3L pass18_34_3R
  theorem branch18_34_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_34_3, Remainder graph18_34.1 B m keys) :
      Remainder graph18_34.1 s18_34_80 m keys :=
    reduce 0xba8765432109 8 maps18_34_3 pass18_34_3 h
  private theorem pass18_34_4L : allSteps graph18_34.1 kids18_34_4 (List.take 9 (starPaths graph18_34.1 s18_34_81 0xba8765432109 8)) (List.take 9 maps18_34_4) = true := by decide +kernel
  private theorem pass18_34_4R : allSteps graph18_34.1 kids18_34_4 (List.drop 9 (starPaths graph18_34.1 s18_34_81 0xba8765432109 8)) (List.drop 9 maps18_34_4) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_34_4 : allSteps graph18_34.1 kids18_34_4 (starPaths graph18_34.1 s18_34_81 0xba8765432109 8) maps18_34_4 = true := divide 9 pass18_34_4L pass18_34_4R
  theorem branch18_34_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_34_4, Remainder graph18_34.1 B m keys) :
      Remainder graph18_34.1 s18_34_81 m keys :=
    reduce 0xba8765432109 8 maps18_34_4 pass18_34_4 h
  private theorem pass18_34_5L : allSteps graph18_34.1 kids18_34_5 (List.take 10 (starPaths graph18_34.1 s18_34_82 0xba8765432109 8)) (List.take 10 maps18_34_5) = true := by decide +kernel
  private theorem pass18_34_5R : allSteps graph18_34.1 kids18_34_5 (List.drop 10 (starPaths graph18_34.1 s18_34_82 0xba8765432109 8)) (List.drop 10 maps18_34_5) = true := by decide +kernel
  private theorem pass18_34_5 : allSteps graph18_34.1 kids18_34_5 (starPaths graph18_34.1 s18_34_82 0xba8765432109 8) maps18_34_5 = true := divide 10 pass18_34_5L pass18_34_5R
  theorem branch18_34_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_34_5, Remainder graph18_34.1 B m keys) :
      Remainder graph18_34.1 s18_34_82 m keys :=
    reduce 0xba8765432109 8 maps18_34_5 pass18_34_5 h
  private theorem pass18_34_6 : allSteps graph18_34.1 kids18_34_6 (starPaths graph18_34.1 s18_34_83 0xba9765432108 8) maps18_34_6 = true := by decide +kernel
  theorem branch18_34_6 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_34_6, Remainder graph18_34.1 B m keys) :
      Remainder graph18_34.1 s18_34_83 m keys :=
    reduce 0xba9765432108 8 maps18_34_6 pass18_34_6 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_34_7L : allSteps graph18_34.1 kids18_34_7 (List.take 13 (starPaths graph18_34.1 s18_34_84 0xba8765432109 8)) (List.take 13 maps18_34_7) = true := by decide +kernel
  private theorem pass18_34_7R : allSteps graph18_34.1 kids18_34_7 (List.drop 13 (starPaths graph18_34.1 s18_34_84 0xba8765432109 8)) (List.drop 13 maps18_34_7) = true := by decide +kernel
  private theorem pass18_34_7 : allSteps graph18_34.1 kids18_34_7 (starPaths graph18_34.1 s18_34_84 0xba8765432109 8) maps18_34_7 = true := divide 13 pass18_34_7L pass18_34_7R
  theorem branch18_34_7 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_34_7, Remainder graph18_34.1 B m keys) :
      Remainder graph18_34.1 s18_34_84 m keys :=
    reduce 0xba8765432109 8 maps18_34_7 pass18_34_7 h
  private theorem pass18_34_8L : allSteps graph18_34.1 kids18_34_8 (List.take 9 (starPaths graph18_34.1 s18_34_85 0xba8765432109 8)) (List.take 9 maps18_34_8) = true := by decide +kernel
  private theorem pass18_34_8R : allSteps graph18_34.1 kids18_34_8 (List.drop 9 (starPaths graph18_34.1 s18_34_85 0xba8765432109 8)) (List.drop 9 maps18_34_8) = true := by decide +kernel
  private theorem pass18_34_8 : allSteps graph18_34.1 kids18_34_8 (starPaths graph18_34.1 s18_34_85 0xba8765432109 8) maps18_34_8 = true := divide 9 pass18_34_8L pass18_34_8R
  theorem branch18_34_8 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_34_8, Remainder graph18_34.1 B m keys) :
      Remainder graph18_34.1 s18_34_85 m keys :=
    reduce 0xba8765432109 8 maps18_34_8 pass18_34_8 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_34_9LL : allSteps graph18_34.1 kids18_34_9 (List.take 14 (List.take 28 (starPaths graph18_34.1 s18_34_86 0xba9876543210 8))) (List.take 14 (List.take 28 maps18_34_9)) = true := by decide +kernel
  private theorem pass18_34_9LR : allSteps graph18_34.1 kids18_34_9 (List.drop 14 (List.take 28 (starPaths graph18_34.1 s18_34_86 0xba9876543210 8))) (List.drop 14 (List.take 28 maps18_34_9)) = true := by decide +kernel
  private theorem pass18_34_9L : allSteps graph18_34.1 kids18_34_9 (List.take 28 (starPaths graph18_34.1 s18_34_86 0xba9876543210 8)) (List.take 28 maps18_34_9) = true := divide 14 pass18_34_9LL pass18_34_9LR
  private theorem pass18_34_9RL : allSteps graph18_34.1 kids18_34_9 (List.take 14 (List.drop 28 (starPaths graph18_34.1 s18_34_86 0xba9876543210 8))) (List.take 14 (List.drop 28 maps18_34_9)) = true := by decide +kernel
  private theorem pass18_34_9RR : allSteps graph18_34.1 kids18_34_9 (List.drop 14 (List.drop 28 (starPaths graph18_34.1 s18_34_86 0xba9876543210 8))) (List.drop 14 (List.drop 28 maps18_34_9)) = true := by decide +kernel
  private theorem pass18_34_9R : allSteps graph18_34.1 kids18_34_9 (List.drop 28 (starPaths graph18_34.1 s18_34_86 0xba9876543210 8)) (List.drop 28 maps18_34_9) = true := divide 14 pass18_34_9RL pass18_34_9RR
  private theorem pass18_34_9 : allSteps graph18_34.1 kids18_34_9 (starPaths graph18_34.1 s18_34_86 0xba9876543210 8) maps18_34_9 = true := divide 28 pass18_34_9L pass18_34_9R
  theorem branch18_34_9 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_34_9, Remainder graph18_34.1 B m keys) :
      Remainder graph18_34.1 s18_34_86 m keys :=
    reduce 0xba9876543210 8 maps18_34_9 pass18_34_9 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_34 : List Nat := [0x69b58956748a3ab37834627924b23519a15b14712606804502a013,0x69b58956748a45b3ab37827924623519a14713612b06803402a015,0x67958946845b3ab37829b25724a23619a16b14713508a056034012,0x69b58956746845b3ab37827924a23519a14713612b08a034026015,0x69b5895674ab46837835b27924523a19a14713612b08a034026015,0x69b5894ab47838a35734627925623b19a16715b12406804502a013,0x69b58947845b38a36729a25724623b1ab17915613406804a035012,0x69b58956747838a34b29a25b2462371ab17914513606804a035012,0x69b58947845b38a35734629a26723b1ab17915612406804a025013,0x69b58956747838a35b34629a24b2371ab17914512606804a025013,0x67958947845b3ab36829b25624a23719a16b15713408a046035012,0x9ab58956747836835b34a26924b23717916b14512a08a046025013,0x69b58956747836835b34a29a24b2371ab17914512608a046025013,0x69b5895674783ab36834529a24b23717915b14a12608a046025013,0x69b58947845b36835734a29a26723b1ab17915612408a046025013,0x69b6785894573ab34829a25624b23717915b14a13608a046035012,0x9ab67858945736b34827925624b23a16915b14a13708a046035012,0x9ab68956745837835b34a27924b23616b15914712a08a046025013,0x68959b56746b4583ab37827924a23519a14713612b08a034026015,0x9ab68956745837834b26b25924723a17915b14a13608a046035012,0x68959b4674583ab37829a25724b23617916b14a13508a056034012,0x68959b56747836b35834a29a24b2371ab17914512608a046025013,0x9ab78956845736b34826725924b23a16915b14a13708a046035012,0x78969b56746845b3ab35825924a23719a14713612b08a034026015,0x9ab78956746845b36b35825924723a16914a13712b08a034026015,0x78969b56745836835b34a29a24b2371ab15914712608a046025013,0x9ab78956745836835b34a26924b23716b15914712a08a046025013,0x9ab78956b45836834726925724a23b16715914b13a08a046035012,0x9ab78956745836834b26925b24723a16b15914a13708a046035012,0x9ab78946745836835b26925724b23a16b15914a13708a056034012,0x9ab78956746b45836835b25924723a16914a13712b08a034026015,0x9ab78956b45836834726725924a23b16915714b13a08a046035012,0x9ab78956745836834b26b25924723a16915b14a13708a046035012,0x78969b56745838a35b34629a24b2371ab15914712606804a025013,0x78969b56745838a34b2ab25924623719a15b14713606804a035012,0x78969b56745838a34b29a25b2462371ab15914713606804a035012,0x78959b46745838a36b29a25624b2371ab16915713406804a035012,0x78959b46b45838a36729a25624723b1ab16915713406804a035012,0x78959b56748a3ab35834626924b23719a16b14712506804502a013,0x78969b56748a3ab35834625924b23719a15b14712606804502a013,0x89a67957845b36b34829b25624723a1ab15914613706804a035012,0x89a59b57846736b34827925624b23a1ab16914513706804a035012,0x89a59b5784673ab35634826924b23717916b14512a06804a025013,0x89a69b57845636735b34827924b23a1ab15914712606804a025013,0x89a57856946b36735b34829b24723a1ab17914512606804a025013,0x89a59b56747846b3ab35826924523717914a13612b06803402a015,0x89a59b4784563ab36735827926b23416915714b12a06804a025013,0x89a59b5674783ab35834626924b23717916b14512a06804a025013,0x89a59b5674783ab35834626924b23717916b14a12506804502a013,0x89a69b5674783ab35834625924b23717915b14a12606804502a013,0x89a59b56746b4583ab37826924723517914a13612b06803402a015,0x89a59b4674583ab37835627926b23416915714b12a06804a025013,0x89a69b56745837835b34627924b23a1ab15914712606804a025013,0x89a59b46745837836b26925724b23a1ab17915613406804a035012,0x89a59b46745837836b27925624b23a1ab16915713406804a035012,0x89a67956b45837834b29b25724623a1ab15914713606804a035012,0x89a69b56745837834b27925b24623a1ab15914713606804a035012]
theorem sub18_34 : reps18_34 ⊆ reps18_34 := fun _ h => h
private def u18_34_0x0 := Classify.Keys.row 5 0x01a02603804548a
private def u18_34_0x0x0 := Classify.Keys.row 6 0x01a02603804548a23a
private def u18_34_0x0x1 := Classify.Keys.row 6 0x01a02603804548a3ab
private def u18_34_0x1 := Classify.Keys.row 5 0x01a02603804589a
private def u18_34_0x1x0 := Classify.Keys.row 6 0x01a02603804589a468
private def u18_34_0x1x1 := Classify.Keys.row 6 0x01a02603804589a478
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_34_0x0x0 : Remainder graph18_34.1 u18_34_0x0x0 18 reps18_34 :=
    close reps18_34 [x63,x47,x52,x56,x22,x11,x23,x25,x27,x30,x12,x31,x32,x33,x13,x39,x40,x14,x15,x16,x18,x45] [616276514203524570116801291993113, 941389280076917201098523995127824, 616276514204631374761481563127844, 53428670371004707258147787685898, 611536350273589699041385229058081, 43925915086094429322589243097090, 616276586740180551639233052131365, 43925987620536801555916149669898] sub18_34 (by decide +kernel)
  private theorem end18_34_0x0x1 : Remainder graph18_34.1 u18_34_0x0x1 18 reps18_34 :=
    close reps18_34 [x28,x47,x52,x56,x30,x12,x21,x31,x32,x44,x13,x22,x39,x20,x29,x50,x55,x11,x14,x15,x16,x23] [616276514203524570116801291993100, 616276514204631374761481563127829, 941389280078024005742946572156943, 616276586739073746994552780996622, 611536350273589699041385229058057, 611536350273589699041385229058056, 616276586739073746994552780996616, 616276586739073746994552780996614] sub18_34 (by decide +kernel)
  private theorem end18_34_0x0 : Remainder graph18_34.1 u18_34_0x0 18 reps18_34 := by
    apply split_at [x36]
    have h : ends graph18_34.1 u18_34_0x0 [x36] = [u18_34_0x0x0,u18_34_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_34_0x0x0,List.forall_mem_cons.mpr ⟨end18_34_0x0x1,(by simp)⟩⟩
  private theorem end18_34_0x1x0 : Remainder graph18_34.1 u18_34_0x1x0 18 reps18_34 :=
    close reps18_34 [x47,x43,x28,x36,x13,x22,x30,x40,x53,x15,x32,x45,x51,x18,x27,x48,x57,x11,x12,x14,x16,x21,x23,x31] [43925915086094429322589243097143, 616276514204631374761481563127861, 611536350273589699041385229058092, 611536350273589699041385229058091, 616276514204631374761481563127849, 616276514204631374761481563127862, 616276514203524570116801291993131, 611536350273589699041385229058100] sub18_34 (by decide +kernel)
  private theorem end18_34_0x1x1 : Remainder graph18_34.1 u18_34_0x1x1 18 reps18_34 :=
    close reps18_34 [x47,x43,x28,x36,x13,x22,x30,x39,x57,x16,x25,x33,x46,x18,x27,x48,x53,x11,x12,x14,x15,x21,x23,x31] [611536350273589699041385229058095, 941389280360259190070960405987369, 611536350273589699041385229058094, 941389280361365994715382983016490, 611536350273589699041385229058090, 941389352896915171593134472020012, 611536350273589699041385229058099, 941389352895808366948711894990891] sub18_34 (by decide +kernel)
  private theorem end18_34_0x1 : Remainder graph18_34.1 u18_34_0x1 18 reps18_34 := by
    apply split_at [x41]
    have h : ends graph18_34.1 u18_34_0x1 [x41] = [u18_34_0x1x0,u18_34_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_34_0x1x0,List.forall_mem_cons.mpr ⟨end18_34_0x1x1,(by simp)⟩⟩
  theorem end18_34_0 : Remainder graph18_34.1 s18_34_0 18 reps18_34 := by
    apply split_at [x61]
    have h : ends graph18_34.1 s18_34_0 [x61] = [u18_34_0x0,u18_34_0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_34_0x0,List.forall_mem_cons.mpr ⟨end18_34_0x1,(by simp)⟩⟩
  theorem end18_34_1 : Remainder graph18_34.1 s18_34_1 18 reps18_34 :=
    close reps18_34 [x61,x56,x65,x11,x14,x15,x16,x12,x23,x25,x29,x21,x45,x51,x55] [941389280361365994715382983016457, 941389280361365994715382983016455, 941389280078024005742946572156937, 941389280078024005742946572156935] sub18_34 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_34_2 : Remainder graph18_34.1 s18_34_2 18 reps18_34 :=
    close reps18_34 [x61,x52,x65,x11,x14,x15,x16,x12,x23,x25,x29,x21,x46,x50,x31,x55] [941389280078024005742946572156949, 941389280361365994715382983016460, 941389280078024005742946572156940, 941389280361365994715382983016469] sub18_34 (by decide +kernel)
  theorem end18_34_3 : Remainder graph18_34.1 s18_34_3 18 reps18_34 :=
    close reps18_34 [x34,x52,x56,x28,x65,x36,x11,x14,x15,x16,x12,x23,x29,x46,x31,x55] [43925987620536801555916149669935, 43925987903878790528352560529455] sub18_34 (by decide +kernel)
  theorem end18_34_4 : Remainder graph18_34.1 s18_34_4 18 reps18_34 :=
    close reps18_34 [x52,x56,x28,x65,x36,x11,x14,x15,x16,x12,x25,x29] [] sub18_34 (by decide +kernel)
  theorem end18_34_5 : Remainder graph18_34.1 s18_34_5 18 reps18_34 :=
    close reps18_34 [x34,x52,x56,x28,x65,x11,x14,x15,x20,x12,x23,x25,x50,x31] [] sub18_34 (by decide +kernel)
  theorem end18_34_6 : Remainder graph18_34.1 s18_34_6 18 reps18_34 :=
    close reps18_34 [x61,x56,x65,x11,x14,x15,x20,x12,x23,x25,x29,x21,x45,x51,x55] [941389352895808366948711894990848, 946151799179685420053094707232769, 941389352612466377976275484131328, 946151799463027409025274426687489] sub18_34 (by decide +kernel)
  theorem end18_34_7 : Remainder graph18_34.1 s18_34_7 18 reps18_34 :=
    close reps18_34 [x34,x52,x56,x28,x65,x36,x11,x14,x15,x20,x12,x25,x45,x50] [43925987621643606200339729399858, 43925987904985595172776140259378] sub18_34 (by decide +kernel)
  theorem end18_34_8 : Remainder graph18_34.1 s18_34_8 18 reps18_34 :=
    close reps18_34 [x61,x56,x28,x11,x14,x15,x20,x12,x25,x45,x46,x50,x55] [43925915369436418295025653956611, 43925915086094429322589243097106, 43925915369436418295025653956626, 43925915086094429322589243097091] sub18_34 (by decide +kernel)
  theorem end18_34_9 : Remainder graph18_34.1 s18_34_9 18 reps18_34 :=
    close reps18_34 [x61,x52,x28,x11,x14,x16,x20,x12,x25,x29,x45,x46,x50,x51,x55] [941389352613573182620698061160467, 616276586739073746994552780996631, 941389352896915171593134472019987, 616276586455731758022374064242711] sub18_34 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_34_10 : Remainder graph18_34.1 s18_34_10 18 reps18_34 :=
    close reps18_34 [x52,x56,x28,x65,x11,x15,x16,x20,x12,x23,x45,x46,x50] [941389352895808366948711894990900, 941389352895808366948711894990904, 941389352612466377976275484131380, 941389352612466377976275484131384] sub18_34 (by decide +kernel)
  theorem end18_34_11 : Remainder graph18_34.1 s18_34_11 18 reps18_34 :=
    close reps18_34 [x61,x52,x65,x11,x15,x16,x20,x12,x23,x25,x29,x21,x45,x46,x50] [941389280361365994715382983016461, 941389352895808366948711894990852, 941389280078024005742946572156941, 941389352612466377976275484131332] sub18_34 (by decide +kernel)
  theorem end18_34_12 : Remainder graph18_34.1 s18_34_12 18 reps18_34 :=
    close reps18_34 [x34,x52,x56,x28,x65,x36,x11,x15,x16,x20,x12,x23,x45,x46,x50] [941389280361365994715382983016497, 946151799179685420053094707232818, 941389280361365994715382983016496, 946151799463027409025274426687533, 941389280078024005742946572156976, 946151799179685420053094707232813, 941389280078024005742946572156977, 946151799463027409025274426687538] sub18_34 (by decide +kernel)
  theorem end18_34_13 : Remainder graph18_34.1 s18_34_13 18 reps18_34 :=
    close reps18_34 [x61,x52,x28,x14,x15,x16,x20,x12,x23,x25,x29,x46,x50,x31,x51,x55] [941389280361365994715382983016459, 941389352612466377976275484131345, 941389280078024005742946572156939, 941389352895808366948711894990865] sub18_34 (by decide +kernel)
  theorem end18_34_14 : Remainder graph18_34.1 s18_34_14 18 reps18_34 :=
    close reps18_34 [x63,x28,x36,x38,x39,x40,x13,x30,x46,x14,x23,x31,x53,x15,x24,x32,x57,x16,x25,x11,x12] [611536277738040522163634742755334, 611536277738040522163634742755335, 611536350273589699041385229058082, 611536277738040522163634742755365, 611536277738040522163634742755363, 611536277738040522163634742755364] sub18_34 (by decide +kernel)
  theorem end18_34_15 : Remainder graph18_34.1 s18_34_15 18 reps18_34 :=
    close reps18_34 [x43,x28,x38,x40,x48,x14,x23,x31,x51,x53,x15,x24,x32,x57,x16,x25,x18,x11,x12] [611536350273589699041385229058089, 611536350273589699041385229058088, 611536350273589699041385229058104, 611536350273589699041385229058103, 611536350273589699041385229058102, 611536350273589699041385229058101] sub18_34 (by decide +kernel)
  theorem end18_34_16 : Remainder graph18_34.1 s18_34_16 18 reps18_34 :=
    close reps18_34 [x61,x56,x65,x11,x14,x15,x16,x12,x23,x24,x25,x29,x45,x50,x31,x51,x55] [43925987903878790528352560529414, 941389280361365994715382983016456, 43925987620536801555916149669896, 941389280078024005742946572156934] sub18_34 (by decide +kernel)
  theorem end18_34_17 : Remainder graph18_34.1 s18_34_17 18 reps18_34 :=
    close reps18_34 [x52,x61,x65,x11,x14,x15,x16,x12,x23,x24,x25,x29,x46,x50,x31,x33] [616276586455731758022374064242703, 941389280361365994715382983016462] sub18_34 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_34_18 : Remainder graph18_34.1 s18_34_18 18 reps18_34 :=
    close reps18_34 [x52,x56,x34,x28,x65,x36,x11,x14,x15,x16,x12,x23,x24,x46,x50,x31] [43925915368329613650602074226734, 616276586456838562667054335377450] sub18_34 (by decide +kernel)
  theorem end18_34_19 : Remainder graph18_34.1 s18_34_19 18 reps18_34 :=
    close reps18_34 [x52,x56,x34,x28,x65,x36,x11,x14,x15,x16,x12,x23,x25,x45,x31] [] sub18_34 (by decide +kernel)
  theorem end18_34_20 : Remainder graph18_34.1 s18_34_20 18 reps18_34 :=
    close reps18_34 [x52,x56,x28,x65,x36,x11,x14,x15,x16,x12,x24,x25,x46,x50] [941389352613573182620698061160501] sub18_34 (by decide +kernel)
  theorem end18_34_21 : Remainder graph18_34.1 s18_34_21 18 reps18_34 :=
    close reps18_34 [x28,x52,x56,x34,x65,x11,x14,x15,x20,x12,x23,x24,x46,x50,x31] [43925915369436418295025653956659] sub18_34 (by decide +kernel)
  theorem end18_34_22 : Remainder graph18_34.1 s18_34_22 18 reps18_34 :=
    close reps18_34 [x61,x56,x65,x11,x14,x15,x20,x12,x23,x24,x25,x29,x45,x46,x31,x51,x55] [946151799179685420053094707232768, 611536278021382511135814462210053, 946151799179685420053094707232773, 611536278021382511135814462210048] sub18_34 (by decide +kernel)
  theorem end18_34_23 : Remainder graph18_34.1 s18_34_23 18 reps18_34 :=
    close reps18_34 [x52,x56,x34,x28,x65,x36,x11,x14,x15,x20,x12,x23,x25,x45,x31] [] sub18_34 (by decide +kernel)
  theorem end18_34_24 : Remainder graph18_34.1 s18_34_24 18 reps18_34 :=
    close reps18_34 [x52,x56,x34,x28,x65,x36,x11,x14,x15,x20,x12,x24,x25,x46,x50] [611536278021382511135814462210097, 53428742906553884136155968094259] sub18_34 (by decide +kernel)
  theorem end18_34_25 : Remainder graph18_34.1 s18_34_25 18 reps18_34 :=
    close reps18_34 [x28,x61,x56,x11,x14,x15,x20,x12,x24,x25,x45,x46,x50,x55,x37] [43925987904985595172776140259348, 611536278021382511135814462210087] sub18_34 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_34_26 : Remainder graph18_34.1 s18_34_26 18 reps18_34 :=
    close reps18_34 [x52,x61,x28] [] sub18_34 (by decide +kernel)
  theorem end18_34_27 : Remainder graph18_34.1 s18_34_27 18 reps18_34 :=
    close reps18_34 [x52,x56,x28,x65,x11,x15,x16,x20,x12,x23,x45,x46,x50,x31] [43925915369436418295025653956662, 941389352612466377976275484131382] sub18_34 (by decide +kernel)
  theorem end18_34_28 : Remainder graph18_34.1 s18_34_28 18 reps18_34 :=
    close reps18_34 [x52,x61,x65,x11,x15,x16,x20,x12,x23,x24,x25,x29,x45,x46,x50,x31] [946151799179685420053094707232806, 616276586455731758022374064242701] sub18_34 (by decide +kernel)
  theorem end18_34_29 : Remainder graph18_34.1 s18_34_29 18 reps18_34 :=
    close reps18_34 [x52,x56,x34,x28,x65,x36,x11,x15,x16,x20,x12,x23,x45,x46,x50,x31] [946151799179685420053094707232816, 611536278021382511135814462210096, 53428742906553884136155968094254, 53428743189895873108334684848175, 616276586740180551639233052131374, 616276586456838562667054335377455] sub18_34 (by decide +kernel)
  theorem end18_34_30 : Remainder graph18_34.1 s18_34_30 18 reps18_34 :=
    close reps18_34 [x52,x61,x28] [] sub18_34 (by decide +kernel)
  theorem end18_34_31 : Remainder graph18_34.1 s18_34_31 18 reps18_34 :=
    close reps18_34 [x52,x61,x28] [] sub18_34 (by decide +kernel)
  theorem end18_34_32 : Remainder graph18_34.1 s18_34_32 18 reps18_34 :=
    close reps18_34 [x61] [] sub18_34 (by decide +kernel)
  theorem end18_34_33 : Remainder graph18_34.1 s18_34_33 18 reps18_34 :=
    close reps18_34 [x61] [] sub18_34 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_34_34 : Remainder graph18_34.1 s18_34_34 18 reps18_34 :=
    close reps18_34 [x61] [] sub18_34 (by decide +kernel)
  theorem end18_34_35 : Remainder graph18_34.1 s18_34_35 18 reps18_34 :=
    close reps18_34 [x47,x52,x19,x28,x65,x11,x14,x16,x12,x24,x29,x21,x46,x50,x51,x55,x33] [616276586456838562667054335377448, 616276513921289385789302846373932] sub18_34 (by decide +kernel)
  theorem end18_34_36 : Remainder graph18_34.1 s18_34_36 18 reps18_34 :=
    close reps18_34 [x47,x52,x56,x19,x28,x65,x11,x14,x16,x25,x29,x21,x45,x50,x51,x55,x32] [43925987903878790528352560529448, 941389280078024005742946572156968] sub18_34 (by decide +kernel)
  theorem end18_34_37 : Remainder graph18_34.1 s18_34_37 18 reps18_34 :=
    close reps18_34 [x61] [] sub18_34 (by decide +kernel)
  theorem end18_34_38 : Remainder graph18_34.1 s18_34_38 18 reps18_34 :=
    close reps18_34 [x61] [] sub18_34 (by decide +kernel)
  theorem end18_34_39 : Remainder graph18_34.1 s18_34_39 18 reps18_34 :=
    close reps18_34 [x61] [] sub18_34 (by decide +kernel)
  theorem end18_34_40 : Remainder graph18_34.1 s18_34_40 18 reps18_34 :=
    close reps18_34 [x14,x47,x52,x56,x19,x28,x65,x11,x20,x25,x29] [] sub18_34 (by decide +kernel)
  theorem end18_34_41 : Remainder graph18_34.1 s18_34_41 18 reps18_34 :=
    close reps18_34 [x61] [] sub18_34 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_34_42 : Remainder graph18_34.1 s18_34_42 18 reps18_34 :=
    close reps18_34 [x61] [] sub18_34 (by decide +kernel)
  theorem end18_34_43 : Remainder graph18_34.1 s18_34_43 18 reps18_34 :=
    close reps18_34 [x52,x56,x19,x65,x11,x14,x24,x25,x29,x21,x45,x46,x50] [941389352896915171593134472020001, 941389352896915171593134472020003, 941389352613573182620698061160481, 941389352613573182620698061160483] sub18_34 (by decide +kernel)
  theorem end18_34_44 : Remainder graph18_34.1 s18_34_44 18 reps18_34 :=
    close reps18_34 [x47,x56,x19,x65,x11,x14,x24,x29,x21,x45,x51] [941389280360259190070960405987362, 941389280076917201098523995127842] sub18_34 (by decide +kernel)
  theorem end18_34_45 : Remainder graph18_34.1 s18_34_45 18 reps18_34 :=
    close reps18_34 [x47,x52,x19,x65,x11,x14,x24,x25,x29,x21,x50,x51] [941389352613573182620698061160473, 941389352896915171593134472019993] sub18_34 (by decide +kernel)
  theorem end18_34_46 : Remainder graph18_34.1 s18_34_46 18 reps18_34 :=
    close reps18_34 [x34,x47,x56,x28,x65,x36,x11,x14,x16,x20,x12,x24,x45,x51,x55] [941389352896915171593134472020007, 946151799180792224697517284261891, 941389352896915171593134472020006, 946151799180792224697517284261892, 941389352613573182620698061160486, 946151799464134213669697003716612, 941389352613573182620698061160487, 946151799464134213669697003716611] sub18_34 (by decide +kernel)
  theorem end18_34_47 : Remainder graph18_34.1 s18_34_47 18 reps18_34 :=
    close reps18_34 [x34,x52,x56,x28,x65,x36,x11,x14,x16,x20,x12,x24,x45,x50] [946151799180792224697517284261906, 946151799464134213669697003716626] sub18_34 (by decide +kernel)
  theorem end18_34_48 : Remainder graph18_34.1 s18_34_48 18 reps18_34 :=
    close reps18_34 [x34,x47,x52,x28,x65,x36,x11,x14,x16,x20,x12,x25,x29,x45,x55] [946151799180792224697517284261911, 946151799464134213669697003716631] sub18_34 (by decide +kernel)
  theorem end18_34_49 : Remainder graph18_34.1 s18_34_49 18 reps18_34 :=
    close reps18_34 [x34,x47,x52,x19,x28,x36,x11,x16,x20,x25,x29,x45,x46,x50,x51,x55] [941389280361365994715382983016476, 946151799180792224697517284261912, 941389280361365994715382983016480, 946151799464134213669697003716638, 941389280078024005742946572156960, 946151799180792224697517284261918, 941389280078024005742946572156956, 946151799464134213669697003716632] sub18_34 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_34_50 : Remainder graph18_34.1 s18_34_50 18 reps18_34 :=
    close reps18_34 [x47,x52,x19,x28,x14,x16,x20,x24,x25,x29,x46,x50,x51,x55] [941389352613573182620698061160474, 941389280360259190070960405987354, 941389352896915171593134472019994, 941389280076917201098523995127834] sub18_34 (by decide +kernel)
  theorem end18_34_51 : Remainder graph18_34.1 s18_34_51 18 reps18_34 :=
    close reps18_34 [x52,x56,x19,x65,x11,x14,x16,x23,x24,x25,x29,x45,x46] [] sub18_34 (by decide +kernel)
  theorem end18_34_52 : Remainder graph18_34.1 s18_34_52 18 reps18_34 :=
    close reps18_34 [x47,x56,x19,x65,x11,x14,x16,x24,x25,x29,x45,x32] [43925987903878790528352560529445] sub18_34 (by decide +kernel)
  theorem end18_34_53 : Remainder graph18_34.1 s18_34_53 18 reps18_34 :=
    close reps18_34 [x47,x52,x19,x65,x11,x14,x16,x23,x24,x25,x29,x46,x55,x33] [616276513920182581144622575239184] sub18_34 (by decide +kernel)
  theorem end18_34_54 : Remainder graph18_34.1 s18_34_54 18 reps18_34 :=
    close reps18_34 [x47,x56,x28,x65,x11,x14,x16,x20,x12,x23,x24,x45,x51,x55,x32] [43925987904985595172776140259364, 941389280076917201098523995127844] sub18_34 (by decide +kernel)
  theorem end18_34_55 : Remainder graph18_34.1 s18_34_55 18 reps18_34 :=
    close reps18_34 [x47,x52,x28,x65,x11,x14,x16,x20,x12,x23,x24,x46] [] sub18_34 (by decide +kernel)
  theorem end18_34_56 : Remainder graph18_34.1 s18_34_56 18 reps18_34 :=
    close reps18_34 [x47,x56,x34,x28,x65,x36,x11,x14,x16,x20,x12,x23,x24,x45,x51,x55,x32] [946151799179685420053094707232781, 611536350558038492658245219647501, 946151799179685420053094707232782, 946151799179685420053094707232780, 611536350558038492658245219647502, 611536350558038492658245219647500] sub18_34 (by decide +kernel)
  theorem end18_34_57 : Remainder graph18_34.1 s18_34_57 18 reps18_34 :=
    close reps18_34 [x28,x52,x56,x34,x65,x36,x11,x14,x16,x20,x12,x23,x24,x45,x46,x50] [946151799179685420053094707232789] sub18_34 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_34_58 : Remainder graph18_34.1 s18_34_58 18 reps18_34 :=
    close reps18_34 [x47,x52,x34,x28,x65,x36,x11,x14,x16,x20,x12,x23,x25,x45,x51,x55] [946151799179685420053094707232793, 611536350558038492658245219647499] sub18_34 (by decide +kernel)
  theorem end18_34_59 : Remainder graph18_34.1 s18_34_59 18 reps18_34 :=
    close reps18_34 [x47,x52,x34,x28,x65,x36,x11,x14,x16,x20,x12,x24,x45,x46] [] sub18_34 (by decide +kernel)
  theorem end18_34_60 : Remainder graph18_34.1 s18_34_60 18 reps18_34 :=
    close reps18_34 [x52,x56,x34,x19,x65,x36,x11,x14,x20,x12,x23,x24,x25,x45,x46] [] sub18_34 (by decide +kernel)
  theorem end18_34_61 : Remainder graph18_34.1 s18_34_61 18 reps18_34 :=
    close reps18_34 [x28,x52,x56,x34,x19,x36,x11,x14,x20,x12,x23,x25,x29,x45,x55] [946151799179685420053094707232785] sub18_34 (by decide +kernel)
  theorem end18_34_62 : Remainder graph18_34.1 s18_34_62 18 reps18_34 :=
    close reps18_34 [x47,x52,x34,x19,x28,x36,x11,x16,x20,x23,x25,x29,x45,x46,x50,x51,x55,x33,x37] [43925915086094429322589243097110, 946151799179685420053094707232794, 941389280078024005742946572156957, 43925915369436418295025653956637, 941389280361365994715382983016470, 611536350558038492658245219647514] sub18_34 (by decide +kernel)
  theorem end18_34_63 : Remainder graph18_34.1 s18_34_63 18 reps18_34 :=
    close reps18_34 [x47,x52,x19,x28,x14,x16,x20,x23,x24,x51,x55,x33,x37] [616276513920182581144622575239190, 53428743189895873108334684848150] sub18_34 (by decide +kernel)
  theorem end18_34_64 : Remainder graph18_34.1 s18_34_64 18 reps18_34 :=
    close reps18_34 [x32,x30,x31,x36,x38,x40,x43,x22,x46,x14,x23,x51,x53,x15,x24,x57,x63,x18,x19] [611536278021382511135814462210063, 611536350556931688013564948512778] sub18_34 (by decide +kernel)
  theorem end18_34_65 : Remainder graph18_34.1 s18_34_65 18 reps18_34 :=
    close reps18_34 [x30,x31,x33,x36,x12,x39,x40,x43,x22,x46,x48,x14,x23,x51,x53,x15,x24,x16,x63,x19,x28,x11] [611536350556931688013564948512787, 611536277739147326808315013890067, 611536350556931688013564948512796, 611536350556931688013564948512800, 611536277739147326808315013890070, 611536277739147326808315013890064, 611536350556931688013564948512790, 611536350556931688013564948512784, 611536350274696503686065500192795, 611536350274696503686065500192799] sub18_34 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_34_66 : Remainder graph18_34.1 s18_34_66 18 reps18_34 :=
    close reps18_34 [x32,x31,x33,x36,x38,x39,x40] [] sub18_34 (by decide +kernel)
  theorem end18_34_67 : Remainder graph18_34.1 s18_34_67 18 reps18_34 :=
    close reps18_34 [x61] [] sub18_34 (by decide +kernel)
  theorem end18_34_68 : Remainder graph18_34.1 s18_34_68 18 reps18_34 :=
    close reps18_34 [x47,x52,x19,x28,x14] [] sub18_34 (by decide +kernel)
  theorem end18_34_69 : Remainder graph18_34.1 s18_34_69 18 reps18_34 :=
    close reps18_34 [x61] [] sub18_34 (by decide +kernel)
  theorem end18_34_70 : Remainder graph18_34.1 s18_34_70 18 reps18_34 :=
    close reps18_34 [x61] [] sub18_34 (by decide +kernel)
  theorem end18_34_71 : Remainder graph18_34.1 s18_34_71 18 reps18_34 :=
    close reps18_34 [x47,x52,x19,x28,x14,x15,x23,x25,x29,x51,x55,x33,x37] [616276586455731758022374064242743, 53428670654346696230326504439863] sub18_34 (by decide +kernel)
  theorem end18_34_72 : Remainder graph18_34.1 s18_34_72 18 reps18_34 :=
    close reps18_34 [x61] [] sub18_34 (by decide +kernel)
  theorem end18_34_73 : Remainder graph18_34.1 s18_34_73 18 reps18_34 :=
    close reps18_34 [x52,x56,x19,x65,x14,x15,x23,x24,x25,x50] [946151871715234596931102887641090, 946151871998576585903282607095810] sub18_34 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_34_74 : Remainder graph18_34.1 s18_34_74 18 reps18_34 :=
    close reps18_34 [x34,x47,x56,x28,x65,x36,x14,x15,x16,x20,x12,x23,x24,x51] [946151871715234596931102887641108, 946151871998576585903282607095828] sub18_34 (by decide +kernel)
  theorem end18_34_75 : Remainder graph18_34.1 s18_34_75 18 reps18_34 :=
    close reps18_34 [x47,x52,x28,x65,x36,x14,x15,x16,x20,x12,x23,x29] [] sub18_34 (by decide +kernel)
  theorem end18_34_76 : Remainder graph18_34.1 s18_34_76 18 reps18_34 :=
    close reps18_34 [x47,x52,x19,x28,x14,x16,x20,x24,x25,x29,x46,x50,x51,x55] [946151871715234596931102887641117, 946151799464134213669697003716637, 946151871998576585903282607095837, 946151799180792224697517284261917] sub18_34 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_34_0 : Remainder graph18_34.1 s18_34_77 18 reps18_34 := by
    apply branch18_34_0
    unfold kids18_34_0
    exact List.forall_mem_cons.mpr ⟨end18_34_1,List.forall_mem_cons.mpr ⟨end18_34_2,List.forall_mem_cons.mpr ⟨end18_34_3,List.forall_mem_cons.mpr ⟨end18_34_4,List.forall_mem_cons.mpr ⟨end18_34_5,List.forall_mem_cons.mpr ⟨end18_34_6,List.forall_mem_cons.mpr ⟨end18_34_7,List.forall_mem_cons.mpr ⟨end18_34_8,List.forall_mem_cons.mpr ⟨end18_34_9,List.forall_mem_cons.mpr ⟨end18_34_10,List.forall_mem_cons.mpr ⟨end18_34_11,List.forall_mem_cons.mpr ⟨end18_34_12,List.forall_mem_cons.mpr ⟨end18_34_13,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_34_1 : Remainder graph18_34.1 s18_34_78 18 reps18_34 := by
    apply branch18_34_1
    unfold kids18_34_1
    exact List.forall_mem_cons.mpr ⟨end18_34_14,List.forall_mem_cons.mpr ⟨end18_34_15,(by simp)⟩⟩
  private theorem joined18_34_2 : Remainder graph18_34.1 s18_34_79 18 reps18_34 := by
    apply branch18_34_2
    unfold kids18_34_2
    exact List.forall_mem_cons.mpr ⟨end18_34_16,List.forall_mem_cons.mpr ⟨end18_34_17,List.forall_mem_cons.mpr ⟨end18_34_18,List.forall_mem_cons.mpr ⟨end18_34_19,List.forall_mem_cons.mpr ⟨end18_34_20,List.forall_mem_cons.mpr ⟨end18_34_21,List.forall_mem_cons.mpr ⟨end18_34_22,List.forall_mem_cons.mpr ⟨end18_34_23,List.forall_mem_cons.mpr ⟨end18_34_24,List.forall_mem_cons.mpr ⟨end18_34_25,List.forall_mem_cons.mpr ⟨end18_34_26,List.forall_mem_cons.mpr ⟨end18_34_27,List.forall_mem_cons.mpr ⟨end18_34_28,List.forall_mem_cons.mpr ⟨end18_34_29,List.forall_mem_cons.mpr ⟨end18_34_30,List.forall_mem_cons.mpr ⟨end18_34_31,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_34_3 : Remainder graph18_34.1 s18_34_80 18 reps18_34 := by
    apply branch18_34_3
    unfold kids18_34_3
    exact List.forall_mem_cons.mpr ⟨end18_34_32,List.forall_mem_cons.mpr ⟨end18_34_33,List.forall_mem_cons.mpr ⟨end18_34_34,List.forall_mem_cons.mpr ⟨end18_34_35,List.forall_mem_cons.mpr ⟨end18_34_36,List.forall_mem_cons.mpr ⟨end18_34_37,List.forall_mem_cons.mpr ⟨end18_34_38,List.forall_mem_cons.mpr ⟨end18_34_39,List.forall_mem_cons.mpr ⟨end18_34_40,List.forall_mem_cons.mpr ⟨end18_34_41,List.forall_mem_cons.mpr ⟨end18_34_42,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_34_4 : Remainder graph18_34.1 s18_34_81 18 reps18_34 := by
    apply branch18_34_4
    unfold kids18_34_4
    exact List.forall_mem_cons.mpr ⟨end18_34_43,List.forall_mem_cons.mpr ⟨end18_34_44,List.forall_mem_cons.mpr ⟨end18_34_45,List.forall_mem_cons.mpr ⟨end18_34_46,List.forall_mem_cons.mpr ⟨end18_34_47,List.forall_mem_cons.mpr ⟨end18_34_48,List.forall_mem_cons.mpr ⟨end18_34_49,List.forall_mem_cons.mpr ⟨end18_34_50,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_34_5 : Remainder graph18_34.1 s18_34_82 18 reps18_34 := by
    apply branch18_34_5
    unfold kids18_34_5
    exact List.forall_mem_cons.mpr ⟨end18_34_51,List.forall_mem_cons.mpr ⟨end18_34_52,List.forall_mem_cons.mpr ⟨end18_34_53,List.forall_mem_cons.mpr ⟨end18_34_54,List.forall_mem_cons.mpr ⟨end18_34_55,List.forall_mem_cons.mpr ⟨end18_34_56,List.forall_mem_cons.mpr ⟨end18_34_57,List.forall_mem_cons.mpr ⟨end18_34_58,List.forall_mem_cons.mpr ⟨end18_34_59,List.forall_mem_cons.mpr ⟨end18_34_60,List.forall_mem_cons.mpr ⟨end18_34_61,List.forall_mem_cons.mpr ⟨end18_34_62,List.forall_mem_cons.mpr ⟨end18_34_63,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_34_6 : Remainder graph18_34.1 s18_34_83 18 reps18_34 := by
    apply branch18_34_6
    unfold kids18_34_6
    exact List.forall_mem_cons.mpr ⟨end18_34_64,List.forall_mem_cons.mpr ⟨end18_34_65,List.forall_mem_cons.mpr ⟨end18_34_66,(by simp)⟩⟩⟩
  private theorem joined18_34_7 : Remainder graph18_34.1 s18_34_84 18 reps18_34 := by
    apply branch18_34_7
    unfold kids18_34_7
    exact List.forall_mem_cons.mpr ⟨end18_34_67,List.forall_mem_cons.mpr ⟨end18_34_68,List.forall_mem_cons.mpr ⟨end18_34_69,List.forall_mem_cons.mpr ⟨end18_34_70,List.forall_mem_cons.mpr ⟨end18_34_71,List.forall_mem_cons.mpr ⟨end18_34_72,(by simp)⟩⟩⟩⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_34_8 : Remainder graph18_34.1 s18_34_85 18 reps18_34 := by
    apply branch18_34_8
    unfold kids18_34_8
    exact List.forall_mem_cons.mpr ⟨end18_34_73,List.forall_mem_cons.mpr ⟨end18_34_74,List.forall_mem_cons.mpr ⟨end18_34_75,List.forall_mem_cons.mpr ⟨end18_34_76,(by simp)⟩⟩⟩⟩
  private theorem joined18_34_9 : Remainder graph18_34.1 s18_34_86 18 reps18_34 := by
    apply branch18_34_9
    unfold kids18_34_9
    exact List.forall_mem_cons.mpr ⟨end18_34_0,List.forall_mem_cons.mpr ⟨joined18_34_0,List.forall_mem_cons.mpr ⟨joined18_34_1,List.forall_mem_cons.mpr ⟨joined18_34_2,List.forall_mem_cons.mpr ⟨joined18_34_3,List.forall_mem_cons.mpr ⟨joined18_34_4,List.forall_mem_cons.mpr ⟨joined18_34_5,List.forall_mem_cons.mpr ⟨joined18_34_6,List.forall_mem_cons.mpr ⟨joined18_34_7,List.forall_mem_cons.mpr ⟨joined18_34_8,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_34 : Pack.Checked graph18_34.1 18 reps18_34 :=
  Orchard.Stage.finish joined18_34_9
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_34LL : passes 18 ((reps18_34.take 28).take 14) = true := by decide +kernel
  private theorem good18_34LR : passes 18 ((reps18_34.take 28).drop 14) = true := by decide +kernel
  private theorem good18_34L : passes 18 (reps18_34.take 28) = true := divide 14 good18_34LL good18_34LR
  private theorem good18_34RL : passes 18 ((reps18_34.drop 28).take 14) = true := by decide +kernel
  private theorem good18_34RR : passes 18 ((reps18_34.drop 28).drop 14) = true := by decide +kernel
  private theorem good18_34R : passes 18 (reps18_34.drop 28) = true := divide 14 good18_34RL good18_34RR
  private theorem good18_34 : passes 18 reps18_34 = true := divide 28 good18_34L good18_34R
end
theorem valid18_34 : ∀ k ∈ reps18_34, Packing (Keys.row 18 k) := sound good18_34
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_34 : List Nat := [0x69b5895674ab46837835b27924523a19a14713612b08a034026015,0x9ab78956746845b36b35825924723a16914a13712b08a034026015,0x9ab78956b45836834726725924a23b16915714b13a08a046035012,0x89a59b56747846b3ab35826924523717914a13612b06803402a015]
def set18_34_0 : List Pair := (Classify.Pack.Term.reps18_34.drop 0).zip [.s 0x110012000100000000000600100003000300b300000900020500a00a00010900000101,.s 0x8000200020002000100000413000100000402011103000100019c0303020e,.s 0x200010200000000030003000201000002003e000200020000013c0000013a000402e5,.s 0x100000100000000000003000000010003000100030003002901090000010000a80404,.k,.a 0x9a127806a37163562534504b1b234af41200132a132a0 0x20080000 1 [0xc0000169b],.s 0x30300030301010203000200440112013001880100002800b200d4010601a001884306,.s 0x1100320a050006000200020102000602360004090409b8010000000200008c0be0]
def set18_34_8 : List Pair := (Classify.Pack.Term.reps18_34.drop 8).zip [.s 0x3000104000102020000001a004102000081010000210010018a021100a010020041,.s 0x300000403050204000601040041028206130100002100110002000503a0100c0145,.s 0x3000009030a014000910042060000000060003c0302020a053a00080302008001802210,.s 0x300000403050206000a01020021000a0613002103000011010200050311100c0545,.s 0x100150a05080600060100000103030613000500050a39010600050210003c0004,.a 0xb1524a081491758836477235660412f45300132513250 0x200008a9 1 [0x30c08100023ab],.s 0x3014403000100030c002a00200800033300080000032800b9080e0a40020021820c5a,.a 0xb1524a0814917588346772345f4601613250123512350 0xa0020000 44 [0x5080dc100023ab,0x20c0602027040880000469b]]
def set18_34_16 : List Pair := (Classify.Pack.Term.reps18_34.drop 16).zip [.s 0xa000000000005000200000002000641460042000401044100030200000102038002a8,.s 0x3001200040c04000e00000102000700410433000908810301414200040501012c005c,.s 0x100028080302000000000209000100001b000404210003020200020149028202b2,.s 0x1100010800000100010008090000000000000a01020000003600000402009c0084,.s 0x20001000001000003000300020002000000b000020100000201b2000000b00002046e,.s 0x1010000010000010001000001000100000005000500b1000c0005000900b40303,.a 0xb1524a0814916258345660472f4570f71300123512350 0x41010124 1 [0x1840b041a080c0000423a,0x30826102c10a820d0406002c0000736b],.s 0x6000204010008004000000020040600000100040000020303039906030380]
def set18_34_24 : List Pair := (Classify.Pack.Term.reps18_34.drop 24).zip [.k,.a 0xb1a24a082991578836454607172356f61200132513250 0x20080134 1 [0x80000135b],.a 0xb1624a0812915268364560475f4710f72300132513250 0x1a2010138 8288 [0x480c603982184df0851e08310049181012450c0d8142039c50404910501204102071030d084080e70c500c030c7230847a4820ccfd08211f43085a10c16d1411049604557ec206ac70424a7010c12f04604b84041a34a,0xbb8084043820c457082173c2040490c503643100d80c212582140910c1b80810c5c50456d101134a704254f41040e35b,0x4808501202106da08114402000490c2024430456e08208ec10812e04504b8111fda04154f01000c789,0x4804104b8004029ab],.a 0xb1423a0813915268364560471f4730f72500123512350 0x21030124 1 [0xc0080124a,0x81080156b],.a 0xb1625a0814915268364560475f4720f71300123512350 0x608308a9 2 [0x1430e420903054205020d010901040723a,0x141054101410d4109000d000406789],.a 0xb1624915268a03660574f5720f7130a14230123412340 0x808308a9 9 [0x3084284194410620660c45040a8408a202d0c23061942080b458,0x704260201c10403789,0xa008700328421c20cc086a044300110004c10440814020e41080c9ab],.s 0x400080408040804010000000300010000000105010001000105910013009c,.k]
def set18_34_32 : List Pair := (Classify.Pack.Term.reps18_34.drop 32).zip [.s 0x3000100030003010301020004003200200002000e0020013401000082000c04fb,.a 0xb1a24a042991578806454716372356f61200132513250 0xc00c0000 4 [0x82200cc3000235b,0x203000138a,0xd80000169b],.s 0x1100010002000101010100090001140100000a0884000600b201060082008e4345,.s 0x110002000200010202000808860110010401020902000200b601060082008e43e8,.s 0x41000000000109201303812102050600881024031200480130005006060122001a6061,.s 0x41000003000109200100112104050600200008001000480032005406060122011222e8,.a 0xb1624a021992678806356347571423f25100134513450 0x400019a8 2 [0x10000013ab],.a 0xb1524a021992578806352613771456f63400134513450 0x80020132 8 [0x20000013ab,0x4020340000248a,0x480000169b]]
def set18_34_40 : List Pair := (Classify.Pack.Term.reps18_34.drop 40).zip [.s 0x80001000304000000010605020182010600000106010200060182031e420a,.s 0x20003020201000005000a00200030020601a20106010401a00008033601a20012456c,.s 0x3000501010103000400a601080321030900030035030102b1202203150201011204d5,.s 0x300000000060004010400000005024300800101008103012220000000810280038c,.s 0x100050006010400000001030300010001000502a101060000000100a60380,.k,.s 0x700050202000a000a042a006a0321000304150221062000052120023000200300060d,.a 0x9172680635723566b134b243aa0412f45100132513250 0x20000136 1 [0x3040c00002478,0x820200081000359b]]
def set18_34_48 : List Pair := (Classify.Pack.Term.reps18_34.drop 48).zip [.a 0x9172680635723566b134b243a50412f4a100132a132a0 0x20001798 1 [],.s 0x300000006030500000206010400210000061700210000002104020005001020000106,.s 0x20002000000000003000000030003002d000100030001050100000100010000ac,.a 0x9162780637715466b235b143aa0412f42300132513250 0x20080000 4 [0x80000189a],.s 0x60011000404010328080401000320020220a001010805003100a60005008000bc09c1,.s 0x20003000300090003030301280006000e00220002000005a2005c0524012001000680,.s 0x8030a0003002100010300000c0122044e0082010001880100001e002221a0010c4402,.s 0x120002000400040202000c080001280080010009000300000600060080028e4243]
def set18_34_56 : List Pair := (Classify.Pack.Term.reps18_34.drop 56).zip [.s 0x110002000200010202000808040110018001020902000200b601060082008e43e8]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_34_0 : good 18 openCases18_34 set18_34_0 = true := by decide +kernel
  private theorem pass18_34_8 : good 18 openCases18_34 set18_34_8 = true := by decide +kernel
  private theorem pass18_34_16 : good 18 openCases18_34 set18_34_16 = true := by decide +kernel
  private theorem pass18_34_24 : good 18 openCases18_34 set18_34_24 = true := by decide +kernel
  private theorem pass18_34_32 : good 18 openCases18_34 set18_34_32 = true := by decide +kernel
  private theorem pass18_34_40 : good 18 openCases18_34 set18_34_40 = true := by decide +kernel
  private theorem pass18_34_48 : good 18 openCases18_34 set18_34_48 = true := by decide +kernel
  private theorem pass18_34_56 : good 18 openCases18_34 set18_34_56 = true := by decide +kernel
end
def table18_34 := set18_34_0 ++ set18_34_8 ++ set18_34_16 ++ set18_34_24 ++ set18_34_32 ++ set18_34_40 ++ set18_34_48 ++ set18_34_56
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_34 : Eliminate 18 Classify.Pack.Term.reps18_34 openCases18_34 := by
  exact Audit.Short.finish table18_34 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_34_0 pass18_34_8) pass18_34_16) pass18_34_24) pass18_34_32) pass18_34_40) pass18_34_48) pass18_34_56) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_34 : List Nat := [0x9ab78956b45836834726725924a23b16915714b13a08a046035012]
theorem final18_34 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_34 retained18_34 :=
  finish18 _ _ _ screened18_34 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_35 : Certificate := ([(0,7),(0,10),(0,11),(1,8),(1,9),(1,11),(2,8),(3,9),(4,9),(5,10),(6,10),(8,11)],[0,1,2,7,8,9,10,11,3,4,5,6],1329620,4)
end Orchard.Orbit
namespace Orchard.Stage
def s18_35_0 : List Triple := Classify.Keys.row 4 0x16029038045
def s18_35_1 : List Triple := Classify.Keys.row 7 0x1602903405812a137145
def s18_35_2 : List Triple := Classify.Keys.row 7 0x1602903405812713a145
def s18_35_3 : List Triple := Classify.Keys.row 7 0x1602903405812513a147
def s18_35_4 : List Triple := Classify.Keys.row 7 0x1602903405812413a157
def s18_35_5 : List Triple := Classify.Keys.row 7 0x1602903405812413517a
def s18_35_6 : List Triple := Classify.Keys.row 7 0x1602503408912a137145
def s18_35_7 : List Triple := Classify.Keys.row 7 0x1602503408912713a145
def s18_35_8 : List Triple := Classify.Keys.row 7 0x1602503408912413a157
def s18_35_9 : List Triple := Classify.Keys.row 7 0x1602503408912413517a
def s18_35_10 : List Triple := Classify.Keys.row 4 0x16024038059
def s18_35_11 : List Triple := Classify.Keys.row 4 0x16024035089
def s18_35_12 : List Triple := Classify.Keys.row 7 0x1402903805612a136157
def s18_35_13 : List Triple := Classify.Keys.row 7 0x1402903805612613a157
def s18_35_14 : List Triple := Classify.Keys.row 7 0x1402903805612613517a
def s18_35_15 : List Triple := Classify.Keys.row 4 0x14029036058
def s18_35_16 : List Triple := Classify.Keys.row 4 0x14026038059
def s18_35_17 : List Triple := Classify.Keys.row 4 0x14026035089
def s18_35_18 : List Triple := Classify.Keys.row 4 0x14023059068
def s18_35_19 : List Triple := Classify.Keys.row 7 0x1402305608912a136157
def s18_35_20 : List Triple := Classify.Keys.row 7 0x1402305608912613a157
def s18_35_21 : List Triple := Classify.Keys.row 7 0x1402305608912613517a
def s18_35_22 : List Triple := Classify.Keys.row 4 0x12038046059
def s18_35_23 : List Triple := Classify.Keys.row 7 0x1203604508913a147156
def s18_35_24 : List Triple := Classify.Keys.row 7 0x1203604508913a146157
def s18_35_25 : List Triple := Classify.Keys.row 7 0x1203604508913514617a
def s18_35_26 : List Triple := Classify.Keys.row 7 0x1203604508913415617a
def s18_35_27 : List Triple := Classify.Keys.row 7 0x1203405906813a147156
def s18_35_28 : List Triple := Classify.Keys.row 7 0x1203405906813a146157
def s18_35_29 : List Triple := Classify.Keys.row 7 0x1203405906813a145167
def s18_35_30 : List Triple := Classify.Keys.row 7 0x1203405906813614517a
def s18_35_31 : List Triple := Classify.Keys.row 7 0x1203405608913a146157
def s18_35_32 : List Triple := Classify.Keys.row 7 0x1203405608913614517a
def s18_35_33 : List Triple := Classify.Keys.row 4 0x16029034058
def s18_35_34 : List Triple := Classify.Keys.row 4 0x16025034089
def s18_35_35 : List Triple := Classify.Keys.row 4 0x14029038056
def s18_35_36 : List Triple := Classify.Keys.row 4 0x14023056089
def s18_35_37 : List Triple := Classify.Keys.row 4 0x12036045089
def s18_35_38 : List Triple := Classify.Keys.row 4 0x12034059068
def s18_35_39 : List Triple := Classify.Keys.row 4 0x12034056089
def s18_35_40 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_35_0 : List (List Triple) := [s18_35_1,s18_35_2,s18_35_3,s18_35_4,s18_35_5]
private def maps18_35_0 : List Nat := [946151871716341401575525464670212,946151871716341401575525464670211,946151871999683390547705184124932,946151871999683390547705184124931,946151871716341401575525464670210,946151871999683390547705184124930,946151871716341401575525464670209,946151871999683390547705184124929,946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_35_1 : List (List Triple) := [s18_35_6,s18_35_7,s18_35_8,s18_35_9]
private def maps18_35_1 : List Nat := [946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124931,946151871999683390547705184124930,946151871716341401575525464670209,946151871999683390547705184124929,946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_35_2 : List (List Triple) := [s18_35_12,s18_35_13,s18_35_14]
private def maps18_35_2 : List Nat := [946151799464134213669697003716610,946151799464134213669697003716609,946151871999683390547705184124930,946151871999683390547705184124929,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_35_3 : List (List Triple) := [s18_35_19,s18_35_20,s18_35_21]
private def maps18_35_3 : List Nat := [946151799464134213669697003716610,946151799464134213669697003716609,946151871999683390547705184124930,946151871999683390547705184124929,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_35_4 : List (List Triple) := [s18_35_23,s18_35_24,s18_35_25,s18_35_26]
private def maps18_35_4 : List Nat := [946151799180792224697517284261891,946151799180792224697517284261890,946151799180792224697517284261889,946151799180792224697517284261888,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_35_5 : List (List Triple) := [s18_35_27,s18_35_28,s18_35_29,s18_35_30]
private def maps18_35_5 : List Nat := [946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124931,946151871716341401575525464670209,946151871716341401575525464670208,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_35_6 : List (List Triple) := [s18_35_31,s18_35_32]
private def maps18_35_6 : List Nat := [946151799464134213669697003716609,946151799180792224697517284261888,946151799180792224697517284261889,946151871716341401575525464670208,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_35_7 : List (List Triple) := [s18_35_0,s18_35_33,s18_35_34,s18_35_10,s18_35_11,s18_35_35,s18_35_15,s18_35_16,s18_35_17,s18_35_18,s18_35_36,s18_35_22,s18_35_37,s18_35_38,s18_35_39]
private def maps18_35_7 : List Nat := [946151799180792224697517284261902,946151799464134213669697003716621,946151871716341401575525464670221,946151799464134213669697003716620,946151799180792224697517284261899,946151799180792224697517284261900,946151871716341401575525464670219,946151799464134213669697003716619,946151871999683390547705184124939,946151871716341401575525464670218,946151799180792224697517284261897,946151871716341401575525464670217,946151799180792224697517284261896,946151799180792224697517284261895,946151871716341401575525464670216,946151871716341401575525464670215,946151799180792224697517284261894,946151871716341401575525464670214,946151871716341401575525464670213,946151799464134213669697003716618,946151799464134213669697003716617,946151871999683390547705184124937,946151799464134213669697003716616,946151799464134213669697003716615,946151871999683390547705184124936,946151871999683390547705184124935,946151799464134213669697003716614,946151871999683390547705184124934,946151799464134213669697003716613,946151799180792224697517284261892,946151799180792224697517284261891,946151799464134213669697003716612,946151799464134213669697003716611,946151799464134213669697003716610,946151799464134213669697003716609,946151799180792224697517284261888,946151799464134213669697003716608,946151871716341401575525464670212,946151871716341401575525464670211,946151871999683390547705184124932,946151871999683390547705184124931,946151871716341401575525464670210,946151871716341401575525464670209,946151871716341401575525464670208,946151871999683390547705184124928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_35_0 : allSteps graph18_35.1 kids18_35_0 (starPaths graph18_35.1 s18_35_33 0xba9876543201 8) maps18_35_0 = true := by decide +kernel
  theorem branch18_35_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_35_0, Remainder graph18_35.1 B m keys) :
      Remainder graph18_35.1 s18_35_33 m keys :=
    reduce 0xba9876543201 8 maps18_35_0 pass18_35_0 h
  private theorem pass18_35_1 : allSteps graph18_35.1 kids18_35_1 (starPaths graph18_35.1 s18_35_34 0xba9876543201 8) maps18_35_1 = true := by decide +kernel
  theorem branch18_35_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_35_1, Remainder graph18_35.1 B m keys) :
      Remainder graph18_35.1 s18_35_34 m keys :=
    reduce 0xba9876543201 8 maps18_35_1 pass18_35_1 h
  private theorem pass18_35_2 : allSteps graph18_35.1 kids18_35_2 (starPaths graph18_35.1 s18_35_35 0xba9876543201 8) maps18_35_2 = true := by decide +kernel
  theorem branch18_35_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_35_2, Remainder graph18_35.1 B m keys) :
      Remainder graph18_35.1 s18_35_35 m keys :=
    reduce 0xba9876543201 8 maps18_35_2 pass18_35_2 h
  private theorem pass18_35_3 : allSteps graph18_35.1 kids18_35_3 (starPaths graph18_35.1 s18_35_36 0xba9876543201 8) maps18_35_3 = true := by decide +kernel
  theorem branch18_35_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_35_3, Remainder graph18_35.1 B m keys) :
      Remainder graph18_35.1 s18_35_36 m keys :=
    reduce 0xba9876543201 8 maps18_35_3 pass18_35_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_35_4 : allSteps graph18_35.1 kids18_35_4 (starPaths graph18_35.1 s18_35_37 0xba9876543201 8) maps18_35_4 = true := by decide +kernel
  theorem branch18_35_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_35_4, Remainder graph18_35.1 B m keys) :
      Remainder graph18_35.1 s18_35_37 m keys :=
    reduce 0xba9876543201 8 maps18_35_4 pass18_35_4 h
  private theorem pass18_35_5 : allSteps graph18_35.1 kids18_35_5 (starPaths graph18_35.1 s18_35_38 0xba9876543201 8) maps18_35_5 = true := by decide +kernel
  theorem branch18_35_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_35_5, Remainder graph18_35.1 B m keys) :
      Remainder graph18_35.1 s18_35_38 m keys :=
    reduce 0xba9876543201 8 maps18_35_5 pass18_35_5 h
  private theorem pass18_35_6 : allSteps graph18_35.1 kids18_35_6 (starPaths graph18_35.1 s18_35_39 0xba9876543201 8) maps18_35_6 = true := by decide +kernel
  theorem branch18_35_6 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_35_6, Remainder graph18_35.1 B m keys) :
      Remainder graph18_35.1 s18_35_39 m keys :=
    reduce 0xba9876543201 8 maps18_35_6 pass18_35_6 h
  private theorem pass18_35_7LL : allSteps graph18_35.1 kids18_35_7 (List.take 11 (List.take 22 (starPaths graph18_35.1 s18_35_40 0xba9876543210 8))) (List.take 11 (List.take 22 maps18_35_7)) = true := by decide +kernel
  private theorem pass18_35_7LR : allSteps graph18_35.1 kids18_35_7 (List.drop 11 (List.take 22 (starPaths graph18_35.1 s18_35_40 0xba9876543210 8))) (List.drop 11 (List.take 22 maps18_35_7)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_35_7L : allSteps graph18_35.1 kids18_35_7 (List.take 22 (starPaths graph18_35.1 s18_35_40 0xba9876543210 8)) (List.take 22 maps18_35_7) = true := divide 11 pass18_35_7LL pass18_35_7LR
  private theorem pass18_35_7RL : allSteps graph18_35.1 kids18_35_7 (List.take 11 (List.drop 22 (starPaths graph18_35.1 s18_35_40 0xba9876543210 8))) (List.take 11 (List.drop 22 maps18_35_7)) = true := by decide +kernel
  private theorem pass18_35_7RR : allSteps graph18_35.1 kids18_35_7 (List.drop 11 (List.drop 22 (starPaths graph18_35.1 s18_35_40 0xba9876543210 8))) (List.drop 11 (List.drop 22 maps18_35_7)) = true := by decide +kernel
  private theorem pass18_35_7R : allSteps graph18_35.1 kids18_35_7 (List.drop 22 (starPaths graph18_35.1 s18_35_40 0xba9876543210 8)) (List.drop 22 maps18_35_7) = true := divide 11 pass18_35_7RL pass18_35_7RR
  private theorem pass18_35_7 : allSteps graph18_35.1 kids18_35_7 (starPaths graph18_35.1 s18_35_40 0xba9876543210 8) maps18_35_7 = true := divide 22 pass18_35_7L pass18_35_7R
  theorem branch18_35_7 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_35_7, Remainder graph18_35.1 B m keys) :
      Remainder graph18_35.1 s18_35_40 m keys :=
    reduce 0xba9876543210 8 maps18_35_7 pass18_35_7 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_35 : List Nat := [0x79a69b6785894ab45738a35b27b25623414613712a048036029015,0x79a69b67858957b4ab38a34525624723b14613712a048036029015,0x79a69b67858947b45638a35b2ab25723414a137126048036029015,0x79a69b67858957b45638a34b2ab24723514a137126048036029015,0x79a69b5894ab47838a36735b27b25623415714612a068045029013,0x79a69b5894ab47838a37b35626725b23415714612a068045029013,0x79a69b58957b47838a35634b2ab24623716714a125068045029013,0x79a69b58957b47838a36734b2ab24623515614a127068045029013,0x79a69b58947845b38a37b3562ab25724616714a123068034029015,0x79a69b58956747845b38a37b2ab24623514a136127068034029015,0x79a69b58948a47b3ab37835626725b23415714612a068045029013,0x79a69b58957b48a3ab37834626724b23515614712a068045029013,0x79a69b58956748a45b3ab37827b24623514713612a068034029015,0x79a69b58957b48a4563ab37826724b23514713612a068034029015,0x79a68959b5784ab38a36b34727b24623516714512a056048029013,0x79a68959b5784ab38a37b34626b24723516714512a056048029013,0x79a68959b5784ab45638a37b26b24723516713412a048036029015,0x79a68967b59b5784ab38a34525624723b14613712a048036029015,0x79a68959b57846b38a37b3452ab24723616714a125056048029013,0x79a68959b57847b38a36b3452ab24623716714a125056048029013,0x79a68959b57846b38a37b3452ab25624716714a123048036029015,0x79a68967b59b57845638a34b2ab24723514a137126048036029015,0x89a79b5694ab47837a36b35826725b23415714612a068045029013,0x89a79b67856946b4573ab35825b24a23717a134126048036029015,0x89a79b67856946b4573ab35827a25b23414a137126048036029015,0x89a79b56947846b3ab36735827a25b23415714a126068045029013,0x89a79b5785694ab36735b34826b24723a17a146125068045029013,0x89a79b57856946b37a35b3482ab24723616714a125068045029013,0x89a79b56947845b3ab36735826b25724a17a146123068034029015,0x89a79b67856945b3ab35834726b25724a17a146123048036029015,0x89a79b67856947a45b3ab35826b25723414613712a048036029015,0x89a79b56947845b37a36b3582ab25724616714a123068034029015,0x89a7ab69b67857945635834b25b24a23714713a126048036029015,0x89a7ab69b67857945635834b25b24723a14a137126048036029015,0x89a7ab69b57947836735834b25b24623a15614a127068045029013,0x89a69b6785794ab45637b35827a25b23414713a126048036029015,0x89a69b5794ab47837b35834626725b23a17a156124068045029013,0x89a69b6785794ab45637b35825b24723a17a134126048036029015,0x89a69b57947b4583ab37835627a25b24616714a123068034029015,0x89a69b57956847b3ab37834527a25b24616714a123048036029015,0x89a69b67857947b4563ab35827a25b23414a137126048036029015,0x89a69b57947b4583ab37835626725b24a17a146123068034029015,0x89a69b57956847b3ab37834526725b24a17a146123048036029015,0x89a69b67857947b4563ab35825b24a23717a134126048036029015,0x89a69b57956847b37835b34a2ab26724517a146123048036029015,0x89a69b5795684ab46737835b27b24523a17a134126048036029015,0x89a7ab69b57946745837835b25624b23a14a136127068034029015,0x89a69b67857945b37b35834a2ab24723617a146125056048029013,0x89a69b67857945b3ab35834727b24a23617a146125056048029013,0x89a69b57956846745b3ab37827b24a23517a134126048036029015,0x89a69b57956847a45b3ab37827b24623516713412a048036029015,0x89a69b57947845b3ab36735827b25624a17a146123068034029015,0x89a69b67857945b37b35834a2ab25624717a146123048036029015,0x89a69b67857945b3ab35834727b25624a17a146123048036029015,0x89a69b67857947a45b37b3582ab25623414613a127048036029015,0x89a7ab69b67857945b35834725624a23b14613a127048036029015,0x89a69b67857947a45b3ab35827b25623414613712a048036029015,0x89a7ab69b67857945b35834a25624723b14613712a048036029015,0x89a7ab67959b56845737834b26b24a23514613a127048036029015,0x89a67959b4ab47837b35834626b25723a17a156124068045029013,0x89a67959b5784ab37b35634826b24723a17a146125068045029013,0x89a67959b5784ab37b36834526b24723a17a146125056048029013,0x89a67959b47b4583ab37835626b25724a17a146123068034029015,0x89a67959b56847b3ab37834526b25724a17a146123048036029015,0x89a67959b57847b3ab35634826b24a23717a146125068045029013,0x89a67959b57847b3ab36834526b24a23717a146125056048029013,0x89a7ab67959b47845636b35825724b23a14a137126068034029015,0x89a67959b57847b37a36b3482ab24623515614a127068045029013,0x89a67959b5784ab37a36b34827b24623515614712a068045029013,0x89a67959b4ab47837a36b35827b25623415714612a068045029013,0x89a7ab67959b47836b35834a25624b23715714612a068045029013,0x89a67959b56846b4573ab37827b24a23517a134126048036029015,0x89a7ab67959b56846b37834525724a23b14713a126048036029015,0x89a67959b47846b37b35834a2ab25723617a156124068045029013,0x9ab78956947b45838a36735b26b25724a17a146123068034029015,0x9ab78956947b45838a36b35726725b24a17a146123068034029015,0x9ab78956947b45838a36b35727a25b24616714a123068034029015,0x9ab78957b56946745838a36b27a24b23514a137126068034029015,0x9ab78957b56948a36735834b26b24723a17a146125068045029013,0x9ab78957b56948a36b35834726724b23a17a146125068045029013,0x9ab78956948a47b37a36b35826725b23415714612a068045029013,0x9ab78967b56948a37a35834b25b24723615714612a068045029013,0x9ab78957b56948a46b37a35826724523b14713612a068034029015,0x9ab78967b56948a45b37a35825724623b14713612a068034029015,0x9ab78a68957945b36b35834727b24623a16714a125056048029013,0x9ab78a68957945b37b35834626b24723a16714a125056048029013,0x9ab78a68957946b37b35834a25b24723616714512a056048029013,0x9ab78a68957947b36b35834a25b24623716714512a056048029013,0x9ab78a68957956b46735834b27b24523a14a137126048036029015,0x9ab78a68967b57945635834b25b24723a14a137126048036029015,0x9ab78a68967b57945635834b25b24a23714713a126048036029015,0x9ab78a68967b57945b35834725624a23b14613a127048036029015,0x9ab78a68957956b47b35834a26724523b14613712a048036029015,0x9ab78a68967b57945b35834a25624723b14613712a048036029015,0x9ab67958956b47838a35734b27b24a23617a146125068045029013,0x9ab67958957b47838a35634b26b24a23717a146125068045029013,0x9ab67958957b48a37835634b26b24723a17a146125068045029013,0x9ab67958948a47b37835b34626b25723a17a156124068045029013,0x9ab78a67958947b36b35734825b24623a15614a127068045029013,0x9ab67958956b47838a37b34627a24b23515714a126068045029013,0x9ab67958947846b38a37b35627a25b23415714a126068045029013,0x9ab78a67958946b37b35634825b24723a15714a126068045029013,0x9ab67958957b47845638a36b27a24b23514a137126068034029015,0x9ab67958957b47846b38a35627a24523b14a137126068034029015,0x9ab67958947845b38a36b35727b25624a17a146123068034029015,0x9ab67958947845b38a37b35626b25724a17a146123068034029015,0x9ab78957b56846738a34b26b25924a23717a145136069048035012,0x9ab67858957b46b38a34727925624a23b17a145136069048035012,0x9ab78957b56846b38a34726725924a23b17a145136069048035012,0x78959b5684ab46738a37b29a26b25723417a145136069048035012,0x78967b59b5684ab38a34729a25724623b17a145136069048035012,0x79b67858956b4ab38a34729a25724623b17a145136069048035012,0x89a79b57856b47a36834b2ab25924623716714513a069048035012,0x79b78a58956b4ab36834729a25724623b16714513a069048035012,0x89a79b57856b4ab36834727a25924623b16714513a069048035012,0x89a59b57847a46b37b3682ab27925623416714513a069048035012,0x89a7ab59b57846b36834727925624a23b16714513a069048035012,0x9ab78a58957b46b36834727925624a23b16714513a069048035012,0x89a59b5784ab46737b36827926b24523a17a156134069048035012,0x89a7ab59b57846736834b27926b24523a15614a137069048035012,0x89a79b57846745b3ab36826b25924a23717a156134069048035012,0x89a79b57846745b3ab36827a26b25923415614a137069048035012,0x79b78a58946745b3ab36829a26b25723415614a137069048035012,0x79b78a58946b4573ab36829a26725b23415614a137069048035012,0x9ab78a58957b46736834b27926b24523a15614a137069048035012,0x9ab78a67b58945736834b27925b24623a15614a137069048035012,0x9ab67858946b45738a37b27925b24a23617a156134069048035012,0x79b6785894ab45738a36b29a25b24623717a156134069048035012,0x89a79b56846745b3ab37827a26b25923415714a136069048035012,0x89a7ab59b56846737834b27926b24523a15714a136069048035012,0x7ab78959b56846738a34b29a26b24523715714a136069048035012,0x7ab78959b56846b38a34729a26724523b15714a136069048035012,0x9ab78956846745b38a37b27a26b25923415714a136069048035012,0x9ab78967b56845b38a34727a25924623b15714a136069048035012,0x79b78a58956b4ab36834729a26724523b15714613a069048035012,0x9ab78a67b58945b36834727925624a23b15714613a069048035012,0x89a79b56847a45b37836b2ab26725923415714613a069048035012,0x89a67b59b56847a37834b2ab27924523615714613a069048035012,0x9ab67858956b47b38a35734627924a23b17a145126069048025013,0x9ab67858957b46b38a35634727924a23b17a145126069048025013,0x78959b5684ab46738a36b35729a27b23417a145126069048025013,0x78967b59b5684ab38a35734629a24723b17a145126069048025013,0x79b67858956b4ab38a35734629a24723b17a145126069048025013,0x89a67857956b47b3ab35834629b24a23717a145126069048025013,0x89a67857956b4ab37b35834629b24723a17a145126069048025013,0x89a67b5795684ab37835b34629b24723a17a145126069048025013,0x9ab78a58956b47b36835734a27924623b16714512a069048025013,0x89a7ab57956846b37835b34a29b24723616714512a069048025013,0x89a59b5784ab46737b36834527926b23a17a156124069048025013,0x89a67b59b5784ab37a36834527924623b15614712a069048025013,0x79b78a58946745b3ab36835729a26b23415614a127069048025013,0x9ab78a67b58945b36835734a27924623b15614712a069048025013,0x89a67859b46b45737b35834a2ab27923617a156124069048025013,0x89a67859b4ab45737b35834627926b23a17a156124069048025013,0x89a7ab67857945b36b35834729b24623a15614a127069048025013,0x89a7ab67857945b36b35834a29b24623715614712a069048025013,0x79b6785894ab45738a35b34629a26b23717a156124069048025013,0x79a67858957b4ab38a36b34529b24623715614712a069048025013,0x79b78a58956b4673ab36834529a24b23715714a126069048025013,0x9ab78a58956b46737b36834527924b23a15714a126069048025013,0x9ab78a67b58945636835b34727924b23a15714a126069048025013,0x89a67859b47b45637a36b3582ab27923415714a126069048025013,0x89a7ab59b56846737836b34527924b23a15714a126069048025013,0x89a7ab67859b45636b35834727924b23a15714a126069048025013,0x7ab78959b56846738a36b34529a24b23715714a126069048025013,0x7ab78959b56846b38a36734529a24723b15714a126069048025013,0x9ab67858947a45b38a37b35627926b23415714612a069048025013,0x89a67b59b56847a3ab37834527924b23615714612a069048025013,0x9ab67858956b47a38a37b34527924b23615714612a069048025013,0x79a67858956b4ab38a37b34529b24723615714612a069048025013,0x89a79b57856b4673ab36834527a25924b14a137126069048023015,0x89a67b59b57847a3ab36834527925624b14613712a069048023015,0x89a79b57856b47a3ab36834526725924b14613712a069048023015,0x89a59b57847a46b37b3683452ab27925616713a124069048023015,0x89a79b5784ab45636835b34727a26b25916713a124069048023015,0x89a79b5784ab45637a36835b26b25924716713412a069048023015,0x9ab78a58956747b36835b34a27926b24514613712a069048023015,0x9ab78a67b58945736835b34a27925624b14613712a069048023015,0x9ab78a58956746b37b36834527925b24a14713a126069048023015,0x9ab78a67b58945636835734b27925b24a14713a126069048023015,0x79b78a5894ab45636835b34729a26b25716713a124069048023015,0x79b78a5895674ab36835b34729a26b24514613a127069048023015,0x79b78a58956746b3ab36834529a25b24714a137126069048023015,0x79b78a58956b4673ab36834529a25724b14a137126069048023015,0x89a79b56846b45737835b34a2ab26725917a136124069048023015,0x89a7ab57956846b37835b34a29b26724514713612a069048023015,0x89a79b5684ab45737835b34627a26b25916713a124069048023015,0x89a67b5795684ab37835b34629b27a24514713a126069048023015,0x9ab78956846745b38a36b35727b25924a17a134126069048023015,0x9ab78956846b45738a36735b27b25924a17a134126069048023015,0x9ab78956847a45b38a36b35727b25924616713412a069048023015,0x9ab78957b56846738a36b34527a25924b14a137126069048023015,0x9ab78967b56845738a35b34627a25924b14a137126069048023015,0x9ab78957b56847a38a36b34526725924b14613712a069048023015,0x7ab78959b56846738a36b34529a25724b14a137126069048023015,0x7ab78959b56846738a35734b29a26b24514a136127069048023015,0x78959b5684ab46738a37b34529a26b25717a136124069048023015,0x78959b5684ab46738a36b35729a27b24517a134126069048023015,0x89a67857956b47b3ab35834629b27a24514a137126069048023015,0x89a79b67856b4573ab35834627a25924b14a137126069048023015,0x89a67857956b4ab37b35834629b27a24514713a126069048023015,0x89a67859b46b45737b35834a2ab27925617a136124069048023015,0x89a79b67856b45737a35834b2ab25924614a136127069048023015,0x89a7ab67857945b36b35834729b25624a14613a127069048023015,0x89a7ab67857945b36b35834a29b25624714613712a069048023015,0x89a7ab67859b45736b35834a27925624b14613712a069048023015,0x9ab67858946b45738a37b35627925b24a17a134126069048023015,0x79b6785894ab45638a36b35729a25b24717a134126069048023015,0x9ab67858947b45638a36b35727925b24a17a134126069048023015,0x79b6785894ab45638a35b34729a26b25717a136124069048023015,0x79a67858956b4ab38a37b34529b25724614713612a069048023015,0x79a67858957b4ab38a36b34529b25624714613712a069048023015,0x9ab67858957b47a38a36b34527925624b14613712a069048023015,0x9ab67858957b47a38a35634b27926b24514613712a069048023015,0x9ab78956748a45b37b36826b25924723a17a146135069058034012,0x9ab78956b48a45737b36826725924b23a17a146135069058034012,0x9ab78956b48a47b37a36834526725923b15714612a069058024013,0x9ab78957b48a46b37a36834526725923b15614712a069058024013,0x9ab78956748a46b36835b34727b25923a17a145126069058024013,0x9ab78956b48a46736835734b27b25923a17a145126069058024013,0x9ab78956b46845738a37b27a25924b23616714a135069058034012,0x9ab78967b46845738a35b27a25924b23615614a137069058034012,0x9ab78956b47a46838a35734b27b25923616714512a069058024013,0x9ab78957b47a46838a35634b26b25923716714512a069058024013,0x9ab78956b47b46838a36734527a25923b15714a126069058024013,0x9ab78967b46845b38a35634727a25923b15714a126069058024013,0x78959b56748a47b3ab36829a26b24523717a146135069058034012,0x78967b59b48a4573ab36829a25624b23717a146135069058034012,0x78959b56748a47b3ab36834529a26b23717a146125069058024013,0x78959b56748a46b3ab36834729a27b23517a145126069058024013,0x7ab78959b46845738a36b29a25624b23716714a135069058034012,0x7ab78959b46845738a36b29a26724b23515614a137069058034012,0x7ab78959b46845738a35634b29a26b23716714a125069058024013,0x7ab78959b46845738a36734b29a26b23515614a127069058024013,0x78959b5674ab46838a36b34729a27b23517a145126069058024013,0x78967b59b4ab46838a35634729a25723b17a145126069058024013,0x89a67b57947845b3ab36829b25624a23717a146135069058034012,0x89a79b56747845b3ab36826b25924a23717a146135069058034012,0x89a57956b4ab47837b36829b26724523a17a146135069058034012,0x89a59b5674ab47837b36827926b24523a17a146135069058034012,0x89a67b57947845b3ab36829b27a24623515614a137069058034012,0x89a7ab57947846b36835b29b26724523a15614a137069058034012,0x89a57956b47b4683ab37829b27a24523616714a135069058034012,0x89a79b56b4684573ab37827a25924b23616714a135069058034012,0x89a7ab57946845b37836b29b25624723a16714a135069058034012,0x89a7ab59b46845737836b27925624b23a16714a135069058034012,0x89a7ab57947846b36835b34a29b25623716714512a069058024013,0x89a7ab59b47846b36835734a27925623b16714512a069058024013,0x89a67b59b4ab47837a36834527925623b15714612a069058024013,0x89a79b56b4ab47837a36834526725923b15714612a069058024013,0x89a79b67847a45b3ab35634826b25923715714612a069058024013,0x89a7ab57946845b37836b34a29b26723515614712a069058024013,0x89a57956b47b4683ab37834529b27a23616714a125069058024013,0x89a7ab59b46845737835634b27926b23a16714a125069058024013,0x89a7ab59b47845636835734b27926b23a16714a125069058024013,0x89a67859b47b45637a36b3482ab27923515714a126069058024013,0x89a67b59b47845637a36834b2ab27923515714a126069058024013,0x89a79b67846b45737a35b3482ab25923615614a127069058024013,0x89a59b5674ab47837b36834527926b23a17a146125069058024013,0x89a67859b4ab45737b35634827926b23a17a146125069058024013,0x89a57956b4ab47837b36834529b26723a17a146125069058024013,0x89a59b56747846b37b36834a2ab27923517a145126069058024013,0x89a59b56747b46837836b34a2ab27923517a145126069058024013,0x89a79b56747846b36835b34a2ab25923717a145126069058024013,0x79a69b5784ab46838a35b34727b25923616714512a089056024013,0x79a59b5684ab47838a36b35727b26924516713412a089046023015,0x79a59b5784ab46838a36b34727b26923516714512a089056024013,0x79a59b5684ab47838a36b35727b26923416714512a089046025013,0x79a67859b4ab45838a36b35727b26923415614712a089046025013,0x79a67b5785694ab46838a35b29b24523714713612a089034026015,0x9ab67957b56847838a36b34527a25924b14a137126089046023015,0x9ab67956847845b38a37b27a26b25923415714a136089046035012,0x9ab67857947b45838a36b27a26925b23415614a137089046035012,0x7ab69b67857945838a35b34729a24b23615614a127089046025013,0x7ab69b67857945838a35b34729a25624b14a136127089046023015,0x7ab69b67857945838a34b29a25b24723615614a137089046035012,0x7ab69b67857945838a35634b29a25b24714a137126089046023015,0x7ab67959b56847838a36b34529a24b23715714a126089046025013,0x7ab67959b56847838a36b34529a25724b14a137126089046023015,0x7ab67959b56847838a34b29a26b24523715714a136089046035012,0x7ab67959b56847838a35734b29a26b24514a136127089046023015,0x7ab67959b56847846b38a35729a24523b14a136127089034026015,0x79a69b67857b45838a34b2ab25924723615614a137089046035012,0x79a69b67857b45838a35634b2ab25924714a137126089046023015,0x79a69b57846845b38a37b2ab25924723616714a135089056034012,0x79a69b57846845b38a37b3562ab25924716714a123089034026015,0x79a69b56847845b38a37b2ab26725923415714a136089046035012,0x79a67b59b56847838a34b2ab26924523715714a136089046035012,0x79a67b59b56847838a35734b2ab26924514a136127089046023015,0x79a67859b47b45838a36b2ab26925723415614a137089046035012,0x79a67859b47b45838a36b3572ab26923415614a127089046025013,0x79a59b57847b46838a36b2ab26924523716714a135089056034012,0x79a59b57847b46838a36b3452ab26923716714a125089056024013,0x9ab67957b56847838a34b26b25924a23717a145136089046035012,0x9ab67956847845b38a36b35727b25924a17a134126089046023015,0x9ab67956847845b38a36b35727b25924a17a146123089034026015,0x9ab67b57956847838a34b26925b24a23717a145136089046035012,0x9ab67857947b45838a36b26925b24a23717a146135089056034012,0x9ab67857947b45838a36b26925b24a23717a156134089046035012,0x9ab67856947b45838a36b35727925b24a17a134126089046023015,0x9ab67856947b45838a36b35727925b24a17a146123089034026015,0x79b6785694ab45838a36b35729a25b24717a134126089046023015,0x79b6785694ab45838a36b35729a25b24717a146123089034026015,0x69b6785794ab45838a37b29a25b24723617a146135089056034012,0x69b6785794ab45838a37b29a25b24723617a156134089046035012,0x69b6785794ab45838a37b35629a25b24717a134126089046023015,0x69b6785794ab45838a37b35629a25b24717a146123089034026015,0x79b6785694ab45838a35b34729a26b25717a136124089046023015,0x69b6785794ab45838a35b34729a27b23617a146125089056024013,0x69b6785794ab45838a35b34729a27b23617a156124089046025013,0x69b6785794ab45838a35b34729a27b25617a136124089046023015,0x69b5795684ab47838a37b34529a26725b17a136124089046023015,0x69b5795684ab47838a36735b29a27b23417a145126089046025013,0x69b5795684ab47838a36735b29a27b24517a134126089046023015,0x69b5795684ab47838a36735b29a27b24517a146123089034026015,0x67959b5684ab47838a37b29a26b25723417a145136089046035012,0x67959b5684ab47838a37b34529a26b25717a136124089046023015,0x67959b5684ab47838a36b35729a27b23417a145126089046025013,0x67959b5684ab47838a36b35729a27b24517a134126089046023015,0x67959b5684ab47838a36b35729a27b24517a146123089034026015,0x9ab67857948a45b37a36b35827b26923415614712a089046025013,0x9ab67857956b48a37a35834b27b26924514713612a089046023015,0x9ab67857b56948a37a35834b27926b24514713612a089046023015,0x9ab67857b56948a46b37a35827924523b14713612a089034026015,0x9ab57856948a47b37a36835b27926b23416714512a089046025013,0x9ab57856948a47b37a36835b27926b24516713412a089046023015,0x79a69b57b56848a3ab37834526725924b14713612a089046023015,0x79a69b67857b48a4563ab35825924b23714713612a089034026015,0x79a67b59b56848a3ab37834526925724b14713612a089046023015,0x79a67b59b57848a3ab36834526924b23715614712a089046025013,0x79a59b57848a46b3ab36834727b26923516714512a089056024013,0x79a67857b56948a46b3ab35829b24523714713612a089034026015,0x9ab67957856b48a37b36834527a25924b14713a126089046023015,0x9ab67957b56848a37836b34527a25924b14713a126089046023015,0x9ab57956848a47b37836b34527a26925b16713a124089046023015,0x7ab67959b56848a37836b34529a25724b14713a126089046023015,0x79a59b56848a47b37836b3452ab26925716713a124089046023015,0x9ab67857948a45b36b35834727b26923a17a146125089056024013,0x9ab67857948a45b36b35834727b26923a17a156124089046025013,0x9ab67857b56948a36b35834727924b23a17a145126089046025013,0x9ab67b57856948a36835b34727924b23a17a145126089046025013,0x79b67856948a45b3ab35834729a26b25717a136124089046023015,0x69b67857948a45b3ab35834729a27b23617a146125089056024013,0x69b67857948a45b3ab35834729a27b23617a156124089046025013,0x69b67857948a45b3ab35834729a27b25617a136124089046023015,0x67959b57848a47b3ab36834529a26b23717a146125089056024013,0x67959b57848a47b3ab36834529a26b23717a156124089046025013,0x69b57956848a47b3ab37834529a26725b17a136124089046023015,0x67959b56848a47b3ab37829a26b25723417a145136089046035012,0x67959b56848a47b3ab37834529a26b25717a136124089046023015,0x78a69b5795684ab36735b34829a27b24514713a126089046023015,0x78a67959b5684ab36b35734829a27b24514713a126089046023015,0x78a69b5794ab45836835b34729a27b25616713a124089046023015,0x79b78a5694ab45836835b34729a26b25716713a124089046023015,0x78a67959b56847b3ab34829a26b24523715714a136089046035012,0x78a67959b56847b3ab35734829a26b24514a136127089046023015,0x78a69b57946845b3ab35834729a27b23616714a125089056024013,0x78a69b57947b4583ab36829a25b24623716714a135089056034012,0x79b78a56946b4583ab36835729a25b24716714a123089034026015,0x78a67959b47b4583ab36829a26b25723415614a137089046035012,0x78a69b57947b4583ab36829a26725b23415614a137089046035012,0x78a67959b47b4583ab36835729a26b23415614a127089046025013,0x9ab78a57947b46836b35834a26925b23716714512a089056024013,0x9ab78a67b57945836835b34a26924b23715614712a089046025013,0x9ab78a67956845b36b35734827b25924a14713a126089046023015,0x9ab78a67956b45836835734b27b25924a14713a126089046023015,0x9ab78a67b56945836835734b27925b24a14713a126089046023015,0x9ab78a67956845b37b34826b25924723a15714a136089046035012,0x9ab78a67957b45836834b26b25924723a15614a137089046035012,0x9ab78a67956b46845737b35825924b23a14a136127089034026015,0x9ab78a57946b45837b36826925b24723a16714a135089056034012,0x9ab78a67b57945836834b26925b24723a15614a137089046035012,0x9ab78a57946845b36b35834727b26923a16714a125089056024013,0x9ab78a57946b45836835b34727b26923a16714a125089056024013,0x9ab78a67b57945836835b34726924b23a15614a127089046025013,0x9ab78a67b56945836835b34727924b23a15714a126089046025013]
theorem sub18_35 : reps18_35 ⊆ reps18_35 := fun _ h => h
private def u18_35_0x0 := Classify.Keys.row 5 0x016029038045125
private def u18_35_0x0x0 := Classify.Keys.row 6 0x016029038045125134
private def u18_35_0x0x1 := Classify.Keys.row 6 0x016029038045125137
private def u18_35_0x0x2 := Classify.Keys.row 6 0x01602903804512513a
private def u18_35_0x1 := Classify.Keys.row 5 0x016029038045135
private def u18_35_0x1x0 := Classify.Keys.row 6 0x016029038045135124
private def u18_35_0x1x1 := Classify.Keys.row 6 0x016029038045135127
private def u18_35_0x1x2 := Classify.Keys.row 6 0x01602903804513512a
private def u18_35_0x2 := Classify.Keys.row 5 0x016029038045157
private def u18_35_10x0 := Classify.Keys.row 5 0x016024038059689
private def u18_35_10x0x0 := Classify.Keys.row 6 0x016024038059689458
private def u18_35_10x0x1 := Classify.Keys.row 6 0x016024038059689578
private def u18_35_10x1 := Classify.Keys.row 5 0x016024038059789
private def u18_35_10x2 := Classify.Keys.row 5 0x01602403805989a
private def u18_35_10x2x0 := Classify.Keys.row 6 0x01602403805989a458
private def u18_35_10x2x1 := Classify.Keys.row 6 0x01602403805989a468
private def u18_35_10x2x2 := Classify.Keys.row 6 0x01602403805989a478
private def u18_35_11x0 := Classify.Keys.row 5 0x016024035089125
private def u18_35_11x0x0 := Classify.Keys.row 6 0x016024035089125134
private def u18_35_11x0x1 := Classify.Keys.row 6 0x016024035089125137
private def u18_35_11x0x2 := Classify.Keys.row 6 0x01602403508912513a
private def u18_35_11x1 := Classify.Keys.row 5 0x016024035089145
private def u18_35_11x1x0 := Classify.Keys.row 6 0x016024035089145568
private def u18_35_11x1x1 := Classify.Keys.row 6 0x016024035089145578
private def u18_35_11x2 := Classify.Keys.row 5 0x016024035089157
private def u18_35_15x0 := Classify.Keys.row 5 0x014029036058126
private def u18_35_15x0x0 := Classify.Keys.row 6 0x014029036058126135
private def u18_35_15x0x1 := Classify.Keys.row 6 0x014029036058126157
private def u18_35_15x1 := Classify.Keys.row 5 0x014029036058156
private def u18_35_15x1x0 := Classify.Keys.row 6 0x014029036058156579
private def u18_35_15x1x1 := Classify.Keys.row 6 0x01402903605815659b
private def u18_35_15x2 := Classify.Keys.row 5 0x014029036058167
private def u18_35_16x0 := Classify.Keys.row 5 0x014026038059136
private def u18_35_16x0x0 := Classify.Keys.row 6 0x014026038059136125
private def u18_35_16x0x1 := Classify.Keys.row 6 0x014026038059136157
private def u18_35_16x1 := Classify.Keys.row 5 0x014026038059156
private def u18_35_16x1x0 := Classify.Keys.row 6 0x014026038059156458
private def u18_35_16x1x1 := Classify.Keys.row 6 0x014026038059156578
private def u18_35_16x2 := Classify.Keys.row 5 0x014026038059167
private def u18_35_17x0 := Classify.Keys.row 5 0x014026035089125
private def u18_35_17x0x0 := Classify.Keys.row 6 0x014026035089125136
private def u18_35_17x0x1 := Classify.Keys.row 6 0x014026035089125167
private def u18_35_17x1 := Classify.Keys.row 5 0x014026035089156
private def u18_35_17x2 := Classify.Keys.row 5 0x014026035089157
private def u18_35_18x0 := Classify.Keys.row 5 0x014023059068789
private def u18_35_18x1 := Classify.Keys.row 5 0x01402305906889a
private def u18_35_18x1x0 := Classify.Keys.row 6 0x01402305906889a348
private def u18_35_18x1x1 := Classify.Keys.row 6 0x01402305906889a358
private def u18_35_18x1x2 := Classify.Keys.row 6 0x01402305906889a378
private def u18_35_22x0 := Classify.Keys.row 5 0x012038046059136
private def u18_35_22x0x0 := Classify.Keys.row 6 0x012038046059136145
private def u18_35_22x0x1 := Classify.Keys.row 6 0x012038046059136157
private def u18_35_22x1 := Classify.Keys.row 5 0x012038046059156
private def u18_35_22x1x0 := Classify.Keys.row 6 0x012038046059156458
private def u18_35_22x1x1 := Classify.Keys.row 6 0x012038046059156578
private def u18_35_22x2 := Classify.Keys.row 5 0x012038046059167
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_35_0x0x0 : Remainder graph18_35.1 u18_35_0x0x0 18 reps18_35 :=
    close reps18_35 [x19,x21,x22,x24,x28,x29,x31,x32,x36,x37,x41,x39,x43,x44,x47,x48,x45,x50,x60,x53,x64] [946151799180792224697517284261933, 946151799180792224697517284261925, 946151799180792224697517284261937, 946151799180792224697517284261959, 946151799180792224697517284261931, 946151799180792224697517284261911] sub18_35 (by decide +kernel)
  private theorem end18_35_0x0x1 : Remainder graph18_35.1 u18_35_0x0x1 18 reps18_35 :=
    close reps18_35 [x13,x21,x22,x24,x25,x28,x31,x30,x32,x36,x47,x48,x45,x46,x60,x41,x52,x56,x53,x63,x40,x58] [946151799180792224697517284261923, 946151799180792224697517284261920, 946151799180792224697517284261978, 946151799180792224697517284261960] sub18_35 (by decide +kernel)
  private theorem end18_35_0x0x2 : Remainder graph18_35.1 u18_35_0x0x2 18 reps18_35 :=
    close reps18_35 [x13,x21,x28,x22,x24,x29,x31,x30,x32,x37,x47,x48,x45,x50,x60,x61,x41,x52,x63,x53,x64,x43,x65,x39,x55] [946151799180792224697517284261928, 946151799180792224697517284261912, 946151799180792224697517284261890, 946151799180792224697517284261976, 946151799180792224697517284261921, 946151799180792224697517284261977, 946151799180792224697517284261891, 946151799180792224697517284261909] sub18_35 (by decide +kernel)
  private theorem end18_35_0x0 : Remainder graph18_35.1 u18_35_0x0 18 reps18_35 := by
    apply split_at [x12]
    have h : ends graph18_35.1 u18_35_0x0 [x12] = [u18_35_0x0x0,u18_35_0x0x1,u18_35_0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_0x0x0,List.forall_mem_cons.mpr ⟨end18_35_0x0x1,List.forall_mem_cons.mpr ⟨end18_35_0x0x2,(by simp)⟩⟩⟩
  private theorem end18_35_0x1x0 : Remainder graph18_35.1 u18_35_0x1x0 18 reps18_35 :=
    close reps18_35 [x19,x21,x23,x24,x28,x29,x30,x32,x36,x37,x41,x39,x43,x44,x47,x48,x45,x50,x60,x53,x64] [946151799180792224697517284261932, 946151799180792224697517284261940, 946151799180792224697517284261941, 946151799180792224697517284261930, 946151799180792224697517284261951, 946151799180792224697517284261917] sub18_35 (by decide +kernel)
  private theorem end18_35_0x1x1 : Remainder graph18_35.1 u18_35_0x1x1 18 reps18_35 :=
    close reps18_35 [x13,x21,x23,x22,x24,x28,x30,x32,x33,x36,x47,x48,x45,x46,x60,x41,x52,x56,x53,x63,x40,x58] [946151799180792224697517284261942, 946151799180792224697517284261943, 946151799180792224697517284261979, 946151799180792224697517284261946] sub18_35 (by decide +kernel)
  private theorem end18_35_0x1x2 : Remainder graph18_35.1 u18_35_0x1x2 18 reps18_35 :=
    close reps18_35 [x13,x21,x23,x22,x24,x29,x36,x30,x32,x37,x47,x48,x45,x50,x60,x61,x41,x52,x63,x53,x64,x43,x65,x39,x55] [946151799180792224697517284261944, 946151799180792224697517284261888, 946151799180792224697517284261918, 946151799180792224697517284261980, 946151799180792224697517284261945, 946151799180792224697517284261981, 946151799180792224697517284261889, 946151799180792224697517284261905] sub18_35 (by decide +kernel)
  private theorem end18_35_0x1 : Remainder graph18_35.1 u18_35_0x1 18 reps18_35 := by
    apply split_at [x11]
    have h : ends graph18_35.1 u18_35_0x1 [x11] = [u18_35_0x1x0,u18_35_0x1x1,u18_35_0x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_0x1x0,List.forall_mem_cons.mpr ⟨end18_35_0x1x1,List.forall_mem_cons.mpr ⟨end18_35_0x1x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_35_0x2 : Remainder graph18_35.1 u18_35_0x2 18 reps18_35 :=
    close reps18_35 [x47,x11,x12,x13,x48,x23,x31,x45,x60,x41,x52,x56,x53,x57,x63,x21,x22,x24,x25,x28,x30,x32,x33,x36,x40,x43] [946151799180792224697517284261927, 946151799180792224697517284261938, 946151799180792224697517284261908, 946151799180792224697517284261904] sub18_35 (by decide +kernel)
  theorem end18_35_0 : Remainder graph18_35.1 s18_35_0 18 reps18_35 := by
    apply split_at [x14]
    have h : ends graph18_35.1 s18_35_0 [x14] = [u18_35_0x0,u18_35_0x1,u18_35_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_0x0,List.forall_mem_cons.mpr ⟨end18_35_0x1,List.forall_mem_cons.mpr ⟨end18_35_0x2,(by simp)⟩⟩⟩
  theorem end18_35_1 : Remainder graph18_35.1 s18_35_1 18 reps18_35 :=
    close reps18_35 [x34,x21,x22,x23,x24,x25,x31,x36,x32,x41,x43,x39,x40,x48,x45,x46,x60,x63,x51] [946151799180792224697517284261900, 946151799180792224697517284261971, 946151799180792224697517284261970, 946151799180792224697517284261901] sub18_35 (by decide +kernel)
  theorem end18_35_2 : Remainder graph18_35.1 s18_35_2 18 reps18_35 :=
    close reps18_35 [x28,x21,x22,x23,x24,x31,x34,x32,x33,x41,x43,x39,x40,x48,x45,x46,x60,x63,x53,x58] [946151799180792224697517284261934, 946151799180792224697517284261897] sub18_35 (by decide +kernel)
  theorem end18_35_3 : Remainder graph18_35.1 s18_35_3 18 reps18_35 :=
    close reps18_35 [x34,x21,x22,x28,x24,x25,x31,x38,x41,x48,x60,x63,x53,x58,x51] [946151799180792224697517284261965, 946151799180792224697517284261991, 946151799180792224697517284261990, 946151799180792224697517284261954] sub18_35 (by decide +kernel)
  theorem end18_35_4 : Remainder graph18_35.1 s18_35_4 18 reps18_35 :=
    close reps18_35 [x28,x21,x23,x24,x31,x34,x32,x33,x38,x41,x43,x39,x40,x48,x60,x63,x53,x57] [946151799180792224697517284261926, 946151799180792224697517284261964, 946151799180792224697517284261896, 946151799180792224697517284261919] sub18_35 (by decide +kernel)
  theorem end18_35_5 : Remainder graph18_35.1 s18_35_5 18 reps18_35 :=
    close reps18_35 [x28,x21,x23,x24,x25,x34,x36,x32,x33,x38,x41,x43,x39,x40,x48,x60,x63,x53,x57] [946151799180792224697517284261939, 946151799180792224697517284261992, 946151799180792224697517284261929, 946151799180792224697517284261963, 946151799180792224697517284261950, 946151799180792224697517284261962, 946151799180792224697517284261993, 946151799180792224697517284261916] sub18_35 (by decide +kernel)
  theorem end18_35_6 : Remainder graph18_35.1 s18_35_6 18 reps18_35 :=
    close reps18_35 [x21,x22,x27,x31,x34,x36,x41,x43,x39,x47,x48,x45,x46,x61,x52,x63,x51] [946151799180792224697517284262157, 946151799180792224697517284262219, 946151799180792224697517284262211, 946151799180792224697517284262215] sub18_35 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_35_7 : Remainder graph18_35.1 s18_35_7 18 reps18_35 :=
    close reps18_35 [x21,x22,x27,x31,x34,x32,x33,x41,x43,x39,x40,x47,x48,x45,x46,x61,x52,x63,x53,x58] [946151799180792224697517284262169, 946151799180792224697517284262257] sub18_35 (by decide +kernel)
  theorem end18_35_8 : Remainder graph18_35.1 s18_35_8 18 reps18_35 :=
    close reps18_35 [x48,x21,x27,x28,x24,x25,x31,x34,x32,x33,x38,x41,x43,x39,x40,x61,x52,x63,x57] [946151799180792224697517284262246, 946151799180792224697517284262173] sub18_35 (by decide +kernel)
  theorem end18_35_9 : Remainder graph18_35.1 s18_35_9 18 reps18_35 :=
    close reps18_35 [x43,x21,x27,x28,x24,x25,x34,x36,x32,x33,x38,x41,x39,x40,x47,x48,x45,x46,x63,x53,x57] [946151799180792224697517284262202, 946151799180792224697517284262207, 946151799180792224697517284262194, 946151799180792224697517284262190, 946151799180792224697517284262183, 946151799180792224697517284262188] sub18_35 (by decide +kernel)
  private theorem end18_35_10x0x0 : Remainder graph18_35.1 u18_35_10x0x0 18 reps18_35 :=
    close reps18_35 [x61,x27,x63,x64,x13,x14,x11,x12,x19,x39,x30,x43,x44,x45,x23,x31,x50,x24,x32,x55,x21,x36,x37] [946151799180792224697517284262065, 946151799180792224697517284262064, 946151799180792224697517284262066, 946151799180792224697517284262067, 946151799180792224697517284262070, 946151799180792224697517284262071, 946151799180792224697517284262069, 946151799180792224697517284262068] sub18_35 (by decide +kernel)
  private theorem end18_35_10x0x1 : Remainder graph18_35.1 u18_35_10x0x1 18 reps18_35 :=
    close reps18_35 [x41,x27,x57,x63,x14,x11,x12,x13,x16,x45,x23,x31,x38,x24,x32,x39,x51,x21,x25,x28,x30,x33,x36,x40] [946151799180792224697517284262096, 946151799180792224697517284262094, 946151799180792224697517284262100, 946151799180792224697517284262101, 946151799180792224697517284262095, 946151799180792224697517284262097, 946151799180792224697517284262099, 946151799180792224697517284262098] sub18_35 (by decide +kernel)
  private theorem end18_35_10x0 : Remainder graph18_35.1 u18_35_10x0 18 reps18_35 := by
    apply split_at [x47]
    have h : ends graph18_35.1 u18_35_10x0 [x47] = [u18_35_10x0x0,u18_35_10x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_10x0x0,List.forall_mem_cons.mpr ⟨end18_35_10x0x1,(by simp)⟩⟩
  private theorem end18_35_10x1 : Remainder graph18_35.1 u18_35_10x1 18 reps18_35 :=
    close reps18_35 [x61,x47,x27,x53,x63,x11,x12,x13,x14,x16,x21,x23,x24,x25,x28,x30,x31,x32,x33,x36,x38,x39,x40,x46,x51,x58] [946151799180792224697517284262076, 946151799180792224697517284262077, 946151799180792224697517284262080, 946151799180792224697517284262079, 946151799180792224697517284262078, 946151799180792224697517284262081, 946151799180792224697517284262084, 946151799180792224697517284262085, 946151799180792224697517284262082, 946151799180792224697517284262083] sub18_35 (by decide +kernel)
  private theorem end18_35_10x2x0 : Remainder graph18_35.1 u18_35_10x2x0 18 reps18_35 :=
    close reps18_35 [x52,x27,x53,x64,x13,x14,x19,x11,x12,x43,x30,x39,x44,x23,x31,x45,x50,x28,x36,x21] [946151799180792224697517284262063, 946151799180792224697517284262058, 946151799180792224697517284262060, 946151799180792224697517284262062, 946151799180792224697517284262059, 946151799180792224697517284262061] sub18_35 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_35_10x2x1 : Remainder graph18_35.1 u18_35_10x2x1 18 reps18_35 :=
    close reps18_35 [x47,x53,x27,x64,x13,x19,x11,x12,x14,x43,x30,x38,x44,x24,x32,x45,x55,x28,x36,x65,x21,x31,x37] [946151799180792224697517284262090, 946151799180792224697517284262087, 946151799180792224697517284262092, 946151799180792224697517284262086, 946151799180792224697517284262088, 946151799180792224697517284262091, 946151799180792224697517284262089, 946151799180792224697517284262093] sub18_35 (by decide +kernel)
  private theorem end18_35_10x2x2 : Remainder graph18_35.1 u18_35_10x2x2 18 reps18_35 :=
    close reps18_35 [x47,x27,x53,x57,x13,x19,x11,x12,x14,x43,x30,x38,x39,x28,x36,x58,x21,x23,x24,x31,x32,x46] [946151799180792224697517284262072, 946151799180792224697517284262074, 946151799180792224697517284262073, 946151799180792224697517284262075] sub18_35 (by decide +kernel)
  private theorem end18_35_10x2 : Remainder graph18_35.1 u18_35_10x2 18 reps18_35 := by
    apply split_at [x41]
    have h : ends graph18_35.1 u18_35_10x2 [x41] = [u18_35_10x2x0,u18_35_10x2x1,u18_35_10x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_10x2x0,List.forall_mem_cons.mpr ⟨end18_35_10x2x1,List.forall_mem_cons.mpr ⟨end18_35_10x2x2,(by simp)⟩⟩⟩
  theorem end18_35_10 : Remainder graph18_35.1 s18_35_10 18 reps18_35 := by
    apply split_at [x60]
    have h : ends graph18_35.1 s18_35_10 [x60] = [u18_35_10x0,u18_35_10x1,u18_35_10x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_10x0,List.forall_mem_cons.mpr ⟨end18_35_10x1,List.forall_mem_cons.mpr ⟨end18_35_10x2,(by simp)⟩⟩⟩
  private theorem end18_35_11x0x0 : Remainder graph18_35.1 u18_35_11x0x0 18 reps18_35 :=
    close reps18_35 [x19,x21,x27,x24,x28,x29,x34,x32,x36,x37,x38,x41,x39,x43,x44,x47,x48,x45,x50,x53,x63,x64] [946151799180792224697517284262201, 946151799180792224697517284262206, 946151799180792224697517284262193, 946151799180792224697517284262189, 946151799180792224697517284262182, 946151799180792224697517284262187] sub18_35 (by decide +kernel)
  private theorem end18_35_11x0x1 : Remainder graph18_35.1 u18_35_11x0x1 18 reps18_35 :=
    close reps18_35 [x13,x21,x27,x24,x25,x28,x34,x30,x32,x36,x47,x48,x38,x45,x46,x41,x52,x56,x53,x57,x63,x39,x40,x51,x58] [946151799180792224697517284262239, 946151799180792224697517284262238, 946151799180792224697517284262252, 946151799180792224697517284262253, 946151799180792224697517284262254, 946151799180792224697517284262220, 946151799180792224697517284262221, 946151799180792224697517284262223] sub18_35 (by decide +kernel)
  private theorem end18_35_11x0x2 : Remainder graph18_35.1 u18_35_11x0x2 18 reps18_35 :=
    close reps18_35 [x13,x21,x27,x28,x24,x29,x34,x30,x32,x37,x47,x48,x38,x45,x50,x61,x63,x53,x64,x65,x55] [946151799180792224697517284262171, 946151799180792224697517284262164, 946151799180792224697517284262158, 946151799180792224697517284262166] sub18_35 (by decide +kernel)
  private theorem end18_35_11x0 : Remainder graph18_35.1 u18_35_11x0 18 reps18_35 := by
    apply split_at [x12]
    have h : ends graph18_35.1 u18_35_11x0 [x12] = [u18_35_11x0x0,u18_35_11x0x1,u18_35_11x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_11x0x0,List.forall_mem_cons.mpr ⟨end18_35_11x0x1,List.forall_mem_cons.mpr ⟨end18_35_11x0x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_35_11x1x0 : Remainder graph18_35.1 u18_35_11x1x0 18 reps18_35 :=
    close reps18_35 [x11,x12,x19,x48,x23,x50,x41,x34,x61,x39,x30,x43,x44,x53,x24,x32,x55,x27,x63,x21,x28,x36,x37,x65] [946151799180792224697517284262237, 946151799180792224697517284262204, 946151799180792224697517284262235, 946151799180792224697517284262199, 946151799180792224697517284262176, 946151799180792224697517284262243, 946151799180792224697517284262168, 946151799180792224697517284262216, 946151799180792224697517284262214] sub18_35 (by decide +kernel)
  private theorem end18_35_11x1x1 : Remainder graph18_35.1 u18_35_11x1x1 18 reps18_35 :=
    close reps18_35 [x52,x11,x12,x16,x48,x23,x45,x41,x34,x30,x39,x40,x43,x27,x53,x57,x63,x21,x24,x25,x32,x36,x51,x58] [946151799180792224697517284262195, 946151799180792224697517284262198, 946151799180792224697517284262162, 946151799180792224697517284262229, 946151799180792224697517284262232, 946151799180792224697517284262209, 946151799180792224697517284262210] sub18_35 (by decide +kernel)
  private theorem end18_35_11x1 : Remainder graph18_35.1 u18_35_11x1 18 reps18_35 := by
    apply split_at [x47]
    have h : ends graph18_35.1 u18_35_11x1 [x47] = [u18_35_11x1x0,u18_35_11x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_11x1x0,List.forall_mem_cons.mpr ⟨end18_35_11x1x1,(by simp)⟩⟩
  private theorem end18_35_11x2 : Remainder graph18_35.1 u18_35_11x2 18 reps18_35 :=
    close reps18_35 [x11,x12,x13,x47,x48,x23,x38,x45,x34,x41,x52,x56,x27,x53,x57,x63,x21,x24,x25,x28,x30,x32,x33,x36,x39,x40] [946151799180792224697517284262241, 946151799180792224697517284262240, 946151799180792224697517284262222, 946151799180792224697517284262224, 946151799180792224697517284262213, 946151799180792224697517284262153] sub18_35 (by decide +kernel)
  theorem end18_35_11 : Remainder graph18_35.1 s18_35_11 18 reps18_35 := by
    apply split_at [x14]
    have h : ends graph18_35.1 s18_35_11 [x14] = [u18_35_11x0,u18_35_11x1,u18_35_11x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_11x0,List.forall_mem_cons.mpr ⟨end18_35_11x1,List.forall_mem_cons.mpr ⟨end18_35_11x2,(by simp)⟩⟩⟩
  theorem end18_35_12 : Remainder graph18_35.1 s18_35_12 18 reps18_35 :=
    close reps18_35 [x47,x21,x23,x24,x22,x25,x31,x36,x30,x33,x48,x38,x52,x53,x39,x51,x61,x63,x40] [946151799180792224697517284261902, 946151799180792224697517284261975, 946151799180792224697517284261974, 946151799180792224697517284261903] sub18_35 (by decide +kernel)
  theorem end18_35_13 : Remainder graph18_35.1 s18_35_13 18 reps18_35 :=
    close reps18_35 [x47,x21,x23,x28,x22,x25,x31,x32,x30,x33,x48,x38,x52,x53,x39,x51,x61,x63,x40] [946151799180792224697517284261972, 946151799180792224697517284261907, 946151799180792224697517284261906, 946151799180792224697517284261973] sub18_35 (by decide +kernel)
  theorem end18_35_14 : Remainder graph18_35.1 s18_35_14 18 reps18_35 :=
    close reps18_35 [x61,x21,x23,x28,x22,x25,x32,x36,x30,x33,x47,x48,x38,x46,x52,x53,x39,x43,x40] [946151799180792224697517284261935, 946151799180792224697517284261949, 946151799180792224697517284261936, 946151799180792224697517284261953] sub18_35 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_35_15x0x0 : Remainder graph18_35.1 u18_35_15x0x0 18 reps18_35 :=
    close reps18_35 [x19,x21,x23,x22,x28,x29,x34,x30,x36,x37,x45,x48,x38,x50,x52,x53,x39,x55,x60,x41,x61,x63,x64,x43,x44] [946151799180792224697517284261948, 946151799180792224697517284261914, 946151799180792224697517284261984, 946151799180792224697517284261966, 946151799180792224697517284261982, 946151799180792224697517284261952, 946151799180792224697517284261983, 946151799180792224697517284261967] sub18_35 (by decide +kernel)
  private theorem end18_35_15x0x1 : Remainder graph18_35.1 u18_35_15x0x1 18 reps18_35 :=
    close reps18_35 [x12,x23,x21,x22,x25,x28,x45,x48,x31,x38,x52,x53,x39,x51,x60,x34,x41,x56,x57,x30,x40] [946151799180792224697517284261894, 946151799180792224697517284261915] sub18_35 (by decide +kernel)
  private theorem end18_35_15x0 : Remainder graph18_35.1 u18_35_15x0 18 reps18_35 := by
    apply split_at [x14]
    have h : ends graph18_35.1 u18_35_15x0 [x14] = [u18_35_15x0x0,u18_35_15x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_15x0x0,List.forall_mem_cons.mpr ⟨end18_35_15x0x1,(by simp)⟩⟩
  private theorem end18_35_15x1x0 : Remainder graph18_35.1 u18_35_15x1x0 18 reps18_35 :=
    close reps18_35 [x53,x11,x12,x16,x23,x31,x38,x60,x63,x52,x24,x39,x51,x34,x41,x56,x21,x22,x25,x28,x30,x33,x36,x40] [946151799180792224697517284261985, 946151799180792224697517284261986, 946151799180792224697517284261961, 946151799180792224697517284261947, 946151799180792224697517284261955, 946151799180792224697517284261956] sub18_35 (by decide +kernel)
  private theorem end18_35_15x1x1 : Remainder graph18_35.1 u18_35_15x1x1 18 reps18_35 :=
    close reps18_35 [x53,x11,x12,x19,x23,x31,x38,x60,x63,x52,x55,x24,x39,x34,x41,x61,x29,x37,x44,x65,x22] [946151799180792224697517284261924, 946151799180792224697517284261922, 946151799180792224697517284261895, 946151799180792224697517284261899] sub18_35 (by decide +kernel)
  private theorem end18_35_15x1 : Remainder graph18_35.1 u18_35_15x1 18 reps18_35 := by
    apply split_at [x48]
    have h : ends graph18_35.1 u18_35_15x1 [x48] = [u18_35_15x1x0,u18_35_15x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_15x1x0,List.forall_mem_cons.mpr ⟨end18_35_15x1x1,(by simp)⟩⟩
  private theorem end18_35_15x2 : Remainder graph18_35.1 u18_35_15x2 18 reps18_35 :=
    close reps18_35 [x14,x11,x12,x52,x53,x24,x39,x45,x60,x34,x41,x56,x48,x57,x63,x21,x22,x23,x25,x28,x30,x31,x33,x36,x38,x40,x43,x46,x58] [946151799180792224697517284261913, 946151799180792224697517284261987, 946151799180792224697517284261989, 946151799180792224697517284261988, 946151799180792224697517284261968, 946151799180792224697517284261969, 946151799180792224697517284261910, 946151799180792224697517284261957, 946151799180792224697517284261958, 946151799180792224697517284261892, 946151799180792224697517284261893, 946151799180792224697517284261898] sub18_35 (by decide +kernel)
  theorem end18_35_15 : Remainder graph18_35.1 s18_35_15 18 reps18_35 := by
    apply split_at [x15]
    have h : ends graph18_35.1 s18_35_15 [x15] = [u18_35_15x0,u18_35_15x1,u18_35_15x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_15x0,List.forall_mem_cons.mpr ⟨end18_35_15x1,List.forall_mem_cons.mpr ⟨end18_35_15x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_35_16x0x0 : Remainder graph18_35.1 u18_35_16x0x0 18 reps18_35 :=
    close reps18_35 [x19,x21,x27,x22,x28,x29,x31,x30,x36,x37,x45,x47,x38,x50,x52,x53,x39,x55,x60,x41,x61,x63,x64,x43,x44] [946151799180792224697517284262028, 946151799180792224697517284262029, 946151799180792224697517284262030, 946151799180792224697517284262033, 946151799180792224697517284262032, 946151799180792224697517284262026, 946151799180792224697517284262027, 946151799180792224697517284262031] sub18_35 (by decide +kernel)
  private theorem end18_35_16x0x1 : Remainder graph18_35.1 u18_35_16x0x1 18 reps18_35 :=
    close reps18_35 [x11,x31,x21,x30,x33,x36,x45,x47,x23,x38,x52,x53,x39,x60,x41,x56,x27,x57,x63,x22,x58] [946151799180792224697517284262034, 946151799180792224697517284262035] sub18_35 (by decide +kernel)
  private theorem end18_35_16x0 : Remainder graph18_35.1 u18_35_16x0 18 reps18_35 := by
    apply split_at [x14]
    have h : ends graph18_35.1 u18_35_16x0 [x14] = [u18_35_16x0x0,u18_35_16x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_16x0x0,List.forall_mem_cons.mpr ⟨end18_35_16x0x1,(by simp)⟩⟩
  private theorem end18_35_16x1x0 : Remainder graph18_35.1 u18_35_16x1x0 18 reps18_35 :=
    close reps18_35 [x52,x11,x12,x19,x23,x31,x50,x60,x61,x39,x22,x30,x43,x44,x53,x32,x55,x27,x63,x64,x36] [946151799180792224697517284262036, 946151799180792224697517284262037, 946151799180792224697517284262038, 946151799180792224697517284262039] sub18_35 (by decide +kernel)
  private theorem end18_35_16x1x1 : Remainder graph18_35.1 u18_35_16x1x1 18 reps18_35 :=
    close reps18_35 [x52,x11,x12,x16,x23,x31,x38,x60,x41,x53,x32,x39,x51,x27,x57,x63,x21,x22,x25,x28,x30,x36,x40,x58] [946151799180792224697517284262040, 946151799180792224697517284262041, 946151799180792224697517284262042, 946151799180792224697517284262043, 946151799180792224697517284262044, 946151799180792224697517284262045] sub18_35 (by decide +kernel)
  private theorem end18_35_16x1 : Remainder graph18_35.1 u18_35_16x1 18 reps18_35 := by
    apply split_at [x47]
    have h : ends graph18_35.1 u18_35_16x1 [x47] = [u18_35_16x1x0,u18_35_16x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_16x1x0,List.forall_mem_cons.mpr ⟨end18_35_16x1x1,(by simp)⟩⟩
  private theorem end18_35_16x2 : Remainder graph18_35.1 u18_35_16x2 18 reps18_35 :=
    close reps18_35 [x14,x11,x12,x52,x53,x32,x39,x45,x60,x41,x47,x56,x27,x57,x63,x21,x22,x23,x25,x28,x30,x31,x33,x36,x38,x40,x43,x46,x58] [946151799180792224697517284262049, 946151799180792224697517284262051, 946151799180792224697517284262053, 946151799180792224697517284262052, 946151799180792224697517284262050, 946151799180792224697517284262047, 946151799180792224697517284262046, 946151799180792224697517284262048, 946151799180792224697517284262055, 946151799180792224697517284262056, 946151799180792224697517284262057, 946151799180792224697517284262054] sub18_35 (by decide +kernel)
  theorem end18_35_16 : Remainder graph18_35.1 s18_35_16 18 reps18_35 := by
    apply split_at [x15]
    have h : ends graph18_35.1 s18_35_16 [x15] = [u18_35_16x0,u18_35_16x1,u18_35_16x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_16x0,List.forall_mem_cons.mpr ⟨end18_35_16x1,List.forall_mem_cons.mpr ⟨end18_35_16x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_35_17x0x0 : Remainder graph18_35.1 u18_35_17x0x0 18 reps18_35 :=
    close reps18_35 [x19,x21,x27,x22,x28,x29,x34,x30,x36,x37,x45,x47,x48,x38,x50,x52,x53,x39,x55,x41,x63] [946151799180792224697517284262205, 946151799180792224697517284262200, 946151799180792224697517284262228, 946151799180792224697517284262227] sub18_35 (by decide +kernel)
  private theorem end18_35_17x0x1 : Remainder graph18_35.1 u18_35_17x0x1 18 reps18_35 :=
    close reps18_35 [x12,x27,x21,x22,x25,x28,x45,x47,x48,x38,x46,x52,x53,x32,x39,x34,x41,x56,x57,x63,x30,x58] [946151799180792224697517284262263, 946151799180792224697517284262165] sub18_35 (by decide +kernel)
  private theorem end18_35_17x0 : Remainder graph18_35.1 u18_35_17x0 18 reps18_35 := by
    apply split_at [x15]
    have h : ends graph18_35.1 u18_35_17x0 [x15] = [u18_35_17x0x0,u18_35_17x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_17x0x0,List.forall_mem_cons.mpr ⟨end18_35_17x0x1,(by simp)⟩⟩
  private theorem end18_35_17x1 : Remainder graph18_35.1 u18_35_17x1 18 reps18_35 :=
    close reps18_35 [x47,x11,x12,x19,x48,x23,x38,x50,x52,x53,x32,x39,x34,x41,x61,x27,x63,x21,x22,x28,x29,x30,x36,x37,x43,x65] [946151799180792224697517284262234, 946151799180792224697517284262262, 946151799180792224697517284262249, 946151799180792224697517284262251, 946151799180792224697517284262217, 946151799180792224697517284262226, 946151799180792224697517284262197, 946151799180792224697517284262231, 946151799180792224697517284262178, 946151799180792224697517284262161, 946151799180792224697517284262156, 946151799180792224697517284262208] sub18_35 (by decide +kernel)
  private theorem end18_35_17x2 : Remainder graph18_35.1 u18_35_17x2 18 reps18_35 :=
    close reps18_35 [x15,x11,x47,x48,x23,x38,x45,x34,x41,x52,x56,x27,x53,x57,x63,x21,x22,x25,x30,x33,x36,x39,x40] [946151799180792224697517284262212, 946151799180792224697517284262155] sub18_35 (by decide +kernel)
  theorem end18_35_17 : Remainder graph18_35.1 s18_35_17 18 reps18_35 := by
    apply split_at [x14]
    have h : ends graph18_35.1 s18_35_17 [x14] = [u18_35_17x0,u18_35_17x1,u18_35_17x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_17x0,List.forall_mem_cons.mpr ⟨end18_35_17x1,List.forall_mem_cons.mpr ⟨end18_35_17x2,(by simp)⟩⟩⟩
  private theorem end18_35_18x0 : Remainder graph18_35.1 u18_35_18x0 18 reps18_35 :=
    close reps18_35 [x47,x34,x41,x27,x53,x63,x11,x12,x14,x15,x16,x22,x23,x24,x25,x28,x30,x31,x32,x33,x36,x38,x39,x40,x43,x45,x46,x51,x58] [946151799180792224697517284262112, 946151799180792224697517284262113, 946151799180792224697517284262110, 946151799180792224697517284262111, 946151799180792224697517284262122, 946151799180792224697517284262123, 946151799180792224697517284262120, 946151799180792224697517284262121, 946151799180792224697517284262106, 946151799180792224697517284262107, 946151799180792224697517284262104, 946151799180792224697517284262105, 946151799180792224697517284262117, 946151799180792224697517284262116] sub18_35 (by decide +kernel)
  private theorem end18_35_18x1x0 : Remainder graph18_35.1 u18_35_18x1x0 18 reps18_35 :=
    close reps18_35 [x47,x27,x53,x64,x12,x19,x11,x14,x15,x36,x31,x32,x37,x43,x22,x38,x39,x44,x28,x23] [946151799180792224697517284262138, 946151799180792224697517284262145, 946151799180792224697517284262147, 946151799180792224697517284262143] sub18_35 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_35_18x1x1 : Remainder graph18_35.1 u18_35_18x1x1 18 reps18_35 :=
    close reps18_35 [x41,x27,x53,x64,x12,x14,x19,x11,x15,x36,x30,x32,x37,x23,x38,x45,x50,x28,x43,x65,x22] [946151799180792224697517284262150, 946151799180792224697517284262141, 946151799180792224697517284262139, 946151799180792224697517284262140] sub18_35 (by decide +kernel)
  private theorem end18_35_18x1x2 : Remainder graph18_35.1 u18_35_18x1x2 18 reps18_35 :=
    close reps18_35 [x41,x27,x53,x57,x12,x19,x11,x14,x15,x36,x30,x31,x32,x28,x43,x58,x22,x23,x24,x39,x40,x45,x46] [946151799180792224697517284262137, 946151799180792224697517284262151, 946151799180792224697517284262136, 946151799180792224697517284262146, 946151799180792224697517284262135, 946151799180792224697517284262149, 946151799180792224697517284262144, 946151799180792224697517284262142, 946151799180792224697517284262148, 946151799180792224697517284262134] sub18_35 (by decide +kernel)
  private theorem end18_35_18x1 : Remainder graph18_35.1 u18_35_18x1 18 reps18_35 := by
    apply split_at [x34]
    have h : ends graph18_35.1 u18_35_18x1 [x34] = [u18_35_18x1x0,u18_35_18x1x1,u18_35_18x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_18x1x0,List.forall_mem_cons.mpr ⟨end18_35_18x1x1,List.forall_mem_cons.mpr ⟨end18_35_18x1x2,(by simp)⟩⟩⟩
  theorem end18_35_18 : Remainder graph18_35.1 s18_35_18 18 reps18_35 := by
    apply split_at [x60]
    have h : ends graph18_35.1 s18_35_18 [x60] = [u18_35_18x0,u18_35_18x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_18x0,List.forall_mem_cons.mpr ⟨end18_35_18x1,(by simp)⟩⟩
  theorem end18_35_19 : Remainder graph18_35.1 s18_35_19 18 reps18_35 :=
    close reps18_35 [x47,x23,x24,x27,x22,x25,x31,x34,x36,x30,x33,x48,x38,x52,x53,x39,x51,x61,x63,x43] [946151799180792224697517284262152, 946151799180792224697517284262154, 946151799180792224697517284262250, 946151799180792224697517284262218] sub18_35 (by decide +kernel)
  theorem end18_35_20 : Remainder graph18_35.1 s18_35_20 18 reps18_35 :=
    close reps18_35 [x47,x23,x27,x28,x22,x25,x31,x32,x34,x30,x33,x48,x38,x52,x53,x39,x61,x63,x43] [946151799180792224697517284262244, 946151799180792224697517284262260, 946151799180792224697517284262180, 946151799180792224697517284262261] sub18_35 (by decide +kernel)
  theorem end18_35_21 : Remainder graph18_35.1 s18_35_21 18 reps18_35 :=
    close reps18_35 [x47,x23,x27,x28,x22,x25,x32,x34,x36,x30,x33,x48,x38,x46,x52,x53,x39,x61,x63,x43] [946151799180792224697517284262233, 946151799180792224697517284262196, 946151799180792224697517284262230, 946151799180792224697517284262225] sub18_35 (by decide +kernel)
  private theorem end18_35_22x0x0 : Remainder graph18_35.1 u18_35_22x0x0 18 reps18_35 :=
    close reps18_35 [x19,x30,x31,x21,x36,x37,x41,x22,x43,x44,x45,x47,x23,x50,x52,x53,x24,x55,x60,x27,x63,x64] [946151799180792224697517284261997, 946151799180792224697517284261998, 946151799180792224697517284261999, 946151799180792224697517284261995, 946151799180792224697517284261996, 946151799180792224697517284261994] sub18_35 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_35_22x0x1 : Remainder graph18_35.1 u18_35_22x0x1 18 reps18_35 :=
    close reps18_35 [x13,x31,x21,x30,x33,x36,x45,x47,x23,x38,x52,x53,x24,x51,x60,x41,x56,x27,x57,x63,x22,x25,x28,x40,x58] [946151799180792224697517284262002, 946151799180792224697517284262001, 946151799180792224697517284262000, 946151799180792224697517284262003, 946151799180792224697517284262004, 946151799180792224697517284262005] sub18_35 (by decide +kernel)
  private theorem end18_35_22x0 : Remainder graph18_35.1 u18_35_22x0 18 reps18_35 := by
    apply split_at [x14]
    have h : ends graph18_35.1 u18_35_22x0 [x14] = [u18_35_22x0x0,u18_35_22x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_22x0x0,List.forall_mem_cons.mpr ⟨end18_35_22x0x1,(by simp)⟩⟩
  private theorem end18_35_22x1x0 : Remainder graph18_35.1 u18_35_22x1x0 18 reps18_35 :=
    close reps18_35 [x52,x13,x12,x19,x23,x31,x50,x60,x61,x22,x30,x43,x44,x53,x24,x32,x55,x27,x63,x64,x21,x28,x36,x65] [946151799180792224697517284262008, 946151799180792224697517284262006, 946151799180792224697517284262009, 946151799180792224697517284262007, 946151799180792224697517284262013, 946151799180792224697517284262011, 946151799180792224697517284262010, 946151799180792224697517284262012] sub18_35 (by decide +kernel)
  private theorem end18_35_22x1x1 : Remainder graph18_35.1 u18_35_22x1x1 18 reps18_35 :=
    close reps18_35 [x52,x12,x13,x16,x23,x31,x38,x41,x24,x32,x51,x27,x57,x63,x21,x22,x25,x28,x36,x40] [946151799180792224697517284262015, 946151799180792224697517284262014] sub18_35 (by decide +kernel)
  private theorem end18_35_22x1 : Remainder graph18_35.1 u18_35_22x1 18 reps18_35 := by
    apply split_at [x47]
    have h : ends graph18_35.1 u18_35_22x1 [x47] = [u18_35_22x1x0,u18_35_22x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_22x1x0,List.forall_mem_cons.mpr ⟨end18_35_22x1x1,(by simp)⟩⟩
  private theorem end18_35_22x2 : Remainder graph18_35.1 u18_35_22x2 18 reps18_35 :=
    close reps18_35 [x14,x12,x13,x52,x53,x24,x32,x45,x60,x41,x47,x56,x27,x57,x63,x21,x22,x23,x25,x28,x30,x31,x33,x36,x38,x40,x43,x46,x58] [946151799180792224697517284262024, 946151799180792224697517284262025, 946151799180792224697517284262022, 946151799180792224697517284262023, 946151799180792224697517284262020, 946151799180792224697517284262021, 946151799180792224697517284262016, 946151799180792224697517284262018, 946151799180792224697517284262019, 946151799180792224697517284262017] sub18_35 (by decide +kernel)
  theorem end18_35_22 : Remainder graph18_35.1 s18_35_22 18 reps18_35 := by
    apply split_at [x15]
    have h : ends graph18_35.1 s18_35_22 [x15] = [u18_35_22x0,u18_35_22x1,u18_35_22x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_35_22x0,List.forall_mem_cons.mpr ⟨end18_35_22x1,List.forall_mem_cons.mpr ⟨end18_35_22x2,(by simp)⟩⟩⟩
  theorem end18_35_23 : Remainder graph18_35.1 s18_35_23 18 reps18_35 :=
    close reps18_35 [x47,x30,x31,x34,x21,x33,x39,x41,x43,x48,x23,x46,x52,x53,x24,x51,x61,x63,x28,x58] [946151871716341401575525464670568, 946151871716341401575525464670567, 946151871716341401575525464670480, 946151871716341401575525464670497, 946151871716341401575525464670490, 946151871716341401575525464670483, 946151871716341401575525464670576, 946151871716341401575525464670579] sub18_35 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_35_24 : Remainder graph18_35.1 s18_35_24 18 reps18_35 :=
    close reps18_35 [x47,x30,x31,x34,x21,x33,x41,x43,x22,x40,x45,x48,x23,x52,x53,x24,x51,x61,x63,x28,x58] [946151871716341401575525464670479, 946151871716341401575525464670494, 946151871716341401575525464670562, 946151871716341401575525464670575, 946151871716341401575525464670495, 946151871716341401575525464670487] sub18_35 (by decide +kernel)
  theorem end18_35_25 : Remainder graph18_35.1 s18_35_25 18 reps18_35 :=
    close reps18_35 [x47,x30,x34,x36,x21,x33,x41,x43,x22,x40,x45,x48,x23,x46,x52,x53,x24,x51,x63] [946151799464134213669697003716956, 946151871716341401575525464670523, 946151799464134213669697003716923, 946151871716341401575525464670556, 946151871716341401575525464670501, 946151871716341401575525464670504, 946151799464134213669697003716904, 946151799464134213669697003716901] sub18_35 (by decide +kernel)
  theorem end18_35_26 : Remainder graph18_35.1 s18_35_26 18 reps18_35 :=
    close reps18_35 [x47,x31,x34,x36,x21,x33,x39,x41,x43,x22,x40,x48,x23,x46,x52,x53,x24,x51,x63] [946151871716341401575525464670506, 946151871716341401575525464670512, 946151799464134213669697003716912, 946151799464134213669697003716906] sub18_35 (by decide +kernel)
  theorem end18_35_27 : Remainder graph18_35.1 s18_35_27 18 reps18_35 :=
    close reps18_35 [x34,x31,x32,x21,x33,x38,x39,x41,x43,x47,x23,x46,x53,x60,x63,x27,x28,x58] [946151799180792224697517284262109, 946151799180792224697517284262119, 946151799180792224697517284262128, 946151799180792224697517284262129] sub18_35 (by decide +kernel)
  theorem end18_35_28 : Remainder graph18_35.1 s18_35_28 18 reps18_35 :=
    close reps18_35 [x34,x31,x32,x21,x33,x38,x41,x43,x22,x40,x45,x47,x23,x53,x60,x63,x27,x57,x28,x58] [946151799180792224697517284262130, 946151799180792224697517284262131, 946151799180792224697517284262108, 946151799180792224697517284262133, 946151799180792224697517284262118, 946151799180792224697517284262132] sub18_35 (by decide +kernel)
  theorem end18_35_29 : Remainder graph18_35.1 s18_35_29 18 reps18_35 :=
    close reps18_35 [x34,x31,x32,x21,x33,x39,x41,x43,x22,x40,x45,x47] [] sub18_35 (by decide +kernel)
  theorem end18_35_30 : Remainder graph18_35.1 s18_35_30 18 reps18_35 :=
    close reps18_35 [x41,x31,x34,x36,x21,x33,x39,x43,x22,x40,x45,x47,x23,x46,x53,x60,x63,x27,x57] [946151799464134213669697003716847, 946151799464134213669697003716846, 946151799464134213669697003716844, 946151799464134213669697003716845, 946151799464134213669697003716823, 946151799464134213669697003716822, 946151799464134213669697003716834, 946151799464134213669697003716835] sub18_35 (by decide +kernel)
  theorem end18_35_31 : Remainder graph18_35.1 s18_35_31 18 reps18_35 :=
    close reps18_35 [x47,x31,x32,x34,x21,x33,x38,x41,x43,x22,x40,x48,x52,x53,x24,x51,x61,x63,x28] [946151799180792224697517284262179, 946151799180792224697517284262172, 946151799180792224697517284262245, 946151799180792224697517284262258] sub18_35 (by decide +kernel)
  theorem end18_35_32 : Remainder graph18_35.1 s18_35_32 18 reps18_35 :=
    close reps18_35 [x47,x31,x34,x36,x21,x33,x39,x41,x43,x22,x40,x48,x23,x46,x52,x53,x24,x51,x63] [946151871716341401575525464670505, 946151871716341401575525464670511, 946151799464134213669697003716911, 946151799464134213669697003716905] sub18_35 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_35_0 : Remainder graph18_35.1 s18_35_33 18 reps18_35 := by
    apply branch18_35_0
    unfold kids18_35_0
    exact List.forall_mem_cons.mpr ⟨end18_35_1,List.forall_mem_cons.mpr ⟨end18_35_2,List.forall_mem_cons.mpr ⟨end18_35_3,List.forall_mem_cons.mpr ⟨end18_35_4,List.forall_mem_cons.mpr ⟨end18_35_5,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_35_1 : Remainder graph18_35.1 s18_35_34 18 reps18_35 := by
    apply branch18_35_1
    unfold kids18_35_1
    exact List.forall_mem_cons.mpr ⟨end18_35_6,List.forall_mem_cons.mpr ⟨end18_35_7,List.forall_mem_cons.mpr ⟨end18_35_8,List.forall_mem_cons.mpr ⟨end18_35_9,(by simp)⟩⟩⟩⟩
  private theorem joined18_35_2 : Remainder graph18_35.1 s18_35_35 18 reps18_35 := by
    apply branch18_35_2
    unfold kids18_35_2
    exact List.forall_mem_cons.mpr ⟨end18_35_12,List.forall_mem_cons.mpr ⟨end18_35_13,List.forall_mem_cons.mpr ⟨end18_35_14,(by simp)⟩⟩⟩
  private theorem joined18_35_3 : Remainder graph18_35.1 s18_35_36 18 reps18_35 := by
    apply branch18_35_3
    unfold kids18_35_3
    exact List.forall_mem_cons.mpr ⟨end18_35_19,List.forall_mem_cons.mpr ⟨end18_35_20,List.forall_mem_cons.mpr ⟨end18_35_21,(by simp)⟩⟩⟩
  private theorem joined18_35_4 : Remainder graph18_35.1 s18_35_37 18 reps18_35 := by
    apply branch18_35_4
    unfold kids18_35_4
    exact List.forall_mem_cons.mpr ⟨end18_35_23,List.forall_mem_cons.mpr ⟨end18_35_24,List.forall_mem_cons.mpr ⟨end18_35_25,List.forall_mem_cons.mpr ⟨end18_35_26,(by simp)⟩⟩⟩⟩
  private theorem joined18_35_5 : Remainder graph18_35.1 s18_35_38 18 reps18_35 := by
    apply branch18_35_5
    unfold kids18_35_5
    exact List.forall_mem_cons.mpr ⟨end18_35_27,List.forall_mem_cons.mpr ⟨end18_35_28,List.forall_mem_cons.mpr ⟨end18_35_29,List.forall_mem_cons.mpr ⟨end18_35_30,(by simp)⟩⟩⟩⟩
  private theorem joined18_35_6 : Remainder graph18_35.1 s18_35_39 18 reps18_35 := by
    apply branch18_35_6
    unfold kids18_35_6
    exact List.forall_mem_cons.mpr ⟨end18_35_31,List.forall_mem_cons.mpr ⟨end18_35_32,(by simp)⟩⟩
  private theorem joined18_35_7 : Remainder graph18_35.1 s18_35_40 18 reps18_35 := by
    apply branch18_35_7
    unfold kids18_35_7
    exact List.forall_mem_cons.mpr ⟨end18_35_0,List.forall_mem_cons.mpr ⟨joined18_35_0,List.forall_mem_cons.mpr ⟨joined18_35_1,List.forall_mem_cons.mpr ⟨end18_35_10,List.forall_mem_cons.mpr ⟨end18_35_11,List.forall_mem_cons.mpr ⟨joined18_35_2,List.forall_mem_cons.mpr ⟨end18_35_15,List.forall_mem_cons.mpr ⟨end18_35_16,List.forall_mem_cons.mpr ⟨end18_35_17,List.forall_mem_cons.mpr ⟨end18_35_18,List.forall_mem_cons.mpr ⟨joined18_35_3,List.forall_mem_cons.mpr ⟨end18_35_22,List.forall_mem_cons.mpr ⟨joined18_35_4,List.forall_mem_cons.mpr ⟨joined18_35_5,List.forall_mem_cons.mpr ⟨joined18_35_6,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_35 : Pack.Checked graph18_35.1 18 reps18_35 :=
  Orchard.Stage.finish joined18_35_7
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_35LLLL : passes 18 ((((reps18_35.take 188).take 94).take 47).take 23) = true := by decide +kernel
  private theorem good18_35LLLR : passes 18 ((((reps18_35.take 188).take 94).take 47).drop 23) = true := by decide +kernel
  private theorem good18_35LLL : passes 18 (((reps18_35.take 188).take 94).take 47) = true := divide 23 good18_35LLLL good18_35LLLR
  private theorem good18_35LLRL : passes 18 ((((reps18_35.take 188).take 94).drop 47).take 23) = true := by decide +kernel
  private theorem good18_35LLRR : passes 18 ((((reps18_35.take 188).take 94).drop 47).drop 23) = true := by decide +kernel
  private theorem good18_35LLR : passes 18 (((reps18_35.take 188).take 94).drop 47) = true := divide 23 good18_35LLRL good18_35LLRR
  private theorem good18_35LL : passes 18 ((reps18_35.take 188).take 94) = true := divide 47 good18_35LLL good18_35LLR
  private theorem good18_35LRLL : passes 18 ((((reps18_35.take 188).drop 94).take 47).take 23) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_35LRLR : passes 18 ((((reps18_35.take 188).drop 94).take 47).drop 23) = true := by decide +kernel
  private theorem good18_35LRL : passes 18 (((reps18_35.take 188).drop 94).take 47) = true := divide 23 good18_35LRLL good18_35LRLR
  private theorem good18_35LRRL : passes 18 ((((reps18_35.take 188).drop 94).drop 47).take 23) = true := by decide +kernel
  private theorem good18_35LRRR : passes 18 ((((reps18_35.take 188).drop 94).drop 47).drop 23) = true := by decide +kernel
  private theorem good18_35LRR : passes 18 (((reps18_35.take 188).drop 94).drop 47) = true := divide 23 good18_35LRRL good18_35LRRR
  private theorem good18_35LR : passes 18 ((reps18_35.take 188).drop 94) = true := divide 47 good18_35LRL good18_35LRR
  private theorem good18_35L : passes 18 (reps18_35.take 188) = true := divide 94 good18_35LL good18_35LR
  private theorem good18_35RLLL : passes 18 ((((reps18_35.drop 188).take 94).take 47).take 23) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_35RLLR : passes 18 ((((reps18_35.drop 188).take 94).take 47).drop 23) = true := by decide +kernel
  private theorem good18_35RLL : passes 18 (((reps18_35.drop 188).take 94).take 47) = true := divide 23 good18_35RLLL good18_35RLLR
  private theorem good18_35RLRL : passes 18 ((((reps18_35.drop 188).take 94).drop 47).take 23) = true := by decide +kernel
  private theorem good18_35RLRR : passes 18 ((((reps18_35.drop 188).take 94).drop 47).drop 23) = true := by decide +kernel
  private theorem good18_35RLR : passes 18 (((reps18_35.drop 188).take 94).drop 47) = true := divide 23 good18_35RLRL good18_35RLRR
  private theorem good18_35RL : passes 18 ((reps18_35.drop 188).take 94) = true := divide 47 good18_35RLL good18_35RLR
  private theorem good18_35RRLL : passes 18 ((((reps18_35.drop 188).drop 94).take 47).take 23) = true := by decide +kernel
  private theorem good18_35RRLR : passes 18 ((((reps18_35.drop 188).drop 94).take 47).drop 23) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_35RRL : passes 18 (((reps18_35.drop 188).drop 94).take 47) = true := divide 23 good18_35RRLL good18_35RRLR
  private theorem good18_35RRRL : passes 18 ((((reps18_35.drop 188).drop 94).drop 47).take 23) = true := by decide +kernel
  private theorem good18_35RRRR : passes 18 ((((reps18_35.drop 188).drop 94).drop 47).drop 23) = true := by decide +kernel
  private theorem good18_35RRR : passes 18 (((reps18_35.drop 188).drop 94).drop 47) = true := divide 23 good18_35RRRL good18_35RRRR
  private theorem good18_35RR : passes 18 ((reps18_35.drop 188).drop 94) = true := divide 47 good18_35RRL good18_35RRR
  private theorem good18_35R : passes 18 (reps18_35.drop 188) = true := divide 94 good18_35RL good18_35RR
  private theorem good18_35 : passes 18 reps18_35 = true := divide 188 good18_35L good18_35R
end
theorem valid18_35 : ∀ k ∈ reps18_35, Packing (Keys.row 18 k) := sound good18_35
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_35 : List Nat := []
def set18_35_0 : List Pair := (Classify.Pack.Term.reps18_35.drop 0).zip [.s 0x40904000101040c000a00e300410041050200020086011221b202110413201200f90310,.s 0x20002000200060000000000010014000c040c000204000000000201980c080031,.s 0x280c010360100e00411023100900c2030300110102108200110aaa0041308304290225,.s 0x800080008000a002200000c0200000c0002880000010000010c02029b00080033,.s 0x5000600030000010000100162000a000a029000050131010800100310000c0c00045c,.s 0x6040600000000040200220048008201080008081e0305010911000014010118880201,.a 0xb2a34a143890258806477162362435f25100134513450 0x60060136 1 [0x20300c1000257b,0x2c0000169b,0xc0000179a],.a 0xb2a34a143890258806477123661524f23500134513450 0x260020000 4832 [0x32784400b48a4301ffdec202d18ac100755940000557b,0x10d608100386b80000269b,0x97680200465d81000279a]]
def set18_35_8 : List Pair := (Classify.Pack.Term.reps18_35.drop 8).zip [.s 0x300050006060200030020038800b8030c00d5011903a50190480d0300085c14000200,.a 0xb2a37a143890258806477125661324f23500153415340 0x600a0000 1 [0x14502840243000345b,0x80000169b,0x342000179a],.s 0xc08050404000005c30522002000a200000301488d008021a000800001000000ac401e,.s 0x121000000300c0000009000006001a0302000140162115000911800200010014884003,.a 0xb273aa124890258806377145661324f23500153415340 0x20060156 1 [0xc0000145b],.a 0xb243aa1248902588063771426f2350613450153415340 0xe0000000 16 [0x10c201841006c0000357b,0x160101500000269b,0x5c1023c0000279a],.s 0x3000600060006000800060009001c0304001c03000100020000000408,.s 0x3000600060006000800060009001c0305001c03000100020000000404]
def set18_35_16 : List Pair := (Classify.Pack.Term.reps18_35.drop 16).zip [.s 0xa00030003000300030006050000190000009d03030400010000000202,.s 0x10021103002201240005000500111817010f030c008105930003001100000c280808,.s 0x5000b0c010504014200220342213000030082001a01b5001100aa008d0a0c080c0901,.s 0x10020021002009000004030008020005019102090185030101a4100d03010828055b,.s 0x100200220424020500240a85001803051090018801040381488d0011028a0c28000c,.s 0x2200280081000a10020822000605001103044302980381000042880a10000214000017,.s 0x300020002030000020009000a009c010101810302000400080000045a,.s 0x220018100211030003000308010005000300830003009806810802040314080331]
def set18_35_24 : List Pair := (Classify.Pack.Term.reps18_35.drop 24).zip [.a 0xb253aa142790256261344805783567f71300153615360 0xa0020000 11 [0x743006080741000379b,0x7440090c0842011040180000589a],.s 0x10050000120548000803030003000202050011008a0604010800000616,.s 0x12001400400431000609201114000a0005010302330901030800ae0a05021d200c0749,.a 0x902568063401345512b3b2a463627af247014a674a671 0x100080000 19 [0x200e0390602782014e1403c0601702000679b,0x80180a4080750200d80000489a],.s 0x82400a0000200a06104208010104400004008401a0000501084008001300cd30900012,.a 0xb263aa172490256231577348680435f46100153615360 0xa00c0000 1 [0xd1006c3000245b,0x942037040540000379b,0x19100d43000289a],.s 0x400040300010006000300000081002200080082001d011220aa02030103051b14f00001,.s 0x82440c040220000613030100580000410c04410105020401900845001102cd2408022b]
def set18_35_32 : List Pair := (Classify.Pack.Term.reps18_35.drop 32).zip [.s 0x400000001020800060004002700020003010305140803210308a30a53029004280102,.s 0x400000001010000060003002300020003010521030103041202aa0053008804280201,.s 0xc000604020000002a0000101e020602831003020111010402000003850c14024c,.s 0x60001060000040000000200020031002200030002000121000aa1000308832008012b,.s 0x8060805080700a50020060a002020a8030203132231050000a901ca0004080124fc0016,.s 0x600280008100e000008a3120a00210606098521210003001900030803081a24100326,.a 0xb253aa142790257716838064562435f23100153415340 0x80040156 1 [0x1018110402000182000447b,0x48401c1000289a],.s 0x2000000020014000303000a040219002d008401010804018149450042040b2420052a]
def set18_35_40 : List Pair := (Classify.Pack.Term.reps18_35.drop 40).zip [.s 0x2000903000008000a00a2000000010022000300ca010000100aa8004200022020012b,.s 0x60006000a00100000040000a9020c060c0000000001000605001208140c000102,.s 0x600000402000003000300006402080101001400b10381000841480303000824100023,.s 0x60021000810041109080103090060060500a304010081018000a20903001820100224,.s 0x82440200142002050600040054031141140844021003840101004c0301209b28090013,.s 0x600180c120002000009a000210a1206060c99212100030011060b0101040024000015,.a 0xb2435a142390257271567834680645f61300153415340 0xe0040000 1 [0x1b430378201d4100037ab,0xd83007c2039c101c80000489a],.s 0x2000020061100101060006000401000005034300811105001002ae088c0249083c0112]
def set18_35_48 : List Pair := (Classify.Pack.Term.reps18_35.drop 48).zip [.s 0x20002000101000000000200000003000000990000000101aa008c0008080c0012,.s 0x600180c120000082b0a090003006100000033088b0303009902020103000b24000201,.s 0xa00030003000300030006040200150000019803030400000300000202,.s 0x600000006000a0612001800c90460060c02010030030000000a040001000024000015,.s 0x2400220061000606061109002000a00305008400441181011140840200081b0c000001,.s 0x60000000000060606000c00640044000c000000300300000000080303000024000001,.s 0x20000010000003000011020000000308010041000300030783000008800018000c,.a 0xb2345a132490257271567348680435f46100153615360 0x80060000 1 [0x200000169b,0x508088203c000037ab]]
def set18_35_56 : List Pair := (Classify.Pack.Term.reps18_35.drop 56).zip [.s 0x2400220061000611000600000900621100008b02130811048800110100011b0c000101,.s 0x308010000000800410000000300050503011021a1008311110000008000800228,.s 0x120012000a080500060002080000000291000100000902060000800c000209,.s 0x1050101000500240304060a02260084030a02922210056003a109000001001800780210,.s 0x11101040024036400000a0a002e02040006019200100960030809000001001800780110,.s 0x11101000020056400000a120014001c020603830010096001090004028d000500740001,.s 0x604040006030300020300006000a10300008500b103810081444c0003001024180103,.s 0x820000401200200005420500440201090d000503b10305018040c90301000324800137]
def set18_35_64 : List Pair := (Classify.Pack.Term.reps18_35.drop 64).zip [.s 0x900004400402440001420000a40046030403810c500905038109080010008800880117,.s 0x20001000400050006000400120103030306090005028000a0008d0004080c0114,.s 0xa0005040600000012004a04080000101600121100090303290602028404800031,.s 0x820004442004230904001000c6001a42030000281701100001058602150995210c005d,.a 0xb2736a123790267714858063461524f23500134513450 0x20000136 1 [0xc0000159b,0xc0000189a],.s 0xc0804040000220061000a0050006806020202008c0200091003000204000d009c0216,.s 0x844103010644074004004e2020112202020205088900a402081182001001940c140018,.s 0xa00090081002100030600001100100303009804020400000100000202]
def set18_35_72 : List Pair := (Classify.Pack.Term.reps18_35.drop 72).zip [.s 0x60018081400060844020424300812001216100b02110000030012048200800029,.s 0x3000300100314050000020090030a01420299038100a90504050400080c000016,.s 0x8000c0402004200110000033900000004060c41010005011906080200000406c80220,.s 0x60006000104010000030100380310000900000000009900810102029814000210,.a 0x90256806a3015345b273b3647716a2f62401234a234a1 0x400a0152 2 [0x4301c50002458,0x4081400002789,0xc300019ab],.s 0x508041000120012000910080051098200014101048940c3110304830601005406f00011,.s 0xc0806000104000044012e0014404200031313420000000209008a0011028c11280504,.a 0xa17239025680635013453476bb2457f72601254625461 0xa0060000 11 [0x182000148a,0x5c20001789,0x100c080201a04048000049ab]]
def set18_35_80 : List Pair := (Classify.Pack.Term.reps18_35.drop 80).zip [.s 0x30003000300030002030001020010000a009d0034019403020104001114000658,.s 0x4000064111100200064104001401060b02021000010281008102100000008814cc0b49,.s 0x120006001200000002000010010915000904060003001800000102018414000110,.a 0x902568063501534572b4b2367714a3f462012a362a361 0x60000158 2 [0x860085024200c30180000548a,0x8600c500c4008300049ab],.s 0x2022060045010000064100000e009a03040208103113a00001030c0208000800d80050,.s 0x20504010104000600060032001e00060119102203300110030c02010351003c0451,.s 0xc0005000b0502004400440016415000000006021c0135030c001201090a080c0c0017,.a 0x902578043501356514b2b3647462a3f372012a672a671 0xe0000132 1 [0x804022030200200e8100300000578a,0x44200741002c000039ab]]
def set18_35_88 : List Pair := (Classify.Pack.Term.reps18_35.drop 88).zip [.s 0x9001000100006080208050006000604800003110301520400120200180008013b,.s 0x304080000000c0022002100000000051100110003055302010903100200280000,.s 0x20210304680048000c002600270a000004000205500c00003002030a03100000e80302,.s 0x80000000200020008004402000502001241010208000100030902000200980ac80039,.s 0x1000110400005400440006102100030805000706020001021001110001141900e00138,.s 0x30201104600042004c42001021010000030409000c0103001000120051101200200139,.s 0x1000100004010303020802020600060022000200200110010208140298000c1058,.s 0x1c00020460004108060a460000414803014223020a00010280008a001508100ae80058]
def set18_35_96 : List Pair := (Classify.Pack.Term.reps18_35.drop 96).zip [.a 0xa17239025880637724b5b2634f2510614350134513450 0x140040000 1064 [0x73a180e202000248a,0x210401c606038608030208104c00005679,0x1081002d8100029ab],.s 0x100001004509050000010841060090030203000201002000b901400210121100cc0a55,.s 0x101105000300410006000c1102011c420400011001023100200a4c020403040cc0015f,.s 0x1100120002000400020006011200030200009008000001052e0a04008904000155,.s 0x10010500450103000209020000002a0002400200990230002003200014009804d41256,.s 0x400030505000500020048002202040204001740100335001003200004028001c00251,.a 0xa14279025880647713b5b243661245f23500153415340 0x20060000 1 [0x80000138a],.s 0x20084c080409000032411000000033110118020101000308c109820603019900f80920]
def set18_35_104 : List Pair := (Classify.Pack.Term.reps18_35.drop 104).zip [.s 0x5080100040a010a00410358038806c103080290403103e100881c150313024906f00314,.s 0x80006000c00090042000000000239000406094101000501110004020000040ac00105,.s 0xa00020000002500060002000a000a03020234000400000302050012000088014d,.s 0xc0042040200020042104100020006003c401040061102010010080506006011aa0944,.a 0xa172490625804560123523b67b4657f73401364536451 0xa0040000 1 [0x44200b040603000338a,0x6010001789,0x804090000029ab],.s 0x404120001030001830022054100180d880040085803840010008c0990011220300c0a,.a 0xb234aa172990678804567253461324f45100123512350 0x200c0127 1 [0x3140c4000238a,0x80000159b],.s 0x21000120002000600000141000c0954012802060300010a00020900001801820a0f]
def set18_35_112 : List Pair := (Classify.Pack.Term.reps18_35.drop 112).zip [.s 0x100011014203100907010000020006300400a6020a09b20808031201040078008e0426,.s 0x300120003000309000002000c0152002400060016018e001209000000040e030c,.a 0xb234aa1327906252014667183f1450734850354835480 0x20080126 2 [0x3040c0000256b,0x20c082000289a],.s 0x220001001203820903000205000808018200980484001c008000100100091c4222,.s 0x60002000100000004030800080008001210140302001a11000002020001b8042e,.s 0xa00000002000200440200000b0002003a414002440302000000020502000a00b8056d,.s 0x2000200030000000100010004000000ba00020002000200d00002010001b8006a,.a 0xb2634a142390627201451375674685f68300354835480 0xc0040123 11 [0x6080440c0ec100c01000459b,0x60c044100c8100037ab,0xc08070081280000389a]]
def set18_35_120 : List Pair := (Classify.Pack.Term.reps18_35.drop 120).zip [.a 0xb263aa172490625201377468561583f13400354835480 0x400a0000 2 [0x142000145b,0x80000179b,0x2140810143000389a],.a 0xb263aa142790625201341375674685f68300354835480 0xa0040000 2 [0x2080101000245b,0x10040400000279b,0x110c0ac201d040140000489a],.s 0x8000203020a012a004b0300000300580482044000d800040180015805940572001a0169,.s 0x4030001050a000b0012034000100550050004c800b40102115a0102005000320765,.s 0x900030000012001010000040400000132000200361102005a0410110a01020063,.s 0xa0006020302040104000a002c000600a80012003011000b020104122803180129,.s 0x600480408000001aa10420640060c04500152100411020508094000060c6011a80b46,.s 0x2100040242050a00410a121182094405060022004005c0008241421104002811102a0c]
def set18_35_128 : List Pair := (Classify.Pack.Term.reps18_35.drop 128).zip [.s 0x8440000008020b000042032022001001820000001804040002018200900512001e044d,.s 0x1200020127000400030404090601ba00000106000003880c100300011a0723,.s 0x9000b00110001012400061203000209060004003000b21210038e0c10121200100463,.s 0x2020212000208000206000300420122041600440000020001080996036000320403,.a 0x90625804a301235571b4b26377a246f23401364a364a1 0xc0000123 1 [0x6050388806e0c0361000c10005568,0x18080520803800003789,0x4a08048000029ab],.s 0x30011000908000206000300220110000201000930020001880002064200a00025,.s 0x3030212030000030801000200540046012c000a01020086003209040028041e036a,.s 0x103000302020003000102000028000e0110000a0006018a00320006007201200046]
def set18_35_136 : List Pair := (Classify.Pack.Term.reps18_35.drop 136).zip [.s 0x201000a008203000003050000180000018e0512010600800000000a01104300,.s 0x81000200021105000403011100000400b800460102098803920002030001bc432d,.s 0x600400404000400001044002200160204025044401100020001080014006800a60115,.s 0x30a000400040305004700000030004c0106421206d203c002800202061100090932090d,.s 0x5001200c3000a000a00c20000060000d0060000100306000001000100080a,.s 0x5000000050006000c0046000e000000420a0303000010008c000002000100080e,.a 0xb234aa172990658804677243561234f45100132513250 0xc0040000 12 [0x180c0cc100d01000338a,0x10300a040178600908064280b01000656b,0x908066080840000379b],.s 0x40014000400140906030c08640110000002820e0200800a010102000500610138401c]
def set18_35_144 : List Pair := (Classify.Pack.Term.reps18_35.drop 144).zip [.s 0x86041000140041410303000834000e4800028220220080008001040005427920100854,.s 0x14000000150005080c0900008a000001000200000400910104000002110014024c,.s 0x10000400060800010400000004012006020004020900000900000901ba030c,.s 0x60004010000410100015000120604028000210011008411000500001800ac0a0a,.s 0x90308250305008100050a06010220b6093001130021006002b101cc0184220801860613,.s 0x14008002000060110018120060000e0806422100410201030003820390000029240307,.s 0x48048420010029001b2112014810020000060000c402340180010204050078032c460c,.s 0x121000000000494000010c100201020007022100400231010141020100065901bc074d]
def set18_35_152 : List Pair := (Classify.Pack.Term.reps18_35.drop 152).zip [.s 0x4000a00050305040c000c002201220003000202b9000004a004c201050a60010e0104,.s 0x60200000d000c0461000a00200084043003022230050002a109020111001000ac0212,.a 0x906b28043501325561b4b367af62403a2471274a274a1 0x40000139 1 [0x108020c06100c10004579,0x430144010a040806180c00006678],.a 0x906b28043501325561b4b367af62403724a12a472a471 0xc0000139 11 [0x2060078a01f1001c1805820005579,0x60380b060298a04b100441807820006678,0x20400906002080260802c0000589a],.s 0x2200450201000900411202040600820042120108a91401003101c21005002911a0005a,.s 0x202000000050006000601420080020601330412008501040300038103180100040a,.s 0x304030011050500070014084000860003000312f300b1021102a20800005801040113,.s 0x302010001002103000000000005210010001100b0001100260405002110a40800]
def set18_35_160 : List Pair := (Classify.Pack.Term.reps18_35.drop 160).zip [.s 0x90008002300040006090400010a0300000204000000aa040006010338031c,.a 0xb2a36a143790627715868043561245f42300132513250 0x20060136 1 [0x80000147b,0xc1000189a],.s 0xf02110005040201040814001801051250101202b01110022408900010202c0a54,.s 0x20000020802000007010000060b00002400410022000501000a8200840a7823220504,.s 0x4200812000000500062006010000160000000312c22030020002840081004001280517,.s 0x3000100010005000000040106001c00000140001002b10310010c0011001000a80757,.s 0xa0004000c004100410002000a00ba04010342001d0005018141020311050801020052,.s 0x400800200020514021100016600120204004144130014090503800095007824244808]
def set18_35_168 : List Pair := (Classify.Pack.Term.reps18_35.drop 168).zip [.s 0xa000200000005004100020300008004014250041a0085010441020011000801000857,.s 0x30000000500060006030000800000008104180085001c03000000020001000806,.s 0x400000010050609000014086006850000000100050200000104aa0205006801010519,.a 0xb243aa124790627713858043661425f45300152315230 0x2000023a 1 [],.s 0x1000120142001409070004000108850909301000100200001802120005007100d4090b,.s 0x2200000011038409050000000c0500080802800481008144480011000002000004,.a 0xb2635a132790625230413476871685f64500154815480 0xe0080000 1 [0xdc30048201e01014c0000479b,0x28c2000189a],.a 0xb2635a123790625230477168568345f34100154815480 0x1200a0000 103 [0x5ec203360403bc000034ab,0x6d1400a84004a0803103000479b,0x360500c11004a43000389a]]
def set18_35_176 : List Pair := (Classify.Pack.Term.reps18_35.drop 176).zip [.s 0x302000002000600050004000100200004021c0202021010110005032001c8001f,.s 0x121009000000461203020942001001000d0215004401030212401100011458044c0236,.s 0xa000602020006054103100010000c0021005141510381100304a00404002108dc0020,.s 0x121006000902420007000012100a04002c424501510803100302880005007001c90213,.s 0x44700822004220500850008064841890018078110f102a2000044cc01940021061d022a,.a 0xb2635a132990658804366147571234f45200152315230 0x80060000 1 [0x34100014ab,0x442000178a,0x19080e0200c0000379b],.s 0x1200030000002200060000000500810005120000f00003005006210800030002010104,.s 0x6030212050000030010084002000049004500010003105302a20805002901d90416]
def set18_35_184 : List Pair := (Classify.Pack.Term.reps18_35.drop 184).zip [.s 0x80005000c0004000400010001050100000003020804840000060100dc0017,.s 0x40003040001060147002900050120041401800215008006991012059503690159040e,.s 0xa0004000c06e400080004000c0501001004100303021108010001000100d80035,.s 0x4020400060300000c0045008d0220008400180000008204010091030020810121,.s 0xc000900110009000900c10600000000110303009800030000040008080303,.a 0x90625804a3015235b374b2746a1724f73601263426341 0x80060000 1 [0x68402810002568,0x4800001789,0xc8602c200029ab],.s 0x604040000000000120040004806a8060c0285012002000205400003150021085d0121,.s 0x180006001409250000000406940000100100040000060300280401120001840121]
def set18_35_192 : List Pair := (Classify.Pack.Term.reps18_35.drop 192).zip [.s 0x420002411100000a0202000a010504412d00450045010300c000a21011005012950103,.s 0xc04180006001000470045004000810904100c42040103160a02030304123101d90034,.s 0x20802120006012002000800021000440011004401000000040a0c94126011150027,.a 0xb2634a1429906788045661374f4520712350152315230 0x20060486 1 [0x80000159b],.s 0xa00120006000000a400000600001100000c0000b00000060104000c00120008010004,.s 0x6001100c30009000900c1000006000010060000d006030000010008080101,.s 0x140002001209000001080400140004000108a90003088304010001000100d8003a,.s 0x280004110a082700000004011100000401140500000a0204a2100100090011062b]
def set18_35_200 : List Pair := (Classify.Pack.Term.reps18_35.drop 200).zip [.s 0x4000210045000060a000010008c0824000402280200020000000091001109550027,.s 0x1020a020500a0050000010091032104800081038202190c840091000940550121,.a 0x9062580435015235746bb2a34a1437f46201273627361 0xc0060000 5 [0x88e0211801228120401e860610806e0802c00008678,0x20880340c058100281000479b,0x242000189a],.a 0x906b28043501523562b4b367af61404a2731273a273a1 0x40040154 1 [0x188050c06100800004678,0xc0000189a],.a 0x906b28043501523562b4b367af6140472a312a372a371 0xc0020154 11 [0x12300cc501c8601c080ce2000810006678,0x908036080640000389a],.s 0x3000002000200010500000001000c00040350038000801011008000000145002a,.s 0x14c00000009000b1100000900090000060000111121009800030000081802000302,.s 0x14c0008000300a1110105090008000106050840112104c002a304010c1902590231]
def set18_35_208 : List Pair := (Classify.Pack.Term.reps18_35.drop 208).zip [.s 0x500000c040c030300a800500589062803010615000000c0068000a104050c2008840110,.s 0x480202000500051205000409000048000100411103100800cd00040a2110850221,.s 0x300000006000500050300008000000085001c0081041800030000030008040101,.s 0x10100000006000500050140008002080025010401930412000303810218208c0101,.a 0xa12389062780467713b5b243661425f45300152315230 0xa0060000 4 [0xa100683030080a01000447a,0x2c2025040b400003589],.s 0xc024406040006114510440024414c04300304009909830e03001203100351049c0130,.s 0x1001030000030200010001000c1000010000000000010a009a00181012008e0003,.s 0xa08080000004800620002000101040402404200500500010a011000100422018c0d29]
def set18_35_216 : List Pair := (Classify.Pack.Term.reps18_35.drop 216).zip [.s 0x200030005030000040304010a011a001000140280021d0002001100100906065d,.a 0xa12379062580536013243b245f2670b46571475647561 0x20020132 1 [0x304080000248a,0x2080c100029ab],.s 0x100103000005040008000c010000011000000000000209048a00181210008e0017,.s 0x420005000003140041040600340012420a02920260442002100102000902091002014c,.s 0x60405000a010802010041004000080046044400240034000200120108043a009a006f,.s 0xa00090209033a03010302002404100806011000840122000c0008000a01c40125,.a 0xa12389062580546013242367bb3456f35701456745671 0x20060000 1 [0x208080000247a,0x800001789],.s 0x42000a41034105001400060102010a030210830239058000854112000900000080030d]
def set18_35_224 : List Pair := (Classify.Pack.Term.reps18_35.drop 224).zip [.s 0x600030300000503160076000a0323001100140380023105260200000009401358,.a 0xa14279062580546013244735bb2367f35601265726571 0x80080000 4 [0x4c1000138a,0x38201400002789,0x48400019ab],.s 0x100820101050100810c12004009000306008000400566018840080010001250542d0b,.s 0x2100070282050800400a1011410904012601cc01480562009a41141188040010d82b61,.s 0x200110104000100850606010200060013098306700505029804a40911001900dc0510,.s 0x10001201a0001000840506040200020002090000b800800001010c0011111901504019,.s 0x30200010000030002020000060026004800320034010001020188000a0144010a,.s 0x902000000020901010301000100400016100000140506102001c40008053a00ce026f]
def set18_35_232 : List Pair := (Classify.Pack.Term.reps18_35.drop 232).zip [.s 0x420081200c0101210421020024040c0000020212c100300020000a02880009019a1055,.a 0xb2634a142990678805466157371245f52300132413240 0x120060000 12 [0x8a0404740000238a,0x2e0402cd0c03fc103080802d00000559b,0xb9040068000027ab],.s 0x1028201800c10044505120d8401c209230a4304b903654010018e0099011901da1d0e,.s 0x1000d02820a14004405000104084a090b01430ac503654209018c0099001040081b0c,.s 0x8e0001080200280003420000214000012421a20004000401880116039804000106026f,.s 0xa000a0009002000100002000100000022202201a000000400011e0000010001de0003,.s 0x8200120050410000420900000348000002001a0030058400020910000001000100080d,.s 0xa000000a0000206630a1001130c300a14001c01320502001008100900010a09c00845]
def set18_35_240 : List Pair := (Classify.Pack.Term.reps18_35.drop 240).zip [.s 0x8200050009030a034141120243440000220032009601a20082091e0100050a00020203,.s 0xc00030802002100020022000100140182082c20100102200200ca0318000000c60642,.a 0xb293aa1427906577168380546f6230513240123412340 0x60020129 1 [0x2010240000247b,0x144028301c2000356b],.s 0x600050309000800120023066100260022040001a400a2010200900100010008d4014b,.s 0x3020201020000030001420206002200b800100196001001000398000a00100464,.s 0x6000a000800290001001004080008041410120706010000120010040001dc0527,.a 0xb2935906578053671623f6250f5140a12340132413240 0x1e081013b 95 [0xa414614e5b4516285c51231fc40d36ac50c75bc4082bc4714f57c61024e471030cc60c07785080a0070c1a4060a31bc4101cc0404136050403207080320604c1cc30807a830472842080a84205c00c30d07ec310971420c8e3441416cc10805ac1042df42100d2410c20d43141f478,0x721430836b440c232c4080d4830413884040320300020810022b420406e02002994104859c2086d6430c01bc0000d2400436b420c36b4108107ab,0xaf051001bc50c098c5081ca44080320504002c404096c204014440c0a7c30404d830c1f3430815e0410023c104046020c0c1c2080af03101089a],.s 0xc0003020600310104042800222020060a032906540584001410100388020909d80042]
def set18_35_248 : List Pair := (Classify.Pack.Term.reps18_35.drop 248).zip [.a 0xb234aa123790627715848053661425f53400132413240 0x20040136 1 [0x80000159b],.s 0x30000010004000200040108000b000000080301028501020000000100de025e,.s 0x5000c0080050000020108000100000a050505021900800000000101964016,.s 0x50002000900010102001200100002030100380400029800100009051000880951,.s 0x100110a0101040300010408000001008202080915008000a800090019099a4815,.s 0xc000000090025002c0026050404000611000120010501200100a40500000108da025f,.s 0xc0000000500290001002a052a00060611000320010304200101aa03000601095c0658,.s 0x40c02030308018c00060400081800020180028901a5020000040099001109dc0107]
def set18_35_256 : List Pair := (Classify.Pack.Term.reps18_35.drop 256).zip [.s 0x820000420a02080034030204020482422000a100910405021001200409211909d20959,.s 0xa0001050d000c008208020302000002150504028108060000000100de0114,.s 0x82401100004105064103140116001200310b1102300580029105a00981220808040d52,.s 0x4000c000000a4060a012e000804100012000000000001010403110008080a0217,.s 0xc08010005002400610600012208840011018322000000021900ac03180009011e0501,.s 0x212000104100d100514041001900323008100810384040800a40888001900d20111,.s 0x21200010514041004100d1200920321008104800380000900a40888001901100c57,.s 0x3000400040004000601020002000002040004020804040000000100de005c]
def set18_35_264 : List Pair := (Classify.Pack.Term.reps18_35.drop 264).zip [.s 0x300030000000100000000030601820308001200a500a5028410120000010001ca0201,.s 0x500140406050000020018098002e803010900001802a140010093000000190a85000d,.s 0x30004000500060006010000020000001c0000001c01000000010000c80101,.s 0x8060a15002000a304620408090a0172051000901894008420a812020c60010121ae0642,.s 0x60000000500000402000a030a006200120110021102a100011100000500210214060b,.s 0x10300090206000005100042040a00830003001104300802008b11d2006050c902000109,.a 0xa14279082584756713b5b243660412f45300152315230 0xc0000158 13 [0x1f0c09a101001000338a,0x6c20001679,0x1d0100019ab],.a 0xa14279082584756715b3b264560413f42300123512350 0x80040000 26 [0x1420180c03040481000438a,0xf8600c20002679,0xa8204c000029ab]]
def set18_35_272 : List Pair := (Classify.Pack.Term.reps18_35.drop 272).zip [.s 0x60101020a000a012000410040001002500442018e001400020110062401320098004f,.s 0x5000001000000010404000c0182004200000102000000a000810144000500a001b80202,.s 0x603000200040204000400410104000400150048030020a0080200010018005c0138,.s 0x30000012110080124000500030000000604c000060914030000d41422011802320300,.s 0x300040100020c00210140002002090204000004e5002204d0000a066502a9215c0309,.s 0x14060400210305014600440080020600400a130811032001020a41020120b81152,.a 0xb2436a1429908678475660412f4530713250152315230 0x4000015a 1 [0xc2000159b,0x61010100027ab],.a 0xb2634a1429908678475660413f4520715230123512350 0x20040468 1 [0x80000159b]]
def set18_35_280 : List Pair := (Classify.Pack.Term.reps18_35.drop 280).zip [.a 0xb2634a1429908678475660413f4520712350152315230 0x20000468 1 [0xc000017ab],.s 0x180a00082000110042014108000200242100420022040000020a41010000110109,.s 0x3000010063008b0125110504820a0a15000502101800b20022000e140600b20030030b,.s 0x10300000c00020001000004040001000105100003041208a8000500a100d80102,.s 0x3000b000302200108000303010006002601e600b200a20012019e050804b0008a013a,.s 0x14060c054a05290608092100400099000010a0040102110021004005010689200b093b,.s 0x205060101000403000201220041000a010801d8089a0020003020bc006600b80126060a,.a 0xb2a34a1438908268475660413f4520715230123512350 0x6002012a 1 [0x1010140000259b,0x1050382014403c1000467b,0x2420201000279a]]
def set18_35_288 : List Pair := (Classify.Pack.Term.reps18_35.drop 288).zip [.s 0xc0501000601260026000d006101950305080402b111820c9202820c0501b841590403,.s 0xa00050a0b004b010200120380030a0188046200dc01b6118008080006012001bc470c,.s 0x900070a000543012200120288008a030300a108d4001511810aea050001992312000f,.s 0x90a2200210941042000110382030605842882000200a2119201180c00001204004508,.s 0x3002100240915042000140584081603010503046805a4029000a40c00021105ca0508,.s 0x100011000100010000010008000800000000000000009a0004000600aa00340006,.s 0xc000900110009000900c10600000000110303009800030000040008080303,.s 0xc0204010201030051034001490689060104344021002100901a99032002c90cb00732]
def set18_35_296 : List Pair := (Classify.Pack.Term.reps18_35.drop 296).zip [.s 0xc000102100031080500444041000600004200032400000810018e0a22018801260001,.s 0x20008000a002000000003002005060000000a0000000201800508001801020234,.s 0x46000900080023120301000120050000200948110200aa0012050400ba00020e71,.a 0xa17249082784567735b4b253660412f41300152315230 0xa0040157 1 [0x20602e1009c30070807450240404c0000738a,0x81007430260804c100049ab],.s 0x5000015000e030a0821005000880c2803080614000000c000190a010601021004180237,.s 0x10010800090861044000090a00020106000105000310d800210645003820510630,.s 0x50010000603080c40040800010ae001090681014503c50400008c004112d9041b0202,.s 0x611100000a004114420003030205060042100011400012018e1200080a11002a60]
def set18_35_304 : List Pair := (Classify.Pack.Term.reps18_35.drop 304).zip [.s 0x1430100000a0140150000020100040600401018116000181002006000120198282b,.s 0x40040030904400401030900180808068401c1098212880000004000180a400938,.s 0x1050140030804410501030800180909068401c109e400100a48002012c800080233,.s 0x10000000500040005000401000000000100000003001900c90000001900810003,.s 0x611141000000011042000000000b030000100018410011202e1241080800120004,.s 0x300221149000000240006010005400903000200b90a4108a100081400001020ac0b0b,.s 0x21110805090460040d0684058001010309080100c300190089144000110a49083e,.s 0x120020032100440440050000010208090900810081000840810a41000020510105]
def set18_35_312 : List Pair := (Classify.Pack.Term.reps18_35.drop 312).zip [.s 0x400001000300410402000201000800000210c00c04009801040041000020bc024f,.s 0x120026052200420449090100800204050400390082504104080a41000020dc0005,.s 0x1400002000201420501000100010905000500310c60000000cd002010c904010135,.s 0x20002000203000340050303020018008201da104a05a6010801000006002800be0b09,.a 0xb2637a17299086784756f725060413412530152315230 0x80000159 16 [0x4c0000138a,0x6020680000259b],.s 0x500220003000a000a00c20000060000d0060000100104000000010100080a,.s 0x6002100030009000900c1000006000010060000d004010000000108080101,.s 0x900020090100000040090800810a050300402100810081280c0a0000c100010106]
def set18_35_320 : List Pair := (Classify.Pack.Term.reps18_35.drop 320).zip [.s 0x14000006490000410009400342000000120310000c00a5050500100000010108280c48,.s 0x10010001400060004020500140a000800001c0102041a0200000401380a4c0039,.s 0xc005000060014144211490a6440450a0001040090000308810211060011810acc0001,.s 0x480006000014000002110900400000000804060903080300110000118102030001,.s 0x1050100000305000002010a001801000300081000b50014030200240031000c044d,.s 0x4000020c0305020910004000100004010410240283181802120001008900dc003f,.s 0x41406010084000404050981014402d90008100c0241001224a00082006400a100080037,.s 0x40006010100000c0401000100890040000604402402051220ab0003006011c120ab0003]
def set18_35_328 : List Pair := (Classify.Pack.Term.reps18_35.drop 328).zip [.a 0xb243aa124890826837567142560413f45300152315230 0x40040000 4 [0x610080000259b,0x3080a08080000367b],.s 0x412000106050261080000820126108203040242203200b5010d11000a60039929020408,.a 0xb273aa1248908268365771634f6051514230132413240 0x20000567 1 [0x80000146b,0xc0000159b,0x80000179a],.s 0x11101100082001004010102090108400001008300050012048b00d2006111c002910134,.s 0xa00000012001400440904080400880008006041400082020000020500021000d90000,.s 0xa001105060416004109140014029800090861414400920003002a0501021001010833,.s 0x1808500134006003410d040304089c0c00000842190092000000800c2100110695040a,.s 0x302000000000000050104000400080008026003100191021208020021020803d40009]
def set18_35_336 : List Pair := (Classify.Pack.Term.reps18_35.drop 336).zip [.s 0x5001201260000030503240904001000010108009100b2101108840a05023108d40401,.s 0x20004000000050306002000060012002000000000028000020309001801040502,.s 0x140001004800004104014401000402000002024011090100990106000502b80012064f,.s 0xa0000000501040041000a012000060003414200410005029901240605002100320300,.s 0x110010010000000800080000000001000100000000000100ac00050031009c0006,.s 0x1020404480685060d04650100041101890000000304982289064500b940d50233,.a 0xb273aa17299085783567f734056012614230132413240 0x4002013a 24 [0x181000145b,0x80000169b],.s 0x200060004410000004000000200084080012000008180000090004124410b120020002]
def set18_35_344 : List Pair := (Classify.Pack.Term.reps18_35.drop 344).zip [.s 0x211104040c068405080461008401010308080100c3001902001240001108c0093c,.a 0xb263aa17299086783657f723060514512340132413240 0xa0020139 84 [0x14040b80000247b,0xc81000148a],.s 0x344090500050006000610100000000306510921000001cc0000020009020003,.s 0x1000100010500050004010500010101000100010060001100c90060001100c90d0d,.s 0x120012000300210300030306000018098209da08080584001801840000000201000e0b,.s 0x4200900026014103050905030400511c09090900d811a0048828c10c410001081d0005,.s 0x5001100100002000008050a0003100001000500910113101104a3000102080354003c,.s 0x50000000000060005000c008503140000030000100093121204020000020109090101]
def set18_35_352 : List Pair := (Classify.Pack.Term.reps18_35.drop 352).zip [.s 0x800008301001108004000040605108910000300008002a300810045006540a80a1c090a,.a 0xb2635a132990856836456047172534f41200152315230 0xe0060000 11 [0x2303026c201f8100034ab,0x280102240000278a,0x50300ac2000279b],.a 0xb263aa1429908678345660413f4520715230123512350 0x20040468 1 [0x80000178a],.s 0x100012000600040004080502040004080400b1030000020001000501a801d00109,.a 0xb273aa142990857835467163460523f51200132413240 0x400a0000 6 [0x1c4000145b,0x600141000269b,0x620103000278a],.s 0x3030003020000000200000006000001a001a400a4010001080000000200cc0009,.s 0x442000a0403002a031104480019200c0085017002050081408c24410008069b0103,.s 0x21004300830301000009011001180001000088010801a2008209d8000600ba40a40605]
def set18_35_360 : List Pair := (Classify.Pack.Term.reps18_35.drop 360).zip [.s 0x1200840048000010221212022218180050008200120000000000000600001200120000,.s 0x2400430081000101020900110a005a18000100001500b50080090a000501a923104400,.s 0x30002001101040400000600020008010000140414028511100009019901120145,.s 0xc00000001000400000000014241400004400204020080010800020000018900a8034b,.s 0x50000000c0005000c008505140300000000010093101100000000060008490303,.s 0x5000000060005000c021000040008000000010010101104020000020102c80208,.s 0x500000002040500040210000000080000000100101011040200010200025d023e,.s 0x6000305120009020600460600000609880318415008300012090a0000040000880300]
def set18_35_368 : List Pair := (Classify.Pack.Term.reps18_35.drop 368).zip [.s 0x3000400000022002100000000040001100010000000020952060600280020014a,.s 0x3000018010000210809000300220a0000020021002100831113060001110480060e,.s 0x60300050a0008002b00430522030005420416406200320120098a0600000004dc0748,.s 0x300010004000400020100010a000a000001a20000010c0006032003ae0407,.s 0x40020000c05000020008e0300040000000281000000040600042905060002,.s 0x500010004000401000006011800020001100002110010012800090018009e0145,.s 0x30001010001000100000001000008000000b50000080c0005013100ba0606,.s 0x1101000404000c080000000001000100000800000000aa00050221009c0003]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_35_0 : good 18 openCases18_35 set18_35_0 = true := by decide +kernel
  private theorem pass18_35_8 : good 18 openCases18_35 set18_35_8 = true := by decide +kernel
  private theorem pass18_35_16 : good 18 openCases18_35 set18_35_16 = true := by decide +kernel
  private theorem pass18_35_24 : good 18 openCases18_35 set18_35_24 = true := by decide +kernel
  private theorem pass18_35_32 : good 18 openCases18_35 set18_35_32 = true := by decide +kernel
  private theorem pass18_35_40 : good 18 openCases18_35 set18_35_40 = true := by decide +kernel
  private theorem pass18_35_48 : good 18 openCases18_35 set18_35_48 = true := by decide +kernel
  private theorem pass18_35_56 : good 18 openCases18_35 set18_35_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_35_64 : good 18 openCases18_35 set18_35_64 = true := by decide +kernel
  private theorem pass18_35_72 : good 18 openCases18_35 set18_35_72 = true := by decide +kernel
  private theorem pass18_35_80 : good 18 openCases18_35 set18_35_80 = true := by decide +kernel
  private theorem pass18_35_88 : good 18 openCases18_35 set18_35_88 = true := by decide +kernel
  private theorem pass18_35_96 : good 18 openCases18_35 set18_35_96 = true := by decide +kernel
  private theorem pass18_35_104 : good 18 openCases18_35 set18_35_104 = true := by decide +kernel
  private theorem pass18_35_112 : good 18 openCases18_35 set18_35_112 = true := by decide +kernel
  private theorem pass18_35_120 : good 18 openCases18_35 set18_35_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_35_128 : good 18 openCases18_35 set18_35_128 = true := by decide +kernel
  private theorem pass18_35_136 : good 18 openCases18_35 set18_35_136 = true := by decide +kernel
  private theorem pass18_35_144 : good 18 openCases18_35 set18_35_144 = true := by decide +kernel
  private theorem pass18_35_152 : good 18 openCases18_35 set18_35_152 = true := by decide +kernel
  private theorem pass18_35_160 : good 18 openCases18_35 set18_35_160 = true := by decide +kernel
  private theorem pass18_35_168 : good 18 openCases18_35 set18_35_168 = true := by decide +kernel
  private theorem pass18_35_176 : good 18 openCases18_35 set18_35_176 = true := by decide +kernel
  private theorem pass18_35_184 : good 18 openCases18_35 set18_35_184 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_35_192 : good 18 openCases18_35 set18_35_192 = true := by decide +kernel
  private theorem pass18_35_200 : good 18 openCases18_35 set18_35_200 = true := by decide +kernel
  private theorem pass18_35_208 : good 18 openCases18_35 set18_35_208 = true := by decide +kernel
  private theorem pass18_35_216 : good 18 openCases18_35 set18_35_216 = true := by decide +kernel
  private theorem pass18_35_224 : good 18 openCases18_35 set18_35_224 = true := by decide +kernel
  private theorem pass18_35_232 : good 18 openCases18_35 set18_35_232 = true := by decide +kernel
  private theorem pass18_35_240 : good 18 openCases18_35 set18_35_240 = true := by decide +kernel
  private theorem pass18_35_248 : good 18 openCases18_35 set18_35_248 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_35_256 : good 18 openCases18_35 set18_35_256 = true := by decide +kernel
  private theorem pass18_35_264 : good 18 openCases18_35 set18_35_264 = true := by decide +kernel
  private theorem pass18_35_272 : good 18 openCases18_35 set18_35_272 = true := by decide +kernel
  private theorem pass18_35_280 : good 18 openCases18_35 set18_35_280 = true := by decide +kernel
  private theorem pass18_35_288 : good 18 openCases18_35 set18_35_288 = true := by decide +kernel
  private theorem pass18_35_296 : good 18 openCases18_35 set18_35_296 = true := by decide +kernel
  private theorem pass18_35_304 : good 18 openCases18_35 set18_35_304 = true := by decide +kernel
  private theorem pass18_35_312 : good 18 openCases18_35 set18_35_312 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_35_320 : good 18 openCases18_35 set18_35_320 = true := by decide +kernel
  private theorem pass18_35_328 : good 18 openCases18_35 set18_35_328 = true := by decide +kernel
  private theorem pass18_35_336 : good 18 openCases18_35 set18_35_336 = true := by decide +kernel
  private theorem pass18_35_344 : good 18 openCases18_35 set18_35_344 = true := by decide +kernel
  private theorem pass18_35_352 : good 18 openCases18_35 set18_35_352 = true := by decide +kernel
  private theorem pass18_35_360 : good 18 openCases18_35 set18_35_360 = true := by decide +kernel
  private theorem pass18_35_368 : good 18 openCases18_35 set18_35_368 = true := by decide +kernel
end
def table18_35 := set18_35_0 ++ set18_35_8 ++ set18_35_16 ++ set18_35_24 ++ set18_35_32 ++ set18_35_40 ++ set18_35_48 ++ set18_35_56 ++ set18_35_64 ++ set18_35_72 ++ set18_35_80 ++ set18_35_88 ++ set18_35_96 ++ set18_35_104 ++ set18_35_112 ++ set18_35_120 ++ set18_35_128 ++ set18_35_136 ++ set18_35_144 ++ set18_35_152 ++ set18_35_160 ++ set18_35_168 ++ set18_35_176 ++ set18_35_184 ++ set18_35_192 ++ set18_35_200 ++ set18_35_208 ++ set18_35_216 ++ set18_35_224 ++ set18_35_232 ++ set18_35_240 ++ set18_35_248 ++ set18_35_256 ++ set18_35_264 ++ set18_35_272 ++ set18_35_280 ++ set18_35_288 ++ set18_35_296 ++ set18_35_304 ++ set18_35_312 ++ set18_35_320 ++ set18_35_328 ++ set18_35_336 ++ set18_35_344 ++ set18_35_352 ++ set18_35_360 ++ set18_35_368
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_35 : Eliminate 18 Classify.Pack.Term.reps18_35 openCases18_35 := by
  exact Audit.Short.finish table18_35 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_35_0 pass18_35_8) pass18_35_16) pass18_35_24) pass18_35_32) pass18_35_40) pass18_35_48) pass18_35_56) pass18_35_64) pass18_35_72) pass18_35_80) pass18_35_88) pass18_35_96) pass18_35_104) pass18_35_112) pass18_35_120) pass18_35_128) pass18_35_136) pass18_35_144) pass18_35_152) pass18_35_160) pass18_35_168) pass18_35_176) pass18_35_184) pass18_35_192) pass18_35_200) pass18_35_208) pass18_35_216) pass18_35_224) pass18_35_232) pass18_35_240) pass18_35_248) pass18_35_256) pass18_35_264) pass18_35_272) pass18_35_280) pass18_35_288) pass18_35_296) pass18_35_304) pass18_35_312) pass18_35_320) pass18_35_328) pass18_35_336) pass18_35_344) pass18_35_352) pass18_35_360) pass18_35_368) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_35 : List Nat := []
theorem final18_35 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_35 retained18_35 :=
  finish18 _ _ _ screened18_35 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_36 : Certificate := ([(0,7),(1,8),(1,9),(1,11),(2,8),(3,9),(4,10),(5,10),(6,11),(8,11),(9,11),(10,11)],[1,6,10,11,0,7,2,3,8,9,4,5],2830236,8)
end Orchard.Orbit
namespace Orchard.Stage
def s18_36_0 : List Triple := Classify.Keys.row 3 0x5b27b34b
def s18_36_1 : List Triple := Classify.Keys.row 7 0x5b23b47b01a127136145
def s18_36_2 : List Triple := Classify.Keys.row 7 0x5b23b47b01a127135146
def s18_36_3 : List Triple := Classify.Keys.row 7 0x5b23b47b01a127134156
def s18_36_4 : List Triple := Classify.Keys.row 7 0x5b23b47b01a126134157
def s18_36_5 : List Triple := Classify.Keys.row 7 0x5b23b47b01a125134167
def s18_36_6 : List Triple := Classify.Keys.row 7 0x5b23b47b01612a137145
def s18_36_7 : List Triple := Classify.Keys.row 7 0x5b23b47b01612a134157
def s18_36_8 : List Triple := Classify.Keys.row 7 0x5b23b47b01412a137156
def s18_36_9 : List Triple := Classify.Keys.row 7 0x5b23b47b01412a136157
def s18_36_10 : List Triple := Classify.Keys.row 7 0x5b23b47b01412713516a
def s18_36_11 : List Triple := Classify.Keys.row 7 0x5b23b47b01312714516a
def s18_36_12 : List Triple := Classify.Keys.row 7 0x3b27b45b01a126135147
def s18_36_13 : List Triple := Classify.Keys.row 7 0x3b27b45b01a125137146
def s18_36_14 : List Triple := Classify.Keys.row 7 0x3b27b45b01a125136147
def s18_36_15 : List Triple := Classify.Keys.row 7 0x3b27b45b01a125134167
def s18_36_16 : List Triple := Classify.Keys.row 7 0x3b27b45b01a123147156
def s18_36_17 : List Triple := Classify.Keys.row 7 0x3b27b45b01612a135147
def s18_36_18 : List Triple := Classify.Keys.row 7 0x3b27b45b01612513a147
def s18_36_19 : List Triple := Classify.Keys.row 7 0x3b27b45b01512a137146
def s18_36_20 : List Triple := Classify.Keys.row 7 0x3b27b45b01512a136147
def s18_36_21 : List Triple := Classify.Keys.row 7 0x3b27b45b01512413716a
def s18_36_22 : List Triple := Classify.Keys.row 7 0x3b27b45b01512314716a
def s18_36_23 : List Triple := Classify.Keys.row 3 0x5b23b47b
def s18_36_24 : List Triple := Classify.Keys.row 3 0x3b27b45b
def s18_36_25 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_36_0 : List (List Triple) := [s18_36_1,s18_36_2,s18_36_3,s18_36_4,s18_36_5,s18_36_6,s18_36_7,s18_36_8,s18_36_9,s18_36_10,s18_36_11]
private def maps18_36_0 : List Nat := [946143201885968851102248045232129,946143201885968851102248045232137,946143201885968851102248045232130,946143201885968851102248045232128,946143201885968851102248045232138,945846096258831484469979860287493,945846096258831484469979860287495,945846096258831484469979860287489,945846096258831484469979860287497,945846096258831484469979860287490,945846096258831484469979860287488,945846096258831484469979860287498,946143201885968851102248045232133,946143201885968851102248045232135,945846096258831484469979860287491,945854766372546023915436999180297,945846096258831484469979860287494,946143201885968851102248045232131,945854766372546023915436999180296,946151871999683390547705184124937,945854766372546023915436999180295,946143201885968851102248045232134,946143201885968851102248045232136,946151871999683390547705184124935,946143201885968851102248045232132,945854766372546023915436999180294,945846096258831484469979860287492,945854766372546023915436999180293,946151871999683390547705184124934,946151871999683390547705184124933,945854766372546023915436999180292,945854766372546023915436999180291,945854766372546023915436999180290,946151871999683390547705184124932,945854766372546023915436999180289,946151871999683390547705184124931,945854766372546023915436999180288,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_36_1 : List (List Triple) := [s18_36_12,s18_36_13,s18_36_14,s18_36_15,s18_36_16,s18_36_17,s18_36_18,s18_36_19,s18_36_20,s18_36_21,s18_36_22]
private def maps18_36_1 : List Nat := [945846096258831484469979860287489,945846100792303308024855371563017,945846100792303308024855371563009,945846096258831484469979860287497,945846100792303308024855371563015,945846096258831484469979860287495,945846100792303308024855371563012,946151867466211566992829672849418,945846100792303308024855371563008,946151867466211566992829672849417,945846100792303308024855371563013,945846100792303308024855371563010,945846100792303308024855371563016,945846100792303308024855371563014,946151867466211566992829672849416,946151867466211566992829672849415,945846096258831484469979860287492,945846096258831484469979860287498,945846096258831484469979860287488,946151871999683390547705184124937,945846096258831484469979860287493,945846096258831484469979860287490,945846096258831484469979860287496,945846096258831484469979860287494,946151871999683390547705184124936,946151871999683390547705184124935,945846100792303308024855371563011,946151867466211566992829672849414,945846096258831484469979860287491,946151871999683390547705184124934,946151867466211566992829672849413,946151871999683390547705184124933,946151867466211566992829672849412,946151871999683390547705184124932,946151867466211566992829672849411,946151867466211566992829672849410,946151867466211566992829672849409,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_36_2 : List (List Triple) := [s18_36_0,s18_36_23,s18_36_24]
private def maps18_36_2 : List Nat := [946143206419440674657123556507648,946143201885968851102248045232128,946143206419440674657123556507650,945846100792303308024855371563008,945846096258831484469979860287488,945846096258831484469979860287490,946151867466211566992829672849409,945854761839074200360561487904768,946151867466211566992829672849408,945846096258831484469979860287489,945854766372546023915436999180288,946151871999683390547705184124928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_36_0LL : allSteps graph18_36.1 kids18_36_0 (List.take 10 (List.take 20 (starPaths graph18_36.1 s18_36_23 0xba9876543201 8))) (List.take 10 (List.take 20 maps18_36_0)) = true := by decide +kernel
  private theorem pass18_36_0LR : allSteps graph18_36.1 kids18_36_0 (List.drop 10 (List.take 20 (starPaths graph18_36.1 s18_36_23 0xba9876543201 8))) (List.drop 10 (List.take 20 maps18_36_0)) = true := by decide +kernel
  private theorem pass18_36_0L : allSteps graph18_36.1 kids18_36_0 (List.take 20 (starPaths graph18_36.1 s18_36_23 0xba9876543201 8)) (List.take 20 maps18_36_0) = true := divide 10 pass18_36_0LL pass18_36_0LR
  private theorem pass18_36_0RL : allSteps graph18_36.1 kids18_36_0 (List.take 10 (List.drop 20 (starPaths graph18_36.1 s18_36_23 0xba9876543201 8))) (List.take 10 (List.drop 20 maps18_36_0)) = true := by decide +kernel
  private theorem pass18_36_0RR : allSteps graph18_36.1 kids18_36_0 (List.drop 10 (List.drop 20 (starPaths graph18_36.1 s18_36_23 0xba9876543201 8))) (List.drop 10 (List.drop 20 maps18_36_0)) = true := by decide +kernel
  private theorem pass18_36_0R : allSteps graph18_36.1 kids18_36_0 (List.drop 20 (starPaths graph18_36.1 s18_36_23 0xba9876543201 8)) (List.drop 20 maps18_36_0) = true := divide 10 pass18_36_0RL pass18_36_0RR
  private theorem pass18_36_0 : allSteps graph18_36.1 kids18_36_0 (starPaths graph18_36.1 s18_36_23 0xba9876543201 8) maps18_36_0 = true := divide 20 pass18_36_0L pass18_36_0R
  theorem branch18_36_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_36_0, Remainder graph18_36.1 B m keys) :
      Remainder graph18_36.1 s18_36_23 m keys :=
    reduce 0xba9876543201 8 maps18_36_0 pass18_36_0 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_36_1LL : allSteps graph18_36.1 kids18_36_1 (List.take 10 (List.take 21 (starPaths graph18_36.1 s18_36_24 0xba9876543201 8))) (List.take 10 (List.take 21 maps18_36_1)) = true := by decide +kernel
  private theorem pass18_36_1LR : allSteps graph18_36.1 kids18_36_1 (List.drop 10 (List.take 21 (starPaths graph18_36.1 s18_36_24 0xba9876543201 8))) (List.drop 10 (List.take 21 maps18_36_1)) = true := by decide +kernel
  private theorem pass18_36_1L : allSteps graph18_36.1 kids18_36_1 (List.take 21 (starPaths graph18_36.1 s18_36_24 0xba9876543201 8)) (List.take 21 maps18_36_1) = true := divide 10 pass18_36_1LL pass18_36_1LR
  private theorem pass18_36_1RL : allSteps graph18_36.1 kids18_36_1 (List.take 10 (List.drop 21 (starPaths graph18_36.1 s18_36_24 0xba9876543201 8))) (List.take 10 (List.drop 21 maps18_36_1)) = true := by decide +kernel
  private theorem pass18_36_1RR : allSteps graph18_36.1 kids18_36_1 (List.drop 10 (List.drop 21 (starPaths graph18_36.1 s18_36_24 0xba9876543201 8))) (List.drop 10 (List.drop 21 maps18_36_1)) = true := by decide +kernel
  private theorem pass18_36_1R : allSteps graph18_36.1 kids18_36_1 (List.drop 21 (starPaths graph18_36.1 s18_36_24 0xba9876543201 8)) (List.drop 21 maps18_36_1) = true := divide 10 pass18_36_1RL pass18_36_1RR
  private theorem pass18_36_1 : allSteps graph18_36.1 kids18_36_1 (starPaths graph18_36.1 s18_36_24 0xba9876543201 8) maps18_36_1 = true := divide 21 pass18_36_1L pass18_36_1R
  theorem branch18_36_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_36_1, Remainder graph18_36.1 B m keys) :
      Remainder graph18_36.1 s18_36_24 m keys :=
    reduce 0xba9876543201 8 maps18_36_1 pass18_36_1 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_36_2 : allSteps graph18_36.1 kids18_36_2 (starPaths graph18_36.1 s18_36_25 0xa9876543210b 6) maps18_36_2 = true := by decide +kernel
  theorem branch18_36_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_36_2, Remainder graph18_36.1 B m keys) :
      Remainder graph18_36.1 s18_36_25 m keys :=
    reduce 0xa9876543210b 6 maps18_36_2 pass18_36_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_36 : List Nat := [0x89a57b56847937834627a26924b23516714513a06a05904803b012,0x78a68957b47935834629a25624b23716714513a06a05904803b012,0x89a67857b46935834727925624b23a17a14513606a05904803b012,0x78957b56846938a34729a26724b23517a14513606a05904803b012,0x58957b47946837836a29a26724b23517a15613408a06904503b012,0x68957b47945837836a29a26724b23517a15613408a05904603b012,0x69a67857b48935834727925624b23a17a14513608a05904603b012,0x58957b47846938a36727926a24b23517a15613409a06804503b012,0x68957b47845938a36727926a24b23517a15613409a05804603b012,0x67857b56948938a34727926a24b23517a14513609a05804603b012,0x78a57b56948936834727926a24b23516714513a09a05804603b012,0x78a68957b47935634826a25924b23716714513a09a05804603b012,0x78a68957b45936734827925624b23a16a14713509a05804603b012,0x78968a57b45936734827a26924b23515614713a09a05804603b012,0x78a68957b45936734827926a24b23515614713a09a05804603b012,0x68a67957b48937834527a25924b23615614713a09a05804603b012,0x78a67957b48936834526a25924b23715614713a09a05804603b012,0x68a57b56948946737834527924b23a17a13612509a05803b026014,0x69a57b56848946737834527924b23a17a13612508a05903b026014,0x69a67857b48945635834727924b23a17a13612508a05903b026014,0x79a58957b47846936834526a24b23716713a12508a05603b029014,0x69a58957b47946837834526724b23a17a13612508a05603b029014,0x69a58957b47946837834527a24b23616713a12508a05603b029014,0x79a68957b47845935834626a24b23716713a12508a05603b029014,0x78969a57b46845935834726724b23a17a13612508a05603b029014,0x78969a57b46845935834727a24b23616713a12508a05603b029014,0x89a57b56947946837834526724b23a17a13612506a05803b029014,0x89a57b56947946837834527a24b23616713a12506a05803b029014,0x78a69a57b46845935834727924b23616713a12508905603b02a014,0x78a69a57b48945635834727924b23616713a12506805903b02a014,0x79a68a57b47845935834626924b23716713a12508905603b02a014,0x67858957b47945636a34829a24b23717a13512608a06903b025014,0x78957b56846745936a34829a24b23717a13512608a06903b025014,0x67857b56947945838a34629a24b23717a13512608906a03b025014,0x67957b56847845938a34629a24b23717a13512608906a03b025014,0x69a67857b47945838a34625924b23717a13512608905603b02a014,0x89a67857b47945636a34825924b23717a13512606905803b02a014,0x79a57b56847845938a34626924b23716713512a08906a03b025014,0x79a68957b47845938a34625624b23716713512a06a05803b029014,0x78a58957b47945636a34826924b23716713512a09a06803b025014,0x78a68957b47945636a34825924b23716713512a09a05803b026014,0x58957b47846938a36734527926a24b17a15612309a06803b025014,0x58957b47946837836a34529a26724b17a15612308a06903b025014,0x78957b46845936a35834729a26724b17a15612308a06903b025014,0x89a57b47946837836a34526725924b17a15612306905803b02a014,0x89a67857b46936a35834727925624b17a14512305904803b02a016,0x89a67857b47945636a35826924b23717a13412505904803b02a016,0x89a67956847b37834527a25b24923615714613a06a05904803b012,0x78956847b46938a35729a26725b23417a14513606a05904803b012,0x67857948947b36a35829a25b24623717a15613408a06904503b012,0x79a58947b46837835626725b24923a16a15713408a06904503b012,0x79a67858947b35634826a25b24923715714613a08a06904503b012,0x78969a47b45836835726725b24923a17a15613408a05904603b012,0x79a68947b45837835626725b24923a16a15713408a05904603b012,0x79a68957847b35634826a25b24923716714513a08a05904603b012,0x78969a56847b35734826725b24923a17a14513608a05904603b012,0x78969a56847b35734827a25b24923616714513a08a05904603b012,0x78a56948947b36735827925b24623a16a15713409a06804503b012,0x78a56948947b36735827926a25b23415714613a09a06804503b012,0x78a67958947b35634826a25b24923715714613a09a06804503b012,0x68a57948947b37835627a26925b23416714513a09a05804603b012,0x67856948947b38a35727926a25b23417a14513609a05804603b012,0x78a56948947b36835727926a25b23416714513a09a05804603b012,0x78a68957947b35634826a25b24923716714513a09a05804603b012,0x78968a56947b35734826725b24923a17a14513609a05804603b012,0x78968a56947b35734827a25b24923616714513a09a05804603b012,0x78a68957947b45636a34825b24923716713512a09a05803b026014,0x69a57848947b45637a36827925b23416713512a08a05903b026014,0x69a67848947b45637a35827925b23415713612a08a05903b026014,0x79a68957847b45636a34825b24923716713512a08a05903b026014,0x79a68957847b45936a34825b24623716713512a08a05603b029014,0x69a57847b46845938a36727925b23417a13512608905603b02a014,0x69a67857947b45838a34625b24923717a13512608905603b02a014,0x89a67857947b45636a34825b24923717a13512606905803b02a014,0x89a57947b46837836a34526725b24917a15612306905803b02a014,0x89a67847b45936a35734827925b24617a15612306905803b02a014,0x89a56747b46845937836a27925b23417a13512606905803b02a014,0x69a57848947b38a36734527925b24617a15612306805903b02a014,0x78969a47b45838a35734626725b24917a15612306805903b02a014,0x69a57848947b45638a36727925b23417a13512606805903b02a014,0x89a56747b46945837836a27925b23417a13512606805903b02a014,0x78969a56747b45838a34625b24923717a13512606805903b02a014,0x89a67957847b45636a34825b24923717a13512606805903b02a014,0x67856948947b38a35734627926a25b17a14512309a05803b024016,0x78956847b46936a35734829a26725b17a14512308a05903b024016,0x69a57956848947b37834626725b23a17a13512408a04503b029016,0x78969a56847b38a35734626725b24917a14512305904803b02a016,0x68957947845b38a36727b26a24923517a15613409a05804603b012,0x78a68957945b36734827b25624923a16a14713509a05804603b012,0x78a67948945b36835727b26a25923415614713a09a05804603b012,0x78a68957945b36734827b26a24923515614713a09a05804603b012,0x79a68947845b36735827b25624923a16a15713408a05904603b012,0x67957848945b37a36829a27b25623416a14713508a05904603b012,0x79a68957845b36734827b25624923a16a14713508a05904603b012,0x79a68957845b36734827b26a24923515614713a08a05904603b012,0x78a68947945b36735829a27b25623415714613a06a05904803b012,0x68957847945b38a36729a27b24623517a15613406a05904803b012,0x68957847945b38a36729a27b25623417a14613506a05904803b012,0x89a67957845b36834727b25624923a17a14613506a05904803b012,0x79a58947846945b36835727b26a23416713a12508a05603b029014,0x57956848946745b37836a29a27b23417a13512608a06903b025014,0x58956747946845b37836a29a27b23417a13512608a06903b025014,0x57856947946845b38a36729a27b23417a13512608906a03b025014,0x57956847846945b38a36729a27b23417a13512608906a03b025014,0x69a57847946845b38a36727b25923417a13512608905603b02a014,0x89a56747946845b37836a27b25923417a13512606905803b02a014,0x67a58947946845b37835629a27b23415713a12608a06903b025014,0x78a56947946845b36735829a27b23415713a12608906a03b025014,0x89a57947846945b37a36827b25623416713512a06a05803b029014,0x67857948945b36a35834729a27b24617a15612308a06903b025014,0x69a67857948945b35834727b24623a17a13612508a05603b029014,0x67858947945b36a35734829a27b24617a15612308a06903b025014,0x67858947945b37a35634829a27b24616a15712308a06903b025014,0x69a67858947945b35734827b24623a17a13612508a05603b029014,0x69a67858947945b37a34827b24623515713612a08a05603b029014,0x89a67856947945b35734827b24623a17a13612506a05803b029014,0x89a67856947945b37a34827b24623515713612a06a05803b029014,0x89a67847945b36a35734827b25924617a15612306905803b02a014,0x89a67847945b37a35634827b25924616a15712306905803b02a014,0x67958947845b38a35734627b26a24917a15612309a06803b025014,0x79a57856946845b38a34727b24923616713512a08906a03b025014,0x78968a56946745b35734827b24923a17a13612509a05803b026014,0x78968a56946745b37a34827b24923515713612a09a05803b026014,0x78969a56746845b35834727b24923a17a13612508a05903b026014,0x78969a56846745b35734827b24923a17a13612508a05903b026014,0x78969a56846745b37a34827b24923515713612a08a05903b026014,0x78a69a57946845b35834727b24923616713a12508905603b02a014,0x89a67947845b37a35834627b25624916a15712306805903b02a014,0x68a57948946745b37835627b26923a17a13412509a05803b024016,0x78969a56846745b38a35727b24923617a13412505904803b02a016,0x67858947b46938a35727926a24523b17a15613409a05b048036012,0x78968a47b45936735829a25724623b17a15613406905b04803a012,0x89a67947b45837835627a25924623b16a15713406805b04903a012,0x78956947b46837a35829a26724523b16a15713408a05b049036012,0x67957848947b38a35627a25924623b16a14513709a06805b034012,0x89a67957847b35634827a25924623b16a14513706805b04903a012,0x78969a56847b35734827a25924623b16714513a08a05b049036012,0x89a67857947b35834627a25624923b16a14513706905b04803a012,0x79a58947b46837835626a25724923b16714513a08a06905b034012,0x57956848947b37836a29a26724523b17a14613508a06905b034012,0x57856948947b38a36727926a24523b17a14613509a06805b034012,0x89a57856947b36734827926a24523b17a14613506805b04903a012,0x78956947b45838a36726a25724923b17a14613509a06805b034012,0x78a56948947b36735827926a24523b15714613a09a06805b034012,0x68a67958947b37834527a25624923b15714613a09a05b048036012,0x68a57856948947b37a34627924523b16713512a09a05b038026014,0x78968a56947b45835734627a24923b16713a12509a05b038026014,0x78968a56947b45837a34625724923b16713512a09a05b038026014,0x79a68a56947b45837834625724923b16713512a08905b03a026014,0x68a57947b46945837835629a26723b17a13412508905b03a024016,0x89a67956847b45937834626a25723b17a13512405b04803a029016,0x78a56947945837b36829a26724b23515714613a08906a05b034012,0x78a57946945837b36829a26724b23515614713a08906a05b034012,0x89a57956847837b34627a26924b23516714513a06a05b049038012,0x78a68957945837b34629a26724b23515614713a06a05b049038012,0x89a67857945837b34627a26924b23515614713a06a05b049038012,0x78967a46845937b35829a25724b23615614713a08a06905b034012,0x78a56947946837b35829a25724b23616714513a08906a05b034012,0x78a67946845937b35829a25724b23615614713a08906a05b034012,0x68a67957848937b34527a25924b23615614713a09a05b046038012,0x89a67956847837b34527a25924b23615714613a06a05b049038012,0x78a67958946837b34529a25724b23615614713a06a05b049038012,0x89a67957846837b34527a25924b23615614713a06a05b049038012,0x67858947945638a37b27a26924b23516a15713409a05b048036012,0x78956846745938a37b27a26924b23516a15713409a05b048036012,0x78a68946745937b35827925624b23a16a15713409a05b048036012,0x78a68947945637b35826725924b23a16a15713409a05b048036012,0x79a68947845637b35826725924b23a16a15713408a05b049036012,0x78a68947945837b35626725924b23a16a15713409a05b046038012,0x78a56947945837b36829a26724b23516a15713408905b04603a012,0x78a58947945637b36829a26724b23516a15713406905b04803a012,0x89a67847945637b35827a25924b23616a15713406905b04803a012,0x89a67947845637b35827a25924b23616a15713406805b04903a012,0x78a67956845937b34829a25724b23616a14713508905b04603a012,0x78a67958945637b34829a25724b23616a14713506805b04903a012,0x67957848945638a37b27a25924b23616a14713509a06805b034012,0x78956746945838a37b27a25924b23616a14713509a06805b034012,0x89a67957845637b34827a25924b23616a14713506805b04903a012,0x79a57848945637b36826725924b23a16a14713508a06905b034012,0x79a67858945637b34826925724b23a16a14713508a05b049036012,0x79a68957845637b34826725924b23a16a14713508a05b049036012,0x67858946945738a37b27926a24b23517a15613409a05b048036012,0x68957846745938a37b27926a24b23517a15613409a05b048036012,0x89a57846745937b36827926a24b23517a15613406905b04803a012,0x78968a46745937b35826925724b23a17a15613409a05b048036012,0x78968a46945737b35826725924b23a17a15613409a05b048036012,0x78969a46845737b35826725924b23a17a15613408a05b049036012,0x68a67947845937b35829a25724b23617a15613408905b04603a012,0x78968a46745937b35829a25724b23617a15613406905b04803a012,0x67856947945838a37b29a25724b23617a14613508906a05b034012,0x67956847845938a37b29a25724b23617a14613508906a05b034012,0x69a67858945737b34827925624b23a17a14613508a05b049036012,0x78969a56845737b34826725924b23a17a14613508a05b049036012,0x57856947946838a37b29a26724b23517a14513608906a05b034012,0x57956847846938a37b29a26724b23517a14513608906a05b034012,0x68a57856947937b34829a26724b23517a14513608905b04603a012,0x57856948946738a37b27926a24b23517a14513609a06805b034012,0x58956747846938a37b27926a24b23517a14513609a06805b034012,0x89a57856946737b34827926a24b23517a14513606805b04903a012,0x57856948946738a37b34527926a24b17a13612509a06805b023014,0x58956747846938a37b34527926a24b17a13612509a06805b023014,0x57856947946838a37b34529a26724b17a13612508906a05b023014,0x57956847846938a37b34529a26724b17a13612508906a05b023014,0x68a57856948946737b34527924b23a17a13612509a05b038026014,0x68a58956747846937b34527924b23a17a13612509a05b038026014,0x89a57856947946837b34526724b23a17a13612506a05b038029014,0x89a57956847846937b34526724b23a17a13612506a05b038029014,0x67a58947846938a37b34527925624b15713612a09a06805b023014,0x89a57856947946837b34527a24b23616713a12506a05b038029014,0x89a57956847846937b34527a24b23616713a12506a05b038029014,0x78a56948945737b35834627926a24b16713a12509a06805b023014,0x89a67856947945837b34627a24b23515713a12606a05b038029014,0x89a67956847845937b34627a24b23515713a12606a05b038029014,0x68a67947845937b35834629a25724b17a15612308905b03a026014,0x89a67947845937b35834626a25724b17a15612306805b03a029014,0x89a67947845937b35834627a25624b16a15712306805b03a029014,0x78a58946945737b36a34827925624b16713512a09a06805b023014,0x78a58947945637b36a34826925724b16713512a09a06805b023014,0x78a58946945737b35634827926a24b16713a12509a06805b023014,0x78a69a56846745937b34827924b23515713612a08905b03a026014,0x78a69a58947945637b34825724b23616713512a06805b03a029014,0x67858946945738a37b35627926a24b17a13412509a05b048023016,0x68957846745938a37b35627926a24b17a13412509a05b048023016,0x89a67856947937b35834626a25724b17a14512305b04803a029016,0x68a58956747937834b27b26924523a17a14613509a05b048036012,0x68a67958945737834b27b25624923a17a14613509a05b048036012,0x78a68956747935834b27b25924623a16a14513709a05b048036012,0x78a68957946735834b27b25624923a16a14513709a05b048036012,0x68967a57945837834b29a27b24623515614713a08a05b049036012,0x79a58956746837834b27b26924523a16a14713508a05b049036012,0x79a68956745837834b27b25924623a16a14713508a05b049036012,0x79a68956747835834b27b25924623a16a14513708a05b049036012,0x68a67958947835734b27b25624923a17a14513609a05b046038012,0x78a57956848936734b27b26924523a16a14713509a05b046038012,0x78a68957945836734b27b25624923a16a14713509a05b046038012,0x78a68957945836734b27b26a24923515614713a09a05b046038012,0x78a68957945836734b29a27b24623515614713a06a05b049038012,0x78a67958946835734b29a27b24523615614713a06a05b049038012,0x89a57956847836734b27b26924523a17a14613506a05b049038012,0x89a67956847835734b27b25924623a17a14513606a05b049038012,0x78a58956747936834b29a27b24623516a14513706905b04803a012,0x68a58956747937834b29a27b24523617a14613506905b04803a012,0x68a58956747937834b29a27b24623517a14513606905b04803a012,0x89a57956846737834b27b26a24923517a14513606905b04803a012,0x68a57947846936735834b29a27b24517a15612308905b03a026014,0x89a57947846936735834b27b26a24517a15612306805b03a029014,0x78a56947946836735834b29a27b24516a15712308905b03a026014,0x78a56947946836735834b29a27b24515713a12608906a05b023014,0x67856947945838a35734b29a27b24617a13612508906a05b023014,0x67956847845938a35734b29a27b24617a13612508906a05b023014,0x78a56947945836835734b29a27b24616713a12508906a05b023014,0x89a67856947945835734b27b24623a17a13612506a05b038029014,0x89a67956847845935734b27b24623a17a13612506a05b038029014,0x89a67a56947945837834b27b24623515713612a06805b03a029014,0x67958947845638a35734b27b26a24917a13612509a06805b023014,0x78956946745838a35734b27b26a24917a13612509a06805b023014,0x68a67958947845635734b27b24923a17a13612509a05b038026014,0x78968a56946745835734b27b24923a17a13612509a05b038026014,0x68a67958947845637a34b27b24923515713612a09a05b038026014,0x78968a56946745837a34b27b24923515713612a09a05b038026014,0x79a68a56946745837834b27b24923515713612a08905b03a026014,0x68957847945638a36734b27b26a25917a13512409a05b048023016,0x78956846945738a36734b27b26a25917a13512409a05b048023016,0x68a57947846936735834b29a27b25617a14512308905b03a024016]
theorem sub18_36 : reps18_36 ⊆ reps18_36 := fun _ h => h
private def u18_36_0x0 := Classify.Keys.row 4 0x05b27b34b012
private def u18_36_0x0x0 := Classify.Keys.row 5 0x05b27b34b012036
private def u18_36_0x0x1 := Classify.Keys.row 5 0x05b27b34b012038
private def u18_36_0x0x2 := Classify.Keys.row 5 0x05b27b34b01203a
private def u18_36_0x1 := Classify.Keys.row 4 0x05b27b34b013
private def u18_36_0x1x0 := Classify.Keys.row 5 0x05b27b34b01312a
private def u18_36_0x1x0x0 := Classify.Keys.row 6 0x05b27b34b01312a235
private def u18_36_0x1x0x1 := Classify.Keys.row 6 0x05b27b34b01312a236
private def u18_36_0x1x1 := Classify.Keys.row 5 0x05b27b34b01316a
private def u18_36_0x1x1x0 := Classify.Keys.row 6 0x05b27b34b01316a124
private def u18_36_0x1x1x1 := Classify.Keys.row 6 0x05b27b34b01316a125
private def u18_36_0x1x2 := Classify.Keys.row 5 0x05b27b34b01317a
private def u18_36_0x1x2x0 := Classify.Keys.row 6 0x05b27b34b01317a124
private def u18_36_0x1x2x1 := Classify.Keys.row 6 0x05b27b34b01317a125
private def u18_36_0x1x2x2 := Classify.Keys.row 6 0x05b27b34b01317a126
private def u18_36_0x2 := Classify.Keys.row 4 0x05b27b34b014
private def u18_36_0x2x0 := Classify.Keys.row 5 0x05b27b34b014245
private def u18_36_0x2x0x0 := Classify.Keys.row 6 0x05b27b34b014245467
private def u18_36_0x2x0x1 := Classify.Keys.row 6 0x05b27b34b014245478
private def u18_36_0x2x0x2 := Classify.Keys.row 6 0x05b27b34b014245479
private def u18_36_0x2x1 := Classify.Keys.row 5 0x05b27b34b014246
private def u18_36_0x2x1x0 := Classify.Keys.row 6 0x05b27b34b014246457
private def u18_36_0x2x1x1 := Classify.Keys.row 6 0x05b27b34b014246458
private def u18_36_0x2x1x2 := Classify.Keys.row 6 0x05b27b34b014246459
private def u18_36_0x2x2 := Classify.Keys.row 5 0x05b27b34b014249
private def u18_36_0x2x2x0 := Classify.Keys.row 6 0x05b27b34b014249456
private def u18_36_0x2x2x1 := Classify.Keys.row 6 0x05b27b34b014249457
private def u18_36_0x2x2x2 := Classify.Keys.row 6 0x05b27b34b014249458
private def u18_36_0x3 := Classify.Keys.row 4 0x05b27b34b016
private def u18_36_0x3x0 := Classify.Keys.row 5 0x05b27b34b016023
private def u18_36_0x3x0x0 := Classify.Keys.row 6 0x05b27b34b016023048
private def u18_36_0x3x0x1 := Classify.Keys.row 6 0x05b27b34b016023049
private def u18_36_0x3x1 := Classify.Keys.row 5 0x05b27b34b016038
private def u18_36_0x3x2 := Classify.Keys.row 5 0x05b27b34b01603a
private def u18_36_0x4 := Classify.Keys.row 4 0x05b27b34b01a
private def u18_36_0x4x0 := Classify.Keys.row 5 0x05b27b34b01a023
private def u18_36_0x4x1 := Classify.Keys.row 5 0x05b27b34b01a036
private def u18_36_0x4x1x0 := Classify.Keys.row 6 0x05b27b34b01a036024
private def u18_36_0x4x1x1 := Classify.Keys.row 6 0x05b27b34b01a036029
private def u18_36_0x4x2 := Classify.Keys.row 5 0x05b27b34b01a038
private def u18_36_0x4x2x0 := Classify.Keys.row 6 0x05b27b34b01a038024
private def u18_36_0x4x2x1 := Classify.Keys.row 6 0x05b27b34b01a038026
private def u18_36_0x4x2x2 := Classify.Keys.row 6 0x05b27b34b01a038029
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_36_0x0x0 : Remainder graph18_36.1 u18_36_0x0x0 18 reps18_36 :=
    close reps18_36 [x3,x7,x8,x12,x13,x14,x15,x16,x21,x22,x23,x24,x27,x31,x33,x34,x38,x39,x40,x45,x46,x47,x51,x52,x56,x57] [946151871999683390547705184125152, 946151871999683390547705184125153, 946151871999683390547705184125154, 946151871999683390547705184125155, 946151871999683390547705184125157, 946151871999683390547705184125158, 946151871999683390547705184125159, 946151871999683390547705184125156] sub18_36 (by decide +kernel)
  private theorem end18_36_0x0x1 : Remainder graph18_36.1 u18_36_0x0x1 18 reps18_36 :=
    close reps18_36 [x3,x8,x9,x12,x13,x14,x16,x19,x21,x22,x23,x27,x28,x31,x33,x41,x47,x56,x60,x61,x46,x57] [946151871999683390547705184125161, 946151871999683390547705184125162, 946151871999683390547705184125160, 946151871999683390547705184125163, 946151871999683390547705184125166, 946151871999683390547705184125167, 946151871999683390547705184125164, 946151871999683390547705184125165] sub18_36 (by decide +kernel)
  private theorem end18_36_0x0x2 : Remainder graph18_36.1 u18_36_0x0x2 18 reps18_36 :=
    close reps18_36 [x19,x3,x7,x8,x12,x13,x21,x28,x22,x33,x34,x58,x61,x40,x46,x47] [946151871999683390547705184125168, 946151871999683390547705184125169, 946151871999683390547705184125171, 946151871999683390547705184125170] sub18_36 (by decide +kernel)
  private theorem end18_36_0x0 : Remainder graph18_36.1 u18_36_0x0 18 reps18_36 := by
    apply split_at [x2]
    have h : ends graph18_36.1 u18_36_0x0 [x2] = [u18_36_0x0x0,u18_36_0x0x1,u18_36_0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_36_0x0x0,List.forall_mem_cons.mpr ⟨end18_36_0x0x1,List.forall_mem_cons.mpr ⟨end18_36_0x0x2,(by simp)⟩⟩⟩
  private theorem end18_36_0x1x0x0 : Remainder graph18_36.1 u18_36_0x1x0x0 18 reps18_36 :=
    close reps18_36 [x14,x13,x16,x1,x22,x27,x36,x33,x34,x9,x3,x7,x8,x38,x46,x47,x48,x58,x61,x40,x41,x57,x60] [945854766372546023915436999180441, 945854766372546023915436999180440, 945854766372546023915436999180443, 945854766372546023915436999180442, 945854766372546023915436999180439] sub18_36 (by decide +kernel)
  private theorem end18_36_0x1x0x1 : Remainder graph18_36.1 u18_36_0x1x0x1 18 reps18_36 :=
    close reps18_36 [x1,x13,x14,x15,x22,x23,x36,x31,x9,x3,x5,x7,x54,x58,x61,x38,x39,x40,x41,x45,x46,x47,x51,x56] [945854766372546023915436999180445, 945854766372546023915436999180446, 945854766372546023915436999180444, 945854766372546023915436999180448, 945854766372546023915436999180450, 945854766372546023915436999180447, 945854766372546023915436999180449] sub18_36 (by decide +kernel)
  private theorem end18_36_0x1x0 : Remainder graph18_36.1 u18_36_0x1x0 18 reps18_36 := by
    apply split_at [x21]
    have h : ends graph18_36.1 u18_36_0x1x0 [x21] = [u18_36_0x1x0x0,u18_36_0x1x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_36_0x1x0x0,List.forall_mem_cons.mpr ⟨end18_36_0x1x0x1,(by simp)⟩⟩
  private theorem end18_36_0x1x1x0 : Remainder graph18_36.1 u18_36_0x1x1x0 18 reps18_36 :=
    close reps18_36 [x14,x1,x3,x9,x5,x7,x21,x28,x23,x24,x36,x31,x32,x33,x38,x39,x40,x58,x61,x45,x47,x51,x52,x56] [945854766372546023915436999180455, 945854766372546023915436999180451, 945854766372546023915436999180452, 945854766372546023915436999180453, 945854766372546023915436999180454, 945854766372546023915436999180456, 945854766372546023915436999180457, 945854766372546023915436999180460, 945854766372546023915436999180458, 945854766372546023915436999180459] sub18_36 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_36_0x1x1x1 : Remainder graph18_36.1 u18_36_0x1x1x1 18 reps18_36 :=
    close reps18_36 [x13,x1,x9,x3,x5,x7,x21,x28,x22,x24,x31,x36,x32,x33,x38,x45,x46,x47,x58,x61,x39,x41,x51,x52,x56] [945854766372546023915436999180463, 945854766372546023915436999180464, 945854766372546023915436999180466, 945854766372546023915436999180467, 945854766372546023915436999180468, 945854766372546023915436999180461, 945854766372546023915436999180462, 945854766372546023915436999180465] sub18_36 (by decide +kernel)
  private theorem end18_36_0x1x1 : Remainder graph18_36.1 u18_36_0x1x1 18 reps18_36 := by
    apply split_at [x11]
    have h : ends graph18_36.1 u18_36_0x1x1 [x11] = [u18_36_0x1x1x0,u18_36_0x1x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_36_0x1x1x0,List.forall_mem_cons.mpr ⟨end18_36_0x1x1x1,(by simp)⟩⟩
  private theorem end18_36_0x1x2x0 : Remainder graph18_36.1 u18_36_0x1x2x0 18 reps18_36 :=
    close reps18_36 [x14,x1,x3,x9,x7,x8,x21,x28,x23,x27,x33,x36,x31,x34,x40,x38,x41,x42,x46,x56,x57,x61,x63,x47,x60] [945854766372546023915436999180474, 945854766372546023915436999180469, 945854766372546023915436999180470, 945854766372546023915436999180472, 945854766372546023915436999180473, 945854766372546023915436999180475, 945854766372546023915436999180471, 945854766372546023915436999180476] sub18_36 (by decide +kernel)
  private theorem end18_36_0x1x2x1 : Remainder graph18_36.1 u18_36_0x1x2x1 18 reps18_36 :=
    close reps18_36 [x13,x1,x9,x3,x7,x8,x21,x28,x22,x27,x31,x33,x36,x34,x46,x38,x47,x48,x40,x56,x57,x61] [945854766372546023915436999180478, 945854766372546023915436999180477, 945854766372546023915436999180479, 945854766372546023915436999180480] sub18_36 (by decide +kernel)
  private theorem end18_36_0x1x2x2 : Remainder graph18_36.1 u18_36_0x1x2x2 18 reps18_36 :=
    close reps18_36 [x13,x1,x9,x3,x5,x7,x21,x28,x22,x23,x33,x36,x31,x32,x40,x46,x51,x56,x54,x61,x39,x41,x45,x47] [945854766372546023915436999180481, 945854766372546023915436999180482, 945854766372546023915436999180484, 945854766372546023915436999180485, 945854766372546023915436999180483, 945854766372546023915436999180486] sub18_36 (by decide +kernel)
  private theorem end18_36_0x1x2 : Remainder graph18_36.1 u18_36_0x1x2 18 reps18_36 := by
    apply split_at [x11]
    have h : ends graph18_36.1 u18_36_0x1x2 [x11] = [u18_36_0x1x2x0,u18_36_0x1x2x1,u18_36_0x1x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_36_0x1x2x0,List.forall_mem_cons.mpr ⟨end18_36_0x1x2x1,List.forall_mem_cons.mpr ⟨end18_36_0x1x2x2,(by simp)⟩⟩⟩
  private theorem end18_36_0x1 : Remainder graph18_36.1 u18_36_0x1 18 reps18_36 := by
    apply split_at [x19]
    have h : ends graph18_36.1 u18_36_0x1 [x19] = [u18_36_0x1x0,u18_36_0x1x1,u18_36_0x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_36_0x1x0,List.forall_mem_cons.mpr ⟨end18_36_0x1x1,List.forall_mem_cons.mpr ⟨end18_36_0x1x2,(by simp)⟩⟩⟩
  private theorem end18_36_0x2x0x0 : Remainder graph18_36.1 u18_36_0x2x0x0 18 reps18_36 :=
    close reps18_36 [x41,x1,x2,x5,x7,x8,x11,x14,x16,x12,x15,x21,x24,x27,x46,x31,x45,x47,x33,x56,x32,x53] [945846100792303308024855371563024, 945854766372546023915436999180487, 945854766372546023915436999180491, 945846100792303308024855371563023] sub18_36 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_36_0x2x0x1 : Remainder graph18_36.1 u18_36_0x2x0x1 18 reps18_36 :=
    close reps18_36 [x42,x1,x7,x2,x8,x9,x11,x14,x16,x12,x19,x21,x27,x28,x46,x47,x31,x48,x33,x57,x58,x34,x60,x61] [945854766372546023915436999180489, 946151871999683390547705184125172, 945854766372546023915436999180493, 945854766372546023915436999180496, 946151871999683390547705184125173, 945846096258831484469979860287535] sub18_36 (by decide +kernel)
  private theorem end18_36_0x2x0x2 : Remainder graph18_36.1 u18_36_0x2x0x2 18 reps18_36 :=
    close reps18_36 [x41,x1,x8,x2,x7,x9,x11,x14,x16,x12,x19,x27,x21,x28,x46,x48,x31,x33,x56,x58,x60,x63,x34,x36] [945854766372546023915436999180488, 945854766372546023915436999180495, 945854766372546023915436999180490, 946151871999683390547705184125175, 946151871999683390547705184125174, 945854766372546023915436999180492, 945854766372546023915436999180494, 945854766372546023915436999180497] sub18_36 (by decide +kernel)
  private theorem end18_36_0x2x0 : Remainder graph18_36.1 u18_36_0x2x0 18 reps18_36 := by
    apply split_at [x40]
    have h : ends graph18_36.1 u18_36_0x2x0 [x40] = [u18_36_0x2x0x0,u18_36_0x2x0x1,u18_36_0x2x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_36_0x2x0x0,List.forall_mem_cons.mpr ⟨end18_36_0x2x0x1,List.forall_mem_cons.mpr ⟨end18_36_0x2x0x2,(by simp)⟩⟩⟩
  private theorem end18_36_0x2x1x0 : Remainder graph18_36.1 u18_36_0x2x1x0 18 reps18_36 :=
    close reps18_36 [x41,x1,x2,x5,x7,x8,x11,x14,x16,x12,x15,x23,x21,x27,x31,x45,x47,x33,x51,x56,x57,x32] [945846096258831484469979860287547, 945854766372546023915436999180498, 945846096258831484469979860287539, 945846096258831484469979860287538] sub18_36 (by decide +kernel)
  private theorem end18_36_0x2x1x1 : Remainder graph18_36.1 u18_36_0x2x1x1 18 reps18_36 :=
    close reps18_36 [x40,x1,x7,x2,x5,x8,x11,x14,x12,x15,x16,x23,x21,x27,x31,x45,x46,x34,x52,x56,x60,x32,x33,x51,x53] [946151871999683390547705184125176, 946151871999683390547705184125178, 946151871999683390547705184125179, 945854766372546023915436999180500, 946151871999683390547705184125181, 945854766372546023915436999180502, 945854766372546023915436999180503, 945854766372546023915436999180501] sub18_36 (by decide +kernel)
  private theorem end18_36_0x2x1x2 : Remainder graph18_36.1 u18_36_0x2x1x2 18 reps18_36 :=
    close reps18_36 [x40,x1,x8,x2,x5,x7,x11,x14,x12,x15,x16,x23,x27,x21,x31,x45,x46,x53,x57,x60,x33,x34] [946151871999683390547705184125177, 945846096258831484469979860287541, 946151871999683390547705184125180, 945854766372546023915436999180499] sub18_36 (by decide +kernel)
  private theorem end18_36_0x2x1 : Remainder graph18_36.1 u18_36_0x2x1 18 reps18_36 := by
    apply split_at [x38]
    have h : ends graph18_36.1 u18_36_0x2x1 [x38] = [u18_36_0x2x1x0,u18_36_0x2x1x1,u18_36_0x2x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_36_0x2x1x0,List.forall_mem_cons.mpr ⟨end18_36_0x2x1x1,List.forall_mem_cons.mpr ⟨end18_36_0x2x1x2,(by simp)⟩⟩⟩
  private theorem end18_36_0x2x2x0 : Remainder graph18_36.1 u18_36_0x2x2x0 18 reps18_36 :=
    close reps18_36 [x40,x1,x8,x2,x5,x7,x11,x14,x12,x15,x16,x23,x21,x24,x48,x31,x53,x57,x60,x32,x33,x34,x52] [945854766372546023915436999180505, 946151871999683390547705184125182, 946151871999683390547705184125184, 946151871999683390547705184125186, 945854766372546023915436999180508, 945846096258831484469979860287556] sub18_36 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_36_0x2x2x1 : Remainder graph18_36.1 u18_36_0x2x2x1 18 reps18_36 :=
    close reps18_36 [x41,x1,x8,x2,x7,x9,x11,x14,x16,x12,x19,x23,x21,x28,x48,x31,x57,x33,x56,x36] [945854766372546023915436999180504, 945854766372546023915436999180506, 945846096258831484469979860287545, 945846096258831484469979860287546] sub18_36 (by decide +kernel)
  private theorem end18_36_0x2x2x2 : Remainder graph18_36.1 u18_36_0x2x2x2 18 reps18_36 :=
    close reps18_36 [x40,x1,x7,x8,x2,x9,x11,x14,x12,x16,x19,x23,x21,x28,x48,x31,x60,x34,x56,x61,x57,x63,x33,x36] [946151871999683390547705184125183, 946151871999683390547705184125185, 945846100792303308024855371563020, 945846100792303308024855371563022, 946151871999683390547705184125187, 945846100792303308024855371563021, 946151871999683390547705184125188, 945854766372546023915436999180507] sub18_36 (by decide +kernel)
  private theorem end18_36_0x2x2 : Remainder graph18_36.1 u18_36_0x2x2 18 reps18_36 := by
    apply split_at [x38]
    have h : ends graph18_36.1 u18_36_0x2x2 [x38] = [u18_36_0x2x2x0,u18_36_0x2x2x1,u18_36_0x2x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_36_0x2x2x0,List.forall_mem_cons.mpr ⟨end18_36_0x2x2x1,List.forall_mem_cons.mpr ⟨end18_36_0x2x2x2,(by simp)⟩⟩⟩
  private theorem end18_36_0x2 : Remainder graph18_36.1 u18_36_0x2 18 reps18_36 := by
    apply split_at [x22]
    have h : ends graph18_36.1 u18_36_0x2 [x22] = [u18_36_0x2x0,u18_36_0x2x1,u18_36_0x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_36_0x2x0,List.forall_mem_cons.mpr ⟨end18_36_0x2x1,List.forall_mem_cons.mpr ⟨end18_36_0x2x2,(by simp)⟩⟩⟩
  private theorem end18_36_0x3x0x0 : Remainder graph18_36.1 u18_36_0x3x0x0 18 reps18_36 :=
    close reps18_36 [x8,x11,x12,x13,x14,x16,x22,x23,x24,x27,x34,x31,x32,x33,x38,x39,x40,x47,x52,x56,x60,x45,x46,x51] [946151871999683390547705184125189, 946151871999683390547705184125190, 945846096258831484469979860287554, 945846100792303308024855371563048, 945846100792303308024855371563047, 945846096258831484469979860287551, 945846100792303308024855371563009, 945846100792303308024855371563019] sub18_36 (by decide +kernel)
  private theorem end18_36_0x3x0x1 : Remainder graph18_36.1 u18_36_0x3x0x1 18 reps18_36 :=
    close reps18_36 [x7,x11,x12,x13,x14,x16,x22,x27,x23,x24,x31,x32,x33,x34,x38,x39,x40,x48,x53,x57,x60,x45,x51] [945854766372546023915436999180509, 945854766372546023915436999180510, 945846096258831484469979860287558, 945846096258831484469979860287557, 945846100792303308024855371563046, 945846100792303308024855371563045, 945846100792303308024855371563028, 945846100792303308024855371563038, 945846100792303308024855371563031, 945846096258831484469979860287542] sub18_36 (by decide +kernel)
  private theorem end18_36_0x3x0 : Remainder graph18_36.1 u18_36_0x3x0 18 reps18_36 := by
    apply split_at [x3]
    have h : ends graph18_36.1 u18_36_0x3x0 [x3] = [u18_36_0x3x0x0,u18_36_0x3x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_36_0x3x0x0,List.forall_mem_cons.mpr ⟨end18_36_0x3x0x1,(by simp)⟩⟩
  private theorem end18_36_0x3x1 : Remainder graph18_36.1 u18_36_0x3x1 18 reps18_36 :=
    close reps18_36 [x3,x1,x8,x12,x11,x13,x14,x16,x21,x31,x32,x33,x41,x47,x52,x56,x60,x22,x23,x24,x27,x38,x39,x40,x45,x46,x51,x57] [945846100792303308024855371563036, 945846100792303308024855371563037, 945846096258831484469979860287550, 945846100792303308024855371563018, 945854766372546023915436999180511, 945846096258831484469979860287555] sub18_36 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_36_0x3x2 : Remainder graph18_36.1 u18_36_0x3x2 18 reps18_36 :=
    close reps18_36 [x1,x3,x7,x12,x19,x11,x13,x21,x31,x32,x33,x28,x54,x58,x61,x22,x23,x24,x38,x39,x40,x41,x45,x46,x47] [946151871999683390547705184125191, 945846100792303308024855371563033, 945846096258831484469979860287544, 945846096258831484469979860287553, 945846100792303308024855371563035, 945846100792303308024855371563030, 945846100792303308024855371563008, 945846096258831484469979860287548] sub18_36 (by decide +kernel)
  private theorem end18_36_0x3 : Remainder graph18_36.1 u18_36_0x3 18 reps18_36 := by
    apply split_at [x2]
    have h : ends graph18_36.1 u18_36_0x3 [x2] = [u18_36_0x3x0,u18_36_0x3x1,u18_36_0x3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_36_0x3x0,List.forall_mem_cons.mpr ⟨end18_36_0x3x1,List.forall_mem_cons.mpr ⟨end18_36_0x3x2,(by simp)⟩⟩⟩
  private theorem end18_36_0x4x0 : Remainder graph18_36.1 u18_36_0x4x0 18 reps18_36 :=
    close reps18_36 [x28,x3,x7,x8,x11,x12,x13,x14,x16,x22,x23,x36,x31,x33,x34,x58,x61,x38,x40,x42,x46,x47,x48,x56,x57] [945846100792303308024855371563040, 945846100792303308024855371563054, 945846096258831484469979860287561, 945846100792303308024855371563044, 945846100792303308024855371563039, 945846096258831484469979860287537, 945846096258831484469979860287570, 945846096258831484469979860287569, 945846096258831484469979860287560, 945846100792303308024855371563043, 945846100792303308024855371563041, 945846100792303308024855371563042] sub18_36 (by decide +kernel)
  private theorem end18_36_0x4x1x0 : Remainder graph18_36.1 u18_36_0x4x1x0 18 reps18_36 :=
    close reps18_36 [x7,x11,x12,x13,x14,x15,x21,x28,x23,x24,x36,x31,x33,x38,x39,x40,x41,x54,x58,x61,x45,x46,x51] [945846096258831484469979860287572, 945846096258831484469979860287574, 945846096258831484469979860287566, 945846100792303308024855371563051, 945846096258831484469979860287540, 945846100792303308024855371563032, 945846100792303308024855371563011, 945846096258831484469979860287536, 945846096258831484469979860287552, 945846096258831484469979860287543] sub18_36 (by decide +kernel)
  private theorem end18_36_0x4x1x1 : Remainder graph18_36.1 u18_36_0x4x1x1 18 reps18_36 :=
    close reps18_36 [x3,x11,x12,x13,x14,x15,x21,x28,x22,x23,x36,x31,x33,x63,x42,x48,x53,x57,x54,x58,x38,x39,x45,x46,x51] [945846096258831484469979860287562, 945846100792303308024855371563052, 945846100792303308024855371563050, 945846096258831484469979860287573, 945846100792303308024855371563013, 945846100792303308024855371563012, 945846100792303308024855371563029, 945846100792303308024855371563034] sub18_36 (by decide +kernel)
  private theorem end18_36_0x4x1 : Remainder graph18_36.1 u18_36_0x4x1 18 reps18_36 := by
    apply split_at [x1]
    have h : ends graph18_36.1 u18_36_0x4x1 [x1] = [u18_36_0x4x1x0,u18_36_0x4x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_36_0x4x1x0,List.forall_mem_cons.mpr ⟨end18_36_0x4x1x1,(by simp)⟩⟩
  private theorem end18_36_0x4x2x0 : Remainder graph18_36.1 u18_36_0x4x2x0 18 reps18_36 :=
    close reps18_36 [x8,x11,x12,x13,x14,x16,x21,x28,x23,x27,x36,x31,x33,x41,x38,x40,x42,x61,x47,x56,x58,x46] [945846100792303308024855371563053, 945846096258831484469979860287571, 945846096258831484469979860287563, 945846100792303308024855371563027, 945846096258831484469979860287549, 945846100792303308024855371563017, 945846100792303308024855371563010, 945846100792303308024855371563014] sub18_36 (by decide +kernel)
  private theorem end18_36_0x4x2x1 : Remainder graph18_36.1 u18_36_0x4x2x1 18 reps18_36 :=
    close reps18_36 [x3,x11,x12,x13,x14,x15,x21,x28,x22,x23,x36,x31,x32,x61,x41,x47,x52,x56,x38,x39,x45,x46,x51] [945846096258831484469979860287565, 945846100792303308024855371563049, 945846096258831484469979860287559, 945846096258831484469979860287567, 945846100792303308024855371563016, 945846100792303308024855371563015] sub18_36 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_36_0x4x2x2 : Remainder graph18_36.1 u18_36_0x4x2x2 18 reps18_36 :=
    close reps18_36 [x3,x11,x12,x13,x14,x16,x21,x28,x22,x23,x36,x31,x33,x60,x61,x41,x47,x56,x63,x42,x48,x57] [945846096258831484469979860287564, 945846096258831484469979860287568, 945846100792303308024855371563026, 945846100792303308024855371563025] sub18_36 (by decide +kernel)
  private theorem end18_36_0x4x2 : Remainder graph18_36.1 u18_36_0x4x2 18 reps18_36 := by
    apply split_at [x1]
    have h : ends graph18_36.1 u18_36_0x4x2 [x1] = [u18_36_0x4x2x0,u18_36_0x4x2x1,u18_36_0x4x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_36_0x4x2x0,List.forall_mem_cons.mpr ⟨end18_36_0x4x2x1,List.forall_mem_cons.mpr ⟨end18_36_0x4x2x2,(by simp)⟩⟩⟩
  private theorem end18_36_0x4 : Remainder graph18_36.1 u18_36_0x4 18 reps18_36 := by
    apply split_at [x2]
    have h : ends graph18_36.1 u18_36_0x4 [x2] = [u18_36_0x4x0,u18_36_0x4x1,u18_36_0x4x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_36_0x4x0,List.forall_mem_cons.mpr ⟨end18_36_0x4x1,List.forall_mem_cons.mpr ⟨end18_36_0x4x2,(by simp)⟩⟩⟩
  theorem end18_36_0 : Remainder graph18_36.1 s18_36_0 18 reps18_36 := by
    apply split_at [x0]
    have h : ends graph18_36.1 s18_36_0 [x0] = [u18_36_0x0,u18_36_0x1,u18_36_0x2,u18_36_0x3,u18_36_0x4] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_36_0x0,List.forall_mem_cons.mpr ⟨end18_36_0x1,List.forall_mem_cons.mpr ⟨end18_36_0x2,List.forall_mem_cons.mpr ⟨end18_36_0x3,List.forall_mem_cons.mpr ⟨end18_36_0x4,(by simp)⟩⟩⟩⟩⟩
  theorem end18_36_1 : Remainder graph18_36.1 s18_36_1 18 reps18_36 :=
    close reps18_36 [x2,x1,x3,x5,x7,x22,x23,x28,x30] [] sub18_36 (by decide +kernel)
  theorem end18_36_2 : Remainder graph18_36.1 s18_36_2 18 reps18_36 :=
    close reps18_36 [x28,x1,x2,x3,x5,x7,x22,x23,x30,x33,x36,x32,x38,x41,x46,x45,x58,x51,x54] [946143201885968851102248045232258, 946143201885968851102248045232259] sub18_36 (by decide +kernel)
  theorem end18_36_3 : Remainder graph18_36.1 s18_36_3 18 reps18_36 :=
    close reps18_36 [x2,x1,x3,x5,x7,x22,x23,x28,x31,x33,x36,x38,x39,x46,x47,x58,x51,x61] [946143201885968851102248045232270, 946143201885968851102248045232268, 946143201885968851102248045232269, 946143201885968851102248045232267] sub18_36 (by decide +kernel)
  theorem end18_36_4 : Remainder graph18_36.1 s18_36_4 18 reps18_36 :=
    close reps18_36 [x1,x2,x3,x5,x7,x22,x23,x25,x31,x33] [] sub18_36 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_36_5 : Remainder graph18_36.1 s18_36_5 18 reps18_36 :=
    close reps18_36 [x2,x1,x3,x5,x7,x22,x25,x28,x24,x31,x33,x36,x38,x39,x41,x46,x45,x56,x54,x61] [945846096258831484469979860287637, 946143201885968851102248045232278] sub18_36 (by decide +kernel)
  theorem end18_36_6 : Remainder graph18_36.1 s18_36_6 18 reps18_36 :=
    close reps18_36 [x1,x2,x3,x9,x7,x22,x23,x25,x24,x30,x31,x36,x39,x41,x46,x45,x58,x51,x54] [945846096258831484469979860287624, 945846096258831484469979860287626] sub18_36 (by decide +kernel)
  theorem end18_36_7 : Remainder graph18_36.1 s18_36_7 18 reps18_36 :=
    close reps18_36 [x1,x2,x3,x9,x7,x22,x23,x25,x31,x33,x38,x39,x47,x58,x56,x54] [946143201885968851102248045232276, 945846096258831484469979860287634, 946143201885968851102248045232275, 946143201885968851102248045232273] sub18_36 (by decide +kernel)
  theorem end18_36_8 : Remainder graph18_36.1 s18_36_8 18 reps18_36 :=
    close reps18_36 [x1,x2,x9,x5,x7,x22,x23,x25,x30,x31,x36,x32,x38,x39,x41,x46,x47,x58,x51,x54] [945846096258831484469979860287631, 945846096258831484469979860287632] sub18_36 (by decide +kernel)
  theorem end18_36_9 : Remainder graph18_36.1 s18_36_9 18 reps18_36 :=
    close reps18_36 [x1,x2,x9,x5,x7,x22,x23,x25,x30,x31] [] sub18_36 (by decide +kernel)
  theorem end18_36_10 : Remainder graph18_36.1 s18_36_10 18 reps18_36 :=
    close reps18_36 [x28,x1,x2,x9,x5,x7,x22,x23,x24,x30,x33,x38,x39,x41,x46,x45,x58,x51,x61] [946143201885968851102248045232260, 946143201885968851102248045232261] sub18_36 (by decide +kernel)
  theorem end18_36_11 : Remainder graph18_36.1 s18_36_11 18 reps18_36 :=
    close reps18_36 [x23,x1,x3,x9,x5,x7,x22,x28,x30,x31,x33,x36,x41,x46,x47,x58,x51,x61] [945854766372546023915436999180422, 946143201885968851102248045232262, 946143201885968851102248045232263, 946143201885968851102248045232265] sub18_36 (by decide +kernel)
  theorem end18_36_12 : Remainder graph18_36.1 s18_36_12 18 reps18_36 :=
    close reps18_36 [x21,x1,x3,x4,x5,x7,x22,x23,x28,x30,x33,x36,x32,x39,x41,x46,x45,x47,x58,x54,x61] [945846100792303308024855371563131, 945846100792303308024855371563118, 945846100792303308024855371563132, 945846100792303308024855371563129, 945846100792303308024855371563121, 945846100792303308024855371563123] sub18_36 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_36_13 : Remainder graph18_36.1 s18_36_13 18 reps18_36 :=
    close reps18_36 [x30,x1,x3,x4,x5,x7,x21,x22,x28,x24,x31,x36,x40,x46,x58,x61,x52] [945846100792303308024855371563105, 945846096258831484469979860287575, 945846096258831484469979860287584, 945846100792303308024855371563106] sub18_36 (by decide +kernel)
  theorem end18_36_14 : Remainder graph18_36.1 s18_36_14 18 reps18_36 :=
    close reps18_36 [x21,x1,x3,x4,x5,x7,x22,x28,x24,x30,x31,x33,x36,x39,x41,x46,x45,x47,x58,x51,x56,x54,x61] [945846100792303308024855371563110, 945846100792303308024855371563112, 945846100792303308024855371563111, 945846100792303308024855371563108, 945846100792303308024855371563109, 945846100792303308024855371563113] sub18_36 (by decide +kernel)
  theorem end18_36_15 : Remainder graph18_36.1 s18_36_15 18 reps18_36 :=
    close reps18_36 [x21,x1,x3,x4,x5,x7,x22,x28,x24,x31,x33,x36,x32,x40,x39,x46,x45,x47,x58,x54] [945846096258831484469979860287617, 945846096258831484469979860287616] sub18_36 (by decide +kernel)
  theorem end18_36_16 : Remainder graph18_36.1 s18_36_16 18 reps18_36 :=
    close reps18_36 [x23,x1,x3,x4,x5,x7,x22,x28,x30,x31,x33,x36,x41,x46,x47,x58,x51,x61] [945846100792303308024855371563119, 945846100792303308024855371563125, 945846100792303308024855371563127, 945846100792303308024855371563117] sub18_36 (by decide +kernel)
  theorem end18_36_17 : Remainder graph18_36.1 s18_36_17 18 reps18_36 :=
    close reps18_36 [x9,x1,x3,x4,x21,x22,x23,x24,x30,x33,x36,x32,x39,x46,x45,x47,x58,x56,x54] [945846100792303308024855371563107, 945846100792303308024855371563134] sub18_36 (by decide +kernel)
  theorem end18_36_18 : Remainder graph18_36.1 s18_36_18 18 reps18_36 :=
    close reps18_36 [x4,x1,x3,x9,x21,x22,x28,x24,x30,x31,x33,x32,x39,x46,x45,x58,x56,x61] [945846100792303308024855371563116, 945846100792303308024855371563128] sub18_36 (by decide +kernel)
  theorem end18_36_19 : Remainder graph18_36.1 s18_36_19 18 reps18_36 :=
    close reps18_36 [x30,x1,x3,x9,x5,x7,x21,x22,x23,x24,x31,x36,x40,x46,x45,x47,x58,x52] [945846100792303308024855371563103, 945846096258831484469979860287578, 945846096258831484469979860287582, 945846096258831484469979860287577] sub18_36 (by decide +kernel)
  theorem end18_36_20 : Remainder graph18_36.1 s18_36_20 18 reps18_36 :=
    close reps18_36 [x21,x1,x3,x9,x5,x7,x22,x23,x24,x30,x31,x33,x36,x39,x41,x46,x45,x47,x58,x51,x56,x54,x61] [945846100792303308024855371563115, 946151867466211566992829672849530, 946151867466211566992829672849533, 946151867466211566992829672849522, 945846100792303308024855371563114, 946151867466211566992829672849524] sub18_36 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_36_21 : Remainder graph18_36.1 s18_36_21 18 reps18_36 :=
    close reps18_36 [x30,x1,x3,x9,x5,x7,x21,x23,x28,x24,x31,x36,x40,x46,x45,x47,x58,x52] [945846096258831484469979860287576, 945846096258831484469979860287581, 945846096258831484469979860287580, 945846100792303308024855371563099] sub18_36 (by decide +kernel)
  theorem end18_36_22 : Remainder graph18_36.1 s18_36_22 18 reps18_36 :=
    close reps18_36 [x23,x1,x3,x9,x5,x7,x22,x28,x30,x31,x33,x36,x41,x46,x47,x58,x51,x61] [946151867466211566992829672849520, 945846100792303308024855371563120, 946151867466211566992829672849526, 946151867466211566992829672849535] sub18_36 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_36_0 : Remainder graph18_36.1 s18_36_23 18 reps18_36 := by
    apply branch18_36_0
    unfold kids18_36_0
    exact List.forall_mem_cons.mpr ⟨end18_36_1,List.forall_mem_cons.mpr ⟨end18_36_2,List.forall_mem_cons.mpr ⟨end18_36_3,List.forall_mem_cons.mpr ⟨end18_36_4,List.forall_mem_cons.mpr ⟨end18_36_5,List.forall_mem_cons.mpr ⟨end18_36_6,List.forall_mem_cons.mpr ⟨end18_36_7,List.forall_mem_cons.mpr ⟨end18_36_8,List.forall_mem_cons.mpr ⟨end18_36_9,List.forall_mem_cons.mpr ⟨end18_36_10,List.forall_mem_cons.mpr ⟨end18_36_11,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_36_1 : Remainder graph18_36.1 s18_36_24 18 reps18_36 := by
    apply branch18_36_1
    unfold kids18_36_1
    exact List.forall_mem_cons.mpr ⟨end18_36_12,List.forall_mem_cons.mpr ⟨end18_36_13,List.forall_mem_cons.mpr ⟨end18_36_14,List.forall_mem_cons.mpr ⟨end18_36_15,List.forall_mem_cons.mpr ⟨end18_36_16,List.forall_mem_cons.mpr ⟨end18_36_17,List.forall_mem_cons.mpr ⟨end18_36_18,List.forall_mem_cons.mpr ⟨end18_36_19,List.forall_mem_cons.mpr ⟨end18_36_20,List.forall_mem_cons.mpr ⟨end18_36_21,List.forall_mem_cons.mpr ⟨end18_36_22,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_36_2 : Remainder graph18_36.1 s18_36_25 18 reps18_36 := by
    apply branch18_36_2
    unfold kids18_36_2
    exact List.forall_mem_cons.mpr ⟨end18_36_0,List.forall_mem_cons.mpr ⟨joined18_36_0,List.forall_mem_cons.mpr ⟨joined18_36_1,(by simp)⟩⟩⟩
end
theorem checked18_36 : Pack.Checked graph18_36.1 18 reps18_36 :=
  Orchard.Stage.finish joined18_36_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_36LLLL : passes 18 ((((reps18_36.take 132).take 66).take 33).take 16) = true := by decide +kernel
  private theorem good18_36LLLR : passes 18 ((((reps18_36.take 132).take 66).take 33).drop 16) = true := by decide +kernel
  private theorem good18_36LLL : passes 18 (((reps18_36.take 132).take 66).take 33) = true := divide 16 good18_36LLLL good18_36LLLR
  private theorem good18_36LLRL : passes 18 ((((reps18_36.take 132).take 66).drop 33).take 16) = true := by decide +kernel
  private theorem good18_36LLRR : passes 18 ((((reps18_36.take 132).take 66).drop 33).drop 16) = true := by decide +kernel
  private theorem good18_36LLR : passes 18 (((reps18_36.take 132).take 66).drop 33) = true := divide 16 good18_36LLRL good18_36LLRR
  private theorem good18_36LL : passes 18 ((reps18_36.take 132).take 66) = true := divide 33 good18_36LLL good18_36LLR
  private theorem good18_36LRLL : passes 18 ((((reps18_36.take 132).drop 66).take 33).take 16) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_36LRLR : passes 18 ((((reps18_36.take 132).drop 66).take 33).drop 16) = true := by decide +kernel
  private theorem good18_36LRL : passes 18 (((reps18_36.take 132).drop 66).take 33) = true := divide 16 good18_36LRLL good18_36LRLR
  private theorem good18_36LRRL : passes 18 ((((reps18_36.take 132).drop 66).drop 33).take 16) = true := by decide +kernel
  private theorem good18_36LRRR : passes 18 ((((reps18_36.take 132).drop 66).drop 33).drop 16) = true := by decide +kernel
  private theorem good18_36LRR : passes 18 (((reps18_36.take 132).drop 66).drop 33) = true := divide 16 good18_36LRRL good18_36LRRR
  private theorem good18_36LR : passes 18 ((reps18_36.take 132).drop 66) = true := divide 33 good18_36LRL good18_36LRR
  private theorem good18_36L : passes 18 (reps18_36.take 132) = true := divide 66 good18_36LL good18_36LR
  private theorem good18_36RLLL : passes 18 ((((reps18_36.drop 132).take 66).take 33).take 16) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_36RLLR : passes 18 ((((reps18_36.drop 132).take 66).take 33).drop 16) = true := by decide +kernel
  private theorem good18_36RLL : passes 18 (((reps18_36.drop 132).take 66).take 33) = true := divide 16 good18_36RLLL good18_36RLLR
  private theorem good18_36RLRL : passes 18 ((((reps18_36.drop 132).take 66).drop 33).take 16) = true := by decide +kernel
  private theorem good18_36RLRR : passes 18 ((((reps18_36.drop 132).take 66).drop 33).drop 16) = true := by decide +kernel
  private theorem good18_36RLR : passes 18 (((reps18_36.drop 132).take 66).drop 33) = true := divide 16 good18_36RLRL good18_36RLRR
  private theorem good18_36RL : passes 18 ((reps18_36.drop 132).take 66) = true := divide 33 good18_36RLL good18_36RLR
  private theorem good18_36RRLL : passes 18 ((((reps18_36.drop 132).drop 66).take 33).take 16) = true := by decide +kernel
  private theorem good18_36RRLR : passes 18 ((((reps18_36.drop 132).drop 66).take 33).drop 16) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_36RRL : passes 18 (((reps18_36.drop 132).drop 66).take 33) = true := divide 16 good18_36RRLL good18_36RRLR
  private theorem good18_36RRRL : passes 18 ((((reps18_36.drop 132).drop 66).drop 33).take 16) = true := by decide +kernel
  private theorem good18_36RRRR : passes 18 ((((reps18_36.drop 132).drop 66).drop 33).drop 16) = true := by decide +kernel
  private theorem good18_36RRR : passes 18 (((reps18_36.drop 132).drop 66).drop 33) = true := divide 16 good18_36RRRL good18_36RRRR
  private theorem good18_36RR : passes 18 ((reps18_36.drop 132).drop 66) = true := divide 33 good18_36RRL good18_36RRR
  private theorem good18_36R : passes 18 (reps18_36.drop 132) = true := divide 66 good18_36RL good18_36RR
  private theorem good18_36 : passes 18 reps18_36 = true := divide 132 good18_36L good18_36R
end
theorem valid18_36 : ∀ k ∈ reps18_36, Packing (Keys.row 18 k) := sound good18_36
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_36 : List Nat := [0x78968a47b45936735829a25724623b17a15613406905b04803a012,0x78956947b46837a35829a26724523b16a15713408a05b049036012,0x79a58947b46837835626a25724923b16714513a08a06905b034012,0x57856948947b38a36727926a24523b17a14613509a06805b034012,0x68a67958947b37834527a25624923b15714613a09a05b048036012,0x89a67956847b45937834626a25723b17a13512405b04803a029016]
def set18_36_0 : List Pair := (Classify.Pack.Term.reps18_36.drop 0).zip [.s 0x100000005100010804010800020000000009000a040032010808062000027200000048,.s 0x20005000002000106000802720102050000060288000801000008000c050201e6,.s 0x20000a0006200202000a050004011e0006000000020202034420040008006c0500022a,.s 0x30042004208000300040000060102119c0000008a00000c0c00400042000201a0,.s 0x42001104010052061206440000000207000002091e00220300010000000807,.s 0x8001104010013000202000000002002020002081200220504000a00000064,.s 0x4300010005030701210208001c01000130110203b8001211020110010800060834,.s 0x50005204110041041404500000000207020002110a0520064201000000082f]
def set18_36_8 : List Pair := (Classify.Pack.Term.reps18_36.drop 8).zip [.s 0x402080001001000110120060003000410010e000a014a011800000000003c00160682,.s 0x30000004000440603002202000832000000060102010000180c240000004400000948,.a 0xa0913927488053660471734b551423f4b200123b123b0 0x60060126 2 [0x103000126a,0x1030302030103400004569],.a 0xa091392547805347162360435f5140f4b200123b123b0 0xe00303b7 20 [0x10205bc1042020c80208283087c108783040726a,0x1c30c7420c1c204242085821020314202148031028410f43087840d6c3040c57b,0x4c109d810438008300060c000201104010c2820c28208f42040a689,0x681042410c5c1082c2087c2040578a],.s 0x202000008020302060001012c001c0400001000000720001000200136031a00060964,.s 0x100000a010200060003000001040402009c013006000020000801440334000206a3,.s 0x100040008000200220108020400000400000401040512001000200012023400060323,.s 0x10043000600040000023a11080342000601260130020a001811040200015e0500086d]
def set18_36_16 : List Pair := (Classify.Pack.Term.reps18_36.drop 16).zip [.a 0xa09139254880536604155347b71423f4b200123b123b0 0x100080125 2 [0x142000126a,0xf04016818110080820201f000005679,0xf01000178a],.s 0x800040015021608600204042a0c2500020011050106010925000100330505005c0926,.s 0x1000004010400050020000100000001000102190024000102010000001d0539,.s 0x2002000000020e0000040402221225000001011003000800200022042000000068002b,.s 0x400040000000400040032010300020509010301090000000a004b050500040025,.a 0xa08179024783746726b56051351234f24b00143b143b0 0x1c00803b8 47 [0x1442400e10470336c8c044f91401fca20001743000623a,0x4148600c5d0800712080013800004589,0x79808029580c0237010001b01000469a],.s 0x4000004040001100524001a0001000201010413000101000001001b050500300019,.s 0x40008000c000404000033000004000309010300000200000000190004000801a2]
def set18_36_24 : List Pair := (Classify.Pack.Term.reps18_36.drop 24).zip [.s 0x301030000020c0000040602030016000000280062024101040101041300001848000f,.s 0x80001004c00080405000300000001030801030020008904080048000500080126,.s 0x6000500150c0401000021082a0803000320390103045105ad0112000905002004042e,.a 0xb0324a0613805377169462395f3450f51200142914290 0x61030000 1 [0x8304c3024101c2058201000081040727a,0xc10001468,0xc30483018205c200c10501000657b],.s 0x10001000800040400002103000001000801220008008c00080428000500080134,.s 0x1000c0004001004060427030004020011002300080300050800080501000801bb,.s 0x5000d030800040406003502000403051b01120808028c000802290504000109ba,.s 0x4080008004e00020003042104000400034305021200030100100060000100a80897]
def set18_36_32 : List Pair := (Classify.Pack.Term.reps18_36.drop 32).zip [.a 0xa0817906458345661274723b5b0324f35100142514250 0x20080000 1 [0x820204080000329a,0xc1000136a,0x3040800002789],.s 0x440000401040005006208000000030000020611010100010a40000020340339,.s 0x4000100090004002400450460020200020a400103009901440600025301000088000d,.s 0x10000440000030001001001000200030000092310420111002800090022000000710a03,.s 0x22000400090208002220020001002204020922000001980200241001030101210901a5,.s 0x100010019080c000600050662030400020301082000990019002102100100029c0009,.s 0x100030002010400020005004300100004030d0132011000190210011000050a100933,.s 0x40800090004012a000304210400040203090501128c0101000100200101002406bd]
def set18_36_40 : List Pair := (Classify.Pack.Term.reps18_36.drop 40).zip [.s 0x8000a0008012400030800000004040005000103040101000100010001013403bb,.s 0x200004084400520400040508080c140450000105000001008c05000053040008b8080e,.s 0x42001404040051000506110644000007000200244c00220300000000040900,.s 0x1000080008100000051400004d00000201040002010401044400200011000102ac0396,.s 0x600000404000400300021003402000220000000000200064600190301000020000035,.s 0x402020000000402004500200241002c000d000002000101014103040012000020710129,.s 0x202060009000804000003000a0021040109110002020003a90400003000032120010c,.s 0x20001000101040304010201220102012000420090012e001801140008036603160aad]
def set18_36_48 : List Pair := (Classify.Pack.Term.reps18_36.drop 48).zip [.s 0x2020000000300020202010300520020010200ac000200880140010600100060000402e8,.s 0x300010002000200000100000000040032000a00000038000200000100013a00020082,.s 0x404040000005104230020040000000008102004000000081005320334002200000071,.s 0x20600020026020401020004002c000601000302010800120320001a000207e7,.s 0x10102000801000102040902020400000c0138016202300206012e0150015c00060859,.s 0x2010100110601010a0312010200080108010206880894000600040174011602e0,.s 0x4000500010027010c00000100000405080102019a000000000304003800060729,.s 0x20a0012004400020005120601060004103c003801000000040809200924000e00020cd5]
def set18_36_56 : List Pair := (Classify.Pack.Term.reps18_36.drop 56).zip [.s 0x800120045000701001105010201061006056a0102029e003008200914010803060e40,.s 0x2000102020102010200000124010401000018010000aa000e00300030012600160f88,.s 0x3000002000102030201020020011001020098009200080018001000220012001606e9,.s 0x200201020200000000020811000000012600200004022a000800201236012000000529,.s 0x1004500030200010a0023091002420010013e0114013a001809040214017a00100dee,.s 0x420042000304000300000a0800010210bc0000008a01020c0c0042014200040284,.a 0xa0913927488053660471735b4514b2f42300123b123b0 0x40060126 1 [0x4100c1000226a,0x4081400002569],.s 0x400050001002700080000010001000508010202aa00000000000600380006070b]
def set18_36_64 : List Pair := (Classify.Pack.Term.reps18_36.drop 64).zip [.s 0x901100042000303061005000a0104100400000060008a0110080c0a440046000402a0,.s 0x80111004100040103100501040002114001080104022c003809280a50001e03020dc7,.s 0x100050100000000040043000800000001000000330208015102230012000001010107,.s 0x9000200000118000304030002000004300400001c0101000100010000001d0633,.s 0x2002080200000000181001040210200000021104000800000100230030000000710211,.s 0x2000802090006000e00000c0300060802033704000018100000210010030000380527,.s 0x100010109000a00000101040104040002000b013002100019002a0058000500180010,.s 0x101090200000a021201020102040b0010003100200011036d00210429001101290008]
def set18_36_72 : List Pair := (Classify.Pack.Term.reps18_36.drop 72).zip [.s 0x40008000c000400000013040204000a000000030000010008001a030500000032,.a 0xb0325805347a12351364f36a090624f61200142a142a0 0x82030143 1 [0x1108430620c1100347b,0xe188708550422811404579,0x3841a810c02678,0x1a088d0451002200140489a],.a 0xb032590624805377a126615a3f5340f31200142a142a0 0x41850000 1 [0x6087410a001a0016004800006468,0x8312061b083a1090112821b082610281040947b,0x61088112841a0426086810406579],.s 0x4000000040204010d034400600008000102050209034103c8000100210201003900ad,.s 0x80000000204400022001104100002000200aa0200001000000009042900010039009a,.s 0x100440002020008100045000c000c001000100a080261000603010108001100290038,.s 0x4000500000004000c0174006902010000020002080061050e00100210000000100132,.s 0x900020002001a001305410002000204bb020300180308060200010001011100bb]
def set18_36_80 : List Pair := (Classify.Pack.Term.reps18_36.drop 80).zip [.s 0x2000a0002000801120603000300280002089b000200110501000005200001212002ad,.a 0xa021790524806450143bb2547f4630723561263526351 0x120020000 278 [0x5b1003ac300510801f81000438a,0x1e00409580000269a,0xb40802a010002789],.s 0x2020100080008010200000600040000230021000102010a2c0000003900042020038c,.s 0x442004400010400030000240008080001000000028902030c080042000500aa0064,.s 0x702000004004104040221005005110079000101610021028a02220211020020890254,.s 0x400000201000402010205002902180011091101030011088900200010001200020579,.s 0x6000602010003000c0371026000190104021c02010098020003050204000508100412,.a 0xa091792457805477b23660415523b4f41300123b123b0 0x80020125 21 [0x12181a0801820140000426a,0x4020380000238a,0x48404810002689]]
def set18_36_88 : List Pair := (Classify.Pack.Term.reps18_36.drop 88).zip [.a 0xa09169245780534714b260425f45b0f51300123b123b0 0x1c1010129 819 [0x9c9830cf6384194470c2064a2066050408a4a041041f0422ce80863c4821054082203250c4083e00607800100d23a,0x4ba10c240e618249202060b0880a6d90820cce1001fb44003ed08101921411816280199c10092402106180c02c96106394c10c33382086480c30cce002186000c13689,0x2594104107c2040c98610c0a0c103f608217fc108360021819308303f6004078400c0a78a],.s 0x40203000a00030002021001020002051a01b80124018a110000200612000e001009e6,.s 0x50000000a000100020110010001020402012a00020690111800040006004200120c6a,.s 0x4000601000100012a030801000112000810000000029a000e00220010010c00140a2a,.s 0x20009000a0202000300030002000a002a01b000020400011a00000504002800060065,.a 0xa08169052483457714b260425f45b0f51300123b123b0 0xb62810467 556118883516837934254501 [0x71e21097750ef8c7c25fd205101d619650e13de7608384c74610782f4b54238bf94767a41ec4107c97bfb620d21be65c4ec6431402def1a32100bddd53a18783102fb3b7964bc842167525f982105b76cc7b83002f9a3788d3821401345549f591182d735aec02181b6d385d2ff17eef880dc2030cc6e63950c96e45b0609c95c40cd5931244791bfb3d4e1a24850c30b42fdcf75d92c9b3ba66020c5584a9d5a82a2d020ddbee03089dfe5794e2b277284dead6440884113ae2b123769ae774bd85081cd385674d8e9c54209a4e45140a4bde0fe62136fca9174b4614578d3e1129513cc2104037041507998975019b55ca265bab4318d7388f2417604906eb69b4c21c0bc38508a851cb138ee4574110282b9a5eb9ee39c4a92010011813f5a99a3b76baa3e5fb3ec1160ec4e2315deb030c7cfdae841853eee65c08a562d3c80d0a011c11d911a3f7d8824671d87c410c155d2ce1d0ddf786eabfc0c208983e1e14eaa7b12a297927451c1dfa6b49eb3b283fba71e8861cc7a012377f28b76e57b699041c4f5518590a3c5afabe1fba432035d4f9c647f3dcf9a48d7b031c7f27822f80203f710efd994220bf61571c44e99d6408117f4225a8415993dd806bf4a3823c45188c453c9f77adaa929d7f81c5201558beab62674410007730062105073a79ed68ada827af6804209fe5fc9e0c464be211b8498324160b5dcff280a2c9356671022817538daddf0d7cabf26eb881242806aeb8246182ffe24c7e81200a087b563ac072922fdc5144243f55b0215b29be3fd835c8c128957c376d27ebbba362b9bf061813a591d76903954a63abd047180374adfee5ca91f3179400471c09f23377f309b7cd658b7a871456cccd559a71514da7e705c60c004acace9c1393b1551d1b4710284c4ef30608303192b17bc6080cec174402482ada74e680870c011fc106ceb3c5ea3d688b8404010805ec29330ec541f451850400e8adde6c327b93abd7d8c60401b4dc586836c9d5914ea9c3040a209466ed36b998cea8b2c018185b2f4a8dd8d0466029be0020038cfd942cd56ca8adb3d5001c1dcc77e8519b8b174627c100240549713d0f627a4ea158e7c0140f10ddc0a30fd5a229f4f345240682a945d11a375e3bfed3412c0c3c33d583cd01d67d7f20442801c1812aec66e32d7ac8a005281d1ce7180646ef0e0039f303280c3c33d583cd01d67d7f20022c01c1812aec66e32d7ac8a0013003f80964c64be74ac6b7ad402c16a81de3f9c84b11a54be4802801c1812aec66e32d7ac8a0432c01c1812aec66e32d7ac8a040300374adfee5ca91f3179400062402d5885498a8b94ebbfcfbc01000eb8687b904e1737b934a000c0211eeb1604afb43d60b6681080075c343dc8270b9bdc9a502044d23a,0x1dac611f7d517b11d8a1e2450c559151ea7edad16dff2551040c157ca059edd1ed36839da6020c504c517c15a69484237af7c30c6da9d4b4e9bc9e992474fb84080f4951d51b6c8cfbc685d443085bc4ebefab1b466954c3420404440ac7620ffc27e650d74543040059aa97f3177f2f438bd0c510346b104137eec545e69d73c4106c7adda45a11b805b129d4031063a93d54faae53769ae7b94210736918fe8aacb06d3edb530314487c6ec306ca6e77bb69a802142e0ea6f49af34ba7fc7af2c20811b8928f122f2b7ee93d9b02040105cbc692eb4ce5040472c10c1a85bd4b0570964ca2dde8851876cf04cc19a1f6f757733ec4180cadc6c221a5e111121b0e821875c385fbc83d51e53788998318f836345180fbf720adf4ad44141558beab62674410007730051c76ec7df4154666829d0851c41c66dded2df91e50f8a14cb6831c5d6a7ca98c4f52cfb902ac021c1c8e0715c39ada2771654443203b5da6bc94ddd6f5117e1b8220121fed99b2f58726e7a79e41183b1e69bd73467722dcddbb411481d6a595bee82658ff0def051413a591d76903954a63abd046140374adfee5ca91f3179400461809f23377f309b7cd658b7a861049e0b611982926733300854508004acace9c1393b1551d1b460c284c4ef30608303192b17bc5041f9cc990eacbf594b86f7e81100cec174402482ada74e680860800e8adde6c327b93abd7d8c500001f580dbd009331961c790400013f19148bb4591bd3850483004b4b4f4135a26b03125c09411c05d183d66198b33ad0dee000140b9c2fc1bd4543af1260f3442002859be8f6d94319e9431b812001c1812aec66e32d7ac8a004240a7ab2aa97661ea902b680432404c1281ae4b35430c13633022403f80964c64be74ac6b7ad012401c1812aec66e32d7ac8a0422801c1812aec66e32d7ac8a00128135a39a7d2216d9bc9b680402009fbd5d8ea1d4bb2eba414401c0374adfee5ca91f317940005200d7903cb037eed9274574c401810202ac03cf730638dfd11810802213e9045810b9139c930001001266829a74619d05a781cc104039ad399f53019a37f2b9a000c0075c343dc8270b9bdc9a542003d689,0x1df72bee19650ec32dbefd030c379a25fc6575c2aad16654420c30b535e753dba300665af7420833789cfca5131637c211c6c204099888dffff2389e21ffaa43102ad2876137fc8ca7c49dc9821029a4692bdbd65545fee78ac11013263017366d9da52fd59f810c1af1f16a0e66d2fdda28c5411403635c944138dfd3a9307f410810922a656ae911ae8ec57e810417110f4c1fa604598b49e8c3185fbdf57ff9fbf29dcc295602188a0520932b17661212928e02141558beab62674410007730431c6193bf48b2df22729c9121821c054a2de5463f2e8604bb95411c1605907bce415f476b5f43c11824b588d89b158be36c323701206e3113be55e4910e9b621f431413a591d76903954a63abd004140374adfee5ca91f3179400041809f23377f309b7cd658b7ac4103cf49ecd95e0fb98be1a048308004acace9c1393b1551d1b040c284c4ef30608303192b17b83040cec174402482ada74e680c40800e8adde6c327b93abd7d8830000c955d0af31e86215bb5f82002257052377f61bf94bcdd240181106015f30545a3b220b2140143126b19023bcf8b30fde41401c0ff2183d4ecf6cd39f87928010076aafcd54e385dfdb2217800c082781c2d77ab1bbfaccf3022001c1812aec66e32d7ac8a0422408b9317faaff3b7b87ede0012403f80964c64be74ac6b7ad002416a81de3f9c84b11a54be4c02001c1812aec66e32d7ac8a000280374adfee5ca91f3179400432006705bee8dd8d2f23b2895800801266829a74619d05a781cc0040075c343dc8270b9bdc9a541002c79a],.s 0x10000001400002000501010004010200020026010403160128082611100244000207e9,.s 0x20000011200090200000805020272008e06820100000801000008000c000409ee]
def set18_36_96 : List Pair := (Classify.Pack.Term.reps18_36.drop 96).zip [.s 0x20108001300020001010204060002003e00400102008a000a055400060112224d,.s 0x9000a020200030241000a000a004a01b802020002011803100500050000060001,.a 0xa061790524804367b23461425f45b0f51300123b123b0 0x221810486 42 [0x55d6c31029f614429c6050c55b21051d760410c0311031c66c3158d8c0c3253642158d4c084b92bc20c07b9044a83c81159bf604305c7c6102bbd18305c7c514050018207890508235b10206c28308d2830822deb8108b6eb004764540141923a,0xfa5431006c714210d7040842960c261a7c20c2ea40820cc18210a6200437ec9c108c7de04405c78410171f1822fef030c028110300a0060417d21410b6c84041d240c10899c204b7af041a41bc00cb7af0027645401017578,0x41603041257081271d0104171f10100a0040015520c007f802003d3a040001c40040989a],.s 0x204000100040200120128040104020010068c0112000003050021021a001112380828,.s 0x1000000052091a00100412007306030400081002030000032906220e010010002c04ab,.s 0x1900420800001008000000040004000001040008090004003000410010000d0886,.s 0x28004a08400012044200430602040210810600000101010a01062100110210083d,.s 0x100900004200120101084004000402008802220401020100110672001102150804]
def set18_36_104 : List Pair := (Classify.Pack.Term.reps18_36.drop 104).zip [.s 0x4300120420020208100441000a002200a80a00111000010500001a000400210080,.a 0xb032790625805377a156f5130612a3f34200142a142a0 0xa0030146 21 [0x1c2054001201046002d4001f080a01000745b,0x704110005f0405000004468,0x708108105f0802810004479,0x70417c1000289a],.s 0x4000000020002000a002300010002009102000001032100010200000103390096,.s 0x100010100000000100102010000000400000804330010010d002100100010003d0a8a,.s 0x102001001020200001104000008010104060620010c0009020000080005061c003b,.a 0xa081790648835677b234b0345f3120615240142514250 0x1e0000000 1426 [0x18d83004f2c20057c810037c40000429a,0x31b0500d004402305c2014de0301cc80100acdc0000636a,0xc6c430167f82016144101112800004579],.s 0x4004000004000200060227000400000031110100080300110100080001001001bb,.s 0x408004e000200090444042404000004000106010200004e001000600001022d0893]
def set18_36_112 : List Pair := (Classify.Pack.Term.reps18_36.drop 112).zip [.s 0x1000c024a0016060d016404440424040502610321020909cc021203510210020c00b6,.a 0xa081790247834677b2352514660513f5b400143b143b0 0x160000297 2 [0x560501df0403900303820202dc0100c900000623a,0x564200874100c840000369a],.s 0x21100010000010000200010400080000090502001c01000003100000100030038f,.a 0xb0327a06178053473594f361062495f51200142914290 0x121830000 35 [0x11820cd2042838107390817f02080e04070c200e90c13a03000923a,0x470024ac005b50003a01000445b,0x46042908104f70403a420004678,0x4704290c106ab0403a02000489a],.s 0x1000b010a00020102000100040401010c0521011d01100013000a000106140b8f,.s 0x60001020400060005030500600005003002050000011803cc00100109020020000025,.a 0xb03279062580534715a3f5630f31206a1240142a142a0 0x20030000 1 [0xc0040145b,0xc00001479],.s 0x20100010004000600000005001000050111001001090078008a00300201020002300018]
def set18_36_120 : List Pair := (Classify.Pack.Term.reps18_36.drop 120).zip [.s 0x10100010001000004000000000002000000080133020c0010003000100301000d0587,.s 0x101190041004000120401080404040001000004620241022508290a5200110045091c,.a 0xb0327a0912924568053471546f5230f36100142614260 0xc0850000 1 [0x310c1821024c1040345b,0x6420588403504012082480040568a,0x9420401789],.s 0x100144000000040000000500020001001009000409002d00000800030100690183,.s 0x10c010800040503040500020000000100010419010d000100000301001d059a,.s 0x20200080008004c0006050306000006083000030401020101110000003103000265032d,.s 0x2000900080102040006000005040300210000000100ac000804200004080802b6,.s 0x4000401080104000d056002690101000502040201069100c8001903290215002909b4]
def set18_36_128 : List Pair := (Classify.Pack.Term.reps18_36.drop 128).zip [.s 0x20c0018021900010408042300020610001001000a8909020021061201000088030d,.s 0x20c02090001000b054100020000041a02030399050b0000040201030111021f,.s 0x46000300020801032202100150013c0102010a0140019a09240002014400460f84,.k,.s 0x2000a00100400030001000004002c00060008004209000014050000080010082d,.k,.a 0xa09169254880657713b4b052362435f51400123412340 0x20060000 1 [0xc0000138a],.a 0xb0523904258063451463f4620f6a10713a20123a123a0 0x208103a5 1 [0x80040147b,0x2001800002679]]
def set18_36_136 : List Pair := (Classify.Pack.Term.reps18_36.drop 136).zip [.s 0x2000000050007000000060004016a0204010603820100000001020002016a04a1,.s 0x2020002030103000400020028004a01340106010003a2008400100112033000280425,.k,.s 0x62080000020010083100100044101600020302000005000a1209200002009a08e6,.k,.a 0x90427806347a136614a2f4520b0523f51300123a123a0 0x2c1010128 1971152 [0x21af7030cc6f74841e5d5e10823e5f90184b0539c10d1d1fe8210911ae102052bc020288db40305a6a2804091529104140afe2108c24c10110916d882289bd0c1033921e218848b6c02141147b,0x57e76c10c2df1e801bc89c40021914a608416c0841066bd18800902bf800437d578088245b6401409569,0x331b1108114fd14084488d74304ab3c5841052bc10c0784f4210091214410512cd4821937a190c2137a1a106245b601100b578,0x9267f0824c28f40842446bc30814af08609a7531081480c400820a9fb020c815fc0218916d9044137a1a186245b602100b89a],.a 0xa0917924568064561473725b4b0523f51300123412340 0xa0000129 13 [0x1040060807430180403c0000526a,0x30c0202020040580000438a,0x30c03820030404c00004789],.a 0xa0913927488063561473715b4b0523f52400123412340 0x60040000 2 [0x1420241000226a,0x1c20181008001430004569,0xc1000178a]]
def set18_36_144 : List Pair := (Classify.Pack.Term.reps18_36.drop 144).zip [.k,.a 0xa09129274880357716b4b052351324f34600142614260 0x80020149 1 [0x1018040802020140000437a,0x20501820100c040401010005569,0x8180308018201c0000468a],.s 0x202000009000e0000050204080122041102030202011003ad002004020050101900ae,.a 0xb0523a0912924568034571625f5130f34600142614260 0x200168ab 1 [0xc0000147b,0xc0000168a],.s 0x100000102000401140405000a0501000402000220021c00100028000200100528038a,.a 0xa03179084683745726b4b052351263f34100162416240 0x140020000 31 [0x2dd08096a080ccc0000329a,0x988501cd0805580c01a810027810005579,0x2620c06401009581000368a],.k,.s 0x9004a004a0110000200000c00000600020104001205020018000a0800000201380183]
def set18_36_152 : List Pair := (Classify.Pack.Term.reps18_36.drop 152).zip [.s 0x800080108010005000000000001000100001204820000000a0000001204bc0101,.s 0x20001020102010206012800300220021201040300003e000801020014020e007e0427,.s 0x40000020200040000000a00120220000003200002020211080110000000141212000e,.s 0x1010208010100020123001002100002000800140410000801000002061c001e00ef,.s 0x30000000200000a0000000803400006000c0104000e001000000008030001020068,.s 0x9004300430311000801020c0003060004001e0512003e0018000a0800030201280683,.s 0x7010300090301000a0610000a00500006002c05240030111000220010030003220206,.s 0x10021100510040106002900020300030200040932008a0108000600101042063a01cd]
def set18_36_160 : List Pair := (Classify.Pack.Term.reps18_36.drop 160).zip [.s 0x20001000602040200012a01220220001004460206012a001801120010020e067209a9,.s 0x1000800040005000200a30000000602060240000209120118011203060a0c06140103,.a 0xb052490425714a256134f4680a0613f62300123812380 0x4c1030124 9572225944 [0x37592b7900218e415deb6d042017c9f778208c01891137c411402fd1128004300bab904910850f0c91f8621081329f2304011002f56cb60823805ead96c008709f05fba0210658960599002080c37b,0x4e2be50280219b4ed2acf5042014cd1cf2208c02f58622b01140cdf8c318043020629a4e40850df7f9bd1210822548735c0110052d7e3e882380a5afc7d00871a09f635ea1063d67fe0fe02080c578,0x2db3730b8a0020ca23b98800143423c85980020b491b53400442a49c0f1100860cfc83c82000c1a22959d00228ec80aa97904211e1f4e49a005401e1fdd441040a679,0xd8961984408413e2ff655a1067bde75749410c22cb2f27a822559542b70d08209a4d2280010c14cbdd450011808e7ea94004389f8539e240450fd2f527a010a04d2a2e0c031c06c10fb608630c7756b3550c5382aadde72188017ab65b002200822eaf48023805ead96c00c81e937a1a6818724f01854203081389a],.a 0xa09169264780467715b3b052452364f41300123612360 0x20020129 1 [0x80000127a],.s 0x2000801020008020302030132041001120108010a014a0194002600140456006c0f63,.s 0x500020003000002080310000801360014100000080152000c00020312000001340028,.a 0xb05249a0258043571526f5640f4130a16230123612360 0x80810125 3 [0x708118208800403479,0xc060b02016102404118002410006689,0x130c168401c204c08220003800a01000778a],.s 0x208000a0248001002010002001a001a01100068010004020082052600161840004005fe]
def set18_36_168 : List Pair := (Classify.Pack.Term.reps18_36.drop 168).zip [.s 0x2020002020000030008020e002c0102010000020302018400020004012a002403ab,.s 0x2000a020800000203020000120070011200240002040201860024001404120110010d,.s 0x80000012902020001001005040012010001000408011605080012040600080068,.a 0xb05249062580435715a2f5640f41306a1230123a123a0 0x20830000 1 [0x3041c102001c0000437b,0xc10001678],.s 0x4000801010019000a0523000202040006005001020610031405120300092c2028046f,.s 0x101100008080100070500000009060206000400040378028a00280106002400100307,.s 0x100080008010600070500000000020206024201060a520186001801060c0c01180409,.s 0x48004000110c030002090a004000020110000604401000050005000002111c0883]
def set18_36_176 : List Pair := (Classify.Pack.Term.reps18_36.drop 176).zip [.s 0x10103024101010001000001080042000001260406007a001805320018000001340864,.s 0x400080101010300050121000000000204000200020a120094001801040a2820200086,.s 0x801100003040000020400000601080102000200860012000a01000534044c,.s 0x300000a000300060500000c001e0202000000000318030200000004050000000181,.s 0x20309000300010501011c0008000400000000051a0290000001020002003805a9,.s 0x900430142000a080100030006050001021032000a047a00960c060004084400240582,.s 0x4a00000010080102010400010001101018080a004000900024001604440040058c,.a 0xb052490627804367a146615a2f5230f41300123a123a0 0xc1030000 28 [0x90028d00446006741091020a10012608ac01104821ae0023a080ac0000c37b,0x9801940410e004280049021c30423a080ac00008578,0x120040c0062c00898221e0431e084a80040789a]]
def set18_36_184 : List Pair := (Classify.Pack.Term.reps18_36.drop 184).zip [.s 0x80141000a000800010404030200040010050004080012000203020800007c0ae9,.s 0x103020000000100000102000200020000017801620010000a0120000000140050080e,.s 0x1030000000001000000020002010a0000017001620122000a0122000000140104085e,.s 0x410009010000080401100206000004002610020122031e000a03020104015002c6,.s 0x10101010b020800080000010a064400040026016a01480108051e0302001201782aa3,.s 0x1014800010021004000020a0a0042000200400100043a0104061209120002013c0881,.s 0x14b03010020094100010202001400040046002205101192061209400102012a01c3,.s 0x200241020202070205010210280006021401300102011a0382112001140036017a091b]
def set18_36_192 : List Pair := (Classify.Pack.Term.reps18_36.drop 192).zip [.s 0x1200400006000500020004080802040128000201020280090201040004010601be,.s 0x10022004208410440020206000040001200240500041801000a000522001211020808,.s 0x11000000400801040000020000080200020004040004280000001200300002113a008b,.a 0xa03179084783457726b3b052451423f36100124612460 0x40040127 7 [0x108020c0810101000429a,0x6181410002569,0x6101c0000268a],.s 0x120040090004000000081201500000002e01020500014805200042000011100d2c,.s 0x21004008000400000208000000000200080400040a0006003000420002111e008b,.s 0x400000011090400060020080000000202000800020422020c0006000402302020008a,.s 0x140044090004000000042008100150000001020649080105200041000000120522]
def set18_36_200 : List Pair := (Classify.Pack.Term.reps18_36.drop 200).zip [.s 0x50010005200010004000804140550020001000450000d05210401000101de0099,.s 0x400030091008600c0002040c1001010c4502100941020004080c1005410010098609b9,.s 0x410064000008000840000004010a00004100000900060120200a110921000020520006,.a 0xa091792748803577b346b052451234f36100142614260 0x60060147 1 [0x202000123a,0x1c200c10002569,0xc0000168a],.s 0x9001401110810085600040c22040602000050010200590108052000020410022c00b4,.s 0x1200400024000608040204042200000210003009000400010900000013030d22000092,.s 0x10101040000010000040004002a000102000000006002010108000300020050005409ad,.s 0x200030110021200000004000905040038020003310001080000110510000101880990]
def set18_36_208 : List Pair := (Classify.Pack.Term.reps18_36.drop 208).zip [.s 0x1000400125010608000204042108000210060801210000092100120013004d023c098f,.s 0x200100000020008020200040000210010020b090100010004000200110050222c002b,.s 0x4004000080124020c04100000041009400211010310080488092000190210095a02b2,.s 0x1040009010801040004040b00020200000905310100010d000300020a1c001009b5,.s 0x2001000000200080202000400012300100303080201110004001100110050222c002d,.s 0x1000001030c010000050704000000000515020100200038038a00090001002000380a82,.s 0x20001020c0102000d0600001501290655020501090369018e031203020039222c03a9,.s 0x401040004000801040228010801450004010803510100001a0303001900080837]
def set18_36_216 : List Pair := (Classify.Pack.Term.reps18_36.drop 216).zip [.s 0x1000a000000260005000104000408001802040113008000110021011001010144009b,.s 0x2040a010e0102000500010421010c051d02040120128c100100200038010101440ab5,.a 0xa09139274680634671357b345b0524f51200142314230 0x80040236 8 [0x8840441000226a,0x2410080c060200800004589,0x18200c0000278a],.s 0x101010001000000000000010001000000010003001d0048000300000041005c0505,.s 0x20008000a0102000304000506000601030000038d08000008010000090a0c0315,.s 0x20040004a01220a080200044004040630001001000200020b0c21001100041c59001f,.s 0x20104040800120309000104490414023001000122068002080020000500151488007d,.s 0x20002000200000000000000010021000900000001000100010000000200202424011d]
def set18_36_224 : List Pair := (Classify.Pack.Term.reps18_36.drop 224).zip [.s 0x10012011200430800000200020902003a0150050600780904050000020112015c0c8d,.s 0x20203000a01030004001002000016051c01180102002801080020001206000058092f,.s 0x1001200000203080500040008091000340000000201220052002003020314040003ac,.s 0x100020200000402010207010e0016001800080102030203d000220316001402720dc4,.s 0x241120800010100010210200102002a00080804059e0008002400160544010c09c6,.s 0x404100013000408250010020008000108100000000102180e0022001200360226000e,.s 0x1000020141000301000113030a10040132000008000298008e002201060016017e0926,.s 0x1000120040010309010205010c18040136000008000214009000220314001005460929]
def set18_36_232 : List Pair := (Classify.Pack.Term.reps18_36.drop 232).zip [.s 0x100020000000400050004000800080008000000020002005200040302016a020a00ac,.s 0x220800000300020002080011120108010200020102000600020060002205cc,.s 0x100002014a120000020003000a0014050e004801000022008809240100006000180503,.s 0x1000101090101000701020102010005000006013406b00018002400160264001e0f84,.s 0x40001000301040103000000020000010202280030000c1100001000000008121e0164,.s 0x400020000000400030000000200000002026800020000100801120000000812120063,.s 0x8021200110844020100130206081009a6010804060140019601100112211a0272006f,.s 0x802020005004500050006000a00100122001805020012044601020300211a06600924]
def set18_36_240 : List Pair := (Classify.Pack.Term.reps18_36.drop 240).zip [.s 0x10001000300040201000401040340010001000034008600080016020600080de5,.s 0x1000000271080008000003000200060980012e08020100098609100100001801180065,.s 0x130113014108060010050202000022083e0442013800080918001202140110216e,.s 0x20012020309410002000000000422002a003a04020512010e09040000012801380120,.s 0x1040100010600000100030c0015010102050090006002190ac4002203120860004c0909,.s 0x20003000201000000020800000000012000190008026102020308000000292428041c,.s 0x1000501100022040d03200010000002000011000802700a0c06200012001002080831,.s 0x1090043014204120509020900000c000000001803210031064c0028082000000202080c]
def set18_36_248 : List Pair := (Classify.Pack.Term.reps18_36.drop 248).zip [.s 0x4c054204200048006402000f0000040401064204412201060908000001211e0085,.s 0x204004601020408004402040005000500510603044006a100080121020101c60ab8,.s 0x50009000800020308041c02100001020404180310101100240001000000100ddc00be,.s 0x220001200d04080800042200160203000200300102055901a5201002120105201c0023,.s 0x12000002480006200200050204000504120021000301410481080002020309220400a5,.s 0x401000003050200120421020200060012010e0521001c001101110002203006200aa8,.s 0x209000201140001000002040005010104210001025112b400100429020101d603be,.a 0xa09179245680645613747b235b0534f51200142314230 0xe0020000 1 [0xb030038202ac101c80000426a,0xb4200781000238a,0x2c41020000002789]]
def set18_36_256 : List Pair := (Classify.Pack.Term.reps18_36.drop 256).zip [.s 0x281209100210000002020200060c21000000000001133000000002001002040092,.s 0x1100490104080400060002000204030040000202590324090100030204000d0538,.s 0x1080003010400080100001202020802003104310009001000200011031002200a37,.s 0x18004000460808050302020006000100010001020101510801000200040205019c,.s 0x40001000a00080016042500000000042203200002001000090320000010110450003e,.s 0x100000100040101000401100201000000010022020900a800050014005008ca0003,.s 0x10000010500010000001002000001000000030218000900000011000508d30404,.s 0x14304050001020801140001090100010208084102380682002800030011002b020e]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_36_0 : good 18 openCases18_36 set18_36_0 = true := by decide +kernel
  private theorem pass18_36_8 : good 18 openCases18_36 set18_36_8 = true := by decide +kernel
  private theorem pass18_36_16 : good 18 openCases18_36 set18_36_16 = true := by decide +kernel
  private theorem pass18_36_24 : good 18 openCases18_36 set18_36_24 = true := by decide +kernel
  private theorem pass18_36_32 : good 18 openCases18_36 set18_36_32 = true := by decide +kernel
  private theorem pass18_36_40 : good 18 openCases18_36 set18_36_40 = true := by decide +kernel
  private theorem pass18_36_48 : good 18 openCases18_36 set18_36_48 = true := by decide +kernel
  private theorem pass18_36_56 : good 18 openCases18_36 set18_36_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_36_64 : good 18 openCases18_36 set18_36_64 = true := by decide +kernel
  private theorem pass18_36_72 : good 18 openCases18_36 set18_36_72 = true := by decide +kernel
  private theorem pass18_36_80 : good 18 openCases18_36 set18_36_80 = true := by decide +kernel
  private theorem pass18_36_88 : good 18 openCases18_36 set18_36_88 = true := by decide +kernel
  private theorem pass18_36_96 : good 18 openCases18_36 set18_36_96 = true := by decide +kernel
  private theorem pass18_36_104 : good 18 openCases18_36 set18_36_104 = true := by decide +kernel
  private theorem pass18_36_112 : good 18 openCases18_36 set18_36_112 = true := by decide +kernel
  private theorem pass18_36_120 : good 18 openCases18_36 set18_36_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_36_128 : good 18 openCases18_36 set18_36_128 = true := by decide +kernel
  private theorem pass18_36_136 : good 18 openCases18_36 set18_36_136 = true := by decide +kernel
  private theorem pass18_36_144 : good 18 openCases18_36 set18_36_144 = true := by decide +kernel
  private theorem pass18_36_152 : good 18 openCases18_36 set18_36_152 = true := by decide +kernel
  private theorem pass18_36_160 : good 18 openCases18_36 set18_36_160 = true := by decide +kernel
  private theorem pass18_36_168 : good 18 openCases18_36 set18_36_168 = true := by decide +kernel
  private theorem pass18_36_176 : good 18 openCases18_36 set18_36_176 = true := by decide +kernel
  private theorem pass18_36_184 : good 18 openCases18_36 set18_36_184 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_36_192 : good 18 openCases18_36 set18_36_192 = true := by decide +kernel
  private theorem pass18_36_200 : good 18 openCases18_36 set18_36_200 = true := by decide +kernel
  private theorem pass18_36_208 : good 18 openCases18_36 set18_36_208 = true := by decide +kernel
  private theorem pass18_36_216 : good 18 openCases18_36 set18_36_216 = true := by decide +kernel
  private theorem pass18_36_224 : good 18 openCases18_36 set18_36_224 = true := by decide +kernel
  private theorem pass18_36_232 : good 18 openCases18_36 set18_36_232 = true := by decide +kernel
  private theorem pass18_36_240 : good 18 openCases18_36 set18_36_240 = true := by decide +kernel
  private theorem pass18_36_248 : good 18 openCases18_36 set18_36_248 = true := by decide +kernel
  private theorem pass18_36_256 : good 18 openCases18_36 set18_36_256 = true := by decide +kernel
end
def table18_36 := set18_36_0 ++ set18_36_8 ++ set18_36_16 ++ set18_36_24 ++ set18_36_32 ++ set18_36_40 ++ set18_36_48 ++ set18_36_56 ++ set18_36_64 ++ set18_36_72 ++ set18_36_80 ++ set18_36_88 ++ set18_36_96 ++ set18_36_104 ++ set18_36_112 ++ set18_36_120 ++ set18_36_128 ++ set18_36_136 ++ set18_36_144 ++ set18_36_152 ++ set18_36_160 ++ set18_36_168 ++ set18_36_176 ++ set18_36_184 ++ set18_36_192 ++ set18_36_200 ++ set18_36_208 ++ set18_36_216 ++ set18_36_224 ++ set18_36_232 ++ set18_36_240 ++ set18_36_248 ++ set18_36_256
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_36 : Eliminate 18 Classify.Pack.Term.reps18_36 openCases18_36 := by
  exact Audit.Short.finish table18_36 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_36_0 pass18_36_8) pass18_36_16) pass18_36_24) pass18_36_32) pass18_36_40) pass18_36_48) pass18_36_56) pass18_36_64) pass18_36_72) pass18_36_80) pass18_36_88) pass18_36_96) pass18_36_104) pass18_36_112) pass18_36_120) pass18_36_128) pass18_36_136) pass18_36_144) pass18_36_152) pass18_36_160) pass18_36_168) pass18_36_176) pass18_36_184) pass18_36_192) pass18_36_200) pass18_36_208) pass18_36_216) pass18_36_224) pass18_36_232) pass18_36_240) pass18_36_248) pass18_36_256) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_36 : List Nat := [0x79a58947b46837835626a25724923b16714513a08a06905b034012,0x57856948947b38a36727926a24523b17a14613509a06805b034012,0x89a67956847b45937834626a25723b17a13512405b04803a029016]
theorem final18_36 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_36 retained18_36 :=
  finish18 _ _ _ screened18_36 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_55 : Certificate := ([(0,7),(1,8),(2,9),(2,10),(2,11),(3,9),(3,10),(3,11),(4,11),(5,11),(6,11),(9,10)],[11,2,3,9,10,4,5,6,0,7,1,8],2790388,192)
end Orchard.Orbit
namespace Orchard.Stage
def s18_55_0 : List Triple := Classify.Keys.row 6 0xab19b78b089479569
def s18_55_1 : List Triple := Classify.Keys.row 6 0xab19b78b069489579
def s18_55_2 : List Triple := Classify.Keys.row 3 0xab19b78b
def s18_55_3 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_55_0 : List (List Triple) := [s18_55_0,s18_55_1]
private def maps18_55_0 : List Nat := [946151717861641389681937800757249,946151790397190566559704389255169,946151722395113213237054903943169,946151799464134213669697003716609,946151867466211566992829672849409,946151871981974516236943951659009,946151722395113213237054903943168,946151867466211566992829672849408,946151799446425339358935771250688]
def kids18_55_1 : List (List Triple) := [s18_55_2]
private def maps18_55_1 : List Nat := [945985988034898764347446919036928,946004557135557220407817514631168,946143206419440674657123556507648,946124637318782218134958078967808,945994653615141480699823428599808,946133302899024934487334588530688,946013222715799936298399142248448,941379458992418182166694733037568]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_55_0 : allSteps graph18_55.1 kids18_55_0 (starPaths graph18_55.1 s18_55_2 0xba8765432109 8) maps18_55_0 = true := by decide +kernel
  theorem branch18_55_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_55_0, Remainder graph18_55.1 B m keys) :
      Remainder graph18_55.1 s18_55_2 m keys :=
    reduce 0xba8765432109 8 maps18_55_0 pass18_55_0 h
  private theorem pass18_55_1 : allSteps graph18_55.1 kids18_55_1 (starPaths graph18_55.1 s18_55_3 0xa9876543210b 6) maps18_55_1 = true := by decide +kernel
  theorem branch18_55_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_55_1, Remainder graph18_55.1 B m keys) :
      Remainder graph18_55.1 s18_55_3 m keys :=
    reduce 0xa9876543210b 6 maps18_55_1 pass18_55_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_55 : List Nat := [0x79b68957a48a4673582782452361ab15614913708b06a059034012,0x79b58a56748947a3682782462351ab16914513708b06a059034012,0x89b68a57a47945637826724823517b15914a1360ab069058034012,0x89b78a56a47946835726724523817b15914a1360ab069058034012,0x89b67a57948a45637826824723517b15a1491360ab069058034012,0x89b68a57947a45637826724823517b15a1491360ab069058034012,0x89b78a57946745a36825624823717b16a1491350ab069058034012,0x89b78a57946845a36725624723817b16a1491350ab069058034012,0x78b68a57948947a35626724523819b15a1461370ab069058034012,0x78b58a57947a46936826724823519b16a1451370ab089056034012,0x78b67958a46a45935734826824719b17a1361250ab089056023014,0x78b67957a48a45936825824623719b16a1471350ab089056034012]
theorem sub18_55 : reps18_55 ⊆ reps18_55 := fun _ h => h
private def u18_55_0x0 := Classify.Keys.row 7 0x0ab19b78b08947956917a
private def u18_55_0x1 := Classify.Keys.row 7 0x0ab19b78b08947956957a
private def u18_55_0x2 := Classify.Keys.row 7 0x0ab19b78b08947956967a
private def u18_55_1x0 := Classify.Keys.row 7 0x0ab19b78b06948957958a
private def u18_55_1x1 := Classify.Keys.row 7 0x0ab19b78b06948957968a
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_55_0x0 : Remainder graph18_55.1 u18_55_0x0 18 reps18_55 :=
    close reps18_55 [x46,x25,x33,x61,x43,x49,x0,x1,x2,x3,x4,x11,x12,x13,x14,x26,x34] [946151717843932515371176568291338, 941379463543598880032573068689418, 946151790397190566559704389255178, 941379608596988359477586605129738, 946151717861641389681937800757258, 941379463525890005721811836223498, 946151790379481692248943156789258, 941379608614697233788347837595658] sub18_55 (by decide +kernel)
  private theorem end18_55_0x1 : Remainder graph18_55.1 u18_55_0x1 18 reps18_55 :=
    close reps18_55 [x61,x16,x25,x33,x19,x4,x0,x1,x2,x3,x47,x14,x23,x31,x26,x34,x11,x12,x21,x22,x30] [941370947567926340990846839308291, 946151867448502692682068440383497, 941370947550217466680085606842371, 946151867466211566992829672849417, 941370865965433517002846044438534, 941370865965433517002846044438535, 941370865947724642692084811972614, 941370865947724642692084811972615, 946151717861641389681937800757259, 946151717843932515371176568291339] sub18_55 (by decide +kernel)
  private theorem end18_55_0x2 : Remainder graph18_55.1 u18_55_0x2 18 reps18_55 :=
    close reps18_55 [x61,x16,x25,x33,x19,x5,x0,x1,x2,x3,x52,x15,x24,x32,x26,x34,x11,x12,x21,x22,x30] [941370875032377164112838658899971, 946151722377404338926293671477257, 941370875014668289802077426434051, 946151722395113213237054903943177, 941370793429884340125079455940614, 941370793429884340125079455940615, 941370793412175465814318223474694, 941370793412175465814318223474695, 946151790397190566559704389255179, 946151790379481692248943156789259] sub18_55 (by decide +kernel)
  theorem end18_55_0 : Remainder graph18_55.1 s18_55_0 18 reps18_55 := by
    apply split_at [x58]
    have h : ends graph18_55.1 s18_55_0 [x58] = [u18_55_0x0,u18_55_0x1,u18_55_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_55_0x0,List.forall_mem_cons.mpr ⟨end18_55_0x1,List.forall_mem_cons.mpr ⟨end18_55_0x2,(by simp)⟩⟩⟩
  private theorem end18_55_1x0 : Remainder graph18_55.1 u18_55_1x0 18 reps18_55 :=
    close reps18_55 [x7,x26,x34,x58,x19,x43,x4,x0,x1,x2,x14,x23,x31,x38,x16,x25,x33,x40,x11,x12,x21,x22,x30] [946013218182328112743523630972931, 941379613130460183032462116405257, 946013222715799936298399142248453, 946013218182328112743523630972930, 946013222715799936298399142248452, 945994504010571303389173148418048, 946013218164619238432762398507011, 941379613148169057343223348871177, 941370947567926340990846839308293, 941370943034454517435971328032770, 941370793429884340125079455940612, 945994503992862429078411915952128] sub18_55 (by decide +kernel)
  private theorem end18_55_1x1 : Remainder graph18_55.1 u18_55_1x1 18 reps18_55 :=
    close reps18_55 [x58,x7,x26,x34,x19,x43,x0,x1,x2,x3,x51,x15,x24,x32,x39,x16,x25,x33,x11,x12,x21,x22,x30] [946013222715799936298399142248455, 946013222715799936298399142248454, 946013222698091061987637909782535, 946013222698091061987637909782534, 941379608614697233788347837595659, 941379608596988359477586605129739, 941379540594911006154453935996936, 945994649081669657144947917324289, 941379540612619880465215168462856, 945994649063960782834186684858369, 946151871999683390547705184124936, 946151871981974516236943951659016] sub18_55 (by decide +kernel)
  theorem end18_55_1 : Remainder graph18_55.1 s18_55_1 18 reps18_55 := by
    apply split_at [x61]
    have h : ends graph18_55.1 s18_55_1 [x61] = [u18_55_1x0,u18_55_1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_55_1x0,List.forall_mem_cons.mpr ⟨end18_55_1x1,(by simp)⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_55_0 : Remainder graph18_55.1 s18_55_2 18 reps18_55 := by
    apply branch18_55_0
    unfold kids18_55_0
    exact List.forall_mem_cons.mpr ⟨end18_55_0,List.forall_mem_cons.mpr ⟨end18_55_1,(by simp)⟩⟩
  private theorem joined18_55_1 : Remainder graph18_55.1 s18_55_3 18 reps18_55 := by
    apply branch18_55_1
    unfold kids18_55_1
    exact List.forall_mem_cons.mpr ⟨joined18_55_0,(by simp)⟩
end
theorem checked18_55 : Pack.Checked graph18_55.1 18 reps18_55 :=
  Orchard.Stage.finish joined18_55_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_55 : passes 18 reps18_55 = true := by decide +kernel
theorem valid18_55 : ∀ k ∈ reps18_55, Packing (Keys.row 18 k) := sound good18_55
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_55 : List Nat := []
def set18_55_0 : List Pair := (Classify.Pack.Term.reps18_55.drop 0).zip [.s 0x10008010504100100004301020000010400020140080205f800200432001a10600a14,.s 0x10001005201020903090008040060040600020122095000e200200908003a01200514,.s 0x90009010900230001010008000102000000160c060078000004100000011a0407,.s 0x10003030100010002000200400004001600200024001600400008000a01a2013c001d,.s 0x2830001020a00100202044600500100100804820004014010200008005800160010,.s 0xa0009028900430000004408080002040800840404000204200002000201360012,.s 0x100090009030201110000010211000108002000160422016e0008000a00a0002e030c,.s 0x400001200800020100010200060402000620000012040000400028001211b2003e000a]
def set18_55_8 : List Pair := (Classify.Pack.Term.reps18_55.drop 8).zip [.s 0x3000600030300002000420128000a000000060070054200000200000001020101,.a 0xb0a19a1647908468243671326f6051514230123412340 0x80040000 14 [0x68400810002579,0x401000158a,0x1c0000178b],.s 0x1010203040200000400400024006000080020022000081010002003280060001a0026,.s 0x2000203030002010200420164000c00000124000000040000000a017a00260506]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_55_0 : good 18 openCases18_55 set18_55_0 = true := by decide +kernel
  private theorem pass18_55_8 : good 18 openCases18_55 set18_55_8 = true := by decide +kernel
end
def table18_55 := set18_55_0 ++ set18_55_8
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_55 : Eliminate 18 Classify.Pack.Term.reps18_55 openCases18_55 := by
  exact Audit.Short.finish table18_55 (Audit.Short.merge pass18_55_0 pass18_55_8) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_55 : List Nat := []
theorem final18_55 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_55 retained18_55 :=
  finish18 _ _ _ screened18_55 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_56 : Certificate := ([(0,7),(0,10),(0,11),(1,8),(1,10),(1,11),(2,9),(3,10),(4,10),(5,11),(6,11),(10,11)],[0,1,7,8,2,9,10,11,3,4,5,6],3677196,32)
end Orchard.Orbit
namespace Orchard.Stage
def s18_56_0 : List Triple := Classify.Keys.row 6 0x28a59a67a27b39b48b
def s18_56_1 : List Triple := Classify.Keys.row 6 0x28a59a67a27b34b89b
def s18_56_2 : List Triple := Classify.Keys.row 6 0x28a59a67a24b39b78b
def s18_56_3 : List Triple := Classify.Keys.row 6 0x28a59a67a24b38b79b
def s18_56_4 : List Triple := Classify.Keys.row 6 0x28a59a67a24b37b89b
def s18_56_5 : List Triple := Classify.Keys.row 6 0x28a56a79a27b39b48b
def s18_56_6 : List Triple := Classify.Keys.row 6 0x28a56a79a27b34b89b
def s18_56_7 : List Triple := Classify.Keys.row 6 0x28a56a79a24b39b78b
def s18_56_8 : List Triple := Classify.Keys.row 6 0x26a59a78a28b39b47b
def s18_56_9 : List Triple := Classify.Keys.row 6 0x26a59a78a28b34b79b
def s18_56_10 : List Triple := Classify.Keys.row 3 0x28a59a67a
def s18_56_11 : List Triple := Classify.Keys.row 3 0x28a56a79a
def s18_56_12 : List Triple := Classify.Keys.row 3 0x26a59a78a
def s18_56_13 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_56_0 : List (List Triple) := [s18_56_0,s18_56_1,s18_56_2,s18_56_3,s18_56_4]
private def maps18_56_0 : List Nat := [946151871716341401575525464670212,946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151871716341401575525464670209,946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_56_1 : List (List Triple) := [s18_56_5,s18_56_6,s18_56_7]
private def maps18_56_1 : List Nat := [943914914356889666498437918507008,946151871716341401575525464670210,943914914073547677526258199052288,943914841537998500648250018643970,943914841537998500648250018643969,946151871716341401575525464670208,946151799464134213669697003716608]
def kids18_56_2 : List (List Triple) := [s18_56_8,s18_56_9]
private def maps18_56_2 : List Nat := [943933410921998945680800333692928,943914841821340489620429738098688,943933410638656956708620614238208,943914841537998500648250018643968,943933410921998945680800333692929,946133302615682945515154869075968,946133302899024934487334588530688,943914841537998500648250018643969,946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_56_3 : List (List Triple) := [s18_56_10,s18_56_11,s18_56_12]
private def maps18_56_3 : List Nat := [943933483457548122558808514101248,943914914356889666498437918507008,946151799464134213669697003716610,943933410921998945680800333692928,943914841821340489620429738098688,943914841537998500648250018643970,943933483457548122558808514101249,946133230363475757609326408122368,946133302899024934487334588530688,943914841537998500648250018643969,946151799464134213669697003716608,946151871716341401575525464670208]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_56_0 : allSteps graph18_56.1 kids18_56_0 (starPaths graph18_56.1 s18_56_10 0xa9876543210b 6) maps18_56_0 = true := by decide +kernel
  theorem branch18_56_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_56_0, Remainder graph18_56.1 B m keys) :
      Remainder graph18_56.1 s18_56_10 m keys :=
    reduce 0xa9876543210b 6 maps18_56_0 pass18_56_0 h
  private theorem pass18_56_1 : allSteps graph18_56.1 kids18_56_1 (starPaths graph18_56.1 s18_56_11 0xa9876543210b 6) maps18_56_1 = true := by decide +kernel
  theorem branch18_56_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_56_1, Remainder graph18_56.1 B m keys) :
      Remainder graph18_56.1 s18_56_11 m keys :=
    reduce 0xa9876543210b 6 maps18_56_1 pass18_56_1 h
  private theorem pass18_56_2 : allSteps graph18_56.1 kids18_56_2 (starPaths graph18_56.1 s18_56_12 0xa9876543210b 6) maps18_56_2 = true := by decide +kernel
  theorem branch18_56_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_56_2, Remainder graph18_56.1 B m keys) :
      Remainder graph18_56.1 s18_56_12 m keys :=
    reduce 0xa9876543210b 6 maps18_56_2 pass18_56_2 h
  private theorem pass18_56_3 : allSteps graph18_56.1 kids18_56_3 (starPaths graph18_56.1 s18_56_13 0xb9876543210a 6) maps18_56_3 = true := by decide +kernel
  theorem branch18_56_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_56_3, Remainder graph18_56.1 B m keys) :
      Remainder graph18_56.1 s18_56_13 m keys :=
    reduce 0xb9876543210a 6 maps18_56_3 pass18_56_3 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_56 : List Nat := [0x89a78b67a49b45737935634826825a23b159146127069058024013,0x89a79b67a48b45737835634926825a23b159146127069058024013,0x89a79b67a48b45637835926825a24723b157149136069058034012,0x89a79b67a48b45736835927825a24623b156149137069058034012,0x89a79b67a48b45636835734927825a23b159147126069058024013,0x89a79b67a57845638b34926825a24b237159147136069048035012,0x89a79b67a47845638b35926825a24b237157149136069058034012,0x89a79b67a46845738b35927825a24b236156149137069058034012,0x89a79b67a56845738b34927825a24b236159146137069048035012,0x89a79b67a56845938b34727825a24b236157146139069048035012,0x89a79b67a56845937834b28b25a247236157146139069048035012,0x79a78b68a48945639b35726725a24b238159147136069058034012,0x79a78b68a58945639b34726725a24b238157149136069048035012,0x79a68a57848b45939b36727b25a246238169147135089056034012,0x79a68a56748947b39b37834528b25a236159146127069058024013,0x79a68a58947b45639b37828b26725a234157149136069048035012,0x79a78b68a49b45638935726725a24823b159147136069058034012,0x79a68a56749b47838937b34528b25a236159146127069058024013,0x79a68a57849b46737b35934828b25a236169145127089056024013,0x89b79a68a47b45637835926725a24823b157149136069058034012,0x89b79a68a47845637b35926725a24b238157149136069058034012,0x79b78a69a56745838b34926825a24b237159147136089046035012,0x78a69a56749b45838b37927b26825a234159147136089046035012,0x89a67857a48b45939b35634727b26a238179146125069058024013,0x89a67857a47b45939b35634828b26a237179146125069058024013,0x89a67857a49b45638b37927b26a258234159147136069048035012,0x89a67857a49b45638b37927b26a248235159147136069058034012,0x89a79b67857a45638b34926a25824b237159147136069048035012,0x79a78b58a46845939b36726a25724b238169147135089056034012,0x79a67858a48b45939b35734627b26a238169147125089056024013,0x79a58a56749b47837b36835928b26a234169145127089046025013,0x79a67858a49b45638937b28b26a257234159147136069048035012,0x89b78a59a47b45637936826a25724823b167149135069058034012,0x79b78a59a48b46736835734926a25823b169145127089056024013,0x89b78a59a56847936734b27b26a245238157146139069048035012,0x89b78a59a56846737934b27b26a245238157149136069048035012,0x89b78a59a46845737935634b27b26a238167149125069058024013,0x79b78a59a56846738934b28b26a245237157149136069048035012,0x79b78a59a46845736935834b28b26a237167149125089056024013,0x79b78a59a46845738935634b28b26a237167149125069058024013,0x78a59a56748947b39b36828b26a245237179146135069058034012,0x78a59a56748947b39b36834528b26a237179146125069058024013,0x89a79b56a48b46737835927a26824523b157149136069058034012,0x79b69a58a56748b37834927a26824523b159147136089046035012,0x79b69a58a48b45737835934627a26823b167149125089056024013,0x89a78b56a49b45736735934827a26823b179146125069058024013,0x78b69a58a56749b37936834527a24823b159147126089046025013,0x78b69a58a56749b37934827a26824523b159147136089046035012,0x78b69a58a49b45736735934827a26823b179146125089056024013,0x78b68a59a49b45738936727a25624823b179146135069058034012,0x89a79b67856a45738b34927a25824b236159146137069048035012,0x78b68a59a48945739b36727a25624b238179146135069058034012,0x89a79b56a46845737835934b28b27a236167149125069058024013,0x79b69a58a46845737835934b28b27a236167149125089056024013,0x79b68a59a47845638935734b28b27a236167149125069058024013,0x79b68a59a47845638936734b28b27a235157149126069058024013,0x89a67856a49b45737b35934828b27a236179146125069058024013,0x69a58a56749b47837b36835928b27a234179145126089046025013,0x69a67858a49b45737b35934828b27a236179146125089056024013,0x68a59a56749b47838937b28b27a245236179146135069058034012,0x68a59a56749b47838937b34528b27a236179146125069058024013,0x68a59a56749b47838937b34628b27a235179145126069058024013,0x68a59a56749b47837b36935828b27a234179145126089046025013,0x89a57956a47b46839b37828b27a245236167149135069058034012,0x89a57956a47b46839b37834528b27a236167149125069058024013,0x89a67856a47b45939b35734828b27a236179146125069058024013,0x69a58a57947b46839b37834528b27a236167149125089056024013,0x69a67858a47b45939b35734828b27a236179146125089056024013,0x68a59a56748947b39b37828b27a245236179146135069058034012,0x68a59a56748947b39b37834528b27a236179146125069058024013,0x68a59a56748947b39b37834628b27a235179145126069058024013,0x78968a59a47b45639b35734828b27a236167149125069058024013,0x78968a59a47b45639b36734828b27a235157149126069058024013,0x89b67a59a47b46837835634928a25723b179145126069058024013,0x89b79a56a47b46837835928a26724523b157149136069058034012,0x79b69a57a56848b37834928a26724523b159147136089046035012,0x79a78b56a49b46838935728a26724523b159147136069058034012,0x79a78b56a49b46838936734528a25723b159147126069058024013,0x78b69a57a56849b36735934828a24723b179145126089046025013,0x78b69a57a49b45836835934728a26723b179146125089056024013,0x78b69a57a56849b37934828a26724523b159147136089046035012,0x78b67a59a56849b36935734828a24723b179145126089046025013,0x78b67a59a49b46838935634728a25723b179145126069058024013,0x78b67a59a49b45837936828a25724623b169147135089056034012,0x79b69a67857a45838b34928a25624b237159147136089046035012,0x79b69a67857a45838b35634928a24b237159147126089046025013,0x78b67a59a48945739b36828a25624b237179146135069058034012,0x78b67a59a56847939b35734828a24b236169145127089046025013,0x89b79a56a46845737835934b28a27b236167149125069058024013,0x89b67a59a47845637936834b28a27b235157149126069058024013,0x79a67858956a49b38b34728a27b245236157146139069048035012,0x79a67856a49b45838b36935728a27b234159147126089046025013,0x69a67857a49b45838b37928a27b256234159147136089046035012,0x69a67857a49b45838b37935628a27b234159147126089046025013,0x69a67857a49b45838b35934728a27b236179146125089056024013,0x67a59a57849b46838b37928a27b245236169147135089056034012,0x67a59a57849b46838b37934528a27b236169147125089056024013,0x78967a59a56849b38b34728a27b245236157146139069048035012,0x69a67857a48b45939b35834728a27b236179146125089056024013,0x78967a59a48b45639b36834728a27b235157149126069058024013,0x78967a59a48b45739b36828a27b246235156149137069058034012]
theorem sub18_56 : reps18_56 ⊆ reps18_56 := fun _ h => h
private def u18_56_0x0 := Classify.Keys.row 7 0x28a59a67a27b39b48b378
private def u18_56_0x0x0 := Classify.Keys.row 8 0x28a59a67a27b39b48b378179
private def u18_56_0x0x1 := Classify.Keys.row 8 0x28a59a67a27b39b48b378479
private def u18_56_0x1 := Classify.Keys.row 7 0x28a59a67a27b39b48b578
private def u18_56_0x1x0 := Classify.Keys.row 8 0x28a59a67a27b39b48b578179
private def u18_56_0x1x1 := Classify.Keys.row 8 0x28a59a67a27b39b48b578479
private def u18_56_0x2 := Classify.Keys.row 7 0x28a59a67a27b39b48b789
private def u18_56_0x2x0 := Classify.Keys.row 8 0x28a59a67a27b39b48b789137
private def u18_56_0x2x1 := Classify.Keys.row 8 0x28a59a67a27b39b48b789147
private def u18_56_0x2x2 := Classify.Keys.row 8 0x28a59a67a27b39b48b789157
private def u18_56_1x0 := Classify.Keys.row 7 0x28a59a67a27b34b89b378
private def u18_56_1x1 := Classify.Keys.row 7 0x28a59a67a27b34b89b478
private def u18_56_1x2 := Classify.Keys.row 7 0x28a59a67a27b34b89b578
private def u18_56_2x0 := Classify.Keys.row 7 0x28a59a67a24b39b78b179
private def u18_56_2x1 := Classify.Keys.row 7 0x28a59a67a24b39b78b479
private def u18_56_3x0 := Classify.Keys.row 7 0x28a59a67a24b38b79b478
private def u18_56_3x1 := Classify.Keys.row 7 0x28a59a67a24b38b79b578
private def u18_56_5x0 := Classify.Keys.row 7 0x28a56a79a27b39b48b378
private def u18_56_5x1 := Classify.Keys.row 7 0x28a56a79a27b39b48b578
private def u18_56_5x2 := Classify.Keys.row 7 0x28a56a79a27b39b48b678
private def u18_56_6x0 := Classify.Keys.row 7 0x28a56a79a27b34b89b023
private def u18_56_6x1 := Classify.Keys.row 7 0x28a56a79a27b34b89b123
private def u18_56_6x2 := Classify.Keys.row 7 0x28a56a79a27b34b89b235
private def u18_56_6x3 := Classify.Keys.row 7 0x28a56a79a27b34b89b236
private def u18_56_7x0 := Classify.Keys.row 7 0x28a56a79a24b39b78b127
private def u18_56_7x1 := Classify.Keys.row 7 0x28a56a79a24b39b78b237
private def u18_56_7x2 := Classify.Keys.row 7 0x28a56a79a24b39b78b257
private def u18_56_7x2x0 := Classify.Keys.row 8 0x28a56a79a24b39b78b257012
private def u18_56_7x2x1 := Classify.Keys.row 8 0x28a56a79a24b39b78b257023
private def u18_56_7x2x2 := Classify.Keys.row 8 0x28a56a79a24b39b78b257026
private def u18_56_7x3 := Classify.Keys.row 7 0x28a56a79a24b39b78b267
private def u18_56_7x3x0 := Classify.Keys.row 8 0x28a56a79a24b39b78b267012
private def u18_56_7x3x1 := Classify.Keys.row 8 0x28a56a79a24b39b78b267023
private def u18_56_7x3x2 := Classify.Keys.row 8 0x28a56a79a24b39b78b267025
private def u18_56_8x0 := Classify.Keys.row 7 0x26a59a78a28b39b47b179
private def u18_56_8x1 := Classify.Keys.row 7 0x26a59a78a28b39b47b679
private def u18_56_9x0 := Classify.Keys.row 7 0x26a59a78a28b34b79b127
private def u18_56_9x1 := Classify.Keys.row 7 0x26a59a78a28b34b79b237
private def u18_56_9x1x0 := Classify.Keys.row 8 0x26a59a78a28b34b79b237012
private def u18_56_9x1x1 := Classify.Keys.row 8 0x26a59a78a28b34b79b237024
private def u18_56_9x1x2 := Classify.Keys.row 8 0x26a59a78a28b34b79b237025
private def u18_56_9x2 := Classify.Keys.row 7 0x26a59a78a28b34b79b247
private def u18_56_9x2x0 := Classify.Keys.row 8 0x26a59a78a28b34b79b247012
private def u18_56_9x2x1 := Classify.Keys.row 8 0x26a59a78a28b34b79b247023
private def u18_56_9x2x2 := Classify.Keys.row 8 0x26a59a78a28b34b79b247025
private def u18_56_9x3 := Classify.Keys.row 7 0x26a59a78a28b34b79b257
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_56_0x0x0 : Remainder graph18_56.1 u18_56_0x0x0 18 reps18_56 :=
    close reps18_56 [x40,x60,x7,x47,x8,x42,x11,x12,x0,x13,x14,x21,x1,x22,x23,x2,x30,x31] [870092599395428564471859604881466, 870092671930977741349611093884995, 870074030294770108411489009287262, 946133302615682945515154869076030, 870074102830319285289240498290786, 946133230080133768637146688667705, 870074030578112097383925420146783, 870074030294770108411489009287260, 946133230363475757609326408122434, 870074030294770108411489009287261, 943933483457548122558808514101249, 870074030578112097383925420146784] sub18_56 (by decide +kernel)
  private theorem end18_56_0x0x1 : Remainder graph18_56.1 u18_56_0x0x1 18 reps18_56 :=
    close reps18_56 [x16,x60,x7,x47,x8,x18,x21,x22,x1,x11,x23,x30,x2,x12,x31,x3,x13,x38] [946133302615682945515154869076029, 946133302615682945515154869076028, 946133302899024934487334588530758, 946133302615682945515154869076027, 946133302899024934487334588530757, 946133302899024934487334588530756, 867855642035976829395028750123013, 943914914073547677526258199052308, 867855641752634840422592339263515, 943933483174206133586628794646534, 943914914356889666498437918507027, 943933483457548122558808514101250] sub18_56 (by decide +kernel)
  private theorem end18_56_0x0 : Remainder graph18_56.1 u18_56_0x0 18 reps18_56 := by
    apply split_at [x57]
    have h : ends graph18_56.1 u18_56_0x0 [x57] = [u18_56_0x0x0,u18_56_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_56_0x0x0,List.forall_mem_cons.mpr ⟨end18_56_0x0x1,(by simp)⟩⟩
  private theorem end18_56_0x1x0 : Remainder graph18_56.1 u18_56_0x1x0 18 reps18_56 :=
    close reps18_56 [x33,x60,x7,x34,x8,x42,x11,x14,x0,x12,x13,x23,x1,x21,x22,x4,x31,x38] [870092599395428564471859604881465, 946133230080133768637146688667706, 870092599678770553444296015740990, 946133230363475757609326408122435, 946151799180792224697517284261982, 946151799464134213669697003716706, 870092672214319730322047504744516, 870092599678770553444296015740987, 870092672214319730322047504744517, 870092599678770553444296015740988, 870092672214319730322047504744518, 870092599678770553444296015740989] sub18_56 (by decide +kernel)
  private theorem end18_56_0x1x1 : Remainder graph18_56.1 u18_56_0x1x1 18 reps18_56 :=
    close reps18_56 [x16,x60,x7,x34,x8,x18,x22,x23,x1,x11,x21,x38,x3,x13,x30,x4,x14,x31] [870092671930977741349611093884994, 867855714571526006272780239126529, 946151799180792224697517284261981, 946151799180792224697517284261980, 946151871716341401575525464670304, 946151871716341401575525464670303, 867874211136635285455399345717268, 867874283672184462333150834720787, 867855642035976829395028750123014, 867855714571526006272780239126530, 943933410638656956708620614238235, 943933483174206133586628794646533] sub18_56 (by decide +kernel)
  private theorem end18_56_0x1 : Remainder graph18_56.1 u18_56_0x1 18 reps18_56 := by
    apply split_at [x57]
    have h : ends graph18_56.1 u18_56_0x1 [x57] = [u18_56_0x1x0,u18_56_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_56_0x1x0,List.forall_mem_cons.mpr ⟨end18_56_0x1x1,(by simp)⟩⟩
  private theorem end18_56_0x2x0 : Remainder graph18_56.1 u18_56_0x2x0 18 reps18_56 :=
    close reps18_56 [x40,x34,x7,x47,x18,x8,x42,x11,x0,x13,x14,x21,x1,x22,x23,x2,x30] [870074103113661274261676909150307, 870092672214319730322047504744520, 867855642035976829395028750123015, 867855714571526006272780239126532, 943933483457548122558808514101251, 946151871999683390547705184125028] sub18_56 (by decide +kernel)
  private theorem end18_56_0x2x1 : Remainder graph18_56.1 u18_56_0x2x1 18 reps18_56 :=
    close reps18_56 [x33,x7,x34,x47,x18,x42,x11,x0,x12,x14,x22,x1,x21,x23,x3,x30,x38] [943933483174206133586628794646536, 870092672214319730322047504744519, 943933483174206133586628794646535, 943933483457548122558808514101252] sub18_56 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_56_0x2x2 : Remainder graph18_56.1 u18_56_0x2x2 18 reps18_56 :=
    close reps18_56 [x33,x47,x7,x34,x18,x8,x42,x11,x0,x12,x13,x23,x1,x21,x22,x4,x38] [946151871999683390547705184125027, 946133302899024934487334588530760, 867855642035976829395028750123016, 946133302899024934487334588530759, 943933483174206133586628794646537, 946151871716341401575525464670305] sub18_56 (by decide +kernel)
  private theorem end18_56_0x2 : Remainder graph18_56.1 u18_56_0x2 18 reps18_56 := by
    apply split_at [x16]
    have h : ends graph18_56.1 u18_56_0x2 [x16] = [u18_56_0x2x0,u18_56_0x2x1,u18_56_0x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_56_0x2x0,List.forall_mem_cons.mpr ⟨end18_56_0x2x1,List.forall_mem_cons.mpr ⟨end18_56_0x2x2,(by simp)⟩⟩⟩
  theorem end18_56_0 : Remainder graph18_56.1 s18_56_0 18 reps18_56 := by
    apply split_at [x56]
    have h : ends graph18_56.1 s18_56_0 [x56] = [u18_56_0x0,u18_56_0x1,u18_56_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_56_0x0,List.forall_mem_cons.mpr ⟨end18_56_0x1,List.forall_mem_cons.mpr ⟨end18_56_0x2,(by simp)⟩⟩⟩
  private theorem end18_56_1x0 : Remainder graph18_56.1 u18_56_1x0 18 reps18_56 :=
    close reps18_56 [x57,x16,x40,x7,x41,x47,x21,x1,x11,x22,x23,x35,x2,x12,x31,x8,x18,x42,x0,x13,x14] [870092671930977741349611093884993, 870092599395428564471859604881464, 870074030294770108411489009287259, 946133230363475757609326408122421, 943933483457548122558808514101258, 870074030294770108411489009287258, 946151871716341401575525464670297, 946133302615682945515154869076023, 867855641752634840422592339263538, 946133302615682945515154869076022] sub18_56 (by decide +kernel)
  private theorem end18_56_1x1 : Remainder graph18_56.1 u18_56_1x1 18 reps18_56 :=
    close reps18_56 [x57,x16,x33,x7,x34,x47,x22,x1,x11,x21,x23,x42,x3,x13,x38,x8,x18,x35,x0,x12,x14] [870092672214319730322047504744513, 870092599678770553444296015740984, 870074030578112097383925420146779, 946133230080133768637146688667701, 943933483174206133586628794646538, 870074030578112097383925420146778, 946151871999683390547705184125017, 946133302899024934487334588530743, 867855642035976829395028750123058, 946133302899024934487334588530742] sub18_56 (by decide +kernel)
  private theorem end18_56_1x2 : Remainder graph18_56.1 u18_56_1x2 18 reps18_56 :=
    close reps18_56 [x33,x57,x16,x7,x34,x41,x23,x1,x11,x21,x22,x4,x14,x31,x38,x8,x18,x35,x42] [867874283672184462333150834720842, 867855714571526006272780239126570, 870092671930977741349611093884991, 870092671930977741349611093884992, 870092672214319730322047504744511, 870092672214319730322047504744512, 867874283388842473360714423861322, 867855714288184017300343828267050] sub18_56 (by decide +kernel)
  theorem end18_56_1 : Remainder graph18_56.1 s18_56_1 18 reps18_56 := by
    apply split_at [x56]
    have h : ends graph18_56.1 s18_56_1 [x56] = [u18_56_1x0,u18_56_1x1,u18_56_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_56_1x0,List.forall_mem_cons.mpr ⟨end18_56_1x1,List.forall_mem_cons.mpr ⟨end18_56_1x2,(by simp)⟩⟩⟩
  private theorem end18_56_2x0 : Remainder graph18_56.1 u18_56_2x0 18 reps18_56 :=
    close reps18_56 [x25,x33,x40,x60,x8,x42,x11,x0,x12,x13,x14,x1,x21,x23,x7,x34,x41,x47,x2,x3,x4,x30,x31,x38] [946151799180792224697517284261966, 946151871716341401575525464670289, 946151871999683390547705184125014, 946133230080133768637146688667694, 870074030294770108411489009287190, 943933483457548122558808514101248, 946133230080133768637146688667696, 946151799180792224697517284261967, 946133230080133768637146688667695, 946151871716341401575525464670290, 870092672214319730322047504744488, 870092672214319730322047504744489] sub18_56 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_56_2x1 : Remainder graph18_56.1 u18_56_2x1 18 reps18_56 :=
    close reps18_56 [x60,x25,x16,x33,x8,x18,x1,x11,x21,x23,x41,x3,x13,x30,x38,x7,x34,x47,x0,x2,x4,x12,x14,x31] [867855714288184017300343828267041, 946151871999683390547705184125015, 946133302899024934487334588530739, 946133302615682945515154869076017, 946151799180792224697517284261968, 946151871716341401575525464670291, 867855642035976829395028750123029, 943914841537998500648250018643996, 943914914356889666498437918507024, 943914914073547677526258199052299, 867874283388842473360714423861280, 943914914073547677526258199052300] sub18_56 (by decide +kernel)
  theorem end18_56_2 : Remainder graph18_56.1 s18_56_2 18 reps18_56 := by
    apply split_at [x57]
    have h : ends graph18_56.1 s18_56_2 [x57] = [u18_56_2x0,u18_56_2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_56_2x0,List.forall_mem_cons.mpr ⟨end18_56_2x1,(by simp)⟩⟩
  private theorem end18_56_3x0 : Remainder graph18_56.1 u18_56_3x0 18 reps18_56 :=
    close reps18_56 [x60,x25,x16,x33,x7,x47,x1,x11,x21,x23,x42,x3,x13,x30,x38,x8,x18,x35,x0,x2,x12,x14,x31] [943914841821340489620429738098718, 870092599395428564471859604881426, 943914914356889666498437918507025, 943914914073547677526258199052302, 946151799180792224697517284261963, 870074103113661274261676909150231, 867855642035976829395028750123093, 867855642035976829395028750123092, 870092599678770553444296015740959, 870074030578112097383925420146713, 870074030578112097383925420146714, 943914914073547677526258199052303] sub18_56 (by decide +kernel)
  private theorem end18_56_3x1 : Remainder graph18_56.1 u18_56_3x1 18 reps18_56 :=
    close reps18_56 [x25,x16,x33,x60,x7,x41,x23,x1,x11,x21,x4,x14,x31,x38,x8,x18,x35,x42,x0,x2,x12,x13,x30] [943914914356889666498437918507026, 870092599678770553444296015740958, 943933410638656956708620614238231, 867855714571526006272780239126603, 870092599395428564471859604881425, 870092671930977741349611093884942, 946151799464134213669697003716693, 946151799464134213669697003716692, 943933410921998945680800333692954, 870092671930977741349611093884943, 943933410921998945680800333692953, 943914841821340489620429738098719] sub18_56 (by decide +kernel)
  theorem end18_56_3 : Remainder graph18_56.1 s18_56_3 18 reps18_56 := by
    apply split_at [x56]
    have h : ends graph18_56.1 s18_56_3 [x56] = [u18_56_3x0,u18_56_3x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_56_3x0,List.forall_mem_cons.mpr ⟨end18_56_3x1,(by simp)⟩⟩
  theorem end18_56_4 : Remainder graph18_56.1 s18_56_4 18 reps18_56 :=
    close reps18_56 [x25,x1,x11,x21,x23,x56,x57,x7,x34,x41,x47,x8,x18,x35,x42,x0,x3,x12,x13,x14,x30,x38] [867874283388842473360714423861321, 867855714571526006272780239126571, 943914841537998500648250018643997, 943933410638656956708620614238232, 943914914073547677526258199052301, 867855714571526006272780239126572, 946133230080133768637146688667691, 870074102830319285289240498290701, 946151871716341401575525464670281, 870074103113661274261676909150237, 870092672214319730322047504744472, 946133230080133768637146688667692] sub18_56 (by decide +kernel)
  private theorem end18_56_5x0 : Remainder graph18_56.1 u18_56_5x0 18 reps18_56 :=
    close reps18_56 [x46,x16,x40,x60,x7,x47,x21,x1,x11,x22,x23,x2,x12,x30,x31,x8,x18,x42] [946133302899024934487334588530751, 946133302899024934487334588530752, 943914914356889666498437918507082, 943933483457548122558808514101290, 943914841821340489620429738098762, 943933410921998945680800333692970, 946133230363475757609326408122431, 946133230363475757609326408122432] sub18_56 (by decide +kernel)
  private theorem end18_56_5x1 : Remainder graph18_56.1 u18_56_5x1 18 reps18_56 :=
    close reps18_56 [x60,x16,x33,x40,x7,x34,x23,x1,x11,x21,x22,x48,x4,x14,x31,x8,x18,x42,x0,x2,x3] [946151799180792224697517284261979, 870092671930977741349611093884981, 946133230363475757609326408122433, 946133230080133768637146688667704, 870092599678770553444296015740983, 870074030578112097383925420146777, 870092599678770553444296015740982, 943933410638656956708620614238258, 867855714571526006272780239126538, 946151799180792224697517284261978] sub18_56 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_56_5x2 : Remainder graph18_56.1 u18_56_5x2 18 reps18_56 :=
    close reps18_56 [x60,x16,x33,x40,x7,x34,x24,x1,x11,x21,x22,x53,x5,x15,x32,x8,x18,x42,x0,x2,x3] [946151871716341401575525464670299, 870092599395428564471859604881461, 946133302899024934487334588530753, 946133302615682945515154869076024, 870092672214319730322047504744503, 870074103113661274261676909150297, 870092672214319730322047504744502, 943933483174206133586628794646578, 867855642035976829395028750123018, 946151871716341401575525464670298] sub18_56 (by decide +kernel)
  theorem end18_56_5 : Remainder graph18_56.1 s18_56_5 18 reps18_56 := by
    apply split_at [x56]
    have h : ends graph18_56.1 s18_56_5 [x56] = [u18_56_5x0,u18_56_5x1,u18_56_5x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_56_5x0,List.forall_mem_cons.mpr ⟨end18_56_5x1,List.forall_mem_cons.mpr ⟨end18_56_5x2,(by simp)⟩⟩⟩
  private theorem end18_56_6x0 : Remainder graph18_56.1 u18_56_6x0 18 reps18_56 :=
    close reps18_56 [x23,x11,x22,x7,x8,x0,x3,x4,x33,x34,x35,x12,x31,x56,x16,x40,x46,x18,x42] [867874210853293296482962934857816, 946151871716341401575525464670296, 867874283388842473360714423861336, 946151799180792224697517284261976] sub18_56 (by decide +kernel)
  private theorem end18_56_6x1 : Remainder graph18_56.1 u18_56_6x1 18 reps18_56 :=
    close reps18_56 [x23,x1,x22,x16,x18,x0,x13,x14,x33,x34,x35,x2,x31,x56,x40,x7,x41,x47,x8,x42] [870092599678770553444296015740980, 943933410638656956708620614238260, 870092672214319730322047504744500, 943933483174206133586628794646580] sub18_56 (by decide +kernel)
  private theorem end18_56_6x2 : Remainder graph18_56.1 u18_56_6x2 18 reps18_56 :=
    close reps18_56 [x1,x11,x22,x33,x34,x35,x2,x12,x46,x47,x48,x4,x14,x56,x16,x40,x7,x41,x8,x18] [867874283672184462333150834720856, 946151799464134213669697003716696, 870092671930977741349611093884980, 943933483457548122558808514101300] sub18_56 (by decide +kernel)
  private theorem end18_56_6x3 : Remainder graph18_56.1 u18_56_6x3 18 reps18_56 :=
    close reps18_56 [x1,x11,x22,x33,x34,x35,x2,x12,x51,x52,x53,x5,x15,x56,x16,x40,x7,x41,x8,x18] [867874211136635285455399345717336, 946151871999683390547705184125016, 870092599395428564471859604881460, 943933410921998945680800333692980] sub18_56 (by decide +kernel)
  theorem end18_56_6 : Remainder graph18_56.1 s18_56_6 18 reps18_56 := by
    apply split_at [x21]
    have h : ends graph18_56.1 s18_56_6 [x21] = [u18_56_6x0,u18_56_6x1,u18_56_6x2,u18_56_6x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_56_6x0,List.forall_mem_cons.mpr ⟨end18_56_6x1,List.forall_mem_cons.mpr ⟨end18_56_6x2,List.forall_mem_cons.mpr ⟨end18_56_6x3,(by simp)⟩⟩⟩⟩
  private theorem end18_56_7x0 : Remainder graph18_56.1 u18_56_7x0 18 reps18_56 :=
    close reps18_56 [x23,x1,x21,x33,x40,x46,x18,x0,x12,x13,x14,x60,x7,x34,x41,x47,x8] [867855641752634840422592339263526, 943933410921998945680800333692973, 943933483457548122558808514101293, 867855714288184017300343828267046] sub18_56 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_56_7x1 : Remainder graph18_56.1 u18_56_7x1 18 reps18_56 :=
    close reps18_56 [x23,x1,x11,x16,x40,x46,x34,x2,x12,x30,x31,x60,x7,x41,x8,x18,x42] [943914914356889666498437918507084, 943914914356889666498437918507085, 943914841821340489620429738098765, 943914841821340489620429738098764] sub18_56 (by decide +kernel)
  private theorem end18_56_7x2x0 : Remainder graph18_56.1 u18_56_7x2x0 18 reps18_56 :=
    close reps18_56 [x21,x16,x33,x40,x4,x7,x8,x2,x3,x14,x18,x12,x13,x47,x60,x34,x41] [870092672214319730322047504744485, 946151799180792224697517284261964, 870074103113661274261676909150243, 870074103113661274261676909150242] sub18_56 (by decide +kernel)
  private theorem end18_56_7x2x1 : Remainder graph18_56.1 u18_56_7x2x1 18 reps18_56 :=
    close reps18_56 [x11,x33,x16,x40,x4,x7,x8,x0,x3,x31,x34,x12,x30,x47,x48,x60,x18,x42] [867874283388842473360714423861284, 946151871716341401575525464670285, 867874283388842473360714423861283, 867874210853293296482962934857762] sub18_56 (by decide +kernel)
  private theorem end18_56_7x2x2 : Remainder graph18_56.1 u18_56_7x2x2 18 reps18_56 :=
    close reps18_56 [x11,x51,x16,x33,x4,x7,x8,x0,x2,x47,x48,x14,x31,x52,x53] [867855714288184017300343828267045, 946133230080133768637146688667693, 870092672214319730322047504744487, 870092672214319730322047504744486] sub18_56 (by decide +kernel)
  private theorem end18_56_7x2 : Remainder graph18_56.1 u18_56_7x2 18 reps18_56 := by
    apply split_at [x1]
    have h : ends graph18_56.1 u18_56_7x2 [x1] = [u18_56_7x2x0,u18_56_7x2x1,u18_56_7x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_56_7x2x0,List.forall_mem_cons.mpr ⟨end18_56_7x2x1,List.forall_mem_cons.mpr ⟨end18_56_7x2x2,(by simp)⟩⟩⟩
  private theorem end18_56_7x3x0 : Remainder graph18_56.1 u18_56_7x3x0 18 reps18_56 :=
    close reps18_56 [x21,x16,x33,x40,x5,x7,x8,x2,x3,x15,x18,x12,x13,x52,x60,x34,x41] [870092599678770553444296015740965, 946151871716341401575525464670284, 870074030578112097383925420146723, 870074030578112097383925420146722] sub18_56 (by decide +kernel)
  private theorem end18_56_7x3x1 : Remainder graph18_56.1 u18_56_7x3x1 18 reps18_56 :=
    close reps18_56 [x11,x33,x16,x40,x5,x7,x8,x0,x3,x32,x34,x12,x30,x52,x53,x60,x18,x42] [867874210853293296482962934857764, 946151799180792224697517284261965, 867874210853293296482962934857763, 867874283388842473360714423861282] sub18_56 (by decide +kernel)
  private theorem end18_56_7x3x2 : Remainder graph18_56.1 u18_56_7x3x2 18 reps18_56 :=
    close reps18_56 [x11,x46,x16,x33,x5,x7,x8,x0,x2,x47,x48,x14,x31,x52,x53,x15,x32] [867855641752634840422592339263525, 946133302615682945515154869076013, 870092599678770553444296015740967, 870092599678770553444296015740966] sub18_56 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_56_7x3 : Remainder graph18_56.1 u18_56_7x3 18 reps18_56 := by
    apply split_at [x1]
    have h : ends graph18_56.1 u18_56_7x3 [x1] = [u18_56_7x3x0,u18_56_7x3x1,u18_56_7x3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_56_7x3x0,List.forall_mem_cons.mpr ⟨end18_56_7x3x1,List.forall_mem_cons.mpr ⟨end18_56_7x3x2,(by simp)⟩⟩⟩
  theorem end18_56_7 : Remainder graph18_56.1 s18_56_7 18 reps18_56 := by
    apply split_at [x25]
    have h : ends graph18_56.1 s18_56_7 [x25] = [u18_56_7x0,u18_56_7x1,u18_56_7x2,u18_56_7x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_56_7x0,List.forall_mem_cons.mpr ⟨end18_56_7x1,List.forall_mem_cons.mpr ⟨end18_56_7x2,List.forall_mem_cons.mpr ⟨end18_56_7x3,(by simp)⟩⟩⟩⟩
  private theorem end18_56_8x0 : Remainder graph18_56.1 u18_56_8x0 18 reps18_56 :=
    close reps18_56 [x25,x33,x46,x60,x8,x42,x11,x0,x12,x13,x14,x1,x21,x22,x7,x34,x41,x47,x2,x3,x4,x30,x38] [870092599395428564471859604881487, 870074030294770108411489009287216, 946151871999683390547705184124968, 946151871999683390547705184124969, 870074030294770108411489009287215, 870092599678770553444296015741010, 870092599395428564471859604881486, 870092599678770553444296015741009, 946133230080133768637146688667670, 867874283672184462333150834720768, 870092672214319730322047504744534, 870074030294770108411489009287214] sub18_56 (by decide +kernel)
  private theorem end18_56_8x1 : Remainder graph18_56.1 u18_56_8x1 18 reps18_56 :=
    close reps18_56 [x60,x25,x16,x33,x8,x18,x1,x11,x21,x22,x52,x5,x15,x32,x39,x7,x34,x41,x0,x2,x3,x12,x13,x30] [870092672214319730322047504744535, 943914841821340489620429738098721, 870092599678770553444296015741011, 870092599395428564471859604881488, 870074103113661274261676909150259, 870074030578112097383925420146737, 867855641752634840422592339263516, 943914914073547677526258199052309, 943933410921998945680800333692960, 867855642035976829395028750123020, 867855714571526006272780239126544, 867855642035976829395028750123019] sub18_56 (by decide +kernel)
  theorem end18_56_8 : Remainder graph18_56.1 s18_56_8 18 reps18_56 := by
    apply split_at [x57]
    have h : ends graph18_56.1 s18_56_8 [x57] = [u18_56_8x0,u18_56_8x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_56_8x0,List.forall_mem_cons.mpr ⟨end18_56_8x1,(by simp)⟩⟩
  private theorem end18_56_9x0 : Remainder graph18_56.1 u18_56_9x0 18 reps18_56 :=
    close reps18_56 [x21,x1,x22,x33,x40,x18,x0,x12,x13,x14,x60,x7,x34,x41,x47,x8] [943914841537998500648250018644006, 867874283388842473360714423861293, 867874283672184462333150834720813, 943914841821340489620429738098726] sub18_56 (by decide +kernel)
  private theorem end18_56_9x1x0 : Remainder graph18_56.1 u18_56_9x1x0 18 reps18_56 :=
    close reps18_56 [x22,x16,x40,x46,x2,x7,x8,x3,x4,x12,x18,x13,x14,x34,x60,x41,x47] [946133302899024934487334588530723, 946133302899024934487334588530722, 946151871999683390547705184124965, 870092599395428564471859604881484] sub18_56 (by decide +kernel)
  private theorem end18_56_9x1x1 : Remainder graph18_56.1 u18_56_9x1x1 18 reps18_56 :=
    close reps18_56 [x11,x40,x16,x46,x2,x7,x8,x0,x4,x34,x35,x12,x31,x41,x42] [943914841821340489620429738098725, 870074030294770108411489009287213, 946151871999683390547705184124967, 946151871999683390547705184124966] sub18_56 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_56_9x1x2 : Remainder graph18_56.1 u18_56_9x1x2 18 reps18_56 :=
    close reps18_56 [x11,x46,x16,x40,x2,x7,x8,x0,x3,x31,x34,x35,x12,x47,x14,x38,x60,x18,x42] [943933410921998945680800333692964, 870092599678770553444296015741005, 943933410921998945680800333692963, 943933410638656956708620614238242] sub18_56 (by decide +kernel)
  private theorem end18_56_9x1 : Remainder graph18_56.1 u18_56_9x1 18 reps18_56 := by
    apply split_at [x1]
    have h : ends graph18_56.1 u18_56_9x1 [x1] = [u18_56_9x1x0,u18_56_9x1x1,u18_56_9x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_56_9x1x0,List.forall_mem_cons.mpr ⟨end18_56_9x1x1,List.forall_mem_cons.mpr ⟨end18_56_9x1x2,(by simp)⟩⟩⟩
  private theorem end18_56_9x2x0 : Remainder graph18_56.1 u18_56_9x2x0 18 reps18_56 :=
    close reps18_56 [x21,x16,x33,x46,x3,x7,x8,x2,x4,x13,x18,x12,x14,x41,x60,x34,x47] [946133302615682945515154869076003, 946133302615682945515154869076002, 946151871716341401575525464670245, 870092599678770553444296015741004] sub18_56 (by decide +kernel)
  private theorem end18_56_9x2x1 : Remainder graph18_56.1 u18_56_9x2x1 18 reps18_56 :=
    close reps18_56 [x11,x33,x16,x46,x3,x7,x8,x0,x4,x34,x35,x12,x31,x41,x42,x13,x38] [943914841537998500648250018644005, 870074030578112097383925420146733, 946151871716341401575525464670247, 946151871716341401575525464670246] sub18_56 (by decide +kernel)
  private theorem end18_56_9x2x2 : Remainder graph18_56.1 u18_56_9x2x2 18 reps18_56 :=
    close reps18_56 [x11,x46,x16,x33,x3,x7,x8,x0,x2,x38,x41,x42,x13,x47,x14,x31,x60,x18,x35] [943933410638656956708620614238244, 870092599395428564471859604881485, 943933410638656956708620614238243, 943933410921998945680800333692962] sub18_56 (by decide +kernel)
  private theorem end18_56_9x2 : Remainder graph18_56.1 u18_56_9x2 18 reps18_56 := by
    apply split_at [x1]
    have h : ends graph18_56.1 u18_56_9x2 [x1] = [u18_56_9x2x0,u18_56_9x2x1,u18_56_9x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_56_9x2x0,List.forall_mem_cons.mpr ⟨end18_56_9x2x1,List.forall_mem_cons.mpr ⟨end18_56_9x2x2,(by simp)⟩⟩⟩
  private theorem end18_56_9x3 : Remainder graph18_56.1 u18_56_9x3 18 reps18_56 :=
    close reps18_56 [x21,x1,x11,x16,x33,x40,x47,x4,x14,x31,x38,x60,x7,x34,x41,x8,x18,x35,x42] [867855714571526006272780239126604, 867855714571526006272780239126605, 867855714288184017300343828267085, 867855714288184017300343828267084] sub18_56 (by decide +kernel)
  theorem end18_56_9 : Remainder graph18_56.1 s18_56_9 18 reps18_56 := by
    apply split_at [x25]
    have h : ends graph18_56.1 s18_56_9 [x25] = [u18_56_9x0,u18_56_9x1,u18_56_9x2,u18_56_9x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_56_9x0,List.forall_mem_cons.mpr ⟨end18_56_9x1,List.forall_mem_cons.mpr ⟨end18_56_9x2,List.forall_mem_cons.mpr ⟨end18_56_9x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_56_0 : Remainder graph18_56.1 s18_56_10 18 reps18_56 := by
    apply branch18_56_0
    unfold kids18_56_0
    exact List.forall_mem_cons.mpr ⟨end18_56_0,List.forall_mem_cons.mpr ⟨end18_56_1,List.forall_mem_cons.mpr ⟨end18_56_2,List.forall_mem_cons.mpr ⟨end18_56_3,List.forall_mem_cons.mpr ⟨end18_56_4,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_56_1 : Remainder graph18_56.1 s18_56_11 18 reps18_56 := by
    apply branch18_56_1
    unfold kids18_56_1
    exact List.forall_mem_cons.mpr ⟨end18_56_5,List.forall_mem_cons.mpr ⟨end18_56_6,List.forall_mem_cons.mpr ⟨end18_56_7,(by simp)⟩⟩⟩
  private theorem joined18_56_2 : Remainder graph18_56.1 s18_56_12 18 reps18_56 := by
    apply branch18_56_2
    unfold kids18_56_2
    exact List.forall_mem_cons.mpr ⟨end18_56_8,List.forall_mem_cons.mpr ⟨end18_56_9,(by simp)⟩⟩
  private theorem joined18_56_3 : Remainder graph18_56.1 s18_56_13 18 reps18_56 := by
    apply branch18_56_3
    unfold kids18_56_3
    exact List.forall_mem_cons.mpr ⟨joined18_56_0,List.forall_mem_cons.mpr ⟨joined18_56_1,List.forall_mem_cons.mpr ⟨joined18_56_2,(by simp)⟩⟩⟩
end
theorem checked18_56 : Pack.Checked graph18_56.1 18 reps18_56 :=
  Orchard.Stage.finish joined18_56_3
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_56LL : passes 18 ((reps18_56.take 50).take 25) = true := by decide +kernel
  private theorem good18_56LR : passes 18 ((reps18_56.take 50).drop 25) = true := by decide +kernel
  private theorem good18_56L : passes 18 (reps18_56.take 50) = true := divide 25 good18_56LL good18_56LR
  private theorem good18_56RL : passes 18 ((reps18_56.drop 50).take 25) = true := by decide +kernel
  private theorem good18_56RR : passes 18 ((reps18_56.drop 50).drop 25) = true := by decide +kernel
  private theorem good18_56R : passes 18 (reps18_56.drop 50) = true := divide 25 good18_56RL good18_56RR
  private theorem good18_56 : passes 18 reps18_56 = true := divide 50 good18_56L good18_56R
end
theorem valid18_56 : ∀ k ∈ reps18_56, Packing (Keys.row 18 k) := sound good18_56
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_56 : List Nat := [0x69a58a57947b46839b37834528b27a236167149125089056024013]
def set18_56_0 : List Pair := (Classify.Pack.Term.reps18_56.drop 0).zip [.s 0x4000092106000800812108004e1016100b020900010601020000fa0009036801b40b3a,.s 0x200000006000000010008005a000002280228000000040021080201080068000a0018,.a 0xb2348a256780526715245936490614f61300123412340 0x40060000 6 [0x610140000279b,0xc0000189a],.a 0xb2348a256780527713455619390614f62400123412340 0x40060345 3 [0x141000179b,0x80000189a],.s 0x101000004010400010000000002040201001200090009002e062e,.s 0x120000000a000b004200000000002c24280000010c20020c06012201020502013a0011,.s 0x20000000a0008005a000000010428042800000108000200000120010a006a0018000a,.s 0xa01110000000204040000000001260506000800060102001001020210]
def set18_56_8 : List Pair := (Classify.Pack.Term.reps18_56.drop 8).zip [.s 0xa020600000002000c0000000001260004052202000102050003080101,.a 0xb2438a256780427715344615990613f62300123512350 0x60040354 9 [0x2010140000279b,0x14102c0000289a],.s 0x12030000120000200600060003004228220324004c0906000402900000060002200304,.s 0x60003000a0209007300020063002c06180112003a0204009201020502002200920109,.s 0x44000020090004210000a10002000003001002100206860300000405200218011d,.s 0x600060002000a00a106000161004400140044082e0204010a010605080128213a0112,.s 0x100001001000004000000000000013200000900000402410005002800590a0901320300,.s 0x3000a02800002004a0a00020008420538051801b8044601120028010009b0202a0719]
def set18_56_16 : List Pair := (Classify.Pack.Term.reps18_56.drop 16).zip [.s 0x420005200a0001006020080001112e0418090410000604019001080508036800ac0415,.s 0x908120007002001410006050000380001080304700205102404f401090a5900ac0a05,.s 0x400040006000400020002000002000000020001000001000100ae0137,.s 0x600000000000200020002002000060000002620220000010001000000030200ae0113,.s 0x90800024a00100000010100020100000000120440101601000008005a0136020e,.s 0x300000000000000040006010300020000030000a0000200a001000004000202020114,.s 0x300200022002203000002000000a00404008001000602000200220814,.s 0x2002060004000c01810500014400ac030022000a110281002100342010047801002a02]
def set18_56_24 : List Pair := (Classify.Pack.Term.reps18_56.drop 24).zip [.s 0x200206000400040005000600440008000222000e310100002001022018007901880019,.s 0x28900000003000312000003110a0000009000b60006088011180000091801000800,.s 0x2001830008000100421202000311062400018000220104059210302002007001b00a10,.s 0x30208000000040006010300000000030000b8000208a0030200040a1802020100,.s 0x500000203000000100182000001000100100a0200009a0008000a003801840303,.a 0xb2739a265890816823677143560534f51200132413240 0x80060000 11 [0xe0604c20002459,0xe0801820500000348b],.s 0x4042200a0000a000a01a00400000020b400040020010006850101002c0213,.s 0x100028b00090002004301021200100a0400009200a200640820081800520cb00000001f]
def set18_56_32 : List Pair := (Classify.Pack.Term.reps18_56.drop 32).zip [.s 0x20300080000004900000101050c044800440000055004000010000a015a00260000,.s 0xc0004000000550408005400040400000000000000000400020008025004000039,.s 0x200000000020000050007020000060000010e00a8010603020302000400a8010e0212,.s 0x200000000000000050007020000060000010a00a0010602020202000200a0010a0301,.s 0xf040901040059004005240000000001111211055404090074024904090132022c,.s 0xa00090011002300460806102202000c00001000a2005412040204000411a21014001a,.s 0x2412001030120090000000200000000012100110455042101642041044904340012,.s 0x4b20090100215020080122000000000103105000510009016e024006280006022c]
def set18_56_40 : List Pair := (Classify.Pack.Term.reps18_56.drop 40).zip [.a 0xb2839a2659906178053672356f6140513240123412340 0x80020000 26 [0x341000147b,0xb0c0a0401010003489,0x580000178a],.s 0x3011102000105000400060004000000020803027901600221004008500020019c011c,.a 0xb2348a275680526715466901391435f52400123412340 0xc0020000 34 [0x1f0c096101c410003378,0x28100181000279b,0x14080700000289a],.a 0xb2348a275890815826377145660413f45200123512350 0x80040000 2 [0x145022200d0c030400810005349,0x3020140000269a,0x20200c0000279b],.a 0xb2348a275890814826377164560534f51200132413240 0x180040000 280 [0x3a850113a20177e0c0ba0840253810005359,0x7584008d81000269a,0x1688201b680000279b],.s 0x2000600010004000500000104001a0011027212100005022100660101006800a40331,.a 0xb2349a275890815824367145660412f45300132513250 0x20020000 1 [0x800001379],.s 0x120012020200000004002300140926005e00000800020001140300000a01280407]
def set18_56_48 : List Pair := (Classify.Pack.Term.reps18_56.drop 48).zip [.s 0x30002000103000024000e0512000200110033005006a5020001740109026121040b1f,.s 0x20201080000006100000201050c004a0040000004420002012200500040000a0817,.s 0x22000901012200020700051000000a0860120001420106013201b22006021202380302,.s 0x6000a000000630000006306000066000008080600010201020300000200040114,.s 0x40005000400060000000000000220000402080102010100010134011c,.s 0xa02030209000904450008002010000020056300480140102810560249042808aa002b,.s 0x20000010205010401060104000000000021023100040229006e01010078092c131c,.s 0xc0009000901510110004000000000030000090545042500260209002000241028]
def set18_56_56 : List Pair := (Classify.Pack.Term.reps18_56.drop 56).zip [.s 0x30000000400050006000401000002000000190000001900020001000000b00123,.s 0x1100220a220600080800220022000008b00000080800040600001001020001,.s 0x220000000400240006040000200002000000181400000800001209001000a00003,.s 0x2000800023002006000000001000200606002000100100010000b80001,.s 0x12001102250000010401020000001a00000003047908250021046401180a3101101025,.a 0xb2837a27599061780547f756061234514230132413240 0x20000000 2 [0xc00001389],.s 0x21101000040010002a105000008092204000921081804c00030105006e50010092c0a35,.s 0x4008000100a130192092007e306240a000818010a09140080201400020178099a0403]
def set18_56_64 : List Pair := (Classify.Pack.Term.reps18_56.drop 64).zip [.s 0x8400000a01001409000604080800200000020905040080000000000001098a201e,.a 0xb2839a2756906177358680534f5120614230132413240 0xc0040000 84 [0x18a0080c0961004840004459,0xa080980000247b,0x41804c2000289a],.k,.a 0xb2839a27589081783467f735056012614230132413240 0x60040000 6 [0xc10100000247b,0x10202c1000269a],.s 0x1200120022012300000000050200000006007800560c2401000108000a092209240102,.s 0x204000400240024048600080600000004080200000105000011001010300817,.a 0xb2839a27599061780537f756061234514230132413240 0x40020000 6 [0xc1000147b,0x100000168a],.s 0x10209000d06040041000c01c008020020032102180155061100680018005808980316]
def set18_56_72 : List Pair := (Classify.Pack.Term.reps18_56.drop 72).zip [.a 0xb2839a275990614805347153661245f52300132413240 0x60060000 6 [0xc30202000247b,0x8102c0000268a],.s 0x60001020000040101000c000201200041032022200104001901580059020901b80124,.s 0x6000200000000024a011102140074015c00000100000400200108035200020317,.s 0x50100001100520005090401110800000201061200004000b60122004001200916011c,.s 0x6000300060003002104080061001400760174001201040192050205020322110e020b,.a 0xb2349a285690615805466127371425f53400132413240 0x20000000 1 [0xc00001389,0x80000178b],.s 0x10003100044000008040100020408040241000000450228002200450228186a031b,.a 0xb2349a285790817836457263460514f51200132413240 0x80060000 14 [0x708058202430003359,0x680000169a,0x203000178b]]
def set18_56_80 : List Pair := (Classify.Pack.Term.reps18_56.drop 80).zip [.s 0x120012020100000305022000140826014a00000826022001020202011a0132010b,.s 0x1100100100000008000800000000010001000000000001005c00050031006c0006,.a 0xb2349a285990617805467253461235f51400132413240 0x60060000 1 [0x1010001389,0x240000167a,0x14402c3000278b],.s 0x200000200020200000202020002000c0134006a006001000002000800a0006a01320608,.s 0x122006000030204000001201000007600000004014600040122124001320230021f,.s 0x5000500040400000000540008000100000c0100010000017800000001015a0027,.s 0x600020000000100000042020001620000080800040022010601080040000a0218,.s 0x120010002000050000080400220002000004430004020108020a010100016e011c]
def set18_56_88 : List Pair := (Classify.Pack.Term.reps18_56.drop 88).zip [.s 0x40005000400060000000000000220000402080102010100010134011c,.s 0xa00010200020100040102010420000041002002280101201000580059001909b60c33,.a 0xb2738a285690613804677153461423f45200123512350 0x20020000 1 [0x3080c0000249b,0x820001589],.s 0x1000104000900030461000a012a008a0400030002b1064100b0012e066404310012063b,.s 0xc1120a000300401200000314281122081a00b00006048011180000001a01060805,.a 0xb2738a28579081584567f714046023612350132513250 0x40000000 2 [0x1400001379,0xc0000149b],.s 0x220000000400240006040001200000000200181200000800001409001000b8090a,.s 0x80020004000000040000009010c00000000120004000608220804000a014a011c0006]
def set18_56_96 : List Pair := (Classify.Pack.Term.reps18_56.drop 96).zip [.s 0x180001100810c0001000012000009000000040000b109080028002001000808,.s 0x3000003020200020200000200240024017a001801440008000400040088011a0302,.s 0x2000400004000000050000004000241200000000111204000900020008007800000812,.s 0x500000000000000050000000600300000000002100014021001020001010001200102,.s 0xa00000a060000400012028200220022081a00640104040801000202000a112e0206]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_56_0 : good 18 openCases18_56 set18_56_0 = true := by decide +kernel
  private theorem pass18_56_8 : good 18 openCases18_56 set18_56_8 = true := by decide +kernel
  private theorem pass18_56_16 : good 18 openCases18_56 set18_56_16 = true := by decide +kernel
  private theorem pass18_56_24 : good 18 openCases18_56 set18_56_24 = true := by decide +kernel
  private theorem pass18_56_32 : good 18 openCases18_56 set18_56_32 = true := by decide +kernel
  private theorem pass18_56_40 : good 18 openCases18_56 set18_56_40 = true := by decide +kernel
  private theorem pass18_56_48 : good 18 openCases18_56 set18_56_48 = true := by decide +kernel
  private theorem pass18_56_56 : good 18 openCases18_56 set18_56_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_56_64 : good 18 openCases18_56 set18_56_64 = true := by decide +kernel
  private theorem pass18_56_72 : good 18 openCases18_56 set18_56_72 = true := by decide +kernel
  private theorem pass18_56_80 : good 18 openCases18_56 set18_56_80 = true := by decide +kernel
  private theorem pass18_56_88 : good 18 openCases18_56 set18_56_88 = true := by decide +kernel
  private theorem pass18_56_96 : good 18 openCases18_56 set18_56_96 = true := by decide +kernel
end
def table18_56 := set18_56_0 ++ set18_56_8 ++ set18_56_16 ++ set18_56_24 ++ set18_56_32 ++ set18_56_40 ++ set18_56_48 ++ set18_56_56 ++ set18_56_64 ++ set18_56_72 ++ set18_56_80 ++ set18_56_88 ++ set18_56_96
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_56 : Eliminate 18 Classify.Pack.Term.reps18_56 openCases18_56 := by
  exact Audit.Short.finish table18_56 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_56_0 pass18_56_8) pass18_56_16) pass18_56_24) pass18_56_32) pass18_56_40) pass18_56_48) pass18_56_56) pass18_56_64) pass18_56_72) pass18_56_80) pass18_56_88) pass18_56_96) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_56 : List Nat := []
theorem final18_56 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_56 retained18_56 :=
  finish18 _ _ _ screened18_56 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_57 : Certificate := ([(0,7),(0,10),(0,11),(1,8),(2,9),(3,10),(4,10),(5,11),(6,11),(7,10),(7,11),(10,11)],[0,7,10,11,3,4,5,6,1,8,2,9],5264700,128)
end Orchard.Orbit
namespace Orchard.Stage
def s18_57_0 : List Triple := Classify.Keys.row 6 0x19a28a56a14b23b89b
def s18_57_1 : List Triple := Classify.Keys.row 6 0x19a28a56a12b34b89b
def s18_57_2 : List Triple := Classify.Keys.row 6 0x19a26a58a14b28b39b
def s18_57_3 : List Triple := Classify.Keys.row 6 0x19a26a58a14b23b89b
def s18_57_4 : List Triple := Classify.Keys.row 6 0x19a26a58a12b34b89b
def s18_57_5 : List Triple := Classify.Keys.row 3 0x19a28a56a
def s18_57_6 : List Triple := Classify.Keys.row 3 0x19a26a58a
def s18_57_7 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_57_0 : List (List Triple) := [s18_57_0,s18_57_1]
private def maps18_57_0 : List Nat := [943488990163995489602803415236609,943794833890322679337322752770048,943794834173664668309502472224768,946151871716341401575525464670208,945846027990014211841006127136768]
def kids18_57_1 : List (List Triple) := [s18_57_2,s18_57_3,s18_57_4]
private def maps18_57_1 : List Nat := [943488990163995489602803415236610,943497656027580194465564762308609,943497655744238205493385042853889,946151871716341401575525464670209,946151871716341401575525464670208,946143206419440674657123556507649,943488990163995489602803415236608]
def kids18_57_2 : List (List Triple) := [s18_57_5,s18_57_6]
private def maps18_57_2 : List Nat := [943933483457548122558808514101248,943933483457548122558808514101249,943933410921998945680800333692929,946013222715799936298399142248449,945854693853598916703767474208769,946013150180250759420390961840129,945854766389148093581775654617089,946151799464134213669697003716609,943488990163995489602803415236609,943488990163995489602803415236608]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_57_0 : allSteps graph18_57.1 kids18_57_0 (starPaths graph18_57.1 s18_57_5 0xa9876543210b 6) maps18_57_0 = true := by decide +kernel
  theorem branch18_57_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_57_0, Remainder graph18_57.1 B m keys) :
      Remainder graph18_57.1 s18_57_5 m keys :=
    reduce 0xa9876543210b 6 maps18_57_0 pass18_57_0 h
  private theorem pass18_57_1 : allSteps graph18_57.1 kids18_57_1 (starPaths graph18_57.1 s18_57_6 0xa9876543210b 6) maps18_57_1 = true := by decide +kernel
  theorem branch18_57_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_57_1, Remainder graph18_57.1 B m keys) :
      Remainder graph18_57.1 s18_57_6 m keys :=
    reduce 0xa9876543210b 6 maps18_57_1 pass18_57_1 h
  private theorem pass18_57_2 : allSteps graph18_57.1 kids18_57_2 (starPaths graph18_57.1 s18_57_7 0xb9876543210a 6) maps18_57_2 = true := by decide +kernel
  theorem branch18_57_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_57_2, Remainder graph18_57.1 B m keys) :
      Remainder graph18_57.1 s18_57_7 m keys :=
    reduce 0xb9876543210a 6 maps18_57_2 pass18_57_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_57 : List Nat := [0x89a56a48b47937835934626825723b19b16714512a069058024013,0x89a56a47946837835934b28b25723619b16714512a069058024013,0x89a57856a47936835934b28b24623719b16714512a069048025013,0x89a56a47845937936834b28b26723519b15714612a069058024013,0x89a67856a45937935834b28b24723619b15714612a069048025013,0x89a56846745939b37828b26a25723417915a14b136069048035012,0x89a57847945636835934b28b26a23719b16715a124069048025013,0x89a67857945638b34926a25824b23719b15a147136069048035012,0x89a57847945639b36828b26725a23416a15914b137069048035012,0x89a56746845938b37927825a24b23619b16a147135069058034012,0x89a56846745938b37927825a24b23619b16a157134069048035012,0x89a56748b45937936827825a24623b19b16a147135069058034012,0x59a56848b47937836928a26724523b19b16a157134089046035012,0x67859a47945838b36928a25624b23719b16a157134089046035012,0x67859a46945838b37928a25724b23619b16a147135089056034012,0x67859a48945638b37928a25724b23619b16a147135069058034012,0x78959a56846738b34928a25724b23619b16a145137069048035012,0x89b68a57845937934626725a24b23819a15614713b069048035012,0x89b68a47945637835926725a24823b19a15714b136069058034012,0x89b56a47845937936828a25724623b19a16714b135069058034012,0x89b56a47946837835928a26724523b19a15714b136069058034012,0x68a58947945639b37828b26725a23419a15714b136069048035012]
theorem sub18_57 : reps18_57 ⊆ reps18_57 := fun _ h => h
private def u18_57_0x0 := Classify.Keys.row 7 0x19a28a56a14b23b89b012
private def u18_57_0x1 := Classify.Keys.row 7 0x19a28a56a14b23b89b125
private def u18_57_0x2 := Classify.Keys.row 7 0x19a28a56a14b23b89b126
private def u18_57_0x3 := Classify.Keys.row 7 0x19a28a56a14b23b89b127
private def u18_57_1x0 := Classify.Keys.row 7 0x19a28a56a12b34b89b013
private def u18_57_1x1 := Classify.Keys.row 7 0x19a28a56a12b34b89b014
private def u18_57_1x2 := Classify.Keys.row 7 0x19a28a56a12b34b89b015
private def u18_57_1x3 := Classify.Keys.row 7 0x19a28a56a12b34b89b016
private def u18_57_2x0 := Classify.Keys.row 7 0x19a26a58a14b28b39b012
private def u18_57_2x1 := Classify.Keys.row 7 0x19a26a58a14b28b39b123
private def u18_57_2x2 := Classify.Keys.row 7 0x19a26a58a14b28b39b125
private def u18_57_2x3 := Classify.Keys.row 7 0x19a26a58a14b28b39b127
private def u18_57_3x0 := Classify.Keys.row 7 0x19a26a58a14b23b89b012
private def u18_57_3x1 := Classify.Keys.row 7 0x19a26a58a14b23b89b125
private def u18_57_3x2 := Classify.Keys.row 7 0x19a26a58a14b23b89b127
private def u18_57_4x0 := Classify.Keys.row 7 0x19a26a58a12b34b89b013
private def u18_57_4x1 := Classify.Keys.row 7 0x19a26a58a12b34b89b014
private def u18_57_4x2 := Classify.Keys.row 7 0x19a26a58a12b34b89b015
private def u18_57_4x3 := Classify.Keys.row 7 0x19a26a58a12b34b89b016
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_57_0x0 : Remainder graph18_57.1 u18_57_0x0 18 reps18_57 :=
    close reps18_57 [x14,x12,x15,x22,x23,x24,x7,x8,x2,x3,x4,x34,x41,x47,x52,x35,x42] [946151871999683390547705184124947, 946151799464134213669697003716628, 946151871999683390547705184124948, 946151799464134213669697003716627] sub18_57 (by decide +kernel)
  private theorem end18_57_0x1 : Remainder graph18_57.1 u18_57_0x1 18 reps18_57 :=
    close reps18_57 [x0,x12,x15,x1,x22,x24,x47,x48,x4,x31,x38,x7,x34,x41,x52,x8,x35,x42] [943636305028121667131409195859968, 869795494068235256478366486233094, 870092599395428564471859604881414, 946013150180250759420390961840128] sub18_57 (by decide +kernel)
  private theorem end18_57_0x2 : Remainder graph18_57.1 u18_57_0x2 18 reps18_57 :=
    close reps18_57 [x0,x12,x14,x1,x22,x23,x52,x53,x5,x32,x39,x7,x34,x41,x47,x8,x35,x42] [943636377563670844009417376268288, 869795566603784433356117975236614, 870092671930977741349611093884934, 946013222715799936298399142248448] sub18_57 (by decide +kernel)
  private theorem end18_57_0x3 : Remainder graph18_57.1 u18_57_0x3 18 reps18_57 :=
    close reps18_57 [x14,x0,x12,x1,x22,x23,x56,x57,x33,x40,x46,x7,x34,x41,x47,x8,x35,x42] [946143206419440674657123556507668, 946143133883891497779115376099347, 946143206419440674657123556507667, 946143133883891497779115376099348] sub18_57 (by decide +kernel)
  theorem end18_57_0 : Remainder graph18_57.1 s18_57_0 18 reps18_57 := by
    apply split_at [x11]
    have h : ends graph18_57.1 s18_57_0 [x11] = [u18_57_0x0,u18_57_0x1,u18_57_0x2,u18_57_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_57_0x0,List.forall_mem_cons.mpr ⟨end18_57_0x1,List.forall_mem_cons.mpr ⟨end18_57_0x2,List.forall_mem_cons.mpr ⟨end18_57_0x3,(by simp)⟩⟩⟩⟩
  private theorem end18_57_1x0 : Remainder graph18_57.1 u18_57_1x0 18 reps18_57 :=
    close reps18_57 [x14,x13,x15,x1,x7,x8,x21,x22,x23,x24,x34,x35,x41,x47,x52,x42,x48,x53] [867735634388301008083844792844291, 867735561852751831206093303840769, 943933410921998945680800333692932, 943933410921998945680800333692931, 943933483457548122558808514101250, 943933483457548122558808514101249, 867735634388301008083844792844289, 867735561852751831206093303840771, 943933410921998945680800333692930, 943933410921998945680800333692929, 943933483457548122558808514101252, 943933483457548122558808514101251] sub18_57 (by decide +kernel)
  private theorem end18_57_1x1 : Remainder graph18_57.1 u18_57_1x1 18 reps18_57 :=
    close reps18_57 [x14,x12,x15,x1,x7,x8,x22,x21,x23,x24,x41,x42,x34,x47,x52,x35,x48,x53] [867735634104959019111408381984771, 867735561569409842233656892981249, 943933410638656956708620614238212, 943933410638656956708620614238211, 943933483174206133586628794646530, 943933483174206133586628794646529, 867735634104959019111408381984769, 867735561569409842233656892981251, 943933410638656956708620614238210, 943933410638656956708620614238209, 943933483174206133586628794646532, 943933483174206133586628794646531] sub18_57 (by decide +kernel)
  private theorem end18_57_1x2 : Remainder graph18_57.1 u18_57_1x2 18 reps18_57 :=
    close reps18_57 [x12,x13,x1,x7,x8,x23,x21,x22,x24,x47,x48,x34,x41,x52,x35,x42,x53] [945716044569715455065743321202689, 945716044569715455065743321202690, 945716044286373466093563601747971, 945716044286373466093563601747972, 870092672214319730322047504744449, 870092671930977741349611093884931, 945716044569715455065743321202691, 945716044569715455065743321202692, 945716044286373466093563601747969, 945716044286373466093563601747970, 870092672214319730322047504744451, 870092671930977741349611093884929] sub18_57 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_57_1x3 : Remainder graph18_57.1 u18_57_1x3 18 reps18_57 :=
    close reps18_57 [x12,x13,x1,x7,x8,x24,x21,x22,x23,x52,x53,x34,x41,x47,x35,x42,x48] [945716117105264631943751501611009, 945716117105264631943751501611010, 945716116821922642971571782156291, 945716116821922642971571782156292, 870092599678770553444296015740929, 870092599395428564471859604881411, 945716117105264631943751501611011, 945716117105264631943751501611012, 945716116821922642971571782156289, 945716116821922642971571782156290, 870092599678770553444296015740931, 870092599395428564471859604881409] sub18_57 (by decide +kernel)
  theorem end18_57_1 : Remainder graph18_57.1 s18_57_1 18 reps18_57 := by
    apply split_at [x0]
    have h : ends graph18_57.1 s18_57_1 [x0] = [u18_57_1x0,u18_57_1x1,u18_57_1x2,u18_57_1x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_57_1x0,List.forall_mem_cons.mpr ⟨end18_57_1x1,List.forall_mem_cons.mpr ⟨end18_57_1x2,List.forall_mem_cons.mpr ⟨end18_57_1x3,(by simp)⟩⟩⟩⟩
  private theorem end18_57_2x0 : Remainder graph18_57.1 u18_57_2x0 18 reps18_57 :=
    close reps18_57 [x12,x14,x15,x21,x22,x23,x7,x8,x2,x3,x4,x60,x34,x41,x52,x42,x48,x53,x30,x38,x39] [946151799464134213669697003716629, 945854766105806104609595935162380, 870092672214319730322047504744463, 870092672214319730322047504744462, 945854766389148093581775654617103, 945854766389148093581775654617102, 945854766389148093581775654617104, 943794761354773502459314572361741, 943786095774530786568732944744464, 945854766389148093581775654617101, 869795566320442444383681564377109, 943794761638115491431494291816460] sub18_57 (by decide +kernel)
  private theorem end18_57_2x1 : Remainder graph18_57.1 u18_57_2x1 18 reps18_57 :=
    close reps18_57 [x0,x14,x15,x1,x22,x23,x34,x2,x30,x31,x32,x60,x7,x41,x52,x8,x42,x48,x53] [943786095774530786568732944744463, 867735561852751831206093303840789, 867726896272509115315511676223509, 943794761354773502459314572361743] sub18_57 (by decide +kernel)
  private theorem end18_57_2x2 : Remainder graph18_57.1 u18_57_2x2 18 reps18_57 :=
    close reps18_57 [x0,x12,x15,x1,x21,x22,x48,x4,x31,x38,x45,x60,x7,x34,x41,x52,x42] [943489062699544666480811595644949, 867438455958874545267727363473423, 867429790378631829377145735856143, 943497728279787382371393223262229] sub18_57 (by decide +kernel)
  private theorem end18_57_2x3 : Remainder graph18_57.1 u18_57_2x3 18 reps18_57 :=
    close reps18_57 [x0,x12,x14,x1,x21,x22,x56,x57,x33,x40,x46,x60,x7,x34,x41,x8,x42,x48,x3,x30,x38] [869786900740199728493099936759829, 943786096057872775540912664199180, 943794761354773502459314572361744, 945846100808905377691194026999821, 945846100808905377691194026999824, 943786095774530786568732944744461, 945846100808905377691194026999823, 945846100808905377691194026999822, 870084006634077014431465877127183, 870084006634077014431465877127182, 946143133883891497779115376099349, 945846100525563388719014307545100] sub18_57 (by decide +kernel)
  theorem end18_57_2 : Remainder graph18_57.1 s18_57_2 18 reps18_57 := by
    apply split_at [x11]
    have h : ends graph18_57.1 s18_57_2 [x11] = [u18_57_2x0,u18_57_2x1,u18_57_2x2,u18_57_2x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_57_2x0,List.forall_mem_cons.mpr ⟨end18_57_2x1,List.forall_mem_cons.mpr ⟨end18_57_2x2,List.forall_mem_cons.mpr ⟨end18_57_2x3,(by simp)⟩⟩⟩⟩
  private theorem end18_57_3x0 : Remainder graph18_57.1 u18_57_3x0 18 reps18_57 :=
    close reps18_57 [x26,x12,x14,x15,x22,x23,x7,x8,x2,x3,x4,x34,x41,x52,x35,x42,x48,x53,x30,x38,x39] [870092671930977741349611093884935, 946151799464134213669697003716626, 946151799180792224697517284261905, 869795566320442444383681564377096, 946004484316666054557629614768137, 946004484600008043529809334222859, 870092599678770553444296015740939, 945707378706130750202981974130693, 869795566603784433356117975236613, 946004484316666054557629614768138] sub18_57 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_57_3x1 : Remainder graph18_57.1 u18_57_3x1 18 reps18_57 :=
    close reps18_57 [x0,x12,x15,x26,x1,x22,x48,x4,x31,x38,x45,x7,x34,x41,x52,x8,x35,x42,x53] [946013222432457947326219422793735, 869953950394887099194989973864466, 945707451241679927080990154539016, 869945357350193560182159835250705, 869954022930436276072741462867985, 945716116821922642971571782156296, 869945284814644383304408346247186, 946004556852215231435637795176455] sub18_57 (by decide +kernel)
  private theorem end18_57_3x2 : Remainder graph18_57.1 u18_57_3x2 18 reps18_57 :=
    close reps18_57 [x26,x0,x12,x14,x1,x22,x56,x57,x33,x40,x46,x7,x34,x41,x8,x35,x42,x48,x2,x3,x30,x38] [869786901023541717465536347619333, 946013149896908770448211242385418, 870083934098527837553714388123659, 945716044286373466093563601747973, 946013149896908770448211242385417, 946013150180250759420390961840139, 946143133600549508806935656644625, 869786900740199728493099936759816, 870084006350735025459029466267655, 946143133883891497779115376099346] sub18_57 (by decide +kernel)
  theorem end18_57_3 : Remainder graph18_57.1 s18_57_3 18 reps18_57 := by
    apply split_at [x11]
    have h : ends graph18_57.1 s18_57_3 [x11] = [u18_57_3x0,u18_57_3x1,u18_57_3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_57_3x0,List.forall_mem_cons.mpr ⟨end18_57_3x1,List.forall_mem_cons.mpr ⟨end18_57_3x2,(by simp)⟩⟩⟩
  private theorem end18_57_4x0 : Remainder graph18_57.1 u18_57_4x0 18 reps18_57 :=
    close reps18_57 [x13,x14,x15,x1,x7,x8,x3,x4,x21,x26,x22,x23,x34,x35,x31,x32,x41,x52,x42,x48,x53] [867438528494423722145478852476928, 869656917036558982745657411371028, 946013222432457947326219422793734, 869656917036558982745657411371027] sub18_57 (by decide +kernel)
  private theorem end18_57_4x1 : Remainder graph18_57.1 u18_57_4x1 18 reps18_57 :=
    close reps18_57 [x12,x14,x15,x1,x7,x8,x2,x4,x22,x26,x21,x23,x41,x42,x38,x39,x34,x52,x35,x48,x53] [867438528777765711117915263336448, 869656917319900971718093822230548, 946013222715799936298399142248454, 869656917319900971718093822230547] sub18_57 (by decide +kernel)
  private theorem end18_57_4x2 : Remainder graph18_57.1 u18_57_4x2 18 reps18_57 :=
    close reps18_57 [x12,x13,x1,x7,x8,x2,x3,x23,x26,x21,x22,x48,x31,x38,x45,x34,x41,x35,x42,x53] [945716044569715455065743321202694, 869648251739658255827512194613267, 869648251456316266855075783753747, 945716044286373466093563601747974] sub18_57 (by decide +kernel)
  private theorem end18_57_4x3 : Remainder graph18_57.1 u18_57_4x3 18 reps18_57 :=
    close reps18_57 [x12,x13,x1,x7,x8,x2,x3,x26,x21,x22,x52,x53,x32,x39,x45,x35,x42,x48] [869648251739658255827512194613268, 870092599678770553444296015740928, 869648251456316266855075783753748, 870092599395428564471859604881408] sub18_57 (by decide +kernel)
  theorem end18_57_4 : Remainder graph18_57.1 s18_57_4 18 reps18_57 := by
    apply split_at [x0]
    have h : ends graph18_57.1 s18_57_4 [x0] = [u18_57_4x0,u18_57_4x1,u18_57_4x2,u18_57_4x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_57_4x0,List.forall_mem_cons.mpr ⟨end18_57_4x1,List.forall_mem_cons.mpr ⟨end18_57_4x2,List.forall_mem_cons.mpr ⟨end18_57_4x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_57_0 : Remainder graph18_57.1 s18_57_5 18 reps18_57 := by
    apply branch18_57_0
    unfold kids18_57_0
    exact List.forall_mem_cons.mpr ⟨end18_57_0,List.forall_mem_cons.mpr ⟨end18_57_1,(by simp)⟩⟩
  private theorem joined18_57_1 : Remainder graph18_57.1 s18_57_6 18 reps18_57 := by
    apply branch18_57_1
    unfold kids18_57_1
    exact List.forall_mem_cons.mpr ⟨end18_57_2,List.forall_mem_cons.mpr ⟨end18_57_3,List.forall_mem_cons.mpr ⟨end18_57_4,(by simp)⟩⟩⟩
  private theorem joined18_57_2 : Remainder graph18_57.1 s18_57_7 18 reps18_57 := by
    apply branch18_57_2
    unfold kids18_57_2
    exact List.forall_mem_cons.mpr ⟨joined18_57_0,List.forall_mem_cons.mpr ⟨joined18_57_1,(by simp)⟩⟩
end
theorem checked18_57 : Pack.Checked graph18_57.1 18 reps18_57 :=
  Orchard.Stage.finish joined18_57_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_57 : passes 18 reps18_57 = true := by decide +kernel
theorem valid18_57 : ∀ k ∈ reps18_57, Packing (Keys.row 18 k) := sound good18_57
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_57 : List Nat := [0x89a57856a47936835934b28b24623719b16714512a069048025013,0x67859a47945838b36928a25624b23719b16a157134089046035012]
def set18_57_0 : List Pair := (Classify.Pack.Term.reps18_57.drop 0).zip [.s 0x204000c0204011202080329000000000105020800000019030909260023,.a 0xb1928a1256906358053771625f6230f51400132413240 0x408534ba 1 [0x5041610281080334b,0xc20a840b0c26182c10405468,0x6102c20002479,0xa002c1040289a],.k,.s 0x2000200000005001000000040004103000205030100040029240002080060010020af,.s 0x5000000050004000c00660020030003010403004002050105002400040000000a0285,.s 0x11000002012012000301000002000804080034042221200002010200120510002802dc,.s 0x100020c00490100040600000000050102200000041904090d0000110018016a040e,.s 0x10002000101000401030001010000000102001a0046004201200340005400b20222048c]
def set18_57_8 : List Pair := (Classify.Pack.Term.reps18_57.drop 8).zip [.s 0x300200012008202000002000001a80000040401000002060200800022011d,.s 0x30002000100010001000c000001000106000600000100011e0000010001be0003,.s 0x301000100000001030200002a00200102010000400020010801840010008a000c03da,.s 0x1000b0180000200030106000000020142050600000112003e0008041200ba290d,.s 0x30003020301020103000300040002007e0062010200080132009c00a40100010822dd,.k,.s 0x200020000030000010301000a012401000058000601000122001a000a005800880607,.s 0x900080041000300000002000000020140000205020000007200020402013204d5]
def set18_57_16 : List Pair := (Classify.Pack.Term.reps18_57.drop 16).zip [.s 0x300120143000000050102090800300300002400060020001200300906020a01141154,.s 0x300030202030043000700200000050a00400074044801300206004002460018000e0081,.s 0x50109000800430008042100000400090220020042060001200042000a004a02ae0093,.s 0xa01020011020100000500003a0000000003000000003a030a040a01220604,.s 0x1201020009020100000500003a0000000003000000003a040a030a01140602,.a 0xb1428a192590647804377152661345f42300123512350 0x40040000 7 [0x2080808180000339b,0x820001589]]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_57_0 : good 18 openCases18_57 set18_57_0 = true := by decide +kernel
  private theorem pass18_57_8 : good 18 openCases18_57 set18_57_8 = true := by decide +kernel
  private theorem pass18_57_16 : good 18 openCases18_57 set18_57_16 = true := by decide +kernel
end
def table18_57 := set18_57_0 ++ set18_57_8 ++ set18_57_16
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_57 : Eliminate 18 Classify.Pack.Term.reps18_57 openCases18_57 := by
  exact Audit.Short.finish table18_57 (Audit.Short.merge (Audit.Short.merge pass18_57_0 pass18_57_8) pass18_57_16) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_57 : List Nat := [0x89a57856a47936835934b28b24623719b16714512a069048025013]
theorem final18_57 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_57 retained18_57 :=
  finish18 _ _ _ screened18_57 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_58 : Certificate := ([(0,7),(0,10),(0,11),(1,8),(2,9),(3,11),(4,11),(5,11),(6,11),(7,10),(7,11),(10,11)],[11,0,7,10,1,8,2,9,3,4,5,6],5776044,1152)
end Orchard.Orbit
namespace Orchard.Stage
def s18_58_0 : List Triple := Classify.Keys.row 6 0x19b28b016025039048
def s18_58_1 : List Triple := Classify.Keys.row 6 0x19b28b016025034089
def s18_58_2 : List Triple := Classify.Keys.row 6 0x19b28b012036045089
def s18_58_3 : List Triple := Classify.Keys.row 2 0x19b28b
def s18_58_4 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_58_0 : List (List Triple) := [s18_58_0,s18_58_1,s18_58_2]
private def maps18_58_0 : List Nat := [946151790397190566559704389255170,943794761638115491431494291816449,943794834173664668309502472224769,946151799464134213669697003716610,943794752571171844321501677355009,943794829640192844754626960949249,928289398589947628866370068021250,943794680035622667443735088857089,943794684569094490998852192043009,943794751721145877404690728091649,943794679185596700526924139593729,943794670118653053417188216537089,943794829073508866810252422545409,943794684002410513054477653639169,943794670401995042389624627396609,946151707944671775655390928437249,946151635409122598777639439433728,946151707944671775655390928437248,946151717011615422765126851493889,946151639942594422332514950709248,946151717011615422765126851493888,946151789547164599642893439991809,946151785013692776088033028210688,946151789547164599642893439991808,946151708228013764627827339296769,946151635692464587750075850293248,946151708228013764627827339296768,946151717861641389681937800757249,946151640509278400277146180517888,946151717861641389681937800757248,946151790397190566559704389255169,946151785580376754032664258019328,946151790397190566559704389255168,946151721828429235292680365539329,946151644759408234860068464754688,946151721828429235292680365539328,946151722395113213237054903943169,946151645042750223832263283703808,946151722395113213237054903943168,946151799464134213669697003716609,946151799180792224697517284261888,946151799464134213669697003716608,946151866899527589048455134445569,946151862366055765493594722664448,946151866899527589048455134445568,946151867466211566992829672849409,946151862649397754465789541613568,946151867466211566992829672849408,930646600187635977024450624749569,946151871716341401575525464670208,928289398589947628866370068021248]
def kids18_58_1 : List (List Triple) := [s18_58_3]
private def maps18_58_1 : List Nat := [943933483457548122558808514101248,892791467963485340229838249033728]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_58_0LL : allSteps graph18_58.1 kids18_58_0 (List.take 12 (List.take 25 (starPaths graph18_58.1 s18_58_3 0xba9876543210 8))) (List.take 12 (List.take 25 maps18_58_0)) = true := by decide +kernel
  private theorem pass18_58_0LR : allSteps graph18_58.1 kids18_58_0 (List.drop 12 (List.take 25 (starPaths graph18_58.1 s18_58_3 0xba9876543210 8))) (List.drop 12 (List.take 25 maps18_58_0)) = true := by decide +kernel
  private theorem pass18_58_0L : allSteps graph18_58.1 kids18_58_0 (List.take 25 (starPaths graph18_58.1 s18_58_3 0xba9876543210 8)) (List.take 25 maps18_58_0) = true := divide 12 pass18_58_0LL pass18_58_0LR
  private theorem pass18_58_0RL : allSteps graph18_58.1 kids18_58_0 (List.take 13 (List.drop 25 (starPaths graph18_58.1 s18_58_3 0xba9876543210 8))) (List.take 13 (List.drop 25 maps18_58_0)) = true := by decide +kernel
  private theorem pass18_58_0RR : allSteps graph18_58.1 kids18_58_0 (List.drop 13 (List.drop 25 (starPaths graph18_58.1 s18_58_3 0xba9876543210 8))) (List.drop 13 (List.drop 25 maps18_58_0)) = true := by decide +kernel
  private theorem pass18_58_0R : allSteps graph18_58.1 kids18_58_0 (List.drop 25 (starPaths graph18_58.1 s18_58_3 0xba9876543210 8)) (List.drop 25 maps18_58_0) = true := divide 13 pass18_58_0RL pass18_58_0RR
  private theorem pass18_58_0 : allSteps graph18_58.1 kids18_58_0 (starPaths graph18_58.1 s18_58_3 0xba9876543210 8) maps18_58_0 = true := divide 25 pass18_58_0L pass18_58_0R
  theorem branch18_58_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_58_0, Remainder graph18_58.1 B m keys) :
      Remainder graph18_58.1 s18_58_3 m keys :=
    reduce 0xba9876543210 8 maps18_58_0 pass18_58_0 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_58_1 : allSteps graph18_58.1 kids18_58_1 (starPaths graph18_58.1 s18_58_4 0xa9876543210b 4) maps18_58_1 = true := by decide +kernel
  theorem branch18_58_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_58_1, Remainder graph18_58.1 B m keys) :
      Remainder graph18_58.1 s18_58_4 m keys :=
    reduce 0xa9876543210b 4 maps18_58_1 pass18_58_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_58 : List Nat := [0x67957848a45939a36828b25a24623719b16a147135089056034012,0x78956748a45939a36828b25a24623719b16a147135069058034012,0x67958a46845939a37828b25724a23619b16a147135089056034012,0x67859a46945838a37928b25724a23619b16a147135089056034012,0x67859a48945638a37928b25724a23619b16a147135069058034012,0x68a57948945639a37828b26724a23519b15a147136069058034012]
theorem sub18_58 : reps18_58 ⊆ reps18_58 := fun _ h => h
private def u18_58_0x0 := Classify.Keys.row 7 0x19b28b016025039048123
private def u18_58_0x1 := Classify.Keys.row 7 0x19b28b016025039048124
private def u18_58_0x2 := Classify.Keys.row 7 0x19b28b016025039048127
private def u18_58_0x3 := Classify.Keys.row 7 0x19b28b01602503904812a
private def u18_58_2x0 := Classify.Keys.row 7 0x19b28b012036045089134
private def u18_58_2x1 := Classify.Keys.row 7 0x19b28b012036045089135
private def u18_58_2x2 := Classify.Keys.row 7 0x19b28b012036045089137
private def u18_58_2x3 := Classify.Keys.row 7 0x19b28b01203604508913a
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_58_0x0 : Remainder graph18_58.1 u18_58_0x0 18 reps18_58 :=
    close reps18_58 [x16,x13,x14,x22,x24,x25,x34,x30,x31,x32,x33,x60,x47,x52,x42,x48,x53] [892795191417217112437234749308932, 943488976563580018937950388994053, 892795331954843642637635723624453, 943488836025953488737549414678532] sub18_58 (by decide +kernel)
  private theorem end18_58_0x1 : Remainder graph18_58.1 u18_58_0x1 18 reps18_58 :=
    close reps18_58 [x16,x12,x14,x21,x24,x25,x42,x30,x38,x39,x40,x60,x34,x47,x52,x56,x48] [893092291927596607903415945822213, 943786158959794327364810383147012, 893092514351057951064495717777412, 943785936536332984203730611191813] sub18_58 (by decide +kernel)
  private theorem end18_58_0x2 : Remainder graph18_58.1 u18_58_0x2 18 reps18_58 :=
    close reps18_58 [x12,x13,x14,x21,x22,x24,x56,x57,x33,x40,x46,x60,x34,x47,x52,x42,x48,x53,x31,x38,x45] [945846096275433554136318515724293, 945846019206412553703193232130050, 945846018356386586786382282866692, 945846018356386586786382282866691, 946143052281398673791356173139972, 946143052281398673791356173139971, 930931399216715576797213770498049, 943786096057872775540912664199168, 946143056248186519402098737922053, 946143051431372706874545223876610, 893088646392911803045955678404609, 946143042364429059764809300819968] sub18_58 (by decide +kernel)
  private theorem end18_58_0x3 : Remainder graph18_58.1 u18_58_0x3 18 reps18_58 :=
    close reps18_58 [x12,x13,x14,x21,x22,x24,x60,x61,x34,x47,x52,x63,x42,x48,x53,x36,x43,x49,x31,x38,x45] [895152451666697177836003850354693, 895152374597676177402878566760450, 895152373747650210486067617497092, 895152373747650210486067617497091, 895449407672662297491041507770372, 895449407672662297491041507770371, 895445847990600151204036235132929, 893092451449136399240597998829568, 895449411639450143101784072552453, 895449406822636330574230558507010, 928574197619027228639133213769729, 895449397755692683464494635450368] sub18_58 (by decide +kernel)
  theorem end18_58_0 : Remainder graph18_58.1 s18_58_0 18 reps18_58 := by
    apply split_at [x11]
    have h : ends graph18_58.1 s18_58_0 [x11] = [u18_58_0x0,u18_58_0x1,u18_58_0x2,u18_58_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_58_0x0,List.forall_mem_cons.mpr ⟨end18_58_0x1,List.forall_mem_cons.mpr ⟨end18_58_0x2,List.forall_mem_cons.mpr ⟨end18_58_0x3,(by simp)⟩⟩⟩⟩
  theorem end18_58_1 : Remainder graph18_58.1 s18_58_1 18 reps18_58 :=
    close reps18_58 [x11,x12,x13,x14,x16,x21,x22,x24,x25,x34,x41,x47,x52,x56,x35,x42,x48,x53,x57,x31,x38,x45] [943794761354773502459314572361733, 943497728279787382371393223262212, 943794761354773502459314572361732, 943497728279787382371393223262213, 943794761638115491431494291816453, 943497728563129371343572942716932, 943497728563129371343572942716933, 943794761638115491431494291816452, 943794761638115491431494291816449, 946143042647771048737245711679489, 946143042364429059764809300819969, 943794761354773502459314572361729, 928586668255494540724357161811969, 895449398039034672436931046309889, 895449397755692683464494635450369, 928586667972152551752177442357249] sub18_58 (by decide +kernel)
  private theorem end18_58_2x0 : Remainder graph18_58.1 u18_58_2x0 18 reps18_58 :=
    close reps18_58 [x16,x14,x15,x21,x22,x23,x24,x25,x34,x35,x41,x42,x47,x52,x56,x48,x53] [945854612251106092716008271249411, 945854612251106092716008271249410, 946151866899527589048455134445571, 946151866899527589048455134445570, 943794680035622667443735088857088, 946151866899527589048455134445568, 946151722395113213237054903943170, 946151722395113213237054903943171, 946151722395113213237054903943168, 943794751721145877404690728091648, 945854683936629302676963910483971, 945854683936629302676963910483970] sub18_58 (by decide +kernel)
  private theorem end18_58_2x1 : Remainder graph18_58.1 u18_58_2x1 18 reps18_58 :=
    close reps18_58 [x16,x13,x15,x21,x23,x22,x24,x25,x34,x35,x47,x48,x41,x52,x56,x42,x53] [945854616784577916271125374435331, 945854616784577916271125374435330, 946151862366055765493594722664451, 946151862366055765493594722664450, 943794684569094490998852192043008, 946151862366055765493594722664448, 946151717861641389681937800757250, 946151717861641389681937800757251, 946151717861641389681937800757248, 943794747187674053849830316310528, 945854679403157479122103498702851, 945854679403157479122103498702850] sub18_58 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_58_2x2 : Remainder graph18_58.1 u18_58_2x2 18 reps18_58 :=
    close reps18_58 [x13,x14,x21,x25,x22,x23,x24,x34,x35,x56,x57,x41,x47,x52,x42,x48,x53] [945854761288992292082525604937730, 945854761288992292082525604937731, 943794829073508866810252422545408, 946151645042750223832263283703808, 946151645042750223832263283703811, 946151645042750223832263283703810, 943794824540037043255392010764288, 946151640509278400277146180517888, 945854756755520468527665193156610, 945854756755520468527665193156611, 946151640509278400277146180517890, 946151640509278400277146180517891] sub18_58 (by decide +kernel)
  private theorem end18_58_2x3 : Remainder graph18_58.1 u18_58_2x3 18 reps18_58 :=
    close reps18_58 [x13,x14,x21,x28,x22,x23,x24,x34,x35,x61,x41,x47,x52,x63,x42,x48,x53] [946151789547164599642893439991810, 946151789547164599642893439991811, 946151789547164599642893439991808, 943794602683259678038943468617728, 945854534898743103311216651010051, 945854534898743103311216651010050, 946151785013692776088033028210688, 943794607216731501594060571803648, 946151785013692776088033028210690, 946151785013692776088033028210691, 945854539432214926866333754195970, 945854539432214926866333754195971] sub18_58 (by decide +kernel)
  theorem end18_58_2 : Remainder graph18_58.1 s18_58_2 18 reps18_58 := by
    apply split_at [x12]
    have h : ends graph18_58.1 s18_58_2 [x12] = [u18_58_2x0,u18_58_2x1,u18_58_2x2,u18_58_2x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_58_2x0,List.forall_mem_cons.mpr ⟨end18_58_2x1,List.forall_mem_cons.mpr ⟨end18_58_2x2,List.forall_mem_cons.mpr ⟨end18_58_2x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_58_0 : Remainder graph18_58.1 s18_58_3 18 reps18_58 := by
    apply branch18_58_0
    unfold kids18_58_0
    exact List.forall_mem_cons.mpr ⟨end18_58_0,List.forall_mem_cons.mpr ⟨end18_58_1,List.forall_mem_cons.mpr ⟨end18_58_2,(by simp)⟩⟩⟩
  private theorem joined18_58_1 : Remainder graph18_58.1 s18_58_4 18 reps18_58 := by
    apply branch18_58_1
    unfold kids18_58_1
    exact List.forall_mem_cons.mpr ⟨joined18_58_0,(by simp)⟩
end
theorem checked18_58 : Pack.Checked graph18_58.1 18 reps18_58 :=
  Orchard.Stage.finish joined18_58_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_58 : passes 18 reps18_58 = true := by decide +kernel
theorem valid18_58 : ∀ k ∈ reps18_58, Packing (Keys.row 18 k) := sound good18_58
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_58 : List Nat := [0x67957848a45939a36828b25a24623719b16a147135089056034012]
def set18_58_0 : List Pair := (Classify.Pack.Term.reps18_58.drop 0).zip [.k,.s 0xa01020011020100000500007200000000030000000072030a040a01220604,.s 0x10001000002020200010000000401420000000000240102001000420012016e000b,.s 0x10001000002020200010000000401220000000000440102002000420022015e000b,.s 0x10002000800230100020200000020000400220000002000080012051804480130004f,.s 0x20001000800230100020200000010000800120000004000040022044805180130004f]
set_option maxHeartbeats 4000000 in
private theorem pass18_58_0 : good 18 openCases18_58 set18_58_0 = true := by decide +kernel
def table18_58 := set18_58_0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_58 : Eliminate 18 Classify.Pack.Term.reps18_58 openCases18_58 := by
  exact Audit.Short.finish table18_58 pass18_58_0 (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_58 : List Nat := []
theorem final18_58 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_58 retained18_58 :=
  finish18 _ _ _ screened18_58 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_59 : Certificate := ([(0,8),(0,9),(0,11),(1,8),(2,9),(3,10),(4,10),(5,10),(6,11),(7,11),(8,11),(9,11)],[0,10,11,1,2,8,9,6,7,3,4,5],2458676,24)
end Orchard.Orbit
namespace Orchard.Stage
def s18_59_0 : List Triple := Classify.Keys.row 6 0x1ab25b34b07a28a69a
def s18_59_1 : List Triple := Classify.Keys.row 6 0x1ab25b34b07a26a89a
def s18_59_2 : List Triple := Classify.Keys.row 6 0x1ab25b34b02a69a78a
def s18_59_3 : List Triple := Classify.Keys.row 6 0x1ab25b34b02a67a89a
def s18_59_4 : List Triple := Classify.Keys.row 3 0x1ab25b34b
def s18_59_5 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_59_0 : List (List Triple) := [s18_59_0,s18_59_1,s18_59_2,s18_59_3]
private def maps18_59_0 : List Nat := [946150711147554571527394578137091,946150711430896560499574297591810,946151871716341401575525464670210,946150711430896560499574297591809,946150711430896560499574297591808,946151871716341401575525464670209,946151871716341401575525464670208]
def kids18_59_1 : List (List Triple) := [s18_59_4]
private def maps18_59_1 : List Nat := [945854761288992292082525604937728,945854761855676270026900143341568,945854766389148093581775654617088,946151866899527589048455134445568,946151867466211566992829672849408,946150711147554571527394578137088]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_59_0 : allSteps graph18_59.1 kids18_59_0 (starPaths graph18_59.1 s18_59_4 0xb9876543210a 8) maps18_59_0 = true := by decide +kernel
  theorem branch18_59_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_59_0, Remainder graph18_59.1 B m keys) :
      Remainder graph18_59.1 s18_59_4 m keys :=
    reduce 0xb9876543210a 8 maps18_59_0 pass18_59_0 h
  private theorem pass18_59_1 : allSteps graph18_59.1 kids18_59_1 (starPaths graph18_59.1 s18_59_5 0xa9876543210b 6) maps18_59_1 = true := by decide +kernel
  theorem branch18_59_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_59_1, Remainder graph18_59.1 B m keys) :
      Remainder graph18_59.1 s18_59_5 m keys :=
    reduce 0xa9876543210b 6 maps18_59_1 pass18_59_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_59 : List Nat := [0x89a67a56947845b37936825824623b1ab14913512705703402a016,0x79a68a58946745b37836925624823b1ab14913512705703402a016,0x79a68a56947845b38936725824623b1ab14913512705703402a016,0x79a68a48945b36935834727825623b1ab16715912405704602a013,0x78a69a58946745b37936825624823b1ab14913512705703402a016,0x78a69a48945b36835934726725823b1ab17915612405704602a013,0x89a67a56947836835b34925824b2371ab17914512605704602a013,0x89a67a46945837936835b27825624b1ab15914712305703402a016,0x79a68a58947845636935b26724b2381ab14913712505703402a016,0x79a68a48945637836935b26725824b1ab15914712305703402a016,0x79a68a46945838936735b27825624b1ab15914712305703402a016,0x79a68a56946745838935b27824b2361ab14913712505703402a016,0x78a69a56848937935b34625724b2381ab15914712606704502a013,0x78a69a48945637936835b26725824b1ab15914712305703402a016,0x89a67a47845936935834b26825b2371ab17915612405704602a013,0x79a68a57846938935634b25b2482371ab15914712606704502a013,0x78a69a56848936735934b25b2472381ab17914512605704602a013,0x78a69a47945838935634b26825b2371ab16715912405704602a013,0x89a57946845b37836926a25824723b1ab16714913507a056034012,0x89a67946845b37835926a25824723b1ab15714913607a056034012,0x89a67846945b37935826a25724823b1ab15914713607a056034012,0x89a57946845b36735834927826a23b1ab16914712507a056024013,0x89a57946845b36935834727826a23b1ab16714912507a056024013,0x89a67847945b36935734826a25823b1ab15914612707a056024013,0x89a67947845b36835734926a25823b1ab15914612707a056024013,0x89a67846945837935b26a25724b2381ab15914713607a056034012,0x89a57847946836735934b26a25b2381ab16914512707a056024013,0x89a67847945836935734b26a25b2381ab15914612707a056024013,0x69a67848945b37935828a25724623b1ab15914713607a056034012,0x69a58947845b37936828a25724623b1ab16714913507a056034012,0x69a57848945b36835934728a26723b1ab17914612507a056024013,0x69a58947845b36835734928a26723b1ab17914612507a056024013,0x69a67848945b37935834628a25723b1ab15914712607a056024013,0x78969a46845b36735834928a25723b1ab15914712607a056024013,0x69a57848946736835934b28a25b2371ab17914512607a056024013,0x69a67847945838935734b28a25b2361ab15914612707a056024013,0x69a67848945737935834b28a25b2361ab15914612707a056024013,0x69a57848946736835934b28a25b2371ab17915612407a045026013,0x69a57847946838935634b28a25b2371ab16715912407a045026013,0x89a56747846936835934b2ab25823717916a15b12407a045026013,0x89a56847846936735934b2ab25723817916a15b12407a045026013,0x89a57856946737936834b2ab24823516a15b14912707a045026013,0x89a57956846737836934b2ab24823516a15b14912707a045026013,0x78968a46945836735934b2ab25723819a15b14712607a056024013,0x68a57947846938935634b2ab25823719a16715b12407a045026013,0x68a58947846937935634b2ab25723819a16715b12407a045026013,0x68a57856947938936734b2ab24823519a15b14612707a045026013,0x68a58956747937836934b2ab24823519a15b14612707a045026013]
theorem sub18_59 : reps18_59 ⊆ reps18_59 := fun _ h => h
private def u18_59_0x0 := Classify.Keys.row 7 0x1ab25b34b07a28a69a012
private def u18_59_0x1 := Classify.Keys.row 7 0x1ab25b34b07a28a69a023
private def u18_59_0x2 := Classify.Keys.row 7 0x1ab25b34b07a28a69a024
private def u18_59_0x3 := Classify.Keys.row 7 0x1ab25b34b07a28a69a026
private def u18_59_1x0 := Classify.Keys.row 7 0x1ab25b34b07a26a89a012
private def u18_59_1x1 := Classify.Keys.row 7 0x1ab25b34b07a26a89a023
private def u18_59_1x2 := Classify.Keys.row 7 0x1ab25b34b07a26a89a024
private def u18_59_2x0 := Classify.Keys.row 7 0x1ab25b34b02a69a78a238
private def u18_59_2x1 := Classify.Keys.row 7 0x1ab25b34b02a69a78a248
private def u18_59_2x2 := Classify.Keys.row 7 0x1ab25b34b02a69a78a268
private def u18_59_3x0 := Classify.Keys.row 7 0x1ab25b34b02a67a89a013
private def u18_59_3x1 := Classify.Keys.row 7 0x1ab25b34b02a67a89a035
private def u18_59_3x2 := Classify.Keys.row 7 0x1ab25b34b02a67a89a036
private def u18_59_3x3 := Classify.Keys.row 7 0x1ab25b34b02a67a89a037
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_59_0x0 : Remainder graph18_59.1 u18_59_0x0 18 reps18_59 :=
    close reps18_59 [x2,x3,x21,x22,x18,x12,x13,x14,x15,x60,x34,x41,x47,x52,x48] [946151862649397754465789541613597, 946151862649397754465789541613596, 946151862366055765493594722664476, 946151862366055765493594722664477] sub18_59 (by decide +kernel)
  private theorem end18_59_0x1 : Remainder graph18_59.1 u18_59_0x1 18 reps18_59 :=
    close reps18_59 [x0,x3,x4,x11,x22,x24,x34,x35,x12,x31,x32,x60,x41,x47,x52,x18,x42,x48,x14,x38,x45] [945854766389148093581775654617131, 946151871716341401575525464670242, 946151871716341401575525464670243, 946151871716341401575525464670244, 946151862649397754465789541613599, 946151862649397754465789541613598, 946151862649397754465789541613601, 946151862649397754465789541613600, 945854766389148093581775654617133, 945854766389148093581775654617132, 945854766389148093581775654617135, 945854766389148093581775654617134] sub18_59 (by decide +kernel)
  private theorem end18_59_0x2 : Remainder graph18_59.1 u18_59_0x2 18 reps18_59 :=
    close reps18_59 [x0,x2,x4,x11,x21,x24,x41,x42,x13,x38,x39,x60,x34,x47,x52,x18,x35,x48,x14,x31,x45] [945854766105806104609595935162411, 946151871999683390547705184124962, 946151871999683390547705184124963, 946151871999683390547705184124964, 946151862366055765493594722664479, 946151862366055765493594722664478, 946151862366055765493594722664481, 946151862366055765493594722664480, 945854766105806104609595935162413, 945854766105806104609595935162412, 945854766105806104609595935162415, 945854766105806104609595935162414] sub18_59 (by decide +kernel)
  private theorem end18_59_0x3 : Remainder graph18_59.1 u18_59_0x3 18 reps18_59 :=
    close reps18_59 [x2,x0,x3,x11,x21,x22,x52,x15,x32,x39,x60,x34,x41,x47,x18,x35,x42] [946151871999683390547705184124965, 946151871999683390547705184124966, 946151871716341401575525464670246, 946151871716341401575525464670245] sub18_59 (by decide +kernel)
  theorem end18_59_0 : Remainder graph18_59.1 s18_59_0 18 reps18_59 := by
    apply split_at [x1]
    have h : ends graph18_59.1 s18_59_0 [x1] = [u18_59_0x0,u18_59_0x1,u18_59_0x2,u18_59_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_59_0x0,List.forall_mem_cons.mpr ⟨end18_59_0x1,List.forall_mem_cons.mpr ⟨end18_59_0x2,List.forall_mem_cons.mpr ⟨end18_59_0x3,(by simp)⟩⟩⟩⟩
  private theorem end18_59_1x0 : Remainder graph18_59.1 u18_59_1x0 18 reps18_59 :=
    close reps18_59 [x2,x3,x26,x21,x22,x18,x12,x13,x14,x15,x34,x41,x47,x52,x35,x42,x48,x53] [946151867466211566992829672849433, 946151862649397754465789541613588, 946151862649397754465789541613586, 946151862649397754465789541613587, 946151862366055765493594722664466, 946151862366055765493594722664467, 946151866899527589048455134445593, 946151862366055765493594722664468] sub18_59 (by decide +kernel)
  private theorem end18_59_1x1 : Remainder graph18_59.1 u18_59_1x1 18 reps18_59 :=
    close reps18_59 [x26,x0,x3,x4,x11,x34,x35,x12,x31,x32,x41,x47,x52,x18,x42,x48,x53,x14,x15,x38,x39,x45] [946151871716341401575525464670235, 946151871716341401575525464670234, 946151862649397754465789541613591, 946151862649397754465789541613592, 945854766389148093581775654617130, 945854766389148093581775654617129, 946151862649397754465789541613590, 946151862649397754465789541613589, 945854766389148093581775654617128, 945854766389148093581775654617127] sub18_59 (by decide +kernel)
  private theorem end18_59_1x2 : Remainder graph18_59.1 u18_59_1x2 18 reps18_59 :=
    close reps18_59 [x26,x0,x2,x4,x11,x41,x42,x13,x38,x39,x34,x47,x52,x18,x35,x48,x53,x14,x15,x31,x32,x45] [946151871999683390547705184124955, 946151871999683390547705184124954, 946151862366055765493594722664471, 946151862366055765493594722664472, 945854766105806104609595935162410, 945854766105806104609595935162409, 946151862366055765493594722664470, 946151862366055765493594722664469, 945854766105806104609595935162408, 945854766105806104609595935162407] sub18_59 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_59_1 : Remainder graph18_59.1 s18_59_1 18 reps18_59 := by
    apply split_at [x1]
    have h : ends graph18_59.1 s18_59_1 [x1] = [u18_59_1x0,u18_59_1x1,u18_59_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_59_1x0,List.forall_mem_cons.mpr ⟨end18_59_1x1,List.forall_mem_cons.mpr ⟨end18_59_1x2,(by simp)⟩⟩⟩
  private theorem end18_59_2x0 : Remainder graph18_59.1 u18_59_2x0 18 reps18_59 :=
    close reps18_59 [x60,x11,x22,x24,x41,x47,x2,x0,x3,x4,x5,x35,x12,x31,x32,x18,x42,x48,x13,x14,x38,x45] [946150706897424736944698786316296, 946151862366055765493594722664453, 946151871999683390547705184124944, 946150702080610924417658655080449, 946150711147554571527394578137103, 946151862649397754465789541613572, 946150706330740759000324247912457, 946151866899527589048455134445581, 946151867466211566992829672849420, 946150701797268935445463836131330] sub18_59 (by decide +kernel)
  private theorem end18_59_2x1 : Remainder graph18_59.1 u18_59_2x1 18 reps18_59 :=
    close reps18_59 [x60,x11,x21,x24,x34,x47,x3,x0,x2,x4,x5,x42,x13,x38,x39,x18,x35,x48,x12,x14,x31,x45] [946150706330740759000324247912456, 946151862649397754465789541613573, 946151871716341401575525464670224, 946150701797268935445463836131329, 946150711430896560499574297591823, 946151862366055765493594722664452, 946150706897424736944698786316297, 946151867466211566992829672849421, 946151866899527589048455134445580, 946150702080610924417658655080450] sub18_59 (by decide +kernel)
  private theorem end18_59_2x2 : Remainder graph18_59.1 u18_59_2x2 18 reps18_59 :=
    close reps18_59 [x21,x11,x22,x60,x34,x41,x5,x0,x2,x3,x4,x15,x32,x39,x45,x18,x35,x42,x48] [946150702080610924417658655080451, 946150706897424736944698786316298, 946151871716341401575525464670225, 946150706330740759000324247912459, 946151871999683390547705184124945, 946150706897424736944698786316299, 946150701797268935445463836131331, 946150706330740759000324247912458] sub18_59 (by decide +kernel)
  theorem end18_59_2 : Remainder graph18_59.1 s18_59_2 18 reps18_59 := by
    apply split_at [x26]
    have h : ends graph18_59.1 s18_59_2 [x26] = [u18_59_2x0,u18_59_2x1,u18_59_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_59_2x0,List.forall_mem_cons.mpr ⟨end18_59_2x1,List.forall_mem_cons.mpr ⟨end18_59_2x2,(by simp)⟩⟩⟩
  private theorem end18_59_3x0 : Remainder graph18_59.1 u18_59_3x0 18 reps18_59 :=
    close reps18_59 [x5,x3,x4,x11,x18,x13,x14,x15,x21,x26,x22,x24,x34,x35,x31,x32,x41,x47,x52,x42] [946151871999683390547705184124942, 946150706897424736944698786316294, 946150711430896560499574297591822, 946151867466211566992829672849414] sub18_59 (by decide +kernel)
  private theorem end18_59_3x1 : Remainder graph18_59.1 u18_59_3x1 18 reps18_59 :=
    close reps18_59 [x5,x0,x3,x21,x26,x11,x22,x24,x34,x35,x12,x32,x47,x48,x14,x45,x18,x42] [946151867466211566992829672849415, 946151862649397754465789541613568, 946150706897424736944698786316295, 946150702080610924417658655080448] sub18_59 (by decide +kernel)
  private theorem end18_59_3x2 : Remainder graph18_59.1 u18_59_3x2 18 reps18_59 :=
    close reps18_59 [x0,x3,x4,x21,x24,x26,x11,x22,x34,x35,x12,x31,x52,x53,x15,x39,x41,x47,x18,x42,x48] [946151871716341401575525464670222, 946150706330740759000324247912454, 946150706330740759000324247912455, 946150701797268935445463836131328] sub18_59 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_59_3x3 : Remainder graph18_59.1 u18_59_3x3 18 reps18_59 :=
    close reps18_59 [x0,x3,x4,x21,x25,x26,x11,x22,x34,x35,x12,x31,x56,x57,x16,x40,x41,x47,x18,x42,x48] [946150711147554571527394578137102, 946151866899527589048455134445574, 946151866899527589048455134445575, 946151862366055765493594722664448] sub18_59 (by decide +kernel)
  theorem end18_59_3 : Remainder graph18_59.1 s18_59_3 18 reps18_59 := by
    apply split_at [x2]
    have h : ends graph18_59.1 s18_59_3 [x2] = [u18_59_3x0,u18_59_3x1,u18_59_3x2,u18_59_3x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_59_3x0,List.forall_mem_cons.mpr ⟨end18_59_3x1,List.forall_mem_cons.mpr ⟨end18_59_3x2,List.forall_mem_cons.mpr ⟨end18_59_3x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_59_0 : Remainder graph18_59.1 s18_59_4 18 reps18_59 := by
    apply branch18_59_0
    unfold kids18_59_0
    exact List.forall_mem_cons.mpr ⟨end18_59_0,List.forall_mem_cons.mpr ⟨end18_59_1,List.forall_mem_cons.mpr ⟨end18_59_2,List.forall_mem_cons.mpr ⟨end18_59_3,(by simp)⟩⟩⟩⟩
  private theorem joined18_59_1 : Remainder graph18_59.1 s18_59_5 18 reps18_59 := by
    apply branch18_59_1
    unfold kids18_59_1
    exact List.forall_mem_cons.mpr ⟨joined18_59_0,(by simp)⟩
end
theorem checked18_59 : Pack.Checked graph18_59.1 18 reps18_59 :=
  Orchard.Stage.finish joined18_59_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_59L : passes 18 (reps18_59.take 24) = true := by decide +kernel
  private theorem good18_59R : passes 18 (reps18_59.drop 24) = true := by decide +kernel
  private theorem good18_59 : passes 18 reps18_59 = true := divide 24 good18_59L good18_59R
end
theorem valid18_59 : ∀ k ∈ reps18_59, Packing (Keys.row 18 k) := sound good18_59
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_59 : List Nat := []
def set18_59_0 : List Pair := (Classify.Pack.Term.reps18_59.drop 0).zip [.s 0x8000800000101000105000401000000000403001200240422003a00000107,.s 0x504020009000100000051001000050408000000000403003300630000003808200243,.a 0xb1a23a026891438825475701371236f24600163416340 0x20040000 1 [0xc0000145b,0x20c0820002569,0x208081000279a],.a 0xb1a23a0268915368273557062f2410716340134613460 0x20000000 2 [0x80000145b,0x810001489,0x80000179a],.s 0x4000004050804030000010100720007050200000000042311130222003105210020026b,.a 0xb1a23a026991735825365706172634f24100134613460 0x20060135 1 [0x82000145b,0x304080000278a],.s 0x40005000c0000000603000000022500000100021900020121020400000109,.s 0x8000200080001000000050401000000000600010500120200003a00000107]
def set18_59_8 : List Pair := (Classify.Pack.Term.reps18_59.drop 8).zip [.s 0x9080200000048001100010003000200030008000310000163010b0403012208200341,.s 0x5040200010000015800100001000802080100000500000071028a031100b108200041,.s 0x300000001010103010001000101210000010000050021007110aa001200b110000303,.s 0x3000000000003001103000003052200030003000300220172010b0403000210000200,.s 0x300000003030000020006000a000403030036000500200351050c020003011000012d,.s 0x2000200000013020906000000002c041800000000020101040c2b0231040a18100263,.s 0x900050004050a0000030300000004000000010211003e0501020400000025,.s 0x10102000000000100000200030105000700010000011500540015011400080283]
def set18_59_16 : List Pair := (Classify.Pack.Term.reps18_59.drop 16).zip [.s 0x1010300010002000000020003000700050001000501180570010100350008008d,.s 0x3000300090025060000040000012100000010000000590009003e0400021018000007,.a 0xb1a23a072682537201477169591436f13500345634560 0x60060000 4 [0x80000145b,0x144020301810003468,0x100000189a],.s 0x80008030000080101000406000840000400080240080600060100042a003e00c4,.s 0xa000800010008000201080248080a010000060600084000460108044201bc044b,.s 0xa03040041000001460014210c03300630000000000200023908080300002904080000,.s 0x4000c000401080506010e000300010201000102050008011000010629008803aa,.s 0x3000c0001000c040401000101000800010005060002500808000903410096020b]
def set18_59_24 : List Pair := (Classify.Pack.Term.reps18_59.drop 24).zip [.s 0x40000000500000008000c01000000020000040200024500000008026801040388,.s 0x300010002000100010108014c0100010a000600060144015a0108004001be0641,.s 0xa000600050064004c000e0002060200030664000106040200044202010001041605a7,.s 0xc0000000c0506000200010003000000010600020501040001020001040183,.s 0x200010002000300080201000c03440060000200040200014600180108007801380388,.s 0x300030002000003010001000c0066006400000000004401180134010001020038010f,.a 0xb1a23a072891735836577263460514f51200132413240 0x100020000 46 [0x1040c0400402cc1000345b,0x10618042080158204380000469a],.a 0xb1a23a072891734836477263560514f51200132413240 0x20040000 4 [0x3080c0000245b,0x800001589]]
def set18_59_32 : List Pair := (Classify.Pack.Term.reps18_59.drop 32).zip [.a 0xb1a23a0728915378356771425f5601612340132413240 0x60020567 1 [0x14101c0000245b,0x2010001489],.s 0x3000001010004000802000004000103310201000103040035001400010210019202ad,.s 0x208000006140144050a00260002004300030261000101010200211e05490249100e05a9,.s 0x1044200050004000c0114010010000001080000050200006109461028006000920107,.a 0xb1a25a0728915378356771245f5601614230132413240 0x8000013b 1 [0x20181c0802820340000434b,0x12201f0c07840581000469a],.s 0x500050105010c00040002000100030600000100010218003a00010201001e06a6,.s 0x500140421050401140002000100030600000104080020001200010201001e12b2,.s 0x6000005050000000c000200030000044500110011000101220100020104000088]
def set18_59_40 : List Pair := (Classify.Pack.Term.reps18_59.drop 40).zip [.s 0x200010001004201000004000901420005000902010301003e030102390546048a,.s 0x30002001008020900010002020005016208930021010101210720000005b9021e0c86,.s 0x6000100100c040956002002020005026308810000010101040054020004b9000408ae,.s 0x2020801410008000a0200000200030221005104010001000111200068066101140081,.s 0x60014052106000026000200030022064400110440000100260100020001080086,.s 0x2000100010240000a0004000902630005020102000301003e03400239010a26a8,.s 0x105011200200440091008640000000000011410044400000241041406600028011e1130,.s 0x14000000700c44091209540000000000030c0206000000022100100c00090001062d24]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_59_0 : good 18 openCases18_59 set18_59_0 = true := by decide +kernel
  private theorem pass18_59_8 : good 18 openCases18_59 set18_59_8 = true := by decide +kernel
  private theorem pass18_59_16 : good 18 openCases18_59 set18_59_16 = true := by decide +kernel
  private theorem pass18_59_24 : good 18 openCases18_59 set18_59_24 = true := by decide +kernel
  private theorem pass18_59_32 : good 18 openCases18_59 set18_59_32 = true := by decide +kernel
  private theorem pass18_59_40 : good 18 openCases18_59 set18_59_40 = true := by decide +kernel
end
def table18_59 := set18_59_0 ++ set18_59_8 ++ set18_59_16 ++ set18_59_24 ++ set18_59_32 ++ set18_59_40
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_59 : Eliminate 18 Classify.Pack.Term.reps18_59 openCases18_59 := by
  exact Audit.Short.finish table18_59 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_59_0 pass18_59_8) pass18_59_16) pass18_59_24) pass18_59_32) pass18_59_40) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_59 : List Nat := []
theorem final18_59 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_59 retained18_59 :=
  finish18 _ _ _ screened18_59 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_60 : Certificate := ([(0,8),(0,10),(0,11),(1,8),(2,9),(3,9),(4,10),(5,10),(6,11),(7,11),(8,11),(9,11)],[0,1,8,9,10,11,2,3,4,5,6,7],1994276,8)
end Orchard.Orbit
namespace Orchard.Stage
def s18_60_0 : List Triple := Classify.Keys.row 6 0x1ab25b34b28a37a69a
def s18_60_1 : List Triple := Classify.Keys.row 6 0x1ab25b34b27a36a89a
def s18_60_2 : List Triple := Classify.Keys.row 6 0x1ab25b34b23a69a78a
def s18_60_3 : List Triple := Classify.Keys.row 6 0x1ab25b34b23a67a89a
def s18_60_4 : List Triple := Classify.Keys.row 6 0x1ab23b45b28a37a69a
def s18_60_5 : List Triple := Classify.Keys.row 6 0x1ab23b45b27a36a89a
def s18_60_6 : List Triple := Classify.Keys.row 6 0x15b2ab34b19a38a67a
def s18_60_7 : List Triple := Classify.Keys.row 6 0x15b2ab34b19a37a68a
def s18_60_8 : List Triple := Classify.Keys.row 6 0x15b2ab34b17a38a69a
def s18_60_9 : List Triple := Classify.Keys.row 6 0x15b2ab34b17a36a89a
def s18_60_10 : List Triple := Classify.Keys.row 6 0x15b2ab34b13a69a78a
def s18_60_11 : List Triple := Classify.Keys.row 6 0x15b2ab34b13a67a89a
def s18_60_12 : List Triple := Classify.Keys.row 6 0x13b2ab45b19a38a67a
def s18_60_13 : List Triple := Classify.Keys.row 6 0x13b2ab45b19a37a68a
def s18_60_14 : List Triple := Classify.Keys.row 6 0x13b2ab45b17a38a69a
def s18_60_15 : List Triple := Classify.Keys.row 6 0x13b2ab45b17a36a89a
def s18_60_16 : List Triple := Classify.Keys.row 3 0x1ab25b34b
def s18_60_17 : List Triple := Classify.Keys.row 3 0x1ab23b45b
def s18_60_18 : List Triple := Classify.Keys.row 3 0x15b2ab34b
def s18_60_19 : List Triple := Classify.Keys.row 3 0x13b2ab45b
def s18_60_20 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_60_0 : List (List Triple) := [s18_60_0,s18_60_1,s18_60_2,s18_60_3]
private def maps18_60_0 : List Nat := [946150706879715862633937553850371,946150711430896560499574297591810,946151867448502692682068440383490,946151867448502692682068440383489,946150706879715862633937553850368,946150706879715862633937553850369,946151867448502692682068440383488,946150711430896560499574297591808,946151871999683390547705184124928]
def kids18_60_1 : List (List Triple) := [s18_60_4,s18_60_5]
private def maps18_60_1 : List Nat := [946151871981974516236943951659009,946150711413187686188813065125888,946150706879715862633937553850369,946151871981974516236943951659008,946150711430896560499574297591808,946151867466211566992829672849408]
def kids18_60_2 : List (List Triple) := [s18_60_6,s18_60_7,s18_60_8,s18_60_9,s18_60_10,s18_60_11]
private def maps18_60_2 : List Nat := [946150711430896560499574297591813,946150711430896560499574297591812,946151871999683390547705184124932,946150711430896560499574297591811,946150711430896560499574297591810,946151871999683390547705184124931,946151871999683390547705184124930,946150711430896560499574297591809,946151871999683390547705184124929,946150711430896560499574297591808]
def kids18_60_3 : List (List Triple) := [s18_60_12,s18_60_13,s18_60_14,s18_60_15]
private def maps18_60_3 : List Nat := [946150711430896560499574297591811,946150711430896560499574297591810,946151867466211566992829672849411,946151867466211566992829672849410,946150711430896560499574297591809,946151867466211566992829672849409,946150706897424736944698786316288]
def kids18_60_4 : List (List Triple) := [s18_60_16,s18_60_17,s18_60_18,s18_60_19]
private def maps18_60_4 : List Nat := [946151871981974516236943951659011,946150706897424736944698786316291,946151867448502692682068440383490,946151867466211566992829672849410,946151871981974516236943951659010,946150711430896560499574297591810,946150706879715862633937553850369,946151867466211566992829672849408,946150706879715862633937553850368]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_60_0 : allSteps graph18_60.1 kids18_60_0 (starPaths graph18_60.1 s18_60_16 0xb9876543210a 8) maps18_60_0 = true := by decide +kernel
  theorem branch18_60_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_60_0, Remainder graph18_60.1 B m keys) :
      Remainder graph18_60.1 s18_60_16 m keys :=
    reduce 0xb9876543210a 8 maps18_60_0 pass18_60_0 h
  private theorem pass18_60_1 : allSteps graph18_60.1 kids18_60_1 (starPaths graph18_60.1 s18_60_17 0xb9876543210a 8) maps18_60_1 = true := by decide +kernel
  theorem branch18_60_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_60_1, Remainder graph18_60.1 B m keys) :
      Remainder graph18_60.1 s18_60_17 m keys :=
    reduce 0xb9876543210a 8 maps18_60_1 pass18_60_1 h
  private theorem pass18_60_2 : allSteps graph18_60.1 kids18_60_2 (starPaths graph18_60.1 s18_60_18 0xb9876543210a 8) maps18_60_2 = true := by decide +kernel
  theorem branch18_60_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_60_2, Remainder graph18_60.1 B m keys) :
      Remainder graph18_60.1 s18_60_18 m keys :=
    reduce 0xb9876543210a 8 maps18_60_2 pass18_60_2 h
  private theorem pass18_60_3 : allSteps graph18_60.1 kids18_60_3 (starPaths graph18_60.1 s18_60_19 0xb9876543210a 8) maps18_60_3 = true := by decide +kernel
  theorem branch18_60_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_60_3, Remainder graph18_60.1 B m keys) :
      Remainder graph18_60.1 s18_60_19 m keys :=
    reduce 0xb9876543210a 8 maps18_60_3 pass18_60_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_60_4 : allSteps graph18_60.1 kids18_60_4 (starPaths graph18_60.1 s18_60_20 0xa9876543210b 6) maps18_60_4 = true := by decide +kernel
  theorem branch18_60_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_60_4, Remainder graph18_60.1 B m keys) :
      Remainder graph18_60.1 s18_60_20 m keys :=
    reduce 0xa9876543210b 6 maps18_60_4 pass18_60_4 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_60 : List Nat := [0x89a67846945b37a35826a25724823b1ab159147136079056034012,0x89a67846945b37a35826a25724823b1ab179156134059047036012,0x89a67856947945b37a34826a25823b1ab146135127057036024019,0x89a57956846945b37a34827826a23b1ab147136125067035024019,0x89a56947946845b37a35827826a23b1ab167134125057036024019,0x79a68956747845b38a34626a25823b1ab149135127059037024016,0x79a67856948945b38a34726a25823b1ab146135127057036024019,0x89a57856946745b36a34827a26823b1ab149137125079035024016,0x89a56747846945b36a35827a26823b1ab179134125059037024016,0x69a67848945b38a35727a25824623b1ab159147136079056034012,0x69a67848945b38a35727a25824623b1ab179156134059047036012,0x69a58956747845b38a34627a26823b1ab149137125079035024016,0x69a57848946745b38a35627a26823b1ab179134125059037024016,0x79a68957846745b36a34828a25623b1ab149135127059037024016,0x78969a56845b37a34828a25724623b1ab167149135059047036012,0x69a67858947945b37a34828a25623b1ab146135127057036024019,0x78969a46845b37a35828a25624723b1ab157149136067059034012,0x69a67848945b37a35828a25724623b1ab159147136079056034012,0x69a67848945b37a35828a25724623b1ab179156134059047036012,0x69a58947845b37a36828a25724623b1ab167149135079056034012,0x69a57848945b37a36828a25624723b1ab179146135067059034012,0x78a69a48945736835b26725824b23a1ab159146137079056034012,0x69a67848945738a35b27a25824b2361ab159146137079056034012,0x69a67848945738a35b34627a25824b1ab159137126079056023014,0x69a67848945738a35b34627a25824b1ab179156123059037026014,0x69a57848945638a35b34727a26824b1ab179136125067059023014,0x78969a56745838a35b34627a26824b1ab149137125059047023016,0x69a57848945638a35b34727a26824b1ab167159123079036025014,0x79a68a48945637835b26725824b23a1ab169157134059047036012,0x79a68947845638a35b26a25824b2371ab157149136067059034012,0x79a67848945638a35b26a25824b2371ab169157134059047036012,0x79a68956745838a35b34627826a24b1ab149137125059047023016,0x79a68957845636a35b34828a26724b1ab149137125059047023016,0x89a67a46945837835b26825724b23a1ab159147136079056034012,0x89a67a46945837835b26825724b23a1ab179156134059047036012,0x89a67a56846945735b34827824b23a1ab159137126079036025014,0x89a67a56846945735b34827824b23a1ab179136125059037026014,0x89a56846945737a35b34827826a24b1ab179136125067059023014,0x89a56846745937a35b34827826a24b1ab169157123079036025014,0x89a56846945737a35b34827826a24b1ab167159123079036025014,0x89a67846945837a35b26a25724b2381ab159147136079056034012,0x89a56847846937a35b26a25724b2381ab179145136067059034012,0x89a56847846937a35b26a25724b2381ab167159134079045036012,0x89a67846945837a35b26a25724b2381ab179156134059047036012,0x89a57846745936a35b34827a26824b1ab169137125079056023014,0x89a67957845636a35b34827a26824b1ab149137125059047023016,0x89a67846945736a35b34827a25824b1ab159137126079056023014,0x89a67856947936a35b34827a25824b1ab145137126057046023019,0x89a67846945736a35b34827a25824b1ab179156123059037026014,0x89a67856947936a35b34827a25824b1ab157146123045037026019,0x78a69a56748935834b26825b24723a1ab159146137079045036012,0x69a57848945638a36734b27a26825b1ab179135124059047023016,0x69a57848946738a35634b27a26825b1ab159137124079045023016,0x69a57848945638a36734b27a26825b1ab159147123079035024016,0x69a57848946738a35634b27a26825b1ab179145123059037024016,0x78969a46745838a35634b27a26825b1ab157149123059037024016,0x78969a46845937a35834b28a26725b1ab156147123057036024019,0x69a57848945637a36834b28a26725b1ab179135124059047023016,0x69a57848945637a36834b28a26725b1ab159147123079035024016,0x79a68a56748935834b27825b24623a1ab169145137059047036012,0x79a68a56948946735834b27825b23a1ab145137126057036024019,0x79a68a56948946735834b27825b23a1ab157136124045037026019,0x79a68957845638a34b26a25b2482371ab167149135059047036012,0x79a68946745838a35634b27826a25b1ab157149123059037024016,0x79a68947845936a35834b28a26725b1ab156137124057046023019,0x79a68947845636a35834b28a26725b1ab157149123059037024016,0x79a67856948936a35834b28a25b2471ab145137126057046023019,0x79a67856948936a35834b28a25b2471ab157146123045037026019,0x89a67a56947945837834b26825b23a1ab146135127057036024019,0x89a67a56947946835834b27825b23a1ab145137126057036024019,0x89a67a56947946835834b27825b23a1ab157136124045037026019,0x89a56746945837a36834b27826a25b1ab179135124059047023016,0x89a56947945837a36834b27826a25b1ab167135124057046023019,0x89a56947946837a35834b27826a25b1ab157136124067045023019,0x89a56746945837a36834b27826a25b1ab159147123079035024016,0x89a56947945837a36834b27826a25b1ab157146123067035024019,0x89a56947946837a35834b27826a25b1ab167145123057036024019,0x89a67946845937a35834b27826a25b1ab156147123057036024019,0x89a67856947945837a34b26a25b2381ab146135127057036024019,0x89a67956847845937a34b26a25b2381ab146135127057036024019,0x89a56746945837836a34b27a26825b1ab179135124059047023016,0x89a56947945837836a34b27a26825b1ab167135124057046023019,0x89a56747846936a35834b27a26825b1ab159137124079045023016,0x89a67947845936a35834b27a26825b1ab156137124057046023019,0x89a67846945736a35834b27a25b2481ab159137126079056023014,0x89a67856947936a35834b27a25b2481ab145137126057046023019,0x89a56746945837836a34b27a26825b1ab159147123079035024016,0x89a56947945837836a34b27a26825b1ab157146123067035024019,0x89a56747846936a35834b27a26825b1ab179145123059037024016,0x89a67947845636a35834b27a26825b1ab157149123059037024016,0x89a67846945736a35834b27a25b2481ab179156123059037026014,0x89a67856947936a35834b27a25b2481ab157146123045037026019,0x89a57856947946836a34b27a25b2381ab145137126067035024019,0x89a57956847846936a34b27a25b2381ab145137126067035024019,0x89a57856947946836a34b27a25b2381ab167135124045037026019,0x89a57956847846936a34b27a25b2381ab167135124045037026019,0x89a57846945b37a3682ab26724823516a15914713b079056034012,0x89a67846945b37a3582ab25724823616a15914713b079056034012,0x89a56747846945b37a3582ab26823416a15913b127079036025014,0x89a67946845b37a3582ab27825623416a15714913b059047036012,0x89a67956845b37a3482ab27824623516a15714913b059047036012,0x89a67846945b36a3583472ab25724817a15913b126079056023014,0x89a67846945b36a3573482ab25824717a15913b126079056023014,0x89a56847945b36a3573482ab27824617a16913b125067059023014,0x89a67956845b36a3573482ab27824617a14913b125059047023016,0x89a57856946745b36a3482ab26823717a14913b125079035024016,0x89a57856946845b36a3472ab26723817a14913b125079035024016,0x89a57856947945b36a3482ab26823717a14613b125067035024019,0x89a56747946845b36a3582ab27823417a16913b125059037026014,0x69a57956848945b38a3472ab27823617a14613b125067035024019,0x78969a46845b38a3572ab25824723617a15614913b067059034012,0x78969a46845b38a3572ab26725823417a15614913b059047036012,0x78969a56845b38a3573462ab26724817a14913b125059047023016,0x69a58956746845b38a3472ab27823617a14913b125079035024016,0x69a58956747845b38a3462ab26823717a14913b125079035024016,0x69a57848945b38a3672ab26824723517a15914613b079056034012,0x69a67848945b38a3572ab25824723617a15914613b079056034012,0x69a67848945b38a3573462ab25824717a15913b126079056023014,0x69a56848946745b38a3572ab27823417a15913b126079036025014,0x78a58946945b36a3573482ab26824719a16713b125079056023014,0x78a58956746945b36a3482ab26823719a14713b125079035024016,0x78a68947945b36a3582ab25624823719a15714613b067059034012,0x68a57856948945b37a3462ab26723819a14713b125079035024016,0x78968a46945b37a3563482ab25824719a15713b126067059023014,0x78968a46945b37a3563482ab26725819a15713b124059047023016,0x68a58956746945b37a3482ab27823619a14713b125079035024016,0x68a67948945b37a3583462ab27825619a15713b124059047023016,0x68a67948945b37a3582ab27825623419a15714613b059047036012,0x68a56948946745b37a3582ab27823419a15713b126079036025014,0x68967a57847945b38a3462ab24823519a15613b127059037026014,0x67a58947846945b38a3572ab26823419a15613b127079036025014,0x67a57856948945b38a3462ab26823719a14713b125079035024016,0x89a67a46845937835b2ab25824723616915714b13a079056034012,0x89a67a47845936835b2ab25824623716915714b13a079056034012,0x89a67a46945837835b2ab26825723417915614b13a059047036012,0x89a67a57846935b3482ab26824523717915614b13a059047036012,0x89a67a56846945735b3482ab27823617914b13a125059037024016,0x79a68a48945637835b2ab26725823416915714b13a059047036012,0x78a69a56848945735b3462ab26723817914b13a125059037024016,0x78a69a48945736835b2ab25824623716715914b13a079056034012,0x78a69a48945736835b2ab25824623717915614b13a067059034012,0x78a69a58947945635b3482ab26823716714b13a125057036024019,0x78969a46845938a35b3472ab26725817a15614b123057036024019,0x69a57848946738a35b2ab26824523717a15914b136079056034012,0x69a67848945738a35b2ab25824623717a15914b136079056034012,0x78a68947945636a35b3482ab26725819a15714b123059037024016,0x68a58947846937a35b2ab26724523819a15714b136079056034012,0x78968a46945837a35b2ab25624723819a15714b136067059034012,0x78967a46945838a35b2ab26825723419a15614b137059047036012,0x68967a47945838a35b3462ab27825619a15714b123059037024016,0x67a58947846938a35b2ab26824523719a15714b136079056034012,0x68967a47845938a35b2ab25824623719a15714b136079056034012,0x89a67a46945837835634b2ab26825717915b13a124059047023016,0x89a67a47845936835734b2ab25824616915b13a127079056023014,0x89a67a56947836835734b2ab25824615b14913a127079045023016,0x89a67a46945836835734b2ab27825617915b13a124059047023016,0x89a67a56946845737834b2ab25823615b14913a127079035024016,0x89a67a56947945837834b2ab26823515b14613a127057036024019,0x89a67a56847845935734b2ab24623816915b13a127079036025014,0x89a67a57847945636834b2ab24823516915b13a127059037026014,0x89a67a57847946835634b2ab24523816915b13a127059037026014,0x89a67a57856947936834b2ab24823515b14613a127045037026019,0x79a68a56948936735834b2ab27824515b14713a126057046023019,0x79a68a57848946735634b2ab24523816915b13a127059037026014,0x79a68a58947846935634b2ab25723816715b13a124045037026019,0x79a68a58946937835634b2ab25724815b14713a126067045023019,0x78a69a57948945636834b2ab25823715b14713a126067035024019,0x78a69a56748935834b2ab26824523717915b14613a059047036012,0x78a69a56848935734b2ab26724523817915b14613a059047036012,0x78a69a48945636835734b2ab25824717915b13a126067059023014,0x78a69a48945636735834b2ab26825717915b13a124059047023016,0x78a69a48945636835734b2ab26725817915b13a124059047023016,0x78a69a58946845736734b2ab25623815b14913a127079035024016,0x78a69a58946835734b2ab25624723816715b14913a079045036012,0x78a69a58947946835634b2ab25723816715b13a124045037026019,0x78a69a58946736835734b2ab25624815b14913a127079045023016,0x78a69a58956747936834b2ab24823515b14613a127045037026019,0x89a67946845937a35834b2ab27825616a15b147123057036024019,0x79a68947845938a35634b2ab26725816a15b137124057046023019,0x79a68956745838a34b2ab27824623516a15b149137059047036012,0x79a68957845638a34b2ab26724823516a15b149137059047036012,0x89a56946745837836a34b2ab26825717a15b149123079035024016,0x89a56946845737836a34b2ab26725817a15b149123079035024016,0x89a56947945837836a34b2ab26825717a15b146123067035024019,0x89a56747946836a35834b2ab27824517a16915b123059037026014,0x89a67847945636a35834b2ab25724817a16915b123059037026014,0x89a67946845736a35834b2ab27825617a15b149123059037024016,0x89a67947845636a35834b2ab26825717a15b149123059037024016,0x89a67856947936a35834b2ab25724817a15b146123045037026019,0x69a67857948938a35634b2ab25824717a15b146123045037026019,0x69a67858947938a35634b2ab25724817a15b146123045037026019,0x69a58947946838a35734b2ab27825617a15b136124067045023019,0x69a57956848946738a34b2ab27823517a15b136124045037026019,0x69a58956747946838a34b2ab27823517a15b136124045037026019,0x78969a46745838a35634b2ab26825717a15b149123059037024016,0x78969a46845738a35634b2ab26725817a15b149123059037024016,0x69a58946845738a36734b2ab27825617a15b149123079035024016,0x69a58947845638a36734b2ab26825717a15b149123079035024016,0x78a68946745936a35834b2ab25724819a15b137126079056023014,0x78a68947945636a35834b2ab25724819a15b137126067059023014,0x78a68947945636a35834b2ab25724819a16715b123059037026014,0x78a56948946736a35834b2ab26825719a15b137124079045023016,0x78a67948945636a35834b2ab26825719a15b137124059047023016,0x78a67948945636a35834b2ab26825719a15b147123059037024016,0x68a56948945737a35834b2ab27824619a16715b123079036025014,0x78967a56846945738a34b2ab24823519a15b136127059037026014,0x78967a46945838a35634b2ab26825719a15b137124059047023016,0x78967a46945838a35634b2ab26825719a15b147123059037024016,0x68967a57847945638a34b2ab24823519a15b136127059037026014,0x67a57856948938a34b2ab26824723519a15b146137079045036012,0x67a58947846938a35634b2ab26825719a15b137124079045023016,0x89a56747846945b3ab35827a26823416a15913712b079036025014,0x79a67858946945b3ab34828a25623716a14713512b057036024019,0x89a67856947945b3ab34826a25823717a14613512b057036024019,0x89a67956847845b3ab34626a25723817a14913512b059037024016,0x69a58947946845b3ab37828a26723517a15613412b057036024019,0x69a67858947945b3ab34828a25623717a14613512b057036024019,0x78969a56846745b3ab34828a25723617a14913512b059037024016,0x78a67956848945b3ab34626a25723819a14713512b059037024016,0x68a67957848945b3ab34627a25623819a14713512b059037024016,0x68a57856948945b3ab34727a24623819a16713512b079036025014,0x78968a56746945b3ab34827a25823619a14713512b059037024016,0x78967a56846945b3ab34828a25723619a14713512b059037024016,0x89a67a5684694573ab34827825b23617914b13512a059037024016,0x79a68a5894784693ab34526725b23815614b13712a057036024019,0x78a69a5684894573ab34626725b23817914b13512a059037024016,0x78a69a5894794563ab34826825b23716714b13512a057036024019,0x78a69a5894794683ab34526725b23815614b13712a057036024019,0x89a5674694583ab37827a26825b23417916a14b135059047036012,0x89a6784694573ab35827a25b24823616a15914b137079056034012,0x89a5784674593ab36826a25b24823717a16914b135079056034012,0x89a5784684593ab36726a25b24723817a16914b135079056034012,0x89a5784794563ab36826a25b24823717a16914b135067059034012,0x89a6784694573ab35826a25b24823717a15914b136079056034012,0x89a6784694583ab35726a25b24723817a15914b136079056034012,0x89a6794684593ab35834727826a25b17a15614b123057036024019,0x69a5894794683ab37834528a26725b17a15614b123057036024019,0x78969a4684593ab35834728a26725b17a15614b123057036024019,0x69a6785894794563ab34828a25b23717a14b135126057036024019,0x78969a5684674593ab34828a25b23717a14b135126057036024019,0x69a6784894573ab35828a25b24623717a15914b136079056034012,0x78a6795684894573ab34626a25b23819a14b135127059037024016,0x78a6895674794583ab34626a25b23819a14b135127059037024016,0x78a6894674593ab35826a25b24823719a15714b136079056034012,0x78a6894794563ab35826a25b24823719a15714b136067059034012,0x78a5894694573ab36826a25b24823719a16714b135079056034012,0x68a6795784893ab34527a25b24623819a15614b137059047036012,0x68a5894694573ab37827a25b24823619a16714b135079056034012,0x78967a5684694573ab34828a25b23619a14b135127059037024016,0x68967a5784794563ab34828a25b23619a14b135127059037024016,0x68967a4784593ab35828a25b24623719a15714b136079056034012,0x89a5674694583ab37827a26824b23517916a15b134059047036012,0x89a6784694583ab35727a25624b23817916a15b134059047036012,0x89a5785694673ab34827a26824b23516a15b149137079045036012,0x89a6795784563ab34827a26824b23516a15b149137059047036012,0x89a6795784683ab34527a25624b23816a15b149137059047036012,0x79a6895784563ab34828a26724b23516a15b149137059047036012,0x89a5674684593ab35834727826a24b17a16915b123079036025014,0x89a5684674593ab35734827826a24b17a16915b123079036025014,0x69a6785894793ab35634828a25724b17a15b146123045037026019,0x78969a4684573ab35828a25624b23717a15b149136067059034012,0x69a5894684573ab37828a26724b23517a15b149136079056034012,0x78a6795684893ab34526a25724b23819a15b146137059047036012,0x68a5894784693ab35727a25624b23819a16715b134079045036012,0x78968a4694583ab35727a25624b23819a16715b134059047036012,0x78968a4694583ab35727a25624b23819a15b147136067059034012,0x68a6795784893ab34527a25624b23819a15b146137059047036012,0x68a5785694894673ab34527a24b23819a15b137126079036025014,0x68a5895674784693ab34527a24b23819a15b137126079036025014,0x68967a4784593ab35828a25724b23619a15b146137079056034012,0x67a5894784693ab36834528a25724b19a15b137126079056023014,0x68967a4784593ab35834628a25724b19a15b137126079056023014]
theorem sub18_60 : reps18_60 ⊆ reps18_60 := fun _ h => h
private def u18_60_0x0 := Classify.Keys.row 7 0x1ab25b34b28a37a69a358
private def u18_60_0x1 := Classify.Keys.row 7 0x1ab25b34b28a37a69a368
private def u18_60_1x0 := Classify.Keys.row 7 0x1ab25b34b27a36a89a023
private def u18_60_1x0x0 := Classify.Keys.row 8 0x1ab25b34b27a36a89a023248
private def u18_60_1x0x1 := Classify.Keys.row 8 0x1ab25b34b27a36a89a023268
private def u18_60_1x1 := Classify.Keys.row 7 0x1ab25b34b27a36a89a123
private def u18_60_1x1x0 := Classify.Keys.row 8 0x1ab25b34b27a36a89a123248
private def u18_60_1x1x1 := Classify.Keys.row 8 0x1ab25b34b27a36a89a123268
private def u18_60_1x2 := Classify.Keys.row 7 0x1ab25b34b27a36a89a238
private def u18_60_1x2x0 := Classify.Keys.row 8 0x1ab25b34b27a36a89a238012
private def u18_60_1x2x1 := Classify.Keys.row 8 0x1ab25b34b27a36a89a238024
private def u18_60_1x2x2 := Classify.Keys.row 8 0x1ab25b34b27a36a89a238026
private def u18_60_3x0 := Classify.Keys.row 7 0x1ab25b34b23a67a89a248
private def u18_60_3x1 := Classify.Keys.row 7 0x1ab25b34b23a67a89a268
private def u18_60_3x2 := Classify.Keys.row 7 0x1ab25b34b23a67a89a278
private def u18_60_4x0 := Classify.Keys.row 7 0x1ab23b45b28a37a69a348
private def u18_60_4x1 := Classify.Keys.row 7 0x1ab23b45b28a37a69a358
private def u18_60_4x2 := Classify.Keys.row 7 0x1ab23b45b28a37a69a368
private def u18_60_5x0 := Classify.Keys.row 7 0x1ab23b45b27a36a89a248
private def u18_60_5x1 := Classify.Keys.row 7 0x1ab23b45b27a36a89a258
private def u18_60_5x2 := Classify.Keys.row 7 0x1ab23b45b27a36a89a268
private def u18_60_6x0 := Classify.Keys.row 7 0x15b2ab34b19a38a67a013
private def u18_60_6x1 := Classify.Keys.row 7 0x15b2ab34b19a38a67a123
private def u18_60_6x2 := Classify.Keys.row 7 0x15b2ab34b19a38a67a136
private def u18_60_6x3 := Classify.Keys.row 7 0x15b2ab34b19a38a67a137
private def u18_60_7x0 := Classify.Keys.row 7 0x15b2ab34b19a37a68a238
private def u18_60_7x1 := Classify.Keys.row 7 0x15b2ab34b19a37a68a358
private def u18_60_8x0 := Classify.Keys.row 7 0x15b2ab34b17a38a69a019
private def u18_60_8x1 := Classify.Keys.row 7 0x15b2ab34b17a38a69a149
private def u18_60_9x0 := Classify.Keys.row 7 0x15b2ab34b17a36a89a013
private def u18_60_9x1 := Classify.Keys.row 7 0x15b2ab34b17a36a89a123
private def u18_60_10x0 := Classify.Keys.row 7 0x15b2ab34b13a69a78a489
private def u18_60_10x1 := Classify.Keys.row 7 0x15b2ab34b13a69a78a589
private def u18_60_11x0 := Classify.Keys.row 7 0x15b2ab34b13a67a89a019
private def u18_60_11x1 := Classify.Keys.row 7 0x15b2ab34b13a67a89a149
private def u18_60_11x2 := Classify.Keys.row 7 0x15b2ab34b13a67a89a169
private def u18_60_11x3 := Classify.Keys.row 7 0x15b2ab34b13a67a89a179
private def u18_60_12x0 := Classify.Keys.row 7 0x13b2ab45b19a38a67a014
private def u18_60_12x1 := Classify.Keys.row 7 0x13b2ab45b19a38a67a124
private def u18_60_12x2 := Classify.Keys.row 7 0x13b2ab45b19a38a67a146
private def u18_60_12x3 := Classify.Keys.row 7 0x13b2ab45b19a38a67a147
private def u18_60_13x0 := Classify.Keys.row 7 0x13b2ab45b19a37a68a238
private def u18_60_13x1 := Classify.Keys.row 7 0x13b2ab45b19a37a68a348
private def u18_60_13x2 := Classify.Keys.row 7 0x13b2ab45b19a37a68a358
private def u18_60_14x0 := Classify.Keys.row 7 0x13b2ab45b17a38a69a019
private def u18_60_14x1 := Classify.Keys.row 7 0x13b2ab45b17a38a69a149
private def u18_60_14x2 := Classify.Keys.row 7 0x13b2ab45b17a38a69a159
private def u18_60_15x0 := Classify.Keys.row 7 0x13b2ab45b17a36a89a019
private def u18_60_15x1 := Classify.Keys.row 7 0x13b2ab45b17a36a89a149
private def u18_60_15x2 := Classify.Keys.row 7 0x13b2ab45b17a36a89a159
private def u18_60_15x3 := Classify.Keys.row 7 0x13b2ab45b17a36a89a169
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_60_0x0 : Remainder graph18_60.1 u18_60_0x0 18 reps18_60 :=
    close reps18_60 [x60,x21,x2,x12,x41,x52,x1,x11,x22,x24,x48,x4,x14,x38,x45,x8,x18,x0,x3,x5,x13,x15] [946151871981974516236943951659031, 946150711430896560499574297591874, 946151871981974516236943951659032, 946150711430896560499574297591875, 946151871981974516236943951659030, 946150711413187686188813065125918, 946150706897424736944698786316320, 946150711430896560499574297591872, 946150711430896560499574297591873, 946151871999683390547705184124984, 946150711413187686188813065125917, 946150706879715862633937553850430] sub18_60 (by decide +kernel)
  private theorem end18_60_0x1 : Remainder graph18_60.1 u18_60_0x1 18 reps18_60 :=
    close reps18_60 [x21,x2,x12,x60,x41,x47,x24,x1,x11,x22,x5,x15,x39,x45,x8,x18,x42,x48,x0,x3,x4,x13,x14] [946151871981974516236943951659033, 946151871999683390547705184124985, 946151867448502692682068440383540, 946151867448502692682068440383539, 946150711413187686188813065125919, 946151871981974516236943951659034, 946151871981974516236943951659035, 946151871999683390547705184124986, 946151867448502692682068440383542, 946151867448502692682068440383541, 946150706879715862633937553850431, 946151867448502692682068440383543] sub18_60 (by decide +kernel)
  theorem end18_60_0 : Remainder graph18_60.1 s18_60_0 18 reps18_60 := by
    apply split_at [x34]
    have h : ends graph18_60.1 s18_60_0 [x34] = [u18_60_0x0,u18_60_0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_0x0,List.forall_mem_cons.mpr ⟨end18_60_0x1,(by simp)⟩⟩
  private theorem end18_60_1x0x0 : Remainder graph18_60.1 u18_60_1x0x0 18 reps18_60 :=
    close reps18_60 [x11,x34,x12,x47,x52,x3,x8,x0,x4,x5,x42,x13,x38,x39,x18,x48,x53] [946150711413187686188813065125934, 946151871999683390547705184125012, 946151871999683390547705184125013, 946151867466211566992829672849454, 946151867466211566992829672849455, 946150706879715862633937553850452, 946151871981974516236943951659045, 946150711413187686188813065125932, 946151867448502692682068440383561, 946150706879715862633937553850450, 946150706879715862633937553850451, 946150711413187686188813065125933] sub18_60 (by decide +kernel)
  private theorem end18_60_1x0x1 : Remainder graph18_60.1 u18_60_1x0x1 18 reps18_60 :=
    close reps18_60 [x11,x34,x12,x41,x5,x8,x0,x3,x4,x53,x15,x39,x45,x18,x42,x48] [946151867466211566992829672849453, 946151871999683390547705184125010, 946151871999683390547705184125011, 946151867466211566992829672849452, 946150711430896560499574297591881, 946150706897424736944698786316325, 946151867448502692682068440383559, 946151871999683390547705184125008, 946151871999683390547705184125009, 946150711430896560499574297591879, 946151867448502692682068440383560, 946150706879715862633937553850448] sub18_60 (by decide +kernel)
  private theorem end18_60_1x0 : Remainder graph18_60.1 u18_60_1x0 18 reps18_60 := by
    apply split_at [x26]
    have h : ends graph18_60.1 u18_60_1x0 [x26] = [u18_60_1x0x0,u18_60_1x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_1x0x0,List.forall_mem_cons.mpr ⟨end18_60_1x0x1,(by simp)⟩⟩
  private theorem end18_60_1x1x0 : Remainder graph18_60.1 u18_60_1x1x0 18 reps18_60 :=
    close reps18_60 [x1,x34,x2,x47,x52,x13,x18,x0,x14,x15,x42,x3,x38,x39,x8,x48,x53] [946150711413187686188813065125936, 946151871999683390547705184125018, 946151871999683390547705184125019, 946151867466211566992829672849456, 946151867466211566992829672849457, 946150706879715862633937553850458, 946151871981974516236943951659047, 946151871981974516236943951659046, 946151867448502692682068440383564, 946150706879715862633937553850456, 946151867448502692682068440383565, 946150706879715862633937553850457] sub18_60 (by decide +kernel)
  private theorem end18_60_1x1x1 : Remainder graph18_60.1 u18_60_1x1x1 18 reps18_60 :=
    close reps18_60 [x1,x34,x2,x41,x15,x18,x0,x13,x14,x53,x5,x39,x45,x8,x42,x48] [946151871999683390547705184125017, 946151871999683390547705184125016, 946150711430896560499574297591885, 946150706897424736944698786316326, 946150711430896560499574297591884, 946150706897424736944698786316327, 946151867448502692682068440383562, 946151871999683390547705184125014, 946151871999683390547705184125015, 946150711430896560499574297591882, 946151867448502692682068440383563, 946150706879715862633937553850454] sub18_60 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_60_1x1 : Remainder graph18_60.1 u18_60_1x1 18 reps18_60 := by
    apply split_at [x26]
    have h : ends graph18_60.1 u18_60_1x1 [x26] = [u18_60_1x1x0,u18_60_1x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_1x1x0,List.forall_mem_cons.mpr ⟨end18_60_1x1x1,(by simp)⟩⟩
  private theorem end18_60_1x2x0 : Remainder graph18_60.1 u18_60_1x2x0 18 reps18_60 :=
    close reps18_60 [x22,x2,x12,x41,x47,x52,x8,x3,x4,x5,x18,x13,x14,x15,x48] [946150706897424736944698786316328, 946150706897424736944698786316329, 946150706897424736944698786316331, 946150706897424736944698786316330] sub18_60 (by decide +kernel)
  private theorem end18_60_1x2x1 : Remainder graph18_60.1 u18_60_1x2x1 18 reps18_60 :=
    close reps18_60 [x11,x2,x12,x31,x41,x47,x52,x8,x0,x4,x5,x42,x13,x38,x39,x18,x48,x53] [946151871981974516236943951659048, 946151871981974516236943951659049, 946151871999683390547705184125020, 946151871999683390547705184125021, 946150711430896560499574297591886, 946150711430896560499574297591887] sub18_60 (by decide +kernel)
  private theorem end18_60_1x2x2 : Remainder graph18_60.1 u18_60_1x2x2 18 reps18_60 :=
    close reps18_60 [x11,x2,x12,x31,x52,x41,x47,x8,x0,x3,x4,x53,x15,x39,x18,x42,x48] [946151871981974516236943951659050, 946151871981974516236943951659051, 946151867448502692682068440383567, 946151867448502692682068440383566, 946151871999683390547705184125022, 946151871999683390547705184125023] sub18_60 (by decide +kernel)
  private theorem end18_60_1x2 : Remainder graph18_60.1 u18_60_1x2 18 reps18_60 := by
    apply split_at [x1]
    have h : ends graph18_60.1 u18_60_1x2 [x1] = [u18_60_1x2x0,u18_60_1x2x1,u18_60_1x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_1x2x0,List.forall_mem_cons.mpr ⟨end18_60_1x2x1,List.forall_mem_cons.mpr ⟨end18_60_1x2x2,(by simp)⟩⟩⟩
  theorem end18_60_1 : Remainder graph18_60.1 s18_60_1 18 reps18_60 := by
    apply split_at [x21]
    have h : ends graph18_60.1 s18_60_1 [x21] = [u18_60_1x0,u18_60_1x1,u18_60_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_1x0,List.forall_mem_cons.mpr ⟨end18_60_1x1,List.forall_mem_cons.mpr ⟨end18_60_1x2,(by simp)⟩⟩⟩
  theorem end18_60_2 : Remainder graph18_60.1 s18_60_2 18 reps18_60 :=
    close reps18_60 [x26,x1,x11,x22,x24,x34,x2,x12,x31,x32,x60,x8,x18,x42,x48,x3,x4,x13,x14,x38,x39,x45] [946151867466211566992829672849429, 946150706897424736944698786316316, 946151867448502692682068440383538, 946150706879715862633937553850429, 946150706879715862633937553850427, 946150706879715862633937553850428, 946151871999683390547705184124978, 946150711430896560499574297591867, 946151871981974516236943951659029, 946150711430896560499574297591868, 946150711413187686188813065125916, 946150711430896560499574297591869] sub18_60 (by decide +kernel)
  private theorem end18_60_3x0 : Remainder graph18_60.1 u18_60_3x0 18 reps18_60 :=
    close reps18_60 [x24,x1,x11,x34,x47,x52,x2,x12,x31,x42,x3,x13,x38,x39,x8,x18,x48] [946150711413187686188813065125924, 946150706879715862633937553850438, 946151871981974516236943951659043, 946151867448502692682068440383557, 946150711413187686188813065125923, 946150706879715862633937553850437, 946151871981974516236943951659044, 946151867448502692682068440383558] sub18_60 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_60_3x1 : Remainder graph18_60.1 u18_60_3x1 18 reps18_60 :=
    close reps18_60 [x34,x1,x11,x22,x41,x32,x2,x12,x53,x5,x15,x39,x8,x18,x42,x48,x0,x3,x4,x13,x14] [946150706897424736944698786316323, 946150711430896560499574297591877, 946150706897424736944698786316324, 946150711430896560499574297591878, 946151867466211566992829672849442, 946151867466211566992829672849441, 946151871999683390547705184124996, 946150711413187686188813065125921, 946150706879715862633937553850436, 946150711413187686188813065125922] sub18_60 (by decide +kernel)
  private theorem end18_60_3x2 : Remainder graph18_60.1 u18_60_3x2 18 reps18_60 :=
    close reps18_60 [x34,x1,x11,x22,x41,x33,x2,x12,x57,x6,x16,x40,x8,x18,x42,x48,x0,x3,x4,x13,x14] [946151867466211566992829672849443, 946151871999683390547705184124997, 946151867466211566992829672849444, 946151871999683390547705184124998, 946150706897424736944698786316322, 946150706897424736944698786316321, 946150711430896560499574297591876, 946151871981974516236943951659041, 946151867448502692682068440383556, 946151871981974516236943951659042] sub18_60 (by decide +kernel)
  theorem end18_60_3 : Remainder graph18_60.1 s18_60_3 18 reps18_60 := by
    apply split_at [x26]
    have h : ends graph18_60.1 s18_60_3 [x26] = [u18_60_3x0,u18_60_3x1,u18_60_3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_3x0,List.forall_mem_cons.mpr ⟨end18_60_3x1,List.forall_mem_cons.mpr ⟨end18_60_3x2,(by simp)⟩⟩⟩
  private theorem end18_60_4x0 : Remainder graph18_60.1 u18_60_4x0 18 reps18_60 :=
    close reps18_60 [x60,x2,x12,x31,x47,x52,x22,x1,x11,x23,x24,x42,x3,x13,x39,x8,x18,x0,x4,x5,x14,x15] [946151867448502692682068440383497, 946151867448502692682068440383498, 946150706879715862633937553850374, 946151867466211566992829672849425, 946151871999683390547705184124943, 946151867466211566992829672849426, 946150706879715862633937553850373, 946151867466211566992829672849424, 946150711430896560499574297591821, 946151871999683390547705184124942] sub18_60 (by decide +kernel)
  private theorem end18_60_4x1 : Remainder graph18_60.1 u18_60_4x1 18 reps18_60 :=
    close reps18_60 [x60,x2,x12,x30,x41,x52,x23,x1,x11,x22,x24,x48,x4,x14,x45,x8,x18,x0,x3,x5,x13,x15] [946151871981974516236943951659017, 946151871981974516236943951659018, 946150711413187686188813065125894, 946151871999683390547705184124945, 946151867466211566992829672849423, 946151871999683390547705184124946, 946150711413187686188813065125893, 946151871999683390547705184124944, 946150706897424736944698786316301, 946151867466211566992829672849422] sub18_60 (by decide +kernel)
  private theorem end18_60_4x2 : Remainder graph18_60.1 u18_60_4x2 18 reps18_60 :=
    close reps18_60 [x30,x2,x12,x60,x41,x47,x24,x1,x11,x22,x23,x5,x15,x39,x45,x8,x18] [946151871999683390547705184124948, 946151871981974516236943951659020, 946151871999683390547705184124947, 946151871981974516236943951659019, 946151867466211566992829672849427, 946151867448502692682068440383499, 946151867466211566992829672849428, 946151867448502692682068440383500] sub18_60 (by decide +kernel)
  theorem end18_60_4 : Remainder graph18_60.1 s18_60_4 18 reps18_60 := by
    apply split_at [x34]
    have h : ends graph18_60.1 s18_60_4 [x34] = [u18_60_4x0,u18_60_4x1,u18_60_4x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_4x0,List.forall_mem_cons.mpr ⟨end18_60_4x1,List.forall_mem_cons.mpr ⟨end18_60_4x2,(by simp)⟩⟩⟩
  private theorem end18_60_5x0 : Remainder graph18_60.1 u18_60_5x0 18 reps18_60 :=
    close reps18_60 [x34,x1,x11,x23,x47,x52,x30,x2,x12,x42,x3,x13,x39,x8,x18,x48,x0,x4,x5,x14,x15] [946150711430896560499574297591808, 946150711430896560499574297591809, 946150706897424736944698786316290, 946151867448502692682068440383488, 946151871981974516236943951659010, 946151867448502692682068440383489, 946150711413187686188813065125895, 946151871981974516236943951659011, 946150706879715862633937553850376, 946151867448502692682068440383492] sub18_60 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_60_5x1 : Remainder graph18_60.1 u18_60_5x1 18 reps18_60 :=
    close reps18_60 [x34,x1,x11,x22,x41,x52,x31,x2,x12,x48,x4,x14,x45,x8,x18,x42,x0,x3,x5,x13,x15] [946150706897424736944698786316288, 946150706897424736944698786316289, 946150711430896560499574297591810, 946151871981974516236943951659008, 946151867448502692682068440383490, 946151871981974516236943951659009, 946150706879715862633937553850375, 946151867448502692682068440383491, 946150711413187686188813065125896, 946151871981974516236943951659012] sub18_60 (by decide +kernel)
  private theorem end18_60_5x2 : Remainder graph18_60.1 u18_60_5x2 18 reps18_60 :=
    close reps18_60 [x22,x1,x11,x34,x41,x47,x2,x12,x30,x31,x53,x5,x15,x39,x45,x8,x18,x42,x48] [946151871999683390547705184124935, 946150711430896560499574297591811, 946151871999683390547705184124936, 946150711430896560499574297591812, 946151867466211566992829672849416, 946150706897424736944698786316292, 946151867466211566992829672849415, 946150706897424736944698786316291] sub18_60 (by decide +kernel)
  theorem end18_60_5 : Remainder graph18_60.1 s18_60_5 18 reps18_60 := by
    apply split_at [x26]
    have h : ends graph18_60.1 s18_60_5 [x26] = [u18_60_5x0,u18_60_5x1,u18_60_5x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_5x0,List.forall_mem_cons.mpr ⟨end18_60_5x1,List.forall_mem_cons.mpr ⟨end18_60_5x2,(by simp)⟩⟩⟩
  private theorem end18_60_6x0 : Remainder graph18_60.1 u18_60_6x0 18 reps18_60 :=
    close reps18_60 [x15,x11,x13,x21,x31,x32,x8,x1,x3,x4,x5,x60,x26,x41,x47,x52,x42] [946150711413187686188813065126157, 946151867448502692682068440383738, 946150706879715862633937553850618, 946151871981974516236943951659277] sub18_60 (by decide +kernel)
  private theorem end18_60_6x1 : Remainder graph18_60.1 u18_60_6x1 18 reps18_60 :=
    close reps18_60 [x15,x0,x13,x2,x31,x32,x26,x1,x22,x23,x24,x60,x41,x47,x8,x42,x48] [946151871999683390547705184125135, 946151867466211566992829672849557, 946150706897424736944698786316437, 946150711430896560499574297592015] sub18_60 (by decide +kernel)
  private theorem end18_60_6x2 : Remainder graph18_60.1 u18_60_6x2 18 reps18_60 :=
    close reps18_60 [x0,x11,x13,x2,x21,x31,x52,x53,x5,x24,x39,x60,x26,x41,x47,x8,x42,x48,x3,x22,x38] [946151867466211566992829672849558, 946151867466211566992829672849559, 946150711430896560499574297592017, 946150706897424736944698786316436, 946151871981974516236943951659278, 946151871981974516236943951659279, 946151871999683390547705184125133, 946151871999683390547705184125136, 946150711430896560499574297592018, 946150711430896560499574297592014, 946150706879715862633937553850617, 946150706879715862633937553850616] sub18_60 (by decide +kernel)
  private theorem end18_60_6x3 : Remainder graph18_60.1 u18_60_6x3 18 reps18_60 :=
    close reps18_60 [x0,x11,x13,x2,x21,x31,x56,x57,x6,x25,x40,x60,x26,x41,x47,x8,x42,x48,x3,x22,x38] [946150706897424736944698786316438, 946150706897424736944698786316439, 946151871999683390547705184125137, 946151867466211566992829672849556, 946150711413187686188813065126158, 946150711413187686188813065126159, 946150711430896560499574297592013, 946150711430896560499574297592016, 946151871999683390547705184125138, 946151871999683390547705184125134, 946151867448502692682068440383737, 946151867448502692682068440383736] sub18_60 (by decide +kernel)
  theorem end18_60_6 : Remainder graph18_60.1 s18_60_6 18 reps18_60 := by
    apply split_at [x12]
    have h : ends graph18_60.1 s18_60_6 [x12] = [u18_60_6x0,u18_60_6x1,u18_60_6x2,u18_60_6x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_6x0,List.forall_mem_cons.mpr ⟨end18_60_6x1,List.forall_mem_cons.mpr ⟨end18_60_6x2,List.forall_mem_cons.mpr ⟨end18_60_6x3,(by simp)⟩⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_60_7x0 : Remainder graph18_60.1 u18_60_7x0 18 reps18_60 :=
    close reps18_60 [x12,x2,x31,x60,x41,x47,x11,x0,x13,x15,x1,x22,x23,x24,x8,x42,x48,x53,x3,x4,x5,x38,x39,x45] [946150711413187686188813065126150, 946151871981974516236943951659274, 946151871981974516236943951659271, 946151867448502692682068440383734, 946151871981974516236943951659272, 946151871981974516236943951659273, 946151867466211566992829672849554, 946151871981974516236943951659275, 946150706879715862633937553850609, 946151871981974516236943951659276, 946151867466211566992829672849555, 946150706879715862633937553850610] sub18_60 (by decide +kernel)
  private theorem end18_60_7x1 : Remainder graph18_60.1 u18_60_7x1 18 reps18_60 :=
    close reps18_60 [x60,x12,x2,x21,x26,x0,x11,x13,x15,x48,x4,x23,x38,x45,x8,x42,x53,x1,x3,x5,x22,x24,x39] [946151867448502692682068440383735, 946150706879715862633937553850613, 946151871999683390547705184125132, 946150711430896560499574297592011, 946150711430896560499574297592010, 946150711430896560499574297592009, 946150706879715862633937553850611, 946150706879715862633937553850612, 946150711430896560499574297592008, 946150706897424736944698786316433, 946150711430896560499574297592007, 946150711430896560499574297592006] sub18_60 (by decide +kernel)
  theorem end18_60_7 : Remainder graph18_60.1 s18_60_7 18 reps18_60 := by
    apply split_at [x34]
    have h : ends graph18_60.1 s18_60_7 [x34] = [u18_60_7x0,u18_60_7x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_7x0,List.forall_mem_cons.mpr ⟨end18_60_7x1,(by simp)⟩⟩
  private theorem end18_60_8x0 : Remainder graph18_60.1 u18_60_8x0 18 reps18_60 :=
    close reps18_60 [x12,x11,x13,x60,x42,x48,x2,x1,x3,x4,x5,x21,x31,x32,x26,x41,x47,x52,x22,x23,x24,x38,x39,x45] [946151867448502692682068440383724, 946151871999683390547705184125117, 946151871981974516236943951659267, 946151871999683390547705184125118, 946151867448502692682068440383725, 946151867466211566992829672849550, 946151867448502692682068440383726, 946151871999683390547705184125120, 946151871999683390547705184125119, 946151871999683390547705184125121, 946150711430896560499574297591986, 946151867448502692682068440383727] sub18_60 (by decide +kernel)
  private theorem end18_60_8x1 : Remainder graph18_60.1 u18_60_8x1 18 reps18_60 :=
    close reps18_60 [x60,x12,x0,x11,x8,x2,x21,x31,x32,x41,x3,x22,x38,x39,x26,x47,x52,x1,x4,x5,x23,x24,x45] [946151871981974516236943951659269, 946151867448502692682068440383728, 946151871999683390547705184125124, 946151871999683390547705184125125, 946151867466211566992829672849552, 946151867466211566992829672849551, 946150711413187686188813065126144, 946151871981974516236943951659268, 946151871999683390547705184125122, 946151871999683390547705184125123, 946150711430896560499574297591988, 946150711430896560499574297591987] sub18_60 (by decide +kernel)
  theorem end18_60_8 : Remainder graph18_60.1 s18_60_8 18 reps18_60 := by
    apply split_at [x18]
    have h : ends graph18_60.1 s18_60_8 [x18] = [u18_60_8x0,u18_60_8x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_8x0,List.forall_mem_cons.mpr ⟨end18_60_8x1,(by simp)⟩⟩
  private theorem end18_60_9x0 : Remainder graph18_60.1 u18_60_9x0 18 reps18_60 :=
    close reps18_60 [x18,x11,x34,x21,x31,x8,x1,x3,x4,x5,x26,x41,x47,x52,x42,x48,x53,x22,x23,x24,x38,x39,x45] [946150711413187686188813065126143, 946151867448502692682068440383722, 946150706879715862633937553850597, 946151867448502692682068440383721, 946150711413187686188813065126142, 946150711413187686188813065126141, 946150711413187686188813065126140, 946151867448502692682068440383719, 946151867448502692682068440383720, 946151867448502692682068440383718, 946150706879715862633937553850596, 946150711413187686188813065126139] sub18_60 (by decide +kernel)
  private theorem end18_60_9x1 : Remainder graph18_60.1 u18_60_9x1 18 reps18_60 :=
    close reps18_60 [x34,x18,x0,x13,x2,x26,x1,x22,x23,x24,x41,x47,x52,x8,x42,x48,x53,x3,x4,x5,x38,x39,x45] [946151871999683390547705184125116, 946150711430896560499574297591985, 946151871999683390547705184125115, 946151871999683390547705184125114, 946151871999683390547705184125113, 946151871999683390547705184125112, 946151867448502692682068440383723, 946151871999683390547705184125111, 946151871999683390547705184125110, 946151871999683390547705184125109, 946151871981974516236943951659266, 946151871981974516236943951659265] sub18_60 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_60_9 : Remainder graph18_60.1 s18_60_9 18 reps18_60 := by
    apply split_at [x12]
    have h : ends graph18_60.1 s18_60_9 [x12] = [u18_60_9x0,u18_60_9x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_9x0,List.forall_mem_cons.mpr ⟨end18_60_9x1,(by simp)⟩⟩
  private theorem end18_60_10x0 : Remainder graph18_60.1 u18_60_10x0 18 reps18_60 :=
    close reps18_60 [x18,x34,x26,x47,x8,x48,x13,x0,x11,x15,x2,x21,x31,x32,x3,x22,x38,x39,x1,x4,x5,x23,x24,x45] [946151867448502692682068440383715, 946150706879715862633937553850592, 946151867466211566992829672849549, 946150711430896560499574297591970, 946151867448502692682068440383714, 946151871999683390547705184125094, 946150711430896560499574297591971, 946151871999683390547705184125096, 946151871999683390547705184125098, 946151871999683390547705184125095, 946151871999683390547705184125097, 946151871999683390547705184125099] sub18_60 (by decide +kernel)
  private theorem end18_60_10x1 : Remainder graph18_60.1 u18_60_10x1 18 reps18_60 :=
    close reps18_60 [x34,x26,x41,x18,x8,x42,x0,x11,x13,x15,x31,x2,x21,x32,x4,x23,x38,x45,x1,x3,x5,x22,x24,x39] [946151871999683390547705184125102, 946150711430896560499574297591972, 946151871999683390547705184125101, 946151871999683390547705184125100, 946151867448502692682068440383713, 946151867466211566992829672849546, 946151871999683390547705184125104, 946150711430896560499574297591973, 946151867466211566992829672849547, 946151871999683390547705184125103, 946151867466211566992829672849548, 946150706897424736944698786316425] sub18_60 (by decide +kernel)
  theorem end18_60_10 : Remainder graph18_60.1 s18_60_10 18 reps18_60 := by
    apply split_at [x60]
    have h : ends graph18_60.1 s18_60_10 [x60] = [u18_60_10x0,u18_60_10x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_10x0,List.forall_mem_cons.mpr ⟨end18_60_10x1,(by simp)⟩⟩
  private theorem end18_60_11x0 : Remainder graph18_60.1 u18_60_11x0 18 reps18_60 :=
    close reps18_60 [x15,x11,x13,x42,x48,x53,x2,x1,x3,x4,x5,x34,x21,x31,x26,x41,x47] [946150711430896560499574297591969, 946150711430896560499574297591965, 946151871999683390547705184125085, 946151871999683390547705184125089] sub18_60 (by decide +kernel)
  private theorem end18_60_11x1 : Remainder graph18_60.1 u18_60_11x1 18 reps18_60 :=
    close reps18_60 [x15,x0,x11,x8,x48,x53,x34,x2,x21,x31,x32,x41,x3,x22,x38,x39,x26] [946151871999683390547705184125082, 946151871999683390547705184125084, 946150711430896560499574297591964, 946150711430896560499574297591962] sub18_60 (by decide +kernel)
  private theorem end18_60_11x2 : Remainder graph18_60.1 u18_60_11x2 18 reps18_60 :=
    close reps18_60 [x0,x11,x13,x8,x42,x48,x32,x34,x2,x21,x31,x52,x5,x24,x39,x26,x41,x47,x1,x22,x23] [946150706897424736944698786316423, 946150706897424736944698786316422, 946151867466211566992829672849540, 946151867466211566992829672849541, 946151871999683390547705184125088, 946151871999683390547705184125087, 946151871999683390547705184125086, 946151871999683390547705184125081, 946150706897424736944698786316424, 946150706879715862633937553850591, 946150711430896560499574297591963, 946150711430896560499574297591960] sub18_60 (by decide +kernel)
  private theorem end18_60_11x3 : Remainder graph18_60.1 u18_60_11x3 18 reps18_60 :=
    close reps18_60 [x0,x11,x13,x8,x42,x48,x33,x34,x2,x21,x31,x56,x6,x25,x40,x26,x41,x47,x1,x22,x23] [946151867466211566992829672849543, 946151867466211566992829672849542, 946150706897424736944698786316420, 946150706897424736944698786316421, 946150711430896560499574297591968, 946150711430896560499574297591967, 946150711430896560499574297591966, 946150711430896560499574297591961, 946151867466211566992829672849544, 946151867448502692682068440383711, 946151871999683390547705184125083, 946151871999683390547705184125080] sub18_60 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_60_11 : Remainder graph18_60.1 s18_60_11 18 reps18_60 := by
    apply split_at [x18]
    have h : ends graph18_60.1 s18_60_11 [x18] = [u18_60_11x0,u18_60_11x1,u18_60_11x2,u18_60_11x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_11x0,List.forall_mem_cons.mpr ⟨end18_60_11x1,List.forall_mem_cons.mpr ⟨end18_60_11x2,List.forall_mem_cons.mpr ⟨end18_60_11x3,(by simp)⟩⟩⟩⟩
  private theorem end18_60_12x0 : Remainder graph18_60.1 u18_60_12x0 18 reps18_60 :=
    close reps18_60 [x15,x11,x14,x2,x8,x1,x4,x5,x30,x21,x31,x32,x41,x42,x22,x39,x60,x26,x47] [946150711430896560499574297591937, 946150711430896560499574297591938, 946151871999683390547705184125058, 946151871999683390547705184125057] sub18_60 (by decide +kernel)
  private theorem end18_60_12x1 : Remainder graph18_60.1 u18_60_12x1 18 reps18_60 :=
    close reps18_60 [x15,x0,x14,x21,x26,x1,x23,x24,x30,x2,x31,x32,x41,x42,x3,x39,x60,x8,x48] [946151867448502692682068440383710, 946151867466211566992829672849539, 946150706897424736944698786316419, 946150706879715862633937553850590] sub18_60 (by decide +kernel)
  private theorem end18_60_12x2 : Remainder graph18_60.1 u18_60_12x2 18 reps18_60 :=
    close reps18_60 [x0,x11,x14,x30,x32,x2,x21,x31,x41,x42,x3,x22,x52,x53,x5,x24,x60,x26,x47,x8,x48] [946151867466211566992829672849537, 946151867466211566992829672849538, 946150711413187686188813065126110, 946150711430896560499574297591939] sub18_60 (by decide +kernel)
  private theorem end18_60_12x3 : Remainder graph18_60.1 u18_60_12x3 18 reps18_60 :=
    close reps18_60 [x0,x11,x14,x30,x33,x2,x21,x31,x41,x42,x3,x22,x56,x57,x6,x25,x60,x26,x47,x8,x48] [946150706897424736944698786316417, 946150706897424736944698786316418, 946151871981974516236943951659230, 946151871999683390547705184125059] sub18_60 (by decide +kernel)
  theorem end18_60_12 : Remainder graph18_60.1 s18_60_12 18 reps18_60 := by
    apply split_at [x13]
    have h : ends graph18_60.1 s18_60_12 [x13] = [u18_60_12x0,u18_60_12x1,u18_60_12x2,u18_60_12x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_12x0,List.forall_mem_cons.mpr ⟨end18_60_12x1,List.forall_mem_cons.mpr ⟨end18_60_12x2,List.forall_mem_cons.mpr ⟨end18_60_12x3,(by simp)⟩⟩⟩⟩
  private theorem end18_60_13x0 : Remainder graph18_60.1 u18_60_13x0 18 reps18_60 :=
    close reps18_60 [x30,x2,x31,x60,x41,x47,x11,x0,x13,x14,x15,x1,x22,x23,x24,x8,x42,x48,x53] [946151871981974516236943951659227, 946150711413187686188813065126106, 946151867448502692682068440383708, 946151867466211566992829672849530, 946151871981974516236943951659228, 946151871999683390547705184125050, 946151867448502692682068440383707, 946150706879715862633937553850586] sub18_60 (by decide +kernel)
  private theorem end18_60_13x1 : Remainder graph18_60.1 u18_60_13x1 18 reps18_60 :=
    close reps18_60 [x60,x2,x21,x31,x26,x13,x0,x11,x14,x15,x42,x3,x22,x39,x8,x48,x53,x1,x4,x5,x24,x45] [946150711430896560499574297591927, 946151867466211566992829672849534, 946150711430896560499574297591928, 946151871999683390547705184125053, 946151867466211566992829672849535, 946151867466211566992829672849536, 946151871999683390547705184125051, 946151871999683390547705184125052, 946151867448502692682068440383709, 946150706897424736944698786316409] sub18_60 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_60_13x2 : Remainder graph18_60.1 u18_60_13x2 18 reps18_60 :=
    close reps18_60 [x60,x2,x21,x30,x26,x14,x0,x11,x13,x15,x48,x4,x23,x45,x8,x42,x53,x1,x3,x5,x24,x39] [946150706897424736944698786316407, 946151871999683390547705184125054, 946150706897424736944698786316408, 946151867466211566992829672849533, 946151871999683390547705184125055, 946151871999683390547705184125056, 946151867466211566992829672849531, 946151867466211566992829672849532, 946151871981974516236943951659229, 946150711430896560499574297591929] sub18_60 (by decide +kernel)
  theorem end18_60_13 : Remainder graph18_60.1 s18_60_13 18 reps18_60 := by
    apply split_at [x34]
    have h : ends graph18_60.1 s18_60_13 [x34] = [u18_60_13x0,u18_60_13x1,u18_60_13x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_13x0,List.forall_mem_cons.mpr ⟨end18_60_13x1,List.forall_mem_cons.mpr ⟨end18_60_13x2,(by simp)⟩⟩⟩
  private theorem end18_60_14x0 : Remainder graph18_60.1 u18_60_14x0 18 reps18_60 :=
    close reps18_60 [x13,x11,x14,x60,x42,x48,x2,x1,x3,x4,x5,x21,x30,x31,x32,x26,x41,x47,x52] [946151867448502692682068440383704, 946150706879715862633937553850580, 946151867466211566992829672849517, 946151871981974516236943951659223, 946151871999683390547705184125037, 946151867448502692682068440383703, 946151871981974516236943951659224, 946150711413187686188813065126100] sub18_60 (by decide +kernel)
  private theorem end18_60_14x1 : Remainder graph18_60.1 u18_60_14x1 18 reps18_60 :=
    close reps18_60 [x60,x0,x11,x14,x8,x30,x2,x21,x31,x32,x41,x3,x22,x39,x26,x47,x52,x1,x5,x23,x24,x45] [946151867466211566992829672849523, 946151867466211566992829672849524, 946151867466211566992829672849525, 946151867466211566992829672849526, 946151871999683390547705184125042, 946151871999683390547705184125041, 946151871999683390547705184125038, 946151871999683390547705184125039, 946151871981974516236943951659225, 946151871999683390547705184125040] sub18_60 (by decide +kernel)
  private theorem end18_60_14x2 : Remainder graph18_60.1 u18_60_14x2 18 reps18_60 :=
    close reps18_60 [x60,x0,x11,x13,x8,x31,x2,x21,x30,x32,x47,x4,x23,x45,x26,x41,x52,x1,x5,x22,x24,x39] [946151871999683390547705184125043, 946151871999683390547705184125044, 946151871999683390547705184125045, 946151871999683390547705184125046, 946151867466211566992829672849522, 946151867466211566992829672849521, 946151867466211566992829672849518, 946151867466211566992829672849519, 946151867448502692682068440383705, 946151867466211566992829672849520] sub18_60 (by decide +kernel)
  theorem end18_60_14 : Remainder graph18_60.1 s18_60_14 18 reps18_60 := by
    apply split_at [x18]
    have h : ends graph18_60.1 s18_60_14 [x18] = [u18_60_14x0,u18_60_14x1,u18_60_14x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_14x0,List.forall_mem_cons.mpr ⟨end18_60_14x1,List.forall_mem_cons.mpr ⟨end18_60_14x2,(by simp)⟩⟩⟩
  private theorem end18_60_15x0 : Remainder graph18_60.1 u18_60_15x0 18 reps18_60 :=
    close reps18_60 [x13,x11,x14,x42,x48,x2,x1,x3,x4,x5,x34,x21,x30,x31,x26,x41,x47,x52] [946151867466211566992829672849515, 946151867448502692682068440383701, 946151871981974516236943951659221, 946151871999683390547705184125035] sub18_60 (by decide +kernel)
  private theorem end18_60_15x1 : Remainder graph18_60.1 u18_60_15x1 18 reps18_60 :=
    close reps18_60 [x0,x11,x14,x8,x48,x53,x30,x34,x2,x21,x31,x41,x3,x22,x39,x26,x47,x52,x1,x23,x24] [946150711430896560499574297591907, 946150711430896560499574297591908, 946150706897424736944698786316384, 946150706897424736944698786316385, 946150706879715862633937553850579, 946150706897424736944698786316386, 946151867466211566992829672849510, 946151867466211566992829672849509, 946151871981974516236943951659222, 946151871999683390547705184125032, 946151871999683390547705184125034, 946151871999683390547705184125033] sub18_60 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_60_15x2 : Remainder graph18_60.1 u18_60_15x2 18 reps18_60 :=
    close reps18_60 [x0,x11,x13,x8,x42,x53,x31,x34,x2,x21,x30,x47,x4,x23,x45,x26,x41,x52,x1,x22,x24] [946150706897424736944698786316387, 946150706897424736944698786316388, 946150711430896560499574297591904, 946150711430896560499574297591905, 946150711413187686188813065126099, 946150711430896560499574297591906, 946151871999683390547705184125030, 946151871999683390547705184125029, 946151867448502692682068440383702, 946151867466211566992829672849512, 946151867466211566992829672849514, 946151867466211566992829672849513] sub18_60 (by decide +kernel)
  private theorem end18_60_15x3 : Remainder graph18_60.1 u18_60_15x3 18 reps18_60 :=
    close reps18_60 [x13,x0,x11,x8,x42,x48,x34,x2,x21,x30,x31,x52,x5,x24,x39,x45,x26] [946151871999683390547705184125031, 946151871999683390547705184125036, 946151867466211566992829672849516, 946151867466211566992829672849511] sub18_60 (by decide +kernel)
  theorem end18_60_15 : Remainder graph18_60.1 s18_60_15 18 reps18_60 := by
    apply split_at [x18]
    have h : ends graph18_60.1 s18_60_15 [x18] = [u18_60_15x0,u18_60_15x1,u18_60_15x2,u18_60_15x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_60_15x0,List.forall_mem_cons.mpr ⟨end18_60_15x1,List.forall_mem_cons.mpr ⟨end18_60_15x2,List.forall_mem_cons.mpr ⟨end18_60_15x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_60_0 : Remainder graph18_60.1 s18_60_16 18 reps18_60 := by
    apply branch18_60_0
    unfold kids18_60_0
    exact List.forall_mem_cons.mpr ⟨end18_60_0,List.forall_mem_cons.mpr ⟨end18_60_1,List.forall_mem_cons.mpr ⟨end18_60_2,List.forall_mem_cons.mpr ⟨end18_60_3,(by simp)⟩⟩⟩⟩
  private theorem joined18_60_1 : Remainder graph18_60.1 s18_60_17 18 reps18_60 := by
    apply branch18_60_1
    unfold kids18_60_1
    exact List.forall_mem_cons.mpr ⟨end18_60_4,List.forall_mem_cons.mpr ⟨end18_60_5,(by simp)⟩⟩
  private theorem joined18_60_2 : Remainder graph18_60.1 s18_60_18 18 reps18_60 := by
    apply branch18_60_2
    unfold kids18_60_2
    exact List.forall_mem_cons.mpr ⟨end18_60_6,List.forall_mem_cons.mpr ⟨end18_60_7,List.forall_mem_cons.mpr ⟨end18_60_8,List.forall_mem_cons.mpr ⟨end18_60_9,List.forall_mem_cons.mpr ⟨end18_60_10,List.forall_mem_cons.mpr ⟨end18_60_11,(by simp)⟩⟩⟩⟩⟩⟩
  private theorem joined18_60_3 : Remainder graph18_60.1 s18_60_19 18 reps18_60 := by
    apply branch18_60_3
    unfold kids18_60_3
    exact List.forall_mem_cons.mpr ⟨end18_60_12,List.forall_mem_cons.mpr ⟨end18_60_13,List.forall_mem_cons.mpr ⟨end18_60_14,List.forall_mem_cons.mpr ⟨end18_60_15,(by simp)⟩⟩⟩⟩
  private theorem joined18_60_4 : Remainder graph18_60.1 s18_60_20 18 reps18_60 := by
    apply branch18_60_4
    unfold kids18_60_4
    exact List.forall_mem_cons.mpr ⟨joined18_60_0,List.forall_mem_cons.mpr ⟨joined18_60_1,List.forall_mem_cons.mpr ⟨joined18_60_2,List.forall_mem_cons.mpr ⟨joined18_60_3,(by simp)⟩⟩⟩⟩
end
theorem checked18_60 : Pack.Checked graph18_60.1 18 reps18_60 :=
  Orchard.Stage.finish joined18_60_4
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_60LLLL : passes 18 ((((reps18_60.take 136).take 68).take 34).take 17) = true := by decide +kernel
  private theorem good18_60LLLR : passes 18 ((((reps18_60.take 136).take 68).take 34).drop 17) = true := by decide +kernel
  private theorem good18_60LLL : passes 18 (((reps18_60.take 136).take 68).take 34) = true := divide 17 good18_60LLLL good18_60LLLR
  private theorem good18_60LLRL : passes 18 ((((reps18_60.take 136).take 68).drop 34).take 17) = true := by decide +kernel
  private theorem good18_60LLRR : passes 18 ((((reps18_60.take 136).take 68).drop 34).drop 17) = true := by decide +kernel
  private theorem good18_60LLR : passes 18 (((reps18_60.take 136).take 68).drop 34) = true := divide 17 good18_60LLRL good18_60LLRR
  private theorem good18_60LL : passes 18 ((reps18_60.take 136).take 68) = true := divide 34 good18_60LLL good18_60LLR
  private theorem good18_60LRLL : passes 18 ((((reps18_60.take 136).drop 68).take 34).take 17) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_60LRLR : passes 18 ((((reps18_60.take 136).drop 68).take 34).drop 17) = true := by decide +kernel
  private theorem good18_60LRL : passes 18 (((reps18_60.take 136).drop 68).take 34) = true := divide 17 good18_60LRLL good18_60LRLR
  private theorem good18_60LRRL : passes 18 ((((reps18_60.take 136).drop 68).drop 34).take 17) = true := by decide +kernel
  private theorem good18_60LRRR : passes 18 ((((reps18_60.take 136).drop 68).drop 34).drop 17) = true := by decide +kernel
  private theorem good18_60LRR : passes 18 (((reps18_60.take 136).drop 68).drop 34) = true := divide 17 good18_60LRRL good18_60LRRR
  private theorem good18_60LR : passes 18 ((reps18_60.take 136).drop 68) = true := divide 34 good18_60LRL good18_60LRR
  private theorem good18_60L : passes 18 (reps18_60.take 136) = true := divide 68 good18_60LL good18_60LR
  private theorem good18_60RLLL : passes 18 ((((reps18_60.drop 136).take 68).take 34).take 17) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_60RLLR : passes 18 ((((reps18_60.drop 136).take 68).take 34).drop 17) = true := by decide +kernel
  private theorem good18_60RLL : passes 18 (((reps18_60.drop 136).take 68).take 34) = true := divide 17 good18_60RLLL good18_60RLLR
  private theorem good18_60RLRL : passes 18 ((((reps18_60.drop 136).take 68).drop 34).take 17) = true := by decide +kernel
  private theorem good18_60RLRR : passes 18 ((((reps18_60.drop 136).take 68).drop 34).drop 17) = true := by decide +kernel
  private theorem good18_60RLR : passes 18 (((reps18_60.drop 136).take 68).drop 34) = true := divide 17 good18_60RLRL good18_60RLRR
  private theorem good18_60RL : passes 18 ((reps18_60.drop 136).take 68) = true := divide 34 good18_60RLL good18_60RLR
  private theorem good18_60RRLL : passes 18 ((((reps18_60.drop 136).drop 68).take 34).take 17) = true := by decide +kernel
  private theorem good18_60RRLR : passes 18 ((((reps18_60.drop 136).drop 68).take 34).drop 17) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_60RRL : passes 18 (((reps18_60.drop 136).drop 68).take 34) = true := divide 17 good18_60RRLL good18_60RRLR
  private theorem good18_60RRRL : passes 18 ((((reps18_60.drop 136).drop 68).drop 34).take 17) = true := by decide +kernel
  private theorem good18_60RRRR : passes 18 ((((reps18_60.drop 136).drop 68).drop 34).drop 17) = true := by decide +kernel
  private theorem good18_60RRR : passes 18 (((reps18_60.drop 136).drop 68).drop 34) = true := divide 17 good18_60RRRL good18_60RRRR
  private theorem good18_60RR : passes 18 ((reps18_60.drop 136).drop 68) = true := divide 34 good18_60RRL good18_60RRR
  private theorem good18_60R : passes 18 (reps18_60.drop 136) = true := divide 68 good18_60RL good18_60RR
  private theorem good18_60 : passes 18 reps18_60 = true := divide 136 good18_60L good18_60R
end
theorem valid18_60 : ∀ k ∈ reps18_60, Packing (Keys.row 18 k) := sound good18_60
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_60 : List Nat := []
def set18_60_0 : List Pair := (Classify.Pack.Term.reps18_60.drop 0).zip [.s 0xb00080003030002010008004a080c0002000404000840001e000a041a013e00cf,.s 0x22000a20030003000100002004000c0060000200020002010201a600020902006402c1,.a 0xb1a23a2637825343605161495f5701712940192419240 0x60020365 1 [0x1410180000245b,0x2010001678],.s 0x1202010069080100040000040000310921030100030003004a0c1c010100010193061e,.s 0xa0001021100610000000200030032042200000000050200180105000301450c1c0614,.s 0x9001400010040000406030033000a09400301000312030230006608000005009a0500,.a 0xb1a23a2638825942407170534f4610513690193619360 0x20000245 1 [0xc1000145b,0x820001678],.s 0x10000000000040003000200030003030100030000010000190000021900820100]
def set18_60_8 : List Pair := (Classify.Pack.Term.reps18_60.drop 8).zip [.a 0xb1a23a273682635370417915690546f51200162416240 0x60080000 1 [0x30201c10002478,0x240000189a],.s 0x100022110080302000902620200061410080106000a064201020038126a002201ae010c,.s 0x30203000b0303000302230006051200760006000a020a017a00b806000134010c0004,.s 0x1400000061000400040006006309030002030100030202036008090801020000bb0504,.a 0xb1a23a273890517826577034651263f34100162416240 0x60020000 2 [0x2c0000145b,0x2c3014202010003489,0xc1000169a],.s 0x9000a00090049000406030c03000a04710301000318030030006401000001028a0106,.s 0x30002010a00000002060200060132046c0000000001120112032c01060104007e070a,.s 0x100611409100c000111040562120010110001000508521212004f0403085d018d0c18]
def set18_60_16 : List Pair := (Classify.Pack.Term.reps18_60.drop 16).zip [.s 0x3000a030203000600000c0460004e0106000a0140000600680108010002820204,.a 0xb1a23a2837907158356771425f5601613240123412340 0x20000567 1 [0x3040c0000245b,0xc10001489],.a 0xb1a23a2837905178356770425f5610413620123612360 0x40000000 4 [0x2080e08180000345b,0x1000001489,0x80000169a],.s 0x504000142000005000163060000040006000000000056000810040020011209080008,.s 0x300090009000100030303000a007404020100000600000170001a00020500018c010a,.s 0x201000100002301020300000e011200040010000804660136002204600132001603cd,.s 0x100002111090020000003030100050000060000000a0060103200481448002a01060a08,.s 0x50045000c022012040001006111080441000100030003086108780400001810de0101]
def set18_60_24 : List Pair := (Classify.Pack.Term.reps18_60.drop 24).zip [.s 0x2510080022000900811010000507010081030014000010029a0020080100180824,.s 0x1004d000001120a01000004040810054100000000000200790a1c014100081058020a,.s 0x1000000050502000900800204000500050080030000020432021b00040131018a0403,.s 0x48000c01040a0c008106600a140041008103000109041019c60201020908240005,.s 0x5000004000003012103030106010000061100000a0008007a110e0020011001080607,.s 0x1010003000a000a008100060206008000020302040600220128040800280104408b,.s 0x21000200000201000203001002000a00040000000810080068000600020002017e00c1,.s 0x300021600000d0600080085063100250045038003060243002302330824010100d30125]
def set18_60_32 : List Pair := (Classify.Pack.Term.reps18_60.drop 32).zip [.s 0x12000a00440401000d00800a440a150061008003000801040110231004000411ca0107,.s 0x6000002000008002300030522002200022120000201000002011403000420011406c9,.s 0x30009000b02010300040c001a000400080008000a0048003604000010011000cf,.s 0x60000000c000c0002000306240024000321210003040200200000010106000321020b,.s 0x10009000800060003060000050003000100030001004903350400020100480027,.s 0xc0000000a00010001060400040001000100030000040902000400000001de0005,.s 0x4c000805080181000000000405008003090400064100ce000202610081062f,.s 0x112004400000024010001000014023009210001000901402460080e0560040904800208]
def set18_60_40 : List Pair := (Classify.Pack.Term.reps18_60.drop 40).zip [.s 0x300080002000000000000002c0000010a000005040122011801020500013c0300,.s 0x600020010000000000000002c00000406000005040122040005020102013a090c,.s 0x600030011000000000000002c00000506000005020102013a0504012204000603,.s 0x200090003000000000000002c0000010a000001020500013c0504012201180a09,.s 0x120045004a201806010001060c0c010265000100030502042108180408001001ce0406,.s 0x12000a004c00020001000006040910006400000000080104400a2120040c0401590301,.s 0x422010124040204214100000a2d0109026500000000010002500050006800100308002c,.a 0xb1a24a27368253430271f261070594514690194619460 0x40000198 8 [0x140000135b]]
def set18_60_48 : List Pair := (Classify.Pack.Term.reps18_60.drop 48).zip [.s 0xc0000000a000900810a09000500050081030000000601019c0000080000010300,.a 0xb1a24a273682534370127159450469f46100192619260 0x40001ab8 2 [0x100000135b],.a 0xb1a25a236990715826355046771324f46100123612360 0xa0020000 11 [0x1c0c0a82002040240000434b,0x4c00001489,0xe01000178a],.s 0x90009000500010004000100010001000100030003023800320400060000da0201,.s 0x42001102200a00021100010911064900010003000300600031040000011683010c,.a 0xb1a25a273890715826577143650364f31200162416240 0x20060000 1 [0x80000134b],.s 0xc0047001102410a09027000000c11064800000000000000391658020004010800020f,.s 0x1000c0041030c000d067000810409060900810300011108140691020300740e200001]
def set18_60_56 : List Pair := (Classify.Pack.Term.reps18_60.drop 56).zip [.s 0x8024000080308004001000611004100010005040100451809020200551493000a,.s 0x30002080209020003000000000000500079000000000143002112380424043008002004,.s 0x6020a0408000500140024008100180230008103000404062004c20123022800210208,.a 0xb1a25a236890516827355146770413f46200123612360 0x1c0020000 818 [0xa890c0147a100234c1000334b,0x277e0805f30080bd3000003489,0x2a24401a2e860690d0809f9a080805c0000579a],.a 0xb1a25a236882735360717054661295f51400192419240 0x60100000 1 [0x100000134b,0x1090208010700c50004489,0xc0000179a],.s 0x1080000100014010300030502000300010003001002500902041303010057000a,.s 0x9010a020300060081000a00800e060004030200160808010a000404140104408b,.s 0x301020200050100000100040105012100410301000c0055004002d80022027100820221]
def set18_60_64 : List Pair := (Classify.Pack.Term.reps18_60.drop 64).zip [.s 0xc0000000406040081000800090081030301000201000405010205025f0000,.s 0x900000040040000090041000506000001030000090041101012d300010000103a0104,.s 0x220001100000021100000000000005000000650000010008000058090500180008000a,.s 0x140000000000050a090081000900810005030009000205029e0100080000030000,.a 0xb1a25a2367826373605161495f5701712940192419240 0x20040365 1 [0x80000134b,0xc10001458],.a 0xb1a25a236782735360717059461295f51400192419240 0x4004019a 4 [0x818082000234b,0x30805180e281030004468,0xa080c0000289a],.a 0xb1a25a236782735370617159450469f41200192619260 0x6004019a 5 [0x1c202c10140000334b,0x203018400820003468,0xc100c0000289a],.s 0x30000010209000d0301060400010131005100010003016302280432040400340cdb0627]
def set18_60_72 : List Pair := (Classify.Pack.Term.reps18_60.drop 72).zip [.a 0xb1a25a26378273630251f241057069716940194619460 0x40000198 8 [0x140000134b],.a 0xb1a25a26378273530261f241067095715940194519450 0x4002019a 6 [0x1c0000134b],.s 0x2010008000c000506050081001100090081030004000204049a000302280029050a,.a 0xb1a25a263782736350125716970694f61400192419240 0x40020198 4 [0x140000189a],.a 0xb1a25a263782735360126719570594f51400192419240 0x4002019a 6 [0x180000134b],.a 0xb1a25a263782735360126157970514f59400192419240 0x20040000 2 [0x800001468],.a 0xb1a25a2637823453605161495f5701712940192419240 0x40020365 3 [0x4081c0000234b,0xc1000189a],.s 0x100030004000100070182010a00830304030500400017010900000149009b0a0a]
def set18_60_80 : List Pair := (Classify.Pack.Term.reps18_60.drop 80).zip [.s 0x5000400010001000100010001000300000200001a0000020000da0101,.a 0xb1a25a27368263730251f241057069716940194619460 0x20000000 2 [0x800001458],.s 0x50000000100040001000100010001000300000200001a0000020000da0101,.a 0xb1a25a27368263530271f241070596561940194619460 0x20000000 2 [0xc00001478],.s 0x500000000000100080001000100010001000300000800001c0000020100dc0101,.s 0x600010004000200090064000100050001026100030201000000190000001c01930006,.s 0x60000020900090321002100000011067100000000040000300c500202002000000322,.s 0x1001100050081000903010081030001040218049c0202000900160000]
def set18_60_88 : List Pair := (Classify.Pack.Term.reps18_60.drop 88).zip [.s 0xa00000254023100010004000004110070000000000404020000490003027104330321,.s 0x80000000d0004000000840109000003810309054008000240000100410022002b,.s 0x220005200a0002210003050005000503000a65000900080459019c040108000025030c,.s 0x100000000000500050081000900810301030001050219019602020005001a0000,.s 0x1100010001090100000000000000000001000004130007001e08010001001e0606,.a 0xb1a25a2736823473507170695f5140612940192419240 0x40001ab8 2 [0x100000134b],.s 0x1000010001080100000000000000000001000008010001001e04130007001e0606,.a 0xb1a25a2736823473705171695f5041412690192619260 0x20001ab8 1 []]
def set18_60_96 : List Pair := (Classify.Pack.Term.reps18_60.drop 96).zip [.s 0x30009000b00020003030200060102046a000400220424040e0100000a050801bc0409,.s 0x3000b000b030303000102000c00400860001c00240424084a0006000a051a003e000d,.s 0x405120010000200030010000304030894000300010001023104000410020c08af,.s 0x302000103030303020002000a0060014a0194012801420020000600040024005e0405,.s 0x30200010a000303010502000400600448021c012a01440020000200040124015e06c2,.a 0xb132aa1736824353024779025f2610915460145614560 0x8000014a 7 [0x8840641000245b,0x1020040c088402c1000489a],.s 0x30300000a0302000902640004000c036402750322072000040a090308060001120089,.s 0x3010c02020002020001080604000501640468012101200001000d03510018051800a7]
def set18_60_104 : List Pair := (Classify.Pack.Term.reps18_60.drop 104).zip [.s 0x30200000c0003020901400514000503600449032300200003000b000403240c09014b,.s 0x100000000000500030002000300030100000300000303001b0000021801000100,.s 0x903080019004c0005040304210003080302100023262103030c280a0300300139054f,.s 0x40301110601000400000242002200000863024901200000000000150950040800082466,.a 0xb132aa173682735370427945690516f51200142614260 0x80020143 3 [0x1020100000245b,0x60c090402440003468,0x200000189a],.s 0x100010011000000050006005100030a0301000205004b0303081f0840020d00000c0c,.s 0x8004a0301060a0243000a0644000600060200050408000106004a000a10b60200,.s 0x500010100030003010033000801000342000a002a0058001c000402020102007a06c5]
def set18_60_112 : List Pair := (Classify.Pack.Term.reps18_60.drop 112).zip [.s 0x600020000000500080075000000010060001003010001020300230200030100d90060,.s 0x18001102490a440000050504520000030302190a220801000004310001020904290609,.s 0x202190228010c00050303041000030a6003090023041103031030082300290128006f,.s 0x5000000030001001200220002030601220004000400000174010203000102018e04c9,.s 0x100030002000a0063000602060162000603000204011c01000308011a008e0800,.s 0x500440006030612040220006c000d00440264110002010205006c0308020013d20308,.s 0x90004000000620002000a006100030002008806000201000102610601040002340886,.s 0x20209024a00020500000c0608000502200270041102200001123001680639041220a9]
def set18_60_120 : List Pair := (Classify.Pack.Term.reps18_60.drop 120).zip [.s 0x2021902010a4900050400040a00030a200058040100010303103a006300290531064b,.s 0xa0006004900010041000800020222100a005a06020400010a0102010a050200bc01c5,.s 0x6000100110000000502470040000308400809020302030303043b0a40021100080409,.s 0x200040002000602080045000800040004007000000200020002010050001008d60125,.s 0x20600020003050004000c014800080229005900000200020506980004023404c8002a,.s 0x18001002490841000008000802000000020209040004010000040b004208390018062b,.s 0x3020004010d0300030004040028000900400041004900430005022a0424020008111078,.s 0x200020008030300020502000a010a00780284000000100102000605060010017a090a]
def set18_60_128 : List Pair := (Classify.Pack.Term.reps18_60.drop 128).zip [.s 0x100000000010000020002000200030003008100000000000100580000005803010486,.s 0x200000110010000000000008010000000101000000080200000011000302200035010d,.s 0x8000a0008000000000403000000020210000004020000030100010100003d0225,.s 0x900080008000000000401000000010100000004030000001b0003022000390107,.s 0x303030100020300090302000e026000600144002c02200104003801080110008601c8,.s 0xc0905004000200029000000000600080609060200010000002818000a0320003e0203,.a 0xb142aa136782637360426159490517f57200124712470 0x20000364 1 [0xc0000135b,0x2080c10002458],.s 0x600030005020500030025000201600304040a0004011e0002210800020102033607c6]
def set18_60_136 : List Pair := (Classify.Pack.Term.reps18_60.drop 136).zip [.s 0x50002000c000c00000000042600000102064800210000212001200400001000120048,.s 0x30002000000210002000300020068000a0108050001260002011004000106005006cc,.s 0x200020005000000250003000500030060041105010003010100330400035100090560,.s 0x1010301030201010200010004010601620104001400260102005800680032019c02ce,.s 0x30002020200020001000400060064000e0008012a01020008010a000201b803c9,.s 0x3000100090008000d00000402000001010059051300000118001200010351011f0c0a,.s 0x1000101000000030103000001000900090141002801550005124b0112005500051818,.a 0xb142aa173890715826577234660513f52400123412340 0x60000127 7 [0x83020001010003489,0x8200c10180000369a]]
def set18_60_144 : List Pair := (Classify.Pack.Term.reps18_60.drop 144).zip [.s 0x300000000000300030002000600160008000200000002001c00000100010000cf,.s 0x1000000090409000800810004030004010300000c005500814282040000510401020d,.s 0x3000000020111024b008103000440000c010a0204030200820174064801280114420a,.s 0x100020000030001000300000800400004000c000801720004010000520010000002cf,.a 0xb142aa193890546826455617270413f42300123612360 0x2002012a 2 [0xc1000135b,0x2040c00002789],.s 0x20001051000090381000503090501024900040514008440d100010001083a014c,.s 0x303120112000300030002050001300114000201360002003204080022000e07c1,.s 0x10021110a0001120a038103080744080201000006041400861178000a0032012642c6]
def set18_60_152 : List Pair := (Classify.Pack.Term.reps18_60.drop 152).zip [.s 0x600060200000000210208000000000060020802000000280004000004002500000127,.a 0xb152aa1367825363025779012f2460916450145614560 0x6000014b 1 [0x10200c101c0000334b,0x105018400c3024201410005478],.a 0xb152aa1367825363025779012f2460914560164516450 0x2002016b 1 [0x2040c0000289a],.s 0x6030404080004002d023c00000000026004090300000028100208060402140a01086c,.s 0x500020009000900000020000000000400004100000425212008200201001002200648,.s 0x6000302010401001105230003000301630104000300162109091e040200110102061e,.s 0x1000c000c00000407000300030401060000000003010901090000044902090104,.s 0x501000000000000020003000300030100000000030909001d0000081401000100]
def set18_60_160 : List Pair := (Classify.Pack.Term.reps18_60.drop 160).zip [.s 0x900090006011201600020000000000021050402210000002806290303042000310c0c,.s 0x1210000142003008020802020000060061049301000000010006140980005700180012,.s 0x30305000506000000002d000100010065020000030103083010450004000101c11400,.s 0x5080201120010002300030003082008060620000309090600032000100001151e,.s 0x1000500000100000100020000000000020800001100000818000c0003015300031212,.s 0x20004000604000104003d000400080265030403000312080000080254000903d30018,.s 0x300000500020601001005250002000a0463001501000011092100510003009913170a06,.s 0x311001300400202100300030002006000200512000400020022013809260104006000c0]
def set18_60_168 : List Pair := (Classify.Pack.Term.reps18_60.drop 168).zip [.s 0x5000001020102002500030002000603261006022000020016111003200322011001c0,.s 0x100040502000601240005000100010005022101200003081102100058001801c41139,.s 0x3000001080200000104000005000900090071012003030011021105200021000a0105,.a 0xb152aa136990517825365736470426f41200162316230 0x60040000 2 [0x3c0000134b,0xc101c00002489,0x300000178a],.s 0x50002000a000c000500050002000a0461120501000400110101520001038102200164,.a 0xb152aa136990714823464507271635f56200123612360 0x20020124 1 [0xc0000134b],.s 0x900000c0004001001510023000300030001050100110003092101110013000301110006,.a 0xb152aa136990714824364506771235f56200162316230 0x20040164 1 [0x800001589]]
def set18_60_176 : List Pair := (Classify.Pack.Term.reps18_60.drop 176).zip [.a 0xb152aa136982436370525046771294f46100192619260 0xc0000193 46 [0x561000c1000234b,0xe0800a0810400003589,0x700807c0000278a],.a 0xb152aa163782735360126257970514f59400192419240 0x2000019b 1 [0x2140840002468],.s 0x3000300090000030900440005000901680649032103030049021d0505020812011800,.s 0x11001000400a06000400820302000604020212080a00800002016218020102017240c5,.s 0x10a000000030003000200020400001a000200020000001600000414010000cf,.s 0x302030005001105000205008103000060052000290081003444c90100000002000765,.s 0x3000b000900000301000000010009000804710021010004240891000300b002210604,.s 0x1404140011000100090200044003000100000004cf0011028902000000]
def set18_60_184 : List Pair := (Classify.Pack.Term.reps18_60.drop 184).zip [.s 0x5000700000106000c0064008103000104020900280028008141880200041406140506,.s 0x301050002040600050008028103050105006000280020008041cc00000815020d01ab,.s 0x80000000c020000000005000900000440000103000800048b000102000221026d,.s 0x80008020800010600000500090008004101000300080002c3000100410238032f,.s 0x14000000000001080c000500090840020001000300000001cf0011084504000000,.a 0xb152aa173890148825675046346172f12300263726370 0x20060000 1 [0x800001579],.s 0x2000000000000010001000500090045001101000300000000d50303005108090000,.s 0x200060400000000080064000400080008016802000300000c00000144000500db0018]
def set18_60_192 : List Pair := (Classify.Pack.Term.reps18_60.drop 192).zip [.a 0xb152aa173890148827565042341267f13600263726370 0x20020000 1 [0x800001579],.a 0xb152aa1738901478274645012f1360523670263726370 0x60040000 8 [0x280000134b,0x18100c20002589,0xc1000169a],.s 0x200040008000c000d0270008403090609057101080381000046520302007106080067,.s 0x4000c0100000c0464008103000000060000080081000442810200000402020065,.s 0xc0101004d0015051100350000000007000401002100000834084a022302200a2b0104,.s 0x400040a0140001d05550661008003090608056907280181040040400361129106300321,.s 0x300030100020002000002010200000501000075004100010014122000080030031000af,.s 0x90000002e000400040081030005010a0100090082000400380401040041560106]
def set18_60_200 : List Pair := (Classify.Pack.Term.reps18_60.drop 200).zip [.s 0x2000800080020000100040005000904440a1000000000030001c6000100540231012e,.s 0x2004404000004080402240084030900000151080803810205000100600018424a0042,.s 0x21010a020802301000020100000000142901000002000008751608002008250218094f,.s 0x1000000090205000406010081030000090100000c0081005442930400005402000205,.s 0x2000000000000000100010200000500050059000001000001015a0000005800010081,.s 0x1010001000100000000010000000000010100000300000035007800030071003c0404,.s 0x100000001000100010000000100010001010100030003003500330000003500d10202,.s 0x10002060008020d030d02500084030906490141004803810014564a042108540632000f]
def set18_60_208 : List Pair := (Classify.Pack.Term.reps18_60.drop 208).zip [.s 0x10001000000000000020003000300030100000000030001005c0000005500080100,.s 0x1001001100002000200030002080600200106000400020166000809020132007a01c4,.s 0x80141011000410900001000000000060000000c400000001104080020001104020249,.s 0x90005005001300002000301020503010200080021002a04640301040205300311048e,.s 0x21000200001001000100030002000a0051000c1106084a010b010301030119018b120a,.a 0xb123aa1726825342403770594f4610513690193619360 0x8004019a 12 [0x7080a8203c0000345b,0xa200d0c030403810004678,0x18400c1000289a],.s 0x9000c00010003040200030401030000030000021301030000020502830403,.a 0xb123aa172890147837467052656123f13400243624360 0xa0040000 7 [0x9020180405400003589,0xd80000169a]]
def set18_60_216 : List Pair := (Classify.Pack.Term.reps18_60.drop 216).zip [.s 0x3004200030000000500050041120a0061004d1106004b031b00030100010100000c00,.s 0x2000800000041000100030002000a0073000005020802012301030103013101a30060,.s 0x2100041203000500000000002310000808030c00040052011000000000080500010568,.s 0x304000401010104000400060062000000030b4800400012031101000021081000a31078,.s 0x301110229080e0002000300220006046b030a001209300031030102230020042800a6,.s 0x1100120040000000010003010009001802005400060071002201031000000000930004,.s 0x2000001200100000000000000200000801001100000801000100000002003401090222,.s 0x2000a000802000003040000080003000d0002000302210901040101050231004a]
def set18_60_224 : List Pair := (Classify.Pack.Term.reps18_60.drop 224).zip [.s 0x3000500040005000300a300030302060800170206030109090001020000990600,.s 0x60003000402000006006100290002030401000200001009000003002503b30501,.s 0x300030609000c020400000420012a0000021500110000111018180503031503170c00,.s 0x300030000020100040000000100200000031000020000011218180002020009140a12,.s 0x3000a0201030a03030303001805780082001000240024008201120006040000200401,.s 0x30003000a002200000300000400000066011e002000220000012804000502000a004a,.s 0x1004800190300020305080080000a0040051604140080001e040a0132012a0ccc,.s 0x20200000b03000042030e00800166000c0316041400800102010a0532012c0dcd]
def set18_60_232 : List Pair := (Classify.Pack.Term.reps18_60.drop 232).zip [.s 0x30100000b020b03000100000e00800060000a002600260080002a051a0402012a00c2,.s 0x30300000b020000000300000400000066011c002004240000010e000a04000124004c,.s 0xa000000090062000403000062000003020600000600040300040001020a45,.s 0x60200020c0400030c046101510221003903800305050002844a5700100218048f0014,.s 0xa0000021000400000004100010600046100000300000100001013000200081c150012,.s 0x200000000050001004000110040000103000000020000db0003001104850000,.s 0x6814001004100000050c6112030001024511030203130910090101021d01820012,.a 0xb1425a1728901458345657013f1260723460243624360 0xa0020000 22 [0x98000013ab,0x281000169a,0x2820080401000003789]]
def set18_60_240 : List Pair := (Classify.Pack.Term.reps18_60.drop 240).zip [.s 0x4300000201030a0241120a03820004014c11060000008401140000011a00080a0f,.s 0x40009000c000500050463020000010300000202030033000204000a000082056b,.s 0x110000004201081104000500420a000001030100030203023204720403002100b00000,.s 0x8020a0040000a000302000542000218240102010000020002014400600410010e248a,.s 0x90009022203000001000a0080080000080006040600800038010800000012008f,.s 0x202080042002903030002050a00820424005004140424008201020468050a00100403,.a 0xb1425a192790548823577041356134f46200123612360 0x20060000 1 [0x800001679],.s 0x90208004b000800000100004000000c240004051004320000010401280108000a2046]
def set18_60_248 : List Pair := (Classify.Pack.Term.reps18_60.drop 248).zip [.s 0x10004200080800000500420a000001000400020203012100000401000401a0004a,.s 0x20100010000000000000200030000004100010000000108360002003401090048,.s 0x30002000000030002000600020040010a00000000000201480000000201180087,.s 0x3000102090009030303030014057200820000002a00280082013e0402010401260401,.s 0x109000000090062030004020004000002120012030200200606002201260a85,.s 0x300120210004700030300050209660002011805200002002202620806002a032008c9,.s 0x1000a010303030600000400060082031a000800820008010800020500012c004b,.s 0xb01060002030300820004012e0386050600080386080c041c01060914012c01c8]
def set18_60_256 : List Pair := (Classify.Pack.Term.reps18_60.drop 256).zip [.s 0x1010002010303000300000600060080001a000a0080002800020022010401240082,.s 0x4020a000800050401024500150011020003000400000100d600020431001d05ae,.s 0xc004a001000090041060500050500000106110010020001d40400040000810926,.s 0x6414021204030510010269120c01640284110901810a08509600930a06101c0006,.s 0x10000000000030000000001000002004001000002000200640040000801000a8b,.s 0x8010a0102030000030006000600800006000a008004000012000a0512012e0083,.s 0x300000001040104030300a3000601040386075000480386011401160224010605120088,.s 0x4000100010009016202400100000405000102000a0302003e0340013a000620ca]
def set18_60_264 : List Pair := (Classify.Pack.Term.reps18_60.drop 264).zip [.s 0x300090041000a0000000200400402000000120510003000000104000000020104204c,.s 0x4000100010000030000210106010000801100000c008001420056005a0212002c0b8b,.s 0x2101001000000100000100110009080000000000060000005600680000003600080a06,.s 0x9011001310810006003001003044700810301010a0081013500700d6300200138012b,.a 0xa192790746823477135660312f3450b15240142514250 0x2002036a 1 [0x3040800002589],.s 0x10003000b010003030402000605040082004c000c00820076010e00000130031a020c,.s 0x5010302060100030001440005030401310081004b00810a24007c012802315006040c,.a 0xb1524a1928907458354771325f5601612340142314230 0x2002056a 1 [0x800001689]]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_60_0 : good 18 openCases18_60 set18_60_0 = true := by decide +kernel
  private theorem pass18_60_8 : good 18 openCases18_60 set18_60_8 = true := by decide +kernel
  private theorem pass18_60_16 : good 18 openCases18_60 set18_60_16 = true := by decide +kernel
  private theorem pass18_60_24 : good 18 openCases18_60 set18_60_24 = true := by decide +kernel
  private theorem pass18_60_32 : good 18 openCases18_60 set18_60_32 = true := by decide +kernel
  private theorem pass18_60_40 : good 18 openCases18_60 set18_60_40 = true := by decide +kernel
  private theorem pass18_60_48 : good 18 openCases18_60 set18_60_48 = true := by decide +kernel
  private theorem pass18_60_56 : good 18 openCases18_60 set18_60_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_60_64 : good 18 openCases18_60 set18_60_64 = true := by decide +kernel
  private theorem pass18_60_72 : good 18 openCases18_60 set18_60_72 = true := by decide +kernel
  private theorem pass18_60_80 : good 18 openCases18_60 set18_60_80 = true := by decide +kernel
  private theorem pass18_60_88 : good 18 openCases18_60 set18_60_88 = true := by decide +kernel
  private theorem pass18_60_96 : good 18 openCases18_60 set18_60_96 = true := by decide +kernel
  private theorem pass18_60_104 : good 18 openCases18_60 set18_60_104 = true := by decide +kernel
  private theorem pass18_60_112 : good 18 openCases18_60 set18_60_112 = true := by decide +kernel
  private theorem pass18_60_120 : good 18 openCases18_60 set18_60_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_60_128 : good 18 openCases18_60 set18_60_128 = true := by decide +kernel
  private theorem pass18_60_136 : good 18 openCases18_60 set18_60_136 = true := by decide +kernel
  private theorem pass18_60_144 : good 18 openCases18_60 set18_60_144 = true := by decide +kernel
  private theorem pass18_60_152 : good 18 openCases18_60 set18_60_152 = true := by decide +kernel
  private theorem pass18_60_160 : good 18 openCases18_60 set18_60_160 = true := by decide +kernel
  private theorem pass18_60_168 : good 18 openCases18_60 set18_60_168 = true := by decide +kernel
  private theorem pass18_60_176 : good 18 openCases18_60 set18_60_176 = true := by decide +kernel
  private theorem pass18_60_184 : good 18 openCases18_60 set18_60_184 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_60_192 : good 18 openCases18_60 set18_60_192 = true := by decide +kernel
  private theorem pass18_60_200 : good 18 openCases18_60 set18_60_200 = true := by decide +kernel
  private theorem pass18_60_208 : good 18 openCases18_60 set18_60_208 = true := by decide +kernel
  private theorem pass18_60_216 : good 18 openCases18_60 set18_60_216 = true := by decide +kernel
  private theorem pass18_60_224 : good 18 openCases18_60 set18_60_224 = true := by decide +kernel
  private theorem pass18_60_232 : good 18 openCases18_60 set18_60_232 = true := by decide +kernel
  private theorem pass18_60_240 : good 18 openCases18_60 set18_60_240 = true := by decide +kernel
  private theorem pass18_60_248 : good 18 openCases18_60 set18_60_248 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_60_256 : good 18 openCases18_60 set18_60_256 = true := by decide +kernel
  private theorem pass18_60_264 : good 18 openCases18_60 set18_60_264 = true := by decide +kernel
end
def table18_60 := set18_60_0 ++ set18_60_8 ++ set18_60_16 ++ set18_60_24 ++ set18_60_32 ++ set18_60_40 ++ set18_60_48 ++ set18_60_56 ++ set18_60_64 ++ set18_60_72 ++ set18_60_80 ++ set18_60_88 ++ set18_60_96 ++ set18_60_104 ++ set18_60_112 ++ set18_60_120 ++ set18_60_128 ++ set18_60_136 ++ set18_60_144 ++ set18_60_152 ++ set18_60_160 ++ set18_60_168 ++ set18_60_176 ++ set18_60_184 ++ set18_60_192 ++ set18_60_200 ++ set18_60_208 ++ set18_60_216 ++ set18_60_224 ++ set18_60_232 ++ set18_60_240 ++ set18_60_248 ++ set18_60_256 ++ set18_60_264
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_60 : Eliminate 18 Classify.Pack.Term.reps18_60 openCases18_60 := by
  exact Audit.Short.finish table18_60 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_60_0 pass18_60_8) pass18_60_16) pass18_60_24) pass18_60_32) pass18_60_40) pass18_60_48) pass18_60_56) pass18_60_64) pass18_60_72) pass18_60_80) pass18_60_88) pass18_60_96) pass18_60_104) pass18_60_112) pass18_60_120) pass18_60_128) pass18_60_136) pass18_60_144) pass18_60_152) pass18_60_160) pass18_60_168) pass18_60_176) pass18_60_184) pass18_60_192) pass18_60_200) pass18_60_208) pass18_60_216) pass18_60_224) pass18_60_232) pass18_60_240) pass18_60_248) pass18_60_256) pass18_60_264) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_60 : List Nat := []
theorem final18_60 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_60 retained18_60 :=
  finish18 _ _ _ screened18_60 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_61 : Certificate := ([(0,8),(0,10),(0,11),(1,8),(2,9),(3,9),(4,10),(5,11),(6,11),(7,11),(8,10),(9,11)],[0,9,11,1,4,8,10,2,3,5,6,7],1718436,24)
end Orchard.Orbit
namespace Orchard.Stage
def s18_61_0 : List Triple := Classify.Keys.row 6 0x1ab28b34b378489568
def s18_61_1 : List Triple := Classify.Keys.row 6 0x1ab28b34b378468589
def s18_61_2 : List Triple := Classify.Keys.row 7 0x1ab23b48b019027036045
def s18_61_3 : List Triple := Classify.Keys.row 7 0x1ab23b48b019027034056
def s18_61_4 : List Triple := Classify.Keys.row 7 0x1ab23b48b017026034059
def s18_61_5 : List Triple := Classify.Keys.row 7 0x1ab23b48b014027036059
def s18_61_6 : List Triple := Classify.Keys.row 7 0x1ab23b48b013024059067
def s18_61_7 : List Triple := Classify.Keys.row 7 0x14b2ab38b019027036045
def s18_61_8 : List Triple := Classify.Keys.row 7 0x14b2ab38b019027034056
def s18_61_9 : List Triple := Classify.Keys.row 7 0x14b2ab38b019024037056
def s18_61_10 : List Triple := Classify.Keys.row 7 0x14b2ab38b019023047056
def s18_61_11 : List Triple := Classify.Keys.row 7 0x14b2ab38b017026034059
def s18_61_12 : List Triple := Classify.Keys.row 7 0x14b2ab38b017024036059
def s18_61_13 : List Triple := Classify.Keys.row 7 0x14b2ab38b017023046059
def s18_61_14 : List Triple := Classify.Keys.row 7 0x14b2ab38b013024059067
def s18_61_15 : List Triple := Classify.Keys.row 7 0x14b2ab38b012034059067
def s18_61_16 : List Triple := Classify.Keys.row 3 0x1ab28b34b
def s18_61_17 : List Triple := Classify.Keys.row 3 0x1ab23b48b
def s18_61_18 : List Triple := Classify.Keys.row 3 0x14b2ab38b
def s18_61_19 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_61_0 : List (List Triple) := [s18_61_0,s18_61_1]
private def maps18_61_0 : List Nat := [946149405791011376695427050242049,946150566359798206739692466208769,946150566359798206739692466208768,946149478326560553577300701216769,946150711430896560499574297591809,946150711430896560499574297591808,946151799464134213669697003716609,946151871999683390547705184124929,946151799464134213669697003716608]
def kids18_61_1 : List (List Triple) := [s18_61_2,s18_61_3,s18_61_4,s18_61_5,s18_61_6]
private def maps18_61_1 : List Nat := [946149478308851679266539468750852,946151799446425339358935771250692,946151871981974516236943951659012,936047886681809936553212497625090,936050207819383596645608800124930,936048974715047589715604262617089,936047814146260759671338846650370,936050280354932773523616980533250,936049119786145943475486094000129,936048974715047589715604262617090,936049119786145943475486094000130,936050280354932773523616980533249,946149478326560553577300701216772,946151799464134213669697003716612,936049119786145943475486094000132,936047886699518810863973730091010,936050207837092470956370032590850,936048974732756464026365495083009,936047814163969633982100079116290,936050280372641647834378212999170,936049119803854817786247326466049,936048974732756464026365495083010,936049119803854817786247326466050,936050280372641647834378212999169,946149478308851679266539468750851,946151799446425339358935771250691,946149478326560553577300701216771,946151871981974516236943951659011,946151799464134213669697003716611,936049119786145943475486094000131,946149405773302502384665817776130,946150566342089332428931233742850,946149405791011376695427050242050,936050280354932773523616980533248,946150566359798206739692466208770,936050280372641647834378212999168,946149478308851679266539468750850,946150711413187686188813065125890,946149478326560553577300701216770,936050207819383596645608800124928,946150711430896560499574297591810,936050207837092470956370032590848,946151799446425339358935771250690,946151871981974516236943951659010,946151799464134213669697003716610,936047886681809936553212497625088,946151871999683390547705184124930,936047886699518810863973730091008,946150566342089332428931233742849,946150711413187686188813065125889,946151871981974516236943951659009,946150566359798206739692466208769,946149478308851679266539468750848,946151799446425339358935771250688,946150711430896560499574297591809,946149478326560553577300701216768,946151871981974516236943951659008,946151799464134213669697003716609,946151799464134213669697003716608,946150711413187686188813065125888]
def kids18_61_2 : List (List Triple) := [s18_61_7,s18_61_8,s18_61_9,s18_61_10,s18_61_11,s18_61_12,s18_61_13,s18_61_14,s18_61_15]
private def maps18_61_2 : List Nat := [946149478326560553577300701216776,946151799464134213669697003716616,936049119786145943475486094000136,936047886681809936553212497625092,936050207819383596645608800124932,936048974715047589715604262617089,936047814146260759671338846650372,936050280354932773523616980533252,936049119786145943475486094000129,936048974715047589715604262617092,936049119786145943475486094000132,936050280354932773523616980533249,946149478326560553577300701216775,946151799464134213669697003716615,936049119786145943475486094000135,936047886681809936553212497625093,936050207819383596645608800124933,936048974715047589715604262617090,936047814146260759671338846650373,936050280354932773523616980533253,936049119786145943475486094000130,936048974715047589715604262617093,936049119786145943475486094000133,936050280354932773523616980533250,946149405791011376695427050242054,946150566359798206739692466208774,936048974715047589715604262617091,946149405791011376695427050242053,946150566359798206739692466208773,946149405791011376695427050242052,936050280354932773523616980533248,946150566359798206739692466208772,936049119786145943475486094000128,946149478326560553577300701216774,946150711430896560499574297591814,936049119786145943475486094000131,946149478326560553577300701216773,946150711430896560499574297591813,946149478326560553577300701216772,936050207819383596645608800124928,946150711430896560499574297591812,936048974715047589715604262617088,946151799464134213669697003716614,936049119786145943475486094000134,936050280354932773523616980533251,946151799464134213669697003716613,946151871999683390547705184124933,946151799464134213669697003716612,936047886681809936553212497625088,946151871999683390547705184124932,936047814146260759671338846650368,946150566359798206739692466208771,946150711430896560499574297591811,946151799464134213669697003716611,946150566359798206739692466208770,946150711430896560499574297591810,946151799464134213669697003716610,946150566359798206739692466208769,946149405791011376695427050242048,946150566359798206739692466208768,946150711430896560499574297591809,946149478326560553577300701216768,946150711430896560499574297591808,946151799464134213669697003716609,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_61_3 : List (List Triple) := [s18_61_16,s18_61_17,s18_61_18]
private def maps18_61_3 : List Nat := [936050280354932773523616980533248,936050280372641647834378212999168,946151871981974516236943951659010,936047814146260759671338846650370,936047814146260759671338846650369,946151871981974516236943951659008,946149405791011376695427050242048]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_61_0 : allSteps graph18_61.1 kids18_61_0 (starPaths graph18_61.1 s18_61_16 0xba9765432108 8) maps18_61_0 = true := by decide +kernel
  theorem branch18_61_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_61_0, Remainder graph18_61.1 B m keys) :
      Remainder graph18_61.1 s18_61_16 m keys :=
    reduce 0xba9765432108 8 maps18_61_0 pass18_61_0 h
  private theorem pass18_61_1LL : allSteps graph18_61.1 kids18_61_1 (List.take 15 (List.take 30 (starPaths graph18_61.1 s18_61_17 0xba9876543210 8))) (List.take 15 (List.take 30 maps18_61_1)) = true := by decide +kernel
  private theorem pass18_61_1LR : allSteps graph18_61.1 kids18_61_1 (List.drop 15 (List.take 30 (starPaths graph18_61.1 s18_61_17 0xba9876543210 8))) (List.drop 15 (List.take 30 maps18_61_1)) = true := by decide +kernel
  private theorem pass18_61_1L : allSteps graph18_61.1 kids18_61_1 (List.take 30 (starPaths graph18_61.1 s18_61_17 0xba9876543210 8)) (List.take 30 maps18_61_1) = true := divide 15 pass18_61_1LL pass18_61_1LR
  private theorem pass18_61_1RL : allSteps graph18_61.1 kids18_61_1 (List.take 15 (List.drop 30 (starPaths graph18_61.1 s18_61_17 0xba9876543210 8))) (List.take 15 (List.drop 30 maps18_61_1)) = true := by decide +kernel
  private theorem pass18_61_1RR : allSteps graph18_61.1 kids18_61_1 (List.drop 15 (List.drop 30 (starPaths graph18_61.1 s18_61_17 0xba9876543210 8))) (List.drop 15 (List.drop 30 maps18_61_1)) = true := by decide +kernel
  private theorem pass18_61_1R : allSteps graph18_61.1 kids18_61_1 (List.drop 30 (starPaths graph18_61.1 s18_61_17 0xba9876543210 8)) (List.drop 30 maps18_61_1) = true := divide 15 pass18_61_1RL pass18_61_1RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_61_1 : allSteps graph18_61.1 kids18_61_1 (starPaths graph18_61.1 s18_61_17 0xba9876543210 8) maps18_61_1 = true := divide 30 pass18_61_1L pass18_61_1R
  theorem branch18_61_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_61_1, Remainder graph18_61.1 B m keys) :
      Remainder graph18_61.1 s18_61_17 m keys :=
    reduce 0xba9876543210 8 maps18_61_1 pass18_61_1 h
  private theorem pass18_61_2LLL : allSteps graph18_61.1 kids18_61_2 (List.take 8 (List.take 16 (List.take 33 (starPaths graph18_61.1 s18_61_18 0xba9876543210 8)))) (List.take 8 (List.take 16 (List.take 33 maps18_61_2))) = true := by decide +kernel
  private theorem pass18_61_2LLR : allSteps graph18_61.1 kids18_61_2 (List.drop 8 (List.take 16 (List.take 33 (starPaths graph18_61.1 s18_61_18 0xba9876543210 8)))) (List.drop 8 (List.take 16 (List.take 33 maps18_61_2))) = true := by decide +kernel
  private theorem pass18_61_2LL : allSteps graph18_61.1 kids18_61_2 (List.take 16 (List.take 33 (starPaths graph18_61.1 s18_61_18 0xba9876543210 8))) (List.take 16 (List.take 33 maps18_61_2)) = true := divide 8 pass18_61_2LLL pass18_61_2LLR
  private theorem pass18_61_2LRL : allSteps graph18_61.1 kids18_61_2 (List.take 8 (List.drop 16 (List.take 33 (starPaths graph18_61.1 s18_61_18 0xba9876543210 8)))) (List.take 8 (List.drop 16 (List.take 33 maps18_61_2))) = true := by decide +kernel
  private theorem pass18_61_2LRR : allSteps graph18_61.1 kids18_61_2 (List.drop 8 (List.drop 16 (List.take 33 (starPaths graph18_61.1 s18_61_18 0xba9876543210 8)))) (List.drop 8 (List.drop 16 (List.take 33 maps18_61_2))) = true := by decide +kernel
  private theorem pass18_61_2LR : allSteps graph18_61.1 kids18_61_2 (List.drop 16 (List.take 33 (starPaths graph18_61.1 s18_61_18 0xba9876543210 8))) (List.drop 16 (List.take 33 maps18_61_2)) = true := divide 8 pass18_61_2LRL pass18_61_2LRR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_61_2L : allSteps graph18_61.1 kids18_61_2 (List.take 33 (starPaths graph18_61.1 s18_61_18 0xba9876543210 8)) (List.take 33 maps18_61_2) = true := divide 16 pass18_61_2LL pass18_61_2LR
  private theorem pass18_61_2RLL : allSteps graph18_61.1 kids18_61_2 (List.take 8 (List.take 16 (List.drop 33 (starPaths graph18_61.1 s18_61_18 0xba9876543210 8)))) (List.take 8 (List.take 16 (List.drop 33 maps18_61_2))) = true := by decide +kernel
  private theorem pass18_61_2RLR : allSteps graph18_61.1 kids18_61_2 (List.drop 8 (List.take 16 (List.drop 33 (starPaths graph18_61.1 s18_61_18 0xba9876543210 8)))) (List.drop 8 (List.take 16 (List.drop 33 maps18_61_2))) = true := by decide +kernel
  private theorem pass18_61_2RL : allSteps graph18_61.1 kids18_61_2 (List.take 16 (List.drop 33 (starPaths graph18_61.1 s18_61_18 0xba9876543210 8))) (List.take 16 (List.drop 33 maps18_61_2)) = true := divide 8 pass18_61_2RLL pass18_61_2RLR
  private theorem pass18_61_2RRL : allSteps graph18_61.1 kids18_61_2 (List.take 8 (List.drop 16 (List.drop 33 (starPaths graph18_61.1 s18_61_18 0xba9876543210 8)))) (List.take 8 (List.drop 16 (List.drop 33 maps18_61_2))) = true := by decide +kernel
  private theorem pass18_61_2RRR : allSteps graph18_61.1 kids18_61_2 (List.drop 8 (List.drop 16 (List.drop 33 (starPaths graph18_61.1 s18_61_18 0xba9876543210 8)))) (List.drop 8 (List.drop 16 (List.drop 33 maps18_61_2))) = true := by decide +kernel
  private theorem pass18_61_2RR : allSteps graph18_61.1 kids18_61_2 (List.drop 16 (List.drop 33 (starPaths graph18_61.1 s18_61_18 0xba9876543210 8))) (List.drop 16 (List.drop 33 maps18_61_2)) = true := divide 8 pass18_61_2RRL pass18_61_2RRR
  private theorem pass18_61_2R : allSteps graph18_61.1 kids18_61_2 (List.drop 33 (starPaths graph18_61.1 s18_61_18 0xba9876543210 8)) (List.drop 33 maps18_61_2) = true := divide 16 pass18_61_2RL pass18_61_2RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_61_2 : allSteps graph18_61.1 kids18_61_2 (starPaths graph18_61.1 s18_61_18 0xba9876543210 8) maps18_61_2 = true := divide 33 pass18_61_2L pass18_61_2R
  theorem branch18_61_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_61_2, Remainder graph18_61.1 B m keys) :
      Remainder graph18_61.1 s18_61_18 m keys :=
    reduce 0xba9876543210 8 maps18_61_2 pass18_61_2 h
  private theorem pass18_61_3 : allSteps graph18_61.1 kids18_61_3 (starPaths graph18_61.1 s18_61_19 0xa9876543210b 6) maps18_61_3 = true := by decide +kernel
  theorem branch18_61_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_61_3, Remainder graph18_61.1 B m keys) :
      Remainder graph18_61.1 s18_61_19 m keys :=
    reduce 0xa9876543210b 6 maps18_61_3 pass18_61_3 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_61 : List Nat := [0x78969a5684573ab34828b25a24623717a15914b136067049035012,0x69a5684894573ab37828b26725a23417a15914b136079046035012,0x68967a5784593ab34828b25a24723619a15614b137079046035012,0x67a5785694893ab36834528b25a24719a14b137126079046023015,0x68967a5784593ab35634828b25a24719a14b137126079046023015,0x58957a4784693ab36828b26a24523719a16714b135079056034012,0x69a5894684573ab37828b27a25623417915a14b136067049035012,0x68957956a4783ab35834628b27a24519a14b137126067049023015,0x68957956a4783ab35834628b27a24519a16714b123049037026015,0x69a67857a48945635834b28b24723a1ab159137126079036025014,0x68967a59a47845635834b28b25723a1ab179136124049037026015,0x67859a48945736a35834b28b27a2561ab169137124079046023015,0x67859a48945736a35834b28b27a2461ab169137125079056023014,0x68959a56747836a35834b28b27a2451ab149137126079046023015,0x68959a56747836a35834b28b27a2451ab179146123049037026015,0x68959a47845637a35834b28b26a2571ab179136124067049023015,0x67859a48945637a35834b28b26a2471ab169157123079036025014,0x69a58957a47836834b28b26724523a1ab156149137079046035012,0x67a59a57848936834b28b25624723a1ab169145137079046035012,0x69a58956747836835a34b28b27a2451ab149137126079046023015,0x69a58956747836835a34b28b27a2451ab179146123049037026015,0x79a68956a45837834b28b25724623a1ab159147136067049035012,0x68967a59a45837834b28b25624723a1ab157149136079046035012,0x69a58957a46837834b28b25624723a1ab179145136067049035012,0x69a57a56848937834b28b26724523a1ab159147136079046035012,0x69a58946845737835a34b28b27a2561ab179136124067049023015,0x78959a56846738b36a3452ab25724817a16914b123049037026015,0x78967a59a56845738b3462ab24823516914b13a127049037026015,0x79a67858956a45738b3462ab24823516914b13a127049037026015,0x78967a56946845738b35a2ab25823419a14b136127049037026015,0x78967a59a46845738b3562ab25823416914b13a127049037026015,0x78959a56746838b36a3452ab25824717a16914b123049037026015,0x68967a57947845638b35a2ab25823419a14b136127049037026015,0x68957a47845938b36a2ab25824623719a16714b135079056034012,0x68956a47845938b37a2ab26725823419a15714b136079046035012,0x68957a47845938b36a2ab26725823419a15614b137079046035012,0x67857a56948938b36a3452ab25824719a14b137126079046023015,0x69a58947845638b37a2ab26825723417915a14b136067049035012,0x69a58957a47838b3462ab26824523717915614b13a067049035012,0x58957a47846938b36a2ab26824523719a16714b135079056034012,0x69a58946845738b37a2ab27825623417915a14b136067049035012,0x69a58957a46838b3472ab27824523617915614b13a067049035012,0x69a58957a46838b3563472ab27824517914b13a126067049023015,0x69a57a56848938b3472ab27824523616715914b13a079046035012,0x67a59a56848938b3472ab27824523616915714b13a079046035012,0x68959a56747838b36a34527a25824b1ab149137126079046023015,0x68959a56747838b36a34527a25824b1ab179146123049037026015,0x59a57848946738b36a27a26824b2351ab169145137079056034012,0x59a57848946738b36a34527a26824b1ab169137125079056023014,0x68967a59a45838b34727825624b23a1ab157149136079046035012,0x69a58957a46838b34727825624b23a1ab179145136067049035012,0x69a57a56848946738b34527824b23a1ab159137126079036025014,0x69a58946845738b37a27825a24b2361ab167149135079056034012,0x69a58946845738b37a27825a24b2361ab179156134067049035012,0x69a56848945738b37a27825a24b2361ab167159134079046035012,0x59a56848946738b37a34527826a24b1ab169157123079036025014,0x78967a56948b45736835a2ab25823419a14613b127049037026015,0x68959a48b45737836a2ab26725823417a15614913b079046035012,0x68959a57848b36a3472ab26724523817a15614913b079046035012,0x78959a56848b36a3472ab25724623817a16914513b067049035012,0x78959a56848b46736a3452ab25723817a16913b124049037026015,0x78959a48b45636a3583472ab26825717a16913b124067049023015,0x68957a48b45937836a2ab26725823419a15614713b079046035012,0x69a58948b45737a3682ab27825623416715a14913b079046035012,0x69a58948b45737a3682ab27825623417915a14613b067049035012,0x68957956a48b37a3583462ab27824519a14713b126067049023015,0x68959a48b45737836a27a25824623b1ab167149135079056034012,0x68959a48b45737836a27a25824623b1ab179156134067049035012,0x69a58948b45737a36827825a24623b1ab167149135079056034012,0x69a58948b45737a36827825a24623b1ab179156134067049035012]
theorem sub18_61 : reps18_61 ⊆ reps18_61 := fun _ h => h
private def u18_61_0x0 := Classify.Keys.row 7 0x1ab28b34b37848956823a
private def u18_61_0x1 := Classify.Keys.row 7 0x1ab28b34b37848956835a
private def u18_61_0x2 := Classify.Keys.row 7 0x1ab28b34b37848956836a
private def u18_61_1x0 := Classify.Keys.row 7 0x1ab28b34b37846858969a
private def u18_61_1x1 := Classify.Keys.row 7 0x1ab28b34b37846858979a
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_61_0x0 : Remainder graph18_61.1 u18_61_0x0 18 reps18_61 :=
    close reps18_61 [x31,x2,x12,x63,x49,x54,x22,x1,x11,x23,x24,x3,x13,x38,x39,x8,x18] [946150711430896560499574297591826, 946149478326560553577300701216777, 946151871999683390547705184124952, 946151871981974516236943951659059, 946151799464134213669697003716632, 946151799446425339358935771250739, 946150566359798206739692466208786, 946149405791011376695427050242057] sub18_61 (by decide +kernel)
  private theorem end18_61_0x1 : Remainder graph18_61.1 u18_61_0x1 18 reps18_61 :=
    close reps18_61 [x63,x2,x12,x21,x28,x38,x3,x13,x22,x39,x48,x4,x14,x23,x8,x18,x0,x1,x5,x11,x15] [946150566342089332428931233742895, 946151871981974516236943951659062, 936050280372641647834378212999233, 946150566342089332428931233742896, 936047886699518810863973730091064, 946151799446425339358935771250743, 946149478326560553577300701216779, 946149478326560553577300701216780, 936048974732756464026365495083070, 946149405791011376695427050242064] sub18_61 (by decide +kernel)
  private theorem end18_61_0x2 : Remainder graph18_61.1 u18_61_0x2 18 reps18_61 :=
    close reps18_61 [x63,x2,x12,x21,x28,x39,x3,x13,x22,x38,x53,x5,x15,x24,x8,x18,x0,x1,x4,x11,x14] [946150711413187686188813065125935, 946151799446425339358935771250742, 936050207837092470956370032590913, 946150711413187686188813065125936, 936047814163969633982100079116344, 946151871981974516236943951659063, 946149405791011376695427050242059, 946149405791011376695427050242060, 936049119803854817786247326466110, 946149478326560553577300701216784] sub18_61 (by decide +kernel)
  theorem end18_61_0 : Remainder graph18_61.1 s18_61_0 18 reps18_61 := by
    apply split_at [x36]
    have h : ends graph18_61.1 s18_61_0 [x36] = [u18_61_0x0,u18_61_0x1,u18_61_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_61_0x0,List.forall_mem_cons.mpr ⟨end18_61_0x1,List.forall_mem_cons.mpr ⟨end18_61_0x2,(by simp)⟩⟩⟩
  private theorem end18_61_1x0 : Remainder graph18_61.1 u18_61_1x0 18 reps18_61 :=
    close reps18_61 [x36,x42,x8,x18,x28,x49,x32,x2,x12,x3,x13,x22,x38,x5,x15,x24,x45,x0,x1,x4,x11,x14] [946151871999683390547705184124951, 946151871981974516236943951659058, 946151799464134213669697003716630, 946151799446425339358935771250737, 936049119803854817786247326466108, 936049119803854817786247326466107, 946151871999683390547705184124953, 946151871981974516236943951659061, 936050207837092470956370032590911, 946151871981974516236943951659060, 936050207837092470956370032590912, 936049119803854817786247326466109] sub18_61 (by decide +kernel)
  private theorem end18_61_1x1 : Remainder graph18_61.1 u18_61_1x1 18 reps18_61 :=
    close reps18_61 [x42,x8,x18,x36,x28,x49,x2,x12,x21,x31,x40,x3,x13,x22,x6,x16,x25,x46,x0,x1,x4,x11,x14] [946151799464134213669697003716629, 946149478326560553577300701216778, 946150711430896560499574297591828, 946149478326560553577300701216782, 946149478326560553577300701216783, 946149478308851679266539468750894, 946150711430896560499574297591825, 936049119803854817786247326466106, 946150711430896560499574297591827, 946149478326560553577300701216781, 946149478308851679266539468750893, 936049119803854817786247326466105] sub18_61 (by decide +kernel)
  theorem end18_61_1 : Remainder graph18_61.1 s18_61_1 18 reps18_61 := by
    apply split_at [x63]
    have h : ends graph18_61.1 s18_61_1 [x63] = [u18_61_1x0,u18_61_1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_61_1x0,List.forall_mem_cons.mpr ⟨end18_61_1x1,(by simp)⟩⟩
  theorem end18_61_2 : Remainder graph18_61.1 s18_61_2 18 reps18_61 :=
    close reps18_61 [x22,x11,x12,x13,x14,x15,x26,x28,x30,x34] [] sub18_61 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_61_3 : Remainder graph18_61.1 s18_61_3 18 reps18_61 :=
    close reps18_61 [x26,x11,x12,x13,x14,x15,x22,x28,x34,x36,x42,x38,x39,x60,x63] [936047886681809936553212497625155, 936047814146260759671338846650437, 936047886681809936553212497625157, 936047814146260759671338846650435] sub18_61 (by decide +kernel)
  theorem end18_61_4 : Remainder graph18_61.1 s18_61_4 18 reps18_61 :=
    close reps18_61 [x11,x12,x13,x18,x22,x26,x28,x34,x36,x42,x38,x60] [] sub18_61 (by decide +kernel)
  theorem end18_61_5 : Remainder graph18_61.1 s18_61_5 18 reps18_61 :=
    close reps18_61 [x11,x12,x18,x22,x26] [] sub18_61 (by decide +kernel)
  theorem end18_61_6 : Remainder graph18_61.1 s18_61_6 18 reps18_61 :=
    close reps18_61 [x60,x11,x13,x18,x14,x15,x26,x28,x30,x34,x36,x42,x38,x39,x63] [946150566342089332428931233742916, 946149405773302502384665817776194, 946150566342089332428931233742914, 946149405773302502384665817776196] sub18_61 (by decide +kernel)
  theorem end18_61_7 : Remainder graph18_61.1 s18_61_7 18 reps18_61 :=
    close reps18_61 [x30,x11,x12,x19,x14,x15,x21,x22,x26,x23,x36,x31,x41,x42,x39,x60,x47,x52,x63,x48,x49,x54,x45] [936050280354932773523616980533279, 936049119803854817786247326466056, 936050280354932773523616980533274, 936050280354932773523616980533277, 936050280354932773523616980533278, 936050280354932773523616980533280, 936050280354932773523616980533275, 936050280354932773523616980533276] sub18_61 (by decide +kernel)
  theorem end18_61_8 : Remainder graph18_61.1 s18_61_8 18 reps18_61 :=
    close reps18_61 [x11,x12,x19,x14,x15,x21,x22,x26,x23,x36,x31,x32,x41,x42,x38,x39,x60,x47,x52,x63] [936047886681809936553212497625128, 936047814146260759671338846650405, 936047886681809936553212497625125, 936047814146260759671338846650408, 936047814146260759671338846650409, 936047886681809936553212497625126, 936047814146260759671338846650406, 936047886681809936553212497625129] sub18_61 (by decide +kernel)
  theorem end18_61_9 : Remainder graph18_61.1 s18_61_9 18 reps18_61 :=
    close reps18_61 [x30,x11,x12,x19,x14,x15,x21,x26,x23,x24,x36,x41,x42,x38,x39,x60,x63,x49,x54] [936047886699518810863973730091014, 936047886699518810863973730091008, 936047814163969633982100079116294, 936047814163969633982100079116288] sub18_61 (by decide +kernel)
  theorem end18_61_10 : Remainder graph18_61.1 s18_61_10 18 reps18_61 :=
    close reps18_61 [x30,x11,x12,x19,x14,x15,x22,x26,x23,x24,x36,x31,x32,x41,x42,x60,x47,x52,x63,x48,x53] [936047886681809936553212497625130, 936047814163969633982100079116295, 936047814146260759671338846650410, 936047886699518810863973730091015] sub18_61 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_61_11 : Remainder graph18_61.1 s18_61_11 18 reps18_61 :=
    close reps18_61 [x11,x12,x18,x19,x14,x21,x22,x26,x23,x36,x31,x32,x41,x42,x38,x39,x60,x47,x52,x63,x54] [936048974715047589715604262617123, 936048974715047589715604262617122, 936048974715047589715604262617131, 936048974715047589715604262617132] sub18_61 (by decide +kernel)
  theorem end18_61_12 : Remainder graph18_61.1 s18_61_12 18 reps18_61 :=
    close reps18_61 [x18,x11,x12,x19,x14,x21,x26,x23,x24,x30,x36,x41,x42,x38,x39,x60,x47,x63,x49,x54] [936048974732756464026365495083010, 936048974732756464026365495083009] sub18_61 (by decide +kernel)
  theorem end18_61_13 : Remainder graph18_61.1 s18_61_13 18 reps18_61 :=
    close reps18_61 [x11,x12,x18,x22,x26,x23,x24,x30,x36,x31,x32,x41,x42,x60,x47,x63,x53,x49] [946149405773302502384665817776131, 946149405773302502384665817776132, 936048974732756464026365495083012, 946149405791011376695427050242084] sub18_61 (by decide +kernel)
  theorem end18_61_14 : Remainder graph18_61.1 s18_61_14 18 reps18_61 :=
    close reps18_61 [x11,x18,x19,x14,x15,x21,x26,x30,x36,x41,x42,x38,x39,x60,x47,x63,x49] [936048974732756464026365495083013, 946150566342089332428931233742853, 936047814163969633982100079116293, 946149405773302502384665817776133] sub18_61 (by decide +kernel)
  theorem end18_61_15 : Remainder graph18_61.1 s18_61_15 18 reps18_61 :=
    close reps18_61 [x18,x12,x19,x14,x15,x21,x22,x26,x23,x24,x36,x31,x32,x41,x42,x38,x39,x60,x47,x52,x63,x49] [936048974715047589715604262617121, 936047814146260759671338846650407, 936048974715047589715604262617127, 936047814146260759671338846650401, 946150566359798206739692466208807, 946150566359798206739692466208801, 946149405791011376695427050242081, 946149405791011376695427050242087] sub18_61 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_61_0 : Remainder graph18_61.1 s18_61_16 18 reps18_61 := by
    apply branch18_61_0
    unfold kids18_61_0
    exact List.forall_mem_cons.mpr ⟨end18_61_0,List.forall_mem_cons.mpr ⟨end18_61_1,(by simp)⟩⟩
  private theorem joined18_61_1 : Remainder graph18_61.1 s18_61_17 18 reps18_61 := by
    apply branch18_61_1
    unfold kids18_61_1
    exact List.forall_mem_cons.mpr ⟨end18_61_2,List.forall_mem_cons.mpr ⟨end18_61_3,List.forall_mem_cons.mpr ⟨end18_61_4,List.forall_mem_cons.mpr ⟨end18_61_5,List.forall_mem_cons.mpr ⟨end18_61_6,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_61_2 : Remainder graph18_61.1 s18_61_18 18 reps18_61 := by
    apply branch18_61_2
    unfold kids18_61_2
    exact List.forall_mem_cons.mpr ⟨end18_61_7,List.forall_mem_cons.mpr ⟨end18_61_8,List.forall_mem_cons.mpr ⟨end18_61_9,List.forall_mem_cons.mpr ⟨end18_61_10,List.forall_mem_cons.mpr ⟨end18_61_11,List.forall_mem_cons.mpr ⟨end18_61_12,List.forall_mem_cons.mpr ⟨end18_61_13,List.forall_mem_cons.mpr ⟨end18_61_14,List.forall_mem_cons.mpr ⟨end18_61_15,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_61_3 : Remainder graph18_61.1 s18_61_19 18 reps18_61 := by
    apply branch18_61_3
    unfold kids18_61_3
    exact List.forall_mem_cons.mpr ⟨joined18_61_0,List.forall_mem_cons.mpr ⟨joined18_61_1,List.forall_mem_cons.mpr ⟨joined18_61_2,(by simp)⟩⟩⟩
end
theorem checked18_61 : Pack.Checked graph18_61.1 18 reps18_61 :=
  Orchard.Stage.finish joined18_61_3
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_61LL : passes 18 ((reps18_61.take 35).take 17) = true := by decide +kernel
  private theorem good18_61LR : passes 18 ((reps18_61.take 35).drop 17) = true := by decide +kernel
  private theorem good18_61L : passes 18 (reps18_61.take 35) = true := divide 17 good18_61LL good18_61LR
  private theorem good18_61RL : passes 18 ((reps18_61.drop 35).take 17) = true := by decide +kernel
  private theorem good18_61RR : passes 18 ((reps18_61.drop 35).drop 17) = true := by decide +kernel
  private theorem good18_61R : passes 18 (reps18_61.drop 35) = true := divide 17 good18_61RL good18_61RR
  private theorem good18_61 : passes 18 reps18_61 = true := divide 35 good18_61L good18_61R
end
theorem valid18_61 : ∀ k ∈ reps18_61, Packing (Keys.row 18 k) := sound good18_61
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_61 : List Nat := []
def set18_61_0 : List Pair := (Classify.Pack.Term.reps18_61.drop 0).zip [.s 0x80000010a000103031403000a00800404020000040004008200140016101002060046,.s 0x3010800110321048203080108009208040304042000a2010e0026010a01201cda,.a 0xb1428a1925907458345771324f4601615230123512350 0x40020000 2 [0x6081c000023ab,0x5080a08180000367a,0x810001689],.s 0x140110000200040804005500040201002100010300040100200900003002d80468,.s 0x21020511000041000108410001000106040041040300030c3108781040000102d10a05,.s 0x43000100410012008003020706004001040c12002400200168080000420018149f,.s 0x90058032106820320068a000808080000050400a2000205040000000212db,.s 0x10002001202000300000000000021098500610005008100410438081501084000002c]
def set18_61_8 : List Pair := (Classify.Pack.Term.reps18_61.drop 8).zip [.s 0x50000001403050309008100350321098102080014085100a0519d0200020100080502,.a 0xb1a28a2357907158356771324f3601612450142514250 0x20060000 2 [0xc0000134b,0x820001489],.a 0xb1a28a2359904178354770325f3610412560152615260 0x60020000 14 [0x81000134b,0xc2020100c0000367a,0x3400001689],.s 0x7000c050802410008062c00010001050100180003002008480a190004001902dd020b,.s 0x400010000000202010108000100010004004000030001080002750008025804da010b,.s 0x4051400240302094c00090381002400800001030600420432004308040231014d2008,.s 0x5050601000205004c000d008100210184026103000040023801d801000252000b2507,.s 0x900000009001000010001000100010001040000030003003102390001080000d9010b]
def set18_61_16 : List Pair := (Classify.Pack.Term.reps18_61.drop 16).zip [.a 0xb1a28a2637907168356760345f3120715240142514250 0xa0000000 28 [0x2040300000234b,0x40405800002489,0x8040b80000259a],.s 0x1030000010300060006030300060120000c000c00060142004202680144032a010c0601,.a 0xb1a28a235990716836577132460425f45100123512350 0x60020000 14 [0x1c0000134b,0x3c00001489,0x28200c1000267a],.s 0x5040200020106002d000800000000000100390000010102130463002402010049002d,.s 0x120024020309010005008100210081023003000804001001990102043200010903,.s 0x30000000200060006030300060120000c0114000601040366000801020002036c010c,.a 0xb1a28a2359907148374571524f4601613250123512350 0x20020000 2 [0xc0000134b,0xc2000167a],.a 0xb1a28a2357904178374670624f4510613250123512350 0x40000000 4 [0x1c0000134b,0x1000001589,0x408080000269a]]
def set18_61_24 : List Pair := (Classify.Pack.Term.reps18_61.drop 24).zip [.a 0xb1a28a235790715837567142660413f45200123512350 0x100020000 19 [0x28c1000134b,0x6e180b50809c8200fc0000469a],.a 0xb1a28a2735904178374670645f4120613250152315230 0x60020000 14 [0x80000134b,0x2c00001589,0x2410180000269a],.s 0xa00060006000200000004007500000065121401000000000001011200004006030101,.s 0x900110010000a0803000000220000140300100a0100000008003a120000020500066a,.a 0xb142aa135690416824674635770312f35200152615260 0xa0020000 20 [0xc2016040380000338b,0x1410001589,0xcc0000179a],.s 0x10000000100000000030002000300020001000000030013004800000041001a0001,.s 0x90800000c000a005b0000002100000003001202010000040002321401004002280200,.s 0x100040040600140081020003050004014109040800038141450001000202320c6e]
def set18_61_32 : List Pair := (Classify.Pack.Term.reps18_61.drop 32).zip [.a 0xb142aa193590457825477031242356f36100152615260 0xc0000000 2 [0x3108094081640000338b,0x300605c080c6081740000467a],.s 0x200020009011203030103000a04840134010c001201260022012604000178000e0504,.s 0xa05090050032100c303080108058208020606011000a2000a06000408000a44c9,.s 0x10003000b001003030003000a000a0582001a000a0132002200260400003200060001,.a 0xb142aa193690748825677132460412f45300152315230 0x80040000 7 [0x60606820002569,0xc08058201c0000357a],.a 0xb142aa153790417826477062561345f42300123512350 0x20020000 1 [0xc0000169a],.a 0xb142aa135790417826477062361534f45200123512350 0x20060000 1 [0xc0000169a],.s 0x300020000000200030006000600460106000000000100004c0000010000980101]
def set18_61_40 : List Pair := (Classify.Pack.Term.reps18_61.drop 40).zip [.s 0x900580321068303200682000208080000040600a2010a04060000014240c7,.s 0x3000201000006003300060206017a000c0208011c0300010001160310004e020f,.a 0xb142aa1357904178274670634f4520612350152315230 0x60020000 6 [0xc20200000238b,0xc10001589,0x810200000269a],.s 0x301001200050303023300220a8401100004080800140022011402000008014a0106,.a 0xb142aa135990716827567153460423f45200123512350 0x60020000 2 [0x3420281000238b,0x1c103800002489],.s 0x11401260306000509040260010100140300000602420673044b0844020800442522,.s 0x20000060106000400050105006400080021030000050004004801d00220060214590404,.s 0x30011002200120081000406000082001c03000006001601240400010001084048]
def set18_61_48 : List Pair := (Classify.Pack.Term.reps18_61.drop 48).zip [.s 0x100010000004400100480000105040201008003000001024000790008005104da0001,.s 0x20020001000002000602131206000603020010000400060054010210460132012201c0,.s 0x1002102010003000602320a0600060302011000040a020172016200460208014200c1,.a 0xb1a24a235790715827567134660312f34500142514250 0xa0060000 7 [0xa01000138b,0x14100c8301c0803010004489,0x6c0000169a],.s 0x100010100004000210582030004060080000403020052000a003400000172080e4885,.s 0x1010100010041002104820300050600800004030200200162081e0042002a00244885,.s 0x30101006000220683020a0416008200040300000804320922042600000060404c,.a 0xb1a24a2637907168275671546f6031312450142514250 0x80040000 4 [0x3020280000238b,0x4c10001489,0x60202c0000259a]]
def set18_61_56 : List Pair := (Classify.Pack.Term.reps18_61.drop 56).zip [.a 0xb132aa193590456825363704271245f46100152615260 0xa0000000 14 [0x14040080000248b,0x140c0582023040cc0000467a,0x280405000002789],.s 0x1020001000300110400000200020122050a0992000801180034000201260028006404cd,.s 0x6040300000006004700680006032000640a0a020a010e030403000340010220240706,.s 0x20002020000000004004100000062020600180300000001020000001400120166090b,.s 0x800100800000500540c02040700030002020104010801030000b81003037101330567,.s 0x600020005000000040000007900010009007803010001020000b00301020000c80060,.s 0x5000b0303004100130043000a020a01820084060a01360406002200000108015c0007,.s 0x100000003030040070200030022008201000984000a0414004800220044012200460203]
def set18_61_64 : List Pair := (Classify.Pack.Term.reps18_61.drop 64).zip [.s 0x303004006020003002200820100088400000400010600220006000000460302,.s 0x1403050a080005000d00200084000100000300022200010a00000008c90104,.a 0xb1a23a273690714825377164560524f51300123412340 0xe0040000 21 [0x58300502000248b,0x5c40108201d410148000543000559a,0x214200e01014c00003689],.a 0xb1a23a273690417825377064561524f41300123512350 0x60060000 3 [0x1030082000248b,0x143024000c2000359a,0x2000001689],.s 0x1000100000300410403010301060502000e000200040116006801560068013a08000ecd,.s 0x10000000300400403000300060502000e000200020008016a089001460008010600c3]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_61_0 : good 18 openCases18_61 set18_61_0 = true := by decide +kernel
  private theorem pass18_61_8 : good 18 openCases18_61 set18_61_8 = true := by decide +kernel
  private theorem pass18_61_16 : good 18 openCases18_61 set18_61_16 = true := by decide +kernel
  private theorem pass18_61_24 : good 18 openCases18_61 set18_61_24 = true := by decide +kernel
  private theorem pass18_61_32 : good 18 openCases18_61 set18_61_32 = true := by decide +kernel
  private theorem pass18_61_40 : good 18 openCases18_61 set18_61_40 = true := by decide +kernel
  private theorem pass18_61_48 : good 18 openCases18_61 set18_61_48 = true := by decide +kernel
  private theorem pass18_61_56 : good 18 openCases18_61 set18_61_56 = true := by decide +kernel
  private theorem pass18_61_64 : good 18 openCases18_61 set18_61_64 = true := by decide +kernel
end
def table18_61 := set18_61_0 ++ set18_61_8 ++ set18_61_16 ++ set18_61_24 ++ set18_61_32 ++ set18_61_40 ++ set18_61_48 ++ set18_61_56 ++ set18_61_64
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_61 : Eliminate 18 Classify.Pack.Term.reps18_61 openCases18_61 := by
  exact Audit.Short.finish table18_61 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_61_0 pass18_61_8) pass18_61_16) pass18_61_24) pass18_61_32) pass18_61_40) pass18_61_48) pass18_61_56) pass18_61_64) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_61 : List Nat := []
theorem final18_61 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_61 retained18_61 :=
  finish18 _ _ _ screened18_61 (by decide +kernel) K
end Audit.Short
namespace Classify.Site
open Classify.Twelve Classify.Pack.Term
theorem index18_32 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x5c2888300c0000001e08620c0300000007821c0140c00000027c902040202000009c24c81008080000231836040202000000f906030080800003a10600a06020000020630868180800000c09c0190602000003023803a040800003a08600c030200000 0) : Pack.Match xs 18 reps18_32 :=
  by_index hp hu he Orchard.Stage.checked18_32 (by decide +kernel)
theorem index18_33 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x5c2888300c0000001e08620c0300000007821c0140c00000027c902040202000009c24c81008080000231836040202000000f906030080800003a10600a06020000020630868180800000c09c0190602000003023803a040800003a08600c030200000 1) : Pack.Match xs 18 reps18_33 :=
  by_index hp hu he Orchard.Stage.checked18_33 (by decide +kernel)
theorem index18_34 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x5c2888300c0000001e08620c0300000007821c0140c00000027c902040202000009c24c81008080000231836040202000000f906030080800003a10600a06020000020630868180800000c09c0190602000003023803a040800003a08600c030200000 2) : Pack.Match xs 18 reps18_34 :=
  by_index hp hu he Orchard.Stage.checked18_34 (by decide +kernel)
theorem index18_35 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x5c2888300c0000001e08620c0300000007821c0140c00000027c902040202000009c24c81008080000231836040202000000f906030080800003a10600a06020000020630868180800000c09c0190602000003023803a040800003a08600c030200000 3) : Pack.Match xs 18 reps18_35 :=
  by_index hp hu he Orchard.Stage.checked18_35 (by decide +kernel)
theorem index18_36 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x5c2888300c0000001e08620c0300000007821c0140c00000027c902040202000009c24c81008080000231836040202000000f906030080800003a10600a06020000020630868180800000c09c0190602000003023803a040800003a08600c030200000 4) : Pack.Match xs 18 reps18_36 :=
  by_index hp hu he Orchard.Stage.checked18_36 (by decide +kernel)
theorem index18_55 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x5c2888300c0000001e08620c0300000007821c0140c00000027c902040202000009c24c81008080000231836040202000000f906030080800003a10600a06020000020630868180800000c09c0190602000003023803a040800003a08600c030200000 5) : Pack.Match xs 18 reps18_55 :=
  by_index hp hu he Orchard.Stage.checked18_55 (by decide +kernel)
theorem index18_56 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x5c2888300c0000001e08620c0300000007821c0140c00000027c902040202000009c24c81008080000231836040202000000f906030080800003a10600a06020000020630868180800000c09c0190602000003023803a040800003a08600c030200000 6) : Pack.Match xs 18 reps18_56 :=
  by_index hp hu he Orchard.Stage.checked18_56 (by decide +kernel)
theorem index18_57 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x5c2888300c0000001e08620c0300000007821c0140c00000027c902040202000009c24c81008080000231836040202000000f906030080800003a10600a06020000020630868180800000c09c0190602000003023803a040800003a08600c030200000 7) : Pack.Match xs 18 reps18_57 :=
  by_index hp hu he Orchard.Stage.checked18_57 (by decide +kernel)
theorem index18_58 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x5c2888300c0000001e08620c0300000007821c0140c00000027c902040202000009c24c81008080000231836040202000000f906030080800003a10600a06020000020630868180800000c09c0190602000003023803a040800003a08600c030200000 8) : Pack.Match xs 18 reps18_58 :=
  by_index hp hu he Orchard.Stage.checked18_58 (by decide +kernel)
theorem index18_59 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x5c2888300c0000001e08620c0300000007821c0140c00000027c902040202000009c24c81008080000231836040202000000f906030080800003a10600a06020000020630868180800000c09c0190602000003023803a040800003a08600c030200000 9) : Pack.Match xs 18 reps18_59 :=
  by_index hp hu he Orchard.Stage.checked18_59 (by decide +kernel)
theorem index18_60 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x5c2888300c0000001e08620c0300000007821c0140c00000027c902040202000009c24c81008080000231836040202000000f906030080800003a10600a06020000020630868180800000c09c0190602000003023803a040800003a08600c030200000 10) : Pack.Match xs 18 reps18_60 :=
  by_index hp hu he Orchard.Stage.checked18_60 (by decide +kernel)
theorem index18_61 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x5c2888300c0000001e08620c0300000007821c0140c00000027c902040202000009c24c81008080000231836040202000000f906030080800003a10600a06020000020630868180800000c09c0190602000003023803a040800003a08600c030200000 11) : Pack.Match xs 18 reps18_61 :=
  by_index hp hu he Orchard.Stage.checked18_61 (by decide +kernel)
end Classify.Site
namespace Classify.Site
open Lean.Grind Classify.Twelve Classify.Pack.Term
set_option maxHeartbeats 5000000 in
theorem group18_C4 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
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
    (∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 12 ∧
      ∀ i j : V, i < j → ((0x5c2888300c0000001e08620c0300000007821c0140c00000027c902040202000009c24c81008080000231836040202000000f906030080800003a10600a06020000020630868180800000c09c0190602000003023803a040800003a08600c030200000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
        (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) →
    ∃ r ∈ ([0x9ab78956b45836834726725924a23b16915714b13a08a046035012,0x79a58947b46837835626a25724923b16714513a08a06905b034012,0x57856948947b38a36727926a24523b17a14613509a06805b034012,0x89a67956847b45937834626a25723b17a13512405b04803a029016,0x89a57856a47936835934b28b24623719b16714512a069048025013] : List Nat), ∃ f : V → V, Function.Injective f ∧
    ∀ a : Nat, a < 18 →
      let d := fun b : Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
      E (d 8) (d 4) (d 0) := by
  intro V₀ p np D E T size shape U disj code
  have hp := to_packing p shape disj
  obtain ⟨u,hu,b,hb,he⟩ := code
  have h : Survives p 18 [0x9ab78956b45836834726725924a23b16915714b13a08a046035012,0x79a58947b46837835626a25724923b16714513a08a06905b034012,0x57856948947b38a36727926a24523b17a14613509a06805b034012,0x89a67956847b45937834626a25723b17a13512405b04803a029016,0x89a57856a47936835934b28b24623719b16714512a069048025013] := by
    have range : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 := by omega
    rcases range with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact result np shape size (index18_32 hp hu he) valid18_32 (Audit.Short.final18_32 K) (by decide +kernel)
    · exact result np shape size (index18_33 hp hu he) valid18_33 (Audit.Short.final18_33 K) (by decide +kernel)
    · exact result np shape size (index18_34 hp hu he) valid18_34 (Audit.Short.final18_34 K) (by decide +kernel)
    · exact result np shape size (index18_35 hp hu he) valid18_35 (Audit.Short.final18_35 K) (by decide +kernel)
    · exact result np shape size (index18_36 hp hu he) valid18_36 (Audit.Short.final18_36 K) (by decide +kernel)
    · exact result np shape size (index18_55 hp hu he) valid18_55 (Audit.Short.final18_55 K) (by decide +kernel)
    · exact result np shape size (index18_56 hp hu he) valid18_56 (Audit.Short.final18_56 K) (by decide +kernel)
    · exact result np shape size (index18_57 hp hu he) valid18_57 (Audit.Short.final18_57 K) (by decide +kernel)
    · exact result np shape size (index18_58 hp hu he) valid18_58 (Audit.Short.final18_58 K) (by decide +kernel)
    · exact result np shape size (index18_59 hp hu he) valid18_59 (Audit.Short.final18_59 K) (by decide +kernel)
    · exact result np shape size (index18_60 hp hu he) valid18_60 (Audit.Short.final18_60 K) (by decide +kernel)
    · exact result np shape size (index18_61 hp hu he) valid18_61 (Audit.Short.final18_61 K) (by decide +kernel)
  exact h
end Classify.Site

theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H3_R1.H4 :=
  Classify.Site.group18_C4 ℝ
