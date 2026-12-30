import OMAReductions.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H2_R1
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
  -- Level 18, row 1530, extra triple (2, 9, 11)
  (0x29b,(0x78b68967a46b45739a35b25624a2371ab159148136079058034012,0x907158051401234136abb35466257af57402374a374a2,0x20000000,1,[0xc1000178b]))]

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
  -- packing 18, line 1659
  ((0x69a67b56848b45737935b34a27a2361ab189146125078059024013,0xb1a35a27349051880756f7450f5120614230132413240,0x2003013a,2,[0x2081810002379,0xc203041c0000348b,0x82000169a]), [0x0137])]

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
def graph18_6 : Certificate := ([(0,6),(0,8),(0,11),(1,7),(1,10),(1,11),(2,8),(3,9),(4,9),(5,10),(8,11),(9,10)],[1,7,9,10,5,11,0,2,6,8,3,4],1260988,4)
end Orchard.Orbit
namespace Orchard.Stage
def s18_6_0 : List Triple := Classify.Keys.row 4 0x19126138145
def s18_6_1 : List Triple := Classify.Keys.row 7 0x1912613415802a037045
def s18_6_2 : List Triple := Classify.Keys.row 7 0x1912613415802703a045
def s18_6_3 : List Triple := Classify.Keys.row 7 0x1912613415802503a047
def s18_6_4 : List Triple := Classify.Keys.row 7 0x1912613415802403a057
def s18_6_5 : List Triple := Classify.Keys.row 7 0x1912613415802403507a
def s18_6_6 : List Triple := Classify.Keys.row 4 0x19125138146
def s18_6_7 : List Triple := Classify.Keys.row 7 0x1912513416802a037045
def s18_6_8 : List Triple := Classify.Keys.row 7 0x1912513416802703a045
def s18_6_9 : List Triple := Classify.Keys.row 7 0x1912513416802403a057
def s18_6_10 : List Triple := Classify.Keys.row 7 0x1912513416802403507a
def s18_6_11 : List Triple := Classify.Keys.row 4 0x19124138156
def s18_6_12 : List Triple := Classify.Keys.row 4 0x19124136158
def s18_6_13 : List Triple := Classify.Keys.row 4 0x19124135168
def s18_6_14 : List Triple := Classify.Keys.row 4 0x15129138146
def s18_6_15 : List Triple := Classify.Keys.row 7 0x1512913416802403a079
def s18_6_16 : List Triple := Classify.Keys.row 4 0x15124138169
def s18_6_17 : List Triple := Classify.Keys.row 4 0x14129138156
def s18_6_18 : List Triple := Classify.Keys.row 4 0x14129135168
def s18_6_19 : List Triple := Classify.Keys.row 7 0x1412613815907929b689
def s18_6_20 : List Triple := Classify.Keys.row 7 0x1412613815902968979b
def s18_6_21 : List Triple := Classify.Keys.row 4 0x14123159168
def s18_6_22 : List Triple := Classify.Keys.row 4 0x19126134158
def s18_6_23 : List Triple := Classify.Keys.row 4 0x19125134168
def s18_6_24 : List Triple := Classify.Keys.row 4 0x15129134168
def s18_6_25 : List Triple := Classify.Keys.row 4 0x14126138159
def s18_6_26 : List Triple := Classify.Keys.row 4 0x12134159168
def s18_6_27 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_6_0 : List (List Triple) := [s18_6_1,s18_6_2,s18_6_3,s18_6_4,s18_6_5]
private def maps18_6_0 : List Nat := [946151871716341401575525464670212,946151871716341401575525464670211,946151871999683390547705184124932,946151871999683390547705184124931,946151871716341401575525464670210,946151871999683390547705184124930,946151871716341401575525464670209,946151871999683390547705184124929,946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_6_1 : List (List Triple) := [s18_6_7,s18_6_8,s18_6_9,s18_6_10]
private def maps18_6_1 : List Nat := [946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124931,946151871999683390547705184124930,946151871716341401575525464670209,946151871999683390547705184124929,946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_6_2 : List (List Triple) := [s18_6_15]
private def maps18_6_2 : List Nat := [946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_6_3 : List (List Triple) := [s18_6_19,s18_6_20]
private def maps18_6_3 : List Nat := [945993105911062310962237268164609,945993105911062310962237268164608,946151871999683390547705184124928]
def kids18_6_4 : List (List Triple) := []
private def maps18_6_4 : List Nat := []
def kids18_6_5 : List (List Triple) := [s18_6_0,s18_6_22,s18_6_6,s18_6_23,s18_6_11,s18_6_12,s18_6_13,s18_6_14,s18_6_24,s18_6_16,s18_6_17,s18_6_18,s18_6_25,s18_6_21,s18_6_26]
private def maps18_6_5 : List Nat := [945993106194404299934416987619331,945993106194404299934416987619336,945993105911062310962237268164622,945993106194404299934416987619334,945993106194404299934416987619339,945993105911062310962237268164614,945993106194404299934416987619341,945993105911062310962237268164619,945993105911062310962237268164621,945993106194404299934416987619330,945993106194404299934416987619335,946151871716341401575525464670221,945993106194404299934416987619332,945993106194404299934416987619338,945993106194404299934416987619328,946151871716341401575525464670220,946151871716341401575525464670219,945993106194404299934416987619337,946151871716341401575525464670218,945993105911062310962237268164610,945993105911062310962237268164615,946151871999683390547705184124941,945993105911062310962237268164612,945993105911062310962237268164618,945993105911062310962237268164608,945993105911062310962237268164620,946151871999683390547705184124939,945993105911062310962237268164617,946151871999683390547705184124938,945993106194404299934416987619333,946151871716341401575525464670217,945993105911062310962237268164613,946151871999683390547705184124937,945993106194404299934416987619329,946151871716341401575525464670216,946151871716341401575525464670215,946151871999683390547705184124935,946151871716341401575525464670214,946151871716341401575525464670213,946151871716341401575525464670212,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871716341401575525464670211,946151871716341401575525464670210,946151871999683390547705184124930,946151871716341401575525464670209,946151871716341401575525464670208,946151871999683390547705184124928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_6_0 : allSteps graph18_6.1 kids18_6_0 (starPaths graph18_6.1 s18_6_22 0xba9876543210 8) maps18_6_0 = true := by decide +kernel
  theorem branch18_6_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_6_0, Remainder graph18_6.1 B m keys) :
      Remainder graph18_6.1 s18_6_22 m keys :=
    reduce 0xba9876543210 8 maps18_6_0 pass18_6_0 h
  private theorem pass18_6_1 : allSteps graph18_6.1 kids18_6_1 (starPaths graph18_6.1 s18_6_23 0xba9876543210 8) maps18_6_1 = true := by decide +kernel
  theorem branch18_6_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_6_1, Remainder graph18_6.1 B m keys) :
      Remainder graph18_6.1 s18_6_23 m keys :=
    reduce 0xba9876543210 8 maps18_6_1 pass18_6_1 h
  private theorem pass18_6_2 : allSteps graph18_6.1 kids18_6_2 (starPaths graph18_6.1 s18_6_24 0xba9876543210 8) maps18_6_2 = true := by decide +kernel
  theorem branch18_6_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_6_2, Remainder graph18_6.1 B m keys) :
      Remainder graph18_6.1 s18_6_24 m keys :=
    reduce 0xba9876543210 8 maps18_6_2 pass18_6_2 h
  private theorem pass18_6_3 : allSteps graph18_6.1 kids18_6_3 (starPaths graph18_6.1 s18_6_25 0xba8765432109 8) maps18_6_3 = true := by decide +kernel
  theorem branch18_6_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_6_3, Remainder graph18_6.1 B m keys) :
      Remainder graph18_6.1 s18_6_25 m keys :=
    reduce 0xba8765432109 8 maps18_6_3 pass18_6_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_6_4 : allSteps graph18_6.1 kids18_6_4 (starPaths graph18_6.1 s18_6_26 0xba8765432109 8) maps18_6_4 = true := by decide +kernel
  theorem branch18_6_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_6_4, Remainder graph18_6.1 B m keys) :
      Remainder graph18_6.1 s18_6_26 m keys :=
    reduce 0xba8765432109 8 maps18_6_4 pass18_6_4 h
  private theorem pass18_6_5LL : allSteps graph18_6.1 kids18_6_5 (List.take 12 (List.take 24 (starPaths graph18_6.1 s18_6_27 0xba9876543201 8))) (List.take 12 (List.take 24 maps18_6_5)) = true := by decide +kernel
  private theorem pass18_6_5LR : allSteps graph18_6.1 kids18_6_5 (List.drop 12 (List.take 24 (starPaths graph18_6.1 s18_6_27 0xba9876543201 8))) (List.drop 12 (List.take 24 maps18_6_5)) = true := by decide +kernel
  private theorem pass18_6_5L : allSteps graph18_6.1 kids18_6_5 (List.take 24 (starPaths graph18_6.1 s18_6_27 0xba9876543201 8)) (List.take 24 maps18_6_5) = true := divide 12 pass18_6_5LL pass18_6_5LR
  private theorem pass18_6_5RL : allSteps graph18_6.1 kids18_6_5 (List.take 12 (List.drop 24 (starPaths graph18_6.1 s18_6_27 0xba9876543201 8))) (List.take 12 (List.drop 24 maps18_6_5)) = true := by decide +kernel
  private theorem pass18_6_5RR : allSteps graph18_6.1 kids18_6_5 (List.drop 12 (List.drop 24 (starPaths graph18_6.1 s18_6_27 0xba9876543201 8))) (List.drop 12 (List.drop 24 maps18_6_5)) = true := by decide +kernel
  private theorem pass18_6_5R : allSteps graph18_6.1 kids18_6_5 (List.drop 24 (starPaths graph18_6.1 s18_6_27 0xba9876543201 8)) (List.drop 24 maps18_6_5) = true := divide 12 pass18_6_5RL pass18_6_5RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_6_5 : allSteps graph18_6.1 kids18_6_5 (starPaths graph18_6.1 s18_6_27 0xba9876543201 8) maps18_6_5 = true := divide 24 pass18_6_5L pass18_6_5R
  theorem branch18_6_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_6_5, Remainder graph18_6.1 B m keys) :
      Remainder graph18_6.1 s18_6_27 m keys :=
    reduce 0xba9876543201 8 maps18_6_5 pass18_6_5 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_6 : List Nat := [0x68a67959b47846b37b35834a2ab25723618915612407a045029013,0x68a67959b4ab47837b35834626b25723a18915612407a045029013,0x69b67857948a47b3ab35834626a25b23718915612407a045029013,0x69b68a5794ab47837b35834626725b23a18915612407a045029013,0x67959b57848a46b3ab36834727b26a23518915612407a045029013,0x67959b5784ab46838a36b34727b26a23518915612407a045029013,0x78959b56748a46b3ab36834727b26a23516915812407a045029013,0x78959b5674ab46838a36b34727b26a23516915812407a045029013,0x78968a59b4ab46736b35734827b25623a16915812407a045029013,0x7896ab59b48a46736835734b27b25623a16915812407a045029013,0x78968a59b4ab46737b35634826b25723a16915812407a045029013,0x78967b59b4ab46838a35634726a25723b16915812407a045029013,0x68a67959b57847b3ab35634826b24a23718914612507a045029013,0x68a67959b5784ab37b35634826b24723a18914612507a045029013,0x79b68a5785694ab36735b34826b24723a18914612507a045029013,0x67959b5684ab47838a36b35727b26a23418914612507a045029013,0x69b5795684ab47838a36735b27b26a23418914612507a045029013,0x6ab67959b56847838a35734b27b24a23618914612507a045029013,0x69b57956848a47b37836a35b2ab26723418914612507a045029013,0x79b6ab57856948a36835b34726724b23a18914612507a045029013,0x79b68a58956746b37835b34a2ab24723616914812507a045029013,0x79b68a5895674ab37835b34626b24723a16914812507a045029013,0x78968a59b56746b37b35834a2ab24723616914812507a045029013,0x78968a59b56746b3ab35834727b24a23616914812507a045029013,0x78968a59b56747b36b35834a2ab24623716914812507a045029013,0x78968a59b5674ab36b35834727b24623a16914812507a045029013,0x78968a59b56747b3ab35834626b24a23716914812507a045029013,0x78968a59b5674ab37b35834626b24723a16914812507a045029013,0x79b68957856b46a38a36734b2ab24723515914812607a045029013,0x79b6ab68957846738a35634b25b24a23715914812607a045029013,0x78969b68a56747b3ab35834625b24a23715914812607a045029013,0x78969b68a5674ab37b35834625b24723a15914812607a045029013,0x78a67959b46b4583ab36834727b26a23518915612405704a029013,0x68a67959b47b4583ab37834627a26b23518915612405704a029013,0x78968a59b47b45637a36b3482ab26723516915812405704a029013,0x78968a59b47b4563ab36734827a26b23516915812405704a029013,0x78967a59b47b46838a36b3452ab25623716915812405704a029013,0x7896ab59b47b46838a36734527a25623b16915812405704a029013,0x79b68a56947845b37a36b3582ab26723418914612505704a029013,0x79b68a56947845b3ab36735827a26b23418914612505704a029013,0x79b6ab67856945838a35b34727a24b23618914612505704a029013,0x79b78a6ab56945836835b34726724b23a18914612505704a029013,0x6ab67959b56847838a37b34527a24b23618914612505704a029013,0x7ab67959b56847838a36b34526a24b23718914612505704a029013,0x68a67959b47b4583ab37835627a26b23418914612505704a029013,0x7ab68a67959b45837835634b26b24723a18914612505704a029013,0x79b68a58956b4673ab37834527a24b23616914812505704a029013,0x79b68a58946745b3ab37835627a26b23416914812505704a029013,0x78968a59b47b45637a36b3582ab26723416914812505704a029013,0x78968a59b47b4563ab36735827a26b23416914812505704a029013,0x78968a67b59b45637a35834b2ab24723616914812505704a029013,0x7ab78968a59b45636735834b26b24723a16914812505704a029013,0x78968a67b59b4563ab35834727a24b23616914812505704a029013,0x7ab78968a59b45636b35834726724b23a16914812505704a029013,0x78a67959b56846b37b36a3482ab24723518914512605704a029013,0x6ab67959b56847838a37b34627a24b23518914512605704a029013,0x79b68a56947846b3ab36735827a25b23418914512605704a029013,0x79b78a6ab56946836735834b25b24723a18914512605704a029013,0x78969b68a47b4563ab36735827a25b23415914812605704a029013,0x7ab78969b68a45636735834b25b24723a15914812605704a029013,0x68a67959b47b4583ab37835626b25724a18914612307a034029015,0x69b68a57947b4583ab37835626725b24a18914612307a034029015,0x69b68a57947845b3ab36735827b25624a18914612307a034029015,0x79b68a56947845b3ab36735826b25724a18914612307a034029015,0x67959b5684ab47838a36b35727b26a24518914612307a034029015,0x69b5795684ab47838a36735b27b26a24518914612307a034029015,0x69b6785794ab45838a37b35626a25b24718914612307a034029015,0x79b6785694ab45838a36b35726a25b24718914612307a034029015,0x69b57956848a47b37836a35b2ab26724518914612307a034029015,0x69b67857948a45b37b36a3582ab25624718914612307a034029015,0x78a69b57956847b36a35b3482ab26724518914612304a037029015,0x68a67959b57847b3ab35634827a26b24518914612304a037029015,0x7ab69b67857945838a35634b26a25b24718914612304a037029015,0x7ab67959b56847838a36b34526a25724b18914612304a037029015,0x78a67959b56846b4573ab34827b26a23518913612404a037029015,0x78a69b57956846745b3ab34827b26a23518913612404a037029015,0x68a67959b57847b4563ab34827a26b23518913612404a037029015,0x79b68a57856946745b3ab34827a26b23518913612404a037029015,0x7ab68a67959b47845635834b26b25723a18913612404a037029015,0x7ab69b68a57947845635834b26725b23a18913612404a037029015,0x78a6ab67959b46845735834b27b25623a18913612404a037029015,0x79b78a6ab56946845735834b26725b23a18913612404a037029015,0x6ab67959b57847b46838a34527a25623b18913612404a037029015,0x7ab67959b56847846b38a34526a25723b18913612404a037029015,0x79b67a57856946845b38a36b2ab24723518913412604a037029015,0x7ab68a67959b47845636b35825724b23a18913412604a037029015,0x79b78a6ab56946745836835b25724b23a18913412604a037029015,0x6ab67959b57847b46838a35627a24523b18913412604a037029015,0x7896ab56846745b38a37b29b25724a23616914813507a059034012,0x78957b5684ab46738a36b29b26a24523716914813507a059034012,0x7ab78956746845b38a36b29b26a24723516915813405904a037012,0x7896ab56747b46838a35b29b27a24523616915813405904a037012,0x7ab78956846745b38a36b29b26a25723416914813505904a037012,0x7896ab57b56846738a34b29b27a24523616914813505904a037012,0x79b68a5674ab45837836b26925b24723a18914613507a059034012,0x79b6ab56847845b38a36726925724a23b18914613507a059034012,0x69b68a56747b4583ab37827925b24a23618914613507a059034012,0x69b57b5684ab47838a36727926a24523b18914613507a059034012,0x68a67956b47b4583ab37829b25724a23618914613507a059034012,0x6ab67956847845b38a37b29b25724a23618914613507a059034012,0x67957856b48a47b3ab36829b26a24523718914613507a059034012,0x67957b5684ab47838a36b29b26a24523718914613507a059034012,0x6ab67957848a45b37b36829b25624723a18914613507a059034012,0x68a67957b4ab45837836b29b25624723a18914613507a059034012,0x79b67a57846845b38a36b2ab26924723518915613405904a037012,0x79b78a6ab46745836835b26925724b23a18915613405904a037012,0x69b67a57847b46838a35b2ab27924523618915613405904a037012,0x78a69b57b4674583ab36827926a24b23518915613405904a037012,0x78a67957b46b4583ab36829b26a24723518915613405904a037012,0x7ab67957846845b38a36b29b26a24723518915613405904a037012,0x68a67957b47846b3ab35829b27a24523618915613405904a037012,0x6ab67957847b46838a35b29b27a24523618915613405904a037012,0x7ab68a67947845b36b35829b25724623a18915613405904a037012,0x78a6ab67947b45836835b29b25724623a18915613405904a037012,0x79b67a56847845b38a36b2ab26925723418914613505904a037012,0x79b78a6ab56745836834b26925b24723a18914613505904a037012,0x78a69b56747b4583ab36827926a25b23418914613505904a037012,0x69b67a57b56847838a34b2ab27924523618914613505904a037012,0x78a67956b47b4583ab36829b26a25723418914613505904a037012,0x7ab67956847845b38a36b29b26a25723418914613505904a037012,0x68a67957856b47b3ab34829b27a24523618914613505904a037012,0x6ab67957b56847838a34b29b27a24523618914613505904a037012,0x7ab68a67957845b36b34829b25624723a18914613505904a037012,0x78a6ab67957b45836834b29b25624723a18914613505904a037012,0x79b67a56847846b38a35b2ab26925723418914513605904a037012,0x79b68a56747846b3ab35827a26925b23418914513605904a037012,0x79b67a57856b46838a34b2ab26924723518914513605904a037012,0x79b78a6ab56746835834b26925b24723a18914513605904a037012,0x79b68a57856b4673ab34827a26924b23518914513605904a037012,0x79b78a6ab56846735b34826925724b23a18914513605904a037012,0x69b67a57847b46838a35b2ab27925623418914513605904a037012,0x78a69b56747b4683ab35827926a25b23418914513605904a037012,0x69b67a57b56847838a34b2ab27924623518914513605904a037012,0x7ab69b68a56747835834b27925b24623a18914513605904a037012,0x78a69b57b5684673ab34827926a24b23518914513605904a037012,0x7ab69b68a57846735b34827925624b23a18914513605904a037012,0x68a67957b47846b3ab35829b27a25623418914513605904a037012,0x6ab67957847b46838a35b29b27a25623418914513605904a037012,0x78a67956b47b4683ab35829b26a25723418914513605904a037012,0x7ab67956847846b38a35b29b26a25723418914513605904a037012,0x68a67957856b47b3ab34829b27a24623518914513605904a037012,0x6ab67957b56847838a34b29b27a24623518914513605904a037012,0x78a67957b56846b3ab34829b26a24723518914513605904a037012,0x7ab67957856b46838a34b29b26a24723518914513605904a037012,0x78a6ab67956847b35b34829b25724623a18914513605904a037012,0x7ab68a67956b47835834b29b25724623a18914513605904a037012,0x7ab68a67957846b35b34829b25624723a18914513605904a037012,0x78a6ab67957b46835834b29b25624723a18914513605904a037012,0x79b67856b48a45736a35834b2ab26923718914612507a059024013,0x79b68a56747845b36b35834a2ab26923718914612507a059024013,0x69b68a56747845b37b35834a2ab27923618914612507a059024013,0x69b68a56747b45837835b34a2ab27923618914612507a059024013,0x69b57b5684ab47838a36734527926a23b18914612507a059024013,0x69b67857b4ab45838a35634727926a23b18914612507a059024013,0x67957856b48a47b3ab36834529b26a23718914612507a059024013,0x67957b5684ab47838a36b34529b26a23718914612507a059024013,0x78957b5684ab46738a36b34529b26a23716914812507a059024013,0x78967b5684ab45738a35b34629b26a23716914812507a059024013,0x78968a56b4ab45737b35834629b26723a16914812507a059024013,0x78968a57b4ab45636b35834729b26723a16914812507a059024013,0x69b57b56847846a38a36734b2ab27923518914512607a059024013,0x69b57b56848a46737836a34b2ab27923518914512607a059024013,0x69b68a5674ab47837b35834627925b23a18914512607a059024013,0x69b68a5784ab46737b35634827925b23a18914512607a059024013,0x68a67956b4ab47837b35834629b25723a18914512607a059024013,0x6ab67956848a47b37835b34629b25723a18914512607a059024013,0x79b68956b48a45737836a34b2ab26723515814612907a059024013,0x79b6ab68948a45737835634b26725b23a15814612907a059024013,0x79b6895674ab47838a36b34526a25b23715814612907a059024013,0x79b68956b4ab47838a36734526a25723b15814612907a059024013,0x79b68957846a45b38a36b3472ab26723515614812907a059024013,0x79b6895784ab46738a36b34526a25b23715614812907a059024013,0x78969b68a4ab45736735b34827b25623a15814612907a059024013,0x78969b68a4ab45737b35634826725b23a15814612907a059024013,0x78969b56748a45b3ab36834727b26a23515814612907a059024013,0x78969b56748a47b3ab36834526a25b23715814612907a059024013,0x78969b68a46745b37b35834a2ab25723615614812907a059024013,0x78969b68a4ab45737b35834626725b23a15614812907a059024013,0x79b78a68956b4573ab36734826a24b23515814612905904a027013,0x79b78a6ab68945736735b34825624b23a15814612905904a027013,0x79b68967a47845b38a36b3572ab25623415814612905904a027013,0x79b68967a56b47838a35734b2ab24523615814612905904a027013,0x79b78a68946b4573ab36735826a25b23415614812905904a027013,0x79b78a6ab68945736735834b25b24623a15614812905904a027013,0x79b68967a57845b38a36b3472ab24623515614812905904a027013,0x79b68967a57846b38a35b3472ab24523615614812905904a027013,0x78969b68a56747b37a35b3482ab24523615814612905904a027013,0x7ab78969b68a45736735b34825624b23a15814612905904a027013,0x78969b68a57b46737a35834b2ab24523615614812905904a027013,0x7ab78969b68a45736735834b25b24623a15614812905904a027013,0x7ab78956746845b38a36b34729b26a23516915812405904a027013,0x7ab78956b46845738a36734b29b26a23516915812405904a027013,0x7ab78968a46745b36b35734829b25623a16915812405904a027013,0x7ab78968a46b45736735b34829b25623a16915812405904a027013,0x7ab78968a56745b36b35834729b24623a16914812505904a027013,0x7ab78968a56b45736735834b29b24623a16914812505904a027013,0x79b67a57846845b38a36b3472ab26923518915612405904a027013,0x79b68a57846745b37a36b3482ab26923518915612405904a027013,0x79b78a6ab46745836835734b26925b23a18915612405904a027013,0x79b78a6ab46845736735834b26925b23a18915612405904a027013,0x79b67a56847845b38a36b3572ab26923418914612505904a027013,0x79b68a56747845b37a36b3582ab26923418914612505904a027013,0x79b78a6ab56745836835b34726924b23a18914612505904a027013,0x79b78a6ab56845736735b34826924b23a18914612505904a027013,0x78a67957b46b4583ab36834729b26a23518915612405904a027013,0x7ab67957846845b38a36b34729b26a23518915612405904a027013,0x78a67956b47b4583ab36835729b26a23418914612505904a027013,0x7ab67956847845b38a36b35729b26a23418914612505904a027013,0x79b78a6895674ab36a35b34826b24523715814612905904702a013,0x79b78a68956b4ab36a35734826724523b15814612905904702a013,0x79b68967a48a45b3ab37835626b25723415814612905904702a013,0x79b68967a56b48a3ab37834525724b23615814612905904702a013,0x78969b68a5674ab37a35b34827b24523615814612905904702a013,0x78969b68a57b4ab37a35634826724523b15814612905904702a013,0x78969b67a48a45b3ab36835727b25623415814612905904702a013,0x78969b67a57b48a3ab36834525624b23715814612905904702a013,0x78968a57b4ab45637a36b34829b26723516915812405904702a013,0x7896ab57b48a45637a36834b29b26723516915812405904702a013,0x78967a56b4ab46838a37b34529b25723616915812405904702a013,0x78968a67b4ab45637a35b34829b25723616915812405904702a013,0x78967a57b48a46b3ab36834529b25623716915812405904702a013,0x78967a57b4ab46838a36b34529b25623716915812405904702a013,0x78a6ab67946845b37b35834a29b25723618915612405904702a013,0x7ab68a67946b45837835b34a29b25723618915612405904702a013,0x79b6ab67848a45b37a35834626925723b18915612405904702a013,0x79b78a6ab46845b36735834a26925723b18915612405904702a013,0x69b67a5784ab46838a37b34527925b23618915612405904702a013,0x7ab69b67846a45838a35734b27925b23618915612405904702a013,0x79b67a57848a46b3ab36834526925b23718915612405904702a013,0x79b67a5784ab46838a36b34526925b23718915612405904702a013,0x69b67a57b56848a3ab37834527924b23618914612505904702a013,0x7ab69b68a56745837835b34a27924b23618914612505904702a013,0x79b67a57856b48a3ab36834526924b23718914612505904702a013,0x79b78a6ab56745836835b34a26924b23718914612505904702a013,0x78a67956b4ab46837b36a35829b25723418914512605904702a013,0x7ab67956848a46b37836a35b29b25723418914512605904702a013,0x69b67a5784ab46838a37b35627925b23418914512605904702a013,0x78a69b5674ab46837b36a35827925b23418914512605904702a013,0x69b67a57b56848a3ab37834627924b23518914512605904702a013,0x78a69b57b56846a3ab36734827924b23518914512605904702a013,0x68a67b59b4ab47837a35834626925723b18915612407904502a013,0x6ab67859b48a47b37a35834626925723b18915612407904502a013,0x78a67b59b4ab46836a35834726925723b18915612407904502a013,0x7ab67859b48a46b36a35834726925723b18915612407904502a013,0x78a6ab59b47b46836735834a26925723b18915612407904502a013,0x7ab68a59b47846b36735834a26925723b18915612407904502a013,0x69b68a57b4ab47837a35834626725923b18915612407904502a013,0x78a69b57b4ab46836a35834726725923b18915612407904502a013,0x67a59b57848a46b3ab36834727b26923518915612407904502a013,0x67a59b5784ab46838a36b34727b26923518915612407904502a013,0x68a59b57847a46b3ab36734827b26923518915612407904502a013,0x6ab59b57847a46838a36734b27b26923518915612407904502a013,0x68a59b5784ab46737a36b34827b26923518915612407904502a013,0x6ab59b57848a46737a36834b27b26923518915612407904502a013,0x69b67a5784ab46838a35b34727b25923618915612407904502a013,0x69b68a5784ab46737a35b34827b25923618915612407904502a013,0x67a59b5684ab47838a36b35727b26923418914612507904502a013,0x68a59b5674ab47837a36b35827b26923418914612507904502a013,0x68a67b59b57847a3ab35634826924b23718914612507904502a013,0x7ab68a59b56747836b35834a26924b23718914612507904502a013,0x68a67b59b5784ab37a35634826924723b18914612507904502a013,0x78a67b59b5684ab36a35734826924723b18914612507904502a013,0x68a57b5694ab47837a36b35829b26723418914612507904502a013,0x6ab57856948a47b37a36835b29b26723418914612507904502a013,0x68a67b5785694ab37a35b34829b24723618914612507904502a013,0x6ab67857b56948a37a35834b29b24723618914612507904502a013,0x68967a59b4ab47838a36b35727b25623415814612907904502a013,0x68967a59b48a47b3ab37835626b25723415814612907904502a013,0x68967a59b4ab47838a37b35626b25723415814612907904502a013,0x78a68959b5674ab37b36a34826b24723515814612907904502a013,0x7ab68959b56748a37836a34b26b24723515814612907904502a013,0x78a68967b59b4ab36a35734825624723b15814612907904502a013,0x68a58957b47a46b3ab37835629b26723416914812507904502a013,0x7ab68a58956746b37835b34a29b24723616914812507904502a013,0x69b68a58957b47a3ab37834626724b23515614812907904502a013,0x7ab69b68a58946737835b34a25724b23615614812907904502a013,0x68a57b5694ab47837a36b35829b26724518914612307903402a015,0x6ab57856948a47b37a36835b29b26724518914612307903402a015,0x67a59b5684ab47838a36b35727b26924518914612307903402a015,0x68a59b5674ab47837a36b35827b26924518914612307903402a015,0x68a67b59b47a4583ab37835626925724b18914612307903402a015,0x6ab67859b47a45838a37b35626925724b18914612307903402a015,0x7ab69b56848a45737836a35b26725924b18914612307903402a015,0x69b68a57b47a4583ab37835626725924b18914612307903402a015,0x78a6ab59b46745837b36826925724b23a18915613407904a035012,0x7ab68a59b46745837836b26925724b23a18915613407904a035012,0x69b68a57b4674583ab37827a25924b23618915613407904a035012,0x78a69b57b4674583ab36826a25924b23718915613407904a035012,0x67a59b57847b46838a36b2ab26924523718915613407904a035012,0x6ab59b57847b46838a36727a26924523b18915613407904a035012,0x69b67a57846845b38a37b2ab25924723618915613407904a035012,0x7ab69b57846845b38a36726a25924723b18915613407904a035012,0x78a69b57b5684673ab34826a25924b23718914513607904a035012,0x78a6ab59b56846737b34826925724b23a18914513607904a035012,0x67a59b56847846b38a37b2ab26925723418914513607904a035012,0x69b67a57b56847838a34b2ab25924623718914513607904a035012,0x6ab68957846745b38a37b29b27a25623415914813607904a035012,0x7ab68957856b46738a34b29b26a24523715914813607904a035012,0x68a58957b47846b3ab36729b27a25623416914513807904a035012,0x78a6ab58957b46836734b29b25624723a16914513807904a035012,0x78a58956b47b4683ab36729b26a25723416914513807904a035012,0x7ab68a58956b47836734b29b25724623a16914513807904a035012,0x78a68956b47b4583ab36729b26a25723415914613807904a035012,0x78a6ab68957b45836734b29b25624723a15914613807904a035012,0x67a59b57847b46838a36b3452ab26923718915612407904a025013,0x78a67b59b46845736a35834b2ab26923718915612407904a025013,0x78a6ab59b46745836835734b27b26923a18915612407904a025013,0x78a6ab59b46845736735834b27b26923a18915612407904a025013,0x6ab59b57847b46838a36734527a26923b18915612407904a025013,0x6ab67859b47b45838a35734627a26923b18915612407904a025013,0x6ab57856947b46838a36735b29b27a23418914512607904a025013,0x68a57b56947846b3ab36735829b27a23418914512607904a025013,0x7ab68a57856946b36735b34829b24723a18914512607904a025013,0x78a6ab57b56946836735834b29b24723a18914512607904a025013,0x6ab68957846745b38a37b35629b27a23415914812607904a025013,0x6ab68957847b45638a36735b29b27a23415914812607904a025013,0x78a6ab68956745b37b35834629b24723a15914812607904a025013,0x78a6ab68957b45636735834b29b24723a15914812607904a025013,0x69b68a58957b4673ab37834527a24b23615614812907904a025013,0x7ab69b67858945b38a35734626a24723b15614812907904a025013,0x7ab69b67858945738a35b34626a24b23715614812907904a025013,0x7ab69b68a58945737835b34626724b23a15614812907904a025013,0x6ab68959b56747838a37b34527a24b23615814612907904a025013,0x7ab68959b56747838a36b34526a24b23715814612907904a025013,0x78a68967b59b4573ab35634826a24b23715814612907904a025013,0x78a6ab68959b45737b35634826724b23a15814612907904a025013,0x68967a59b57846b38a37b3452ab24723615614812907904a025013,0x6ab68959b57846738a37b34527a24b23615614812907904a025013,0x68967a59b57847b38a36b3452ab24623715614812907904a025013,0x7ab68959b57846738a36b34526a24b23715614812907904a025013,0x6ab68959b57847b38a36734527a24623b15614812907904a025013,0x7ab68959b57846b38a36734526a24723b15614812907904a025013,0x78a68959b46b45737b36a3582ab26723415614812907904a025013,0x78a68959b46b4573ab36735827b26a23415614812907904a025013,0x78a68967b59b45736a35834b2ab24623715614812907904a025013,0x78a6ab68959b45736735834b27b24623a15614812907904a025013,0x78a68967b59b4573ab35834626a24b23715614812907904a025013,0x78a6ab68959b45737b35834626724b23a15614812907904a025013,0x69b68a57847b45637a35b3482ab26725918913612407904a023015,0x69b68a57b47845637a35834b2ab26725918913612407904a023015,0x78a69b56746845b3ab35834727b26a25918913612407904a023015,0x78a69b56846745b3ab35734827b26a25918913612407904a023015,0x67a59b56847846b38a37b3452ab26925718913612407904a023015,0x68a67b59b47845637a35834b2ab26925718913612407904a023015,0x78a67b56946845b3ab35834729b26a25718913612407904a023015,0x7ab67856946b45838a35b34729b26a25718913612407904a023015,0x69b67a57846845b38a37b3562ab25924718913412607904a023015,0x78a69b56746845b37b36a3582ab25924718913412607904a023015,0x69b68a57b4674583ab37835627a25924b18913412607904a023015,0x69b68a57b4784563ab36735827a25924b18913412607904a023015,0x6ab57856947b46838a36735b29b27a24518913412607904a023015,0x68a57b56947846b3ab36735829b27a24518913412607904a023015]
theorem sub18_6 : reps18_6 ⊆ reps18_6 := fun _ h => h
private def u18_6_0x0 := Classify.Keys.row 5 0x019126138145025
private def u18_6_0x0x0 := Classify.Keys.row 6 0x019126138145025279
private def u18_6_0x0x1 := Classify.Keys.row 6 0x01912613814502529b
private def u18_6_0x1 := Classify.Keys.row 5 0x019126138145035
private def u18_6_0x1x0 := Classify.Keys.row 6 0x019126138145035024
private def u18_6_0x1x1 := Classify.Keys.row 6 0x019126138145035027
private def u18_6_0x1x2 := Classify.Keys.row 6 0x01912613814503502a
private def u18_6_0x2 := Classify.Keys.row 5 0x019126138145057
private def u18_6_6x0 := Classify.Keys.row 5 0x019125138146035
private def u18_6_6x0x0 := Classify.Keys.row 6 0x019125138146035024
private def u18_6_6x0x1 := Classify.Keys.row 6 0x019125138146035027
private def u18_6_6x0x2 := Classify.Keys.row 6 0x01912513814603502a
private def u18_6_6x1 := Classify.Keys.row 5 0x019125138146045
private def u18_6_6x1x0 := Classify.Keys.row 6 0x019125138146045478
private def u18_6_6x1x1 := Classify.Keys.row 6 0x01912513814604548a
private def u18_6_6x2 := Classify.Keys.row 5 0x019125138146057
private def u18_6_6x2x0 := Classify.Keys.row 6 0x019125138146057023
private def u18_6_6x2x1 := Classify.Keys.row 6 0x019125138146057024
private def u18_6_6x2x2 := Classify.Keys.row 6 0x01912513814605702a
private def u18_6_11x0 := Classify.Keys.row 5 0x019124138156589
private def u18_6_11x0x0 := Classify.Keys.row 6 0x019124138156589468
private def u18_6_11x0x1 := Classify.Keys.row 6 0x019124138156589478
private def u18_6_11x0x2 := Classify.Keys.row 6 0x01912413815658948a
private def u18_6_11x1 := Classify.Keys.row 5 0x019124138156689
private def u18_6_11x1x0 := Classify.Keys.row 6 0x019124138156689458
private def u18_6_11x1x1 := Classify.Keys.row 6 0x019124138156689578
private def u18_6_11x2 := Classify.Keys.row 5 0x019124138156789
private def u18_6_12x0 := Classify.Keys.row 5 0x019124136158689
private def u18_6_12x0x0 := Classify.Keys.row 6 0x019124136158689348
private def u18_6_12x0x1 := Classify.Keys.row 6 0x019124136158689378
private def u18_6_12x0x2 := Classify.Keys.row 6 0x01912413615868938a
private def u18_6_12x1 := Classify.Keys.row 5 0x019124136158789
private def u18_6_12x1x0 := Classify.Keys.row 6 0x019124136158789348
private def u18_6_12x1x1 := Classify.Keys.row 6 0x01912413615878938a
private def u18_6_13x0 := Classify.Keys.row 5 0x019124135168589
private def u18_6_13x0x0 := Classify.Keys.row 6 0x019124135168589348
private def u18_6_13x0x1 := Classify.Keys.row 6 0x019124135168589378
private def u18_6_13x0x2 := Classify.Keys.row 6 0x01912413516858938a
private def u18_6_13x0x2x0 := Classify.Keys.row 7 0x01912413516858938a478
private def u18_6_13x0x2x0x0 := Classify.Keys.row 8 0x01912413516858938a478269
private def u18_6_13x0x2x0x1 := Classify.Keys.row 8 0x01912413516858938a478279
private def u18_6_13x0x2x0x2 := Classify.Keys.row 8 0x01912413516858938a47829b
private def u18_6_13x1 := Classify.Keys.row 5 0x019124135168789
private def u18_6_14x0 := Classify.Keys.row 5 0x015129138146079
private def u18_6_14x0x0 := Classify.Keys.row 6 0x015129138146079589
private def u18_6_14x0x1 := Classify.Keys.row 6 0x015129138146079689
private def u18_6_16x0 := Classify.Keys.row 5 0x015124138169029
private def u18_6_16x0x0 := Classify.Keys.row 6 0x015124138169029589
private def u18_6_16x0x1 := Classify.Keys.row 6 0x015124138169029789
private def u18_6_16x1 := Classify.Keys.row 5 0x015124138169079
private def u18_6_17x0 := Classify.Keys.row 5 0x014129138156059
private def u18_6_17x1 := Classify.Keys.row 5 0x014129138156079
private def u18_6_17x1x0 := Classify.Keys.row 6 0x014129138156079025
private def u18_6_17x1x0x0 := Classify.Keys.row 7 0x01412913815607902503a
private def u18_6_17x1x1 := Classify.Keys.row 6 0x014129138156079035
private def u18_6_17x1x1x0 := Classify.Keys.row 7 0x01412913815607903502a
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_6_0x0x0 : Remainder graph18_6.1 u18_6_0x0x0 18 reps18_6 :=
    close reps18_6 [x60,x2,x3,x6,x21,x22,x28,x48,x53,x47,x31,x45,x46,x41,x52,x56,x30,x32,x33,x36,x39,x40,x51,x54,x58] [945993106194404299934416987619493, 945993106194404299934416987619563, 945993106194404299934416987619382, 945993106194404299934416987619383] sub18_6 (by decide +kernel)
  private theorem end18_6_0x0x1 : Remainder graph18_6.1 u18_6_0x0x1 18 reps18_6 :=
    close reps18_6 [x2,x3,x9,x21,x22,x28,x48,x60,x53,x47,x50,x31,x45,x41,x52,x61,x37,x44,x55] [945993106194404299934416987619567, 945993106194404299934416987619566, 945993106194404299934416987619489, 945993106194404299934416987619488] sub18_6 (by decide +kernel)
  private theorem end18_6_0x0 : Remainder graph18_6.1 u18_6_0x0 18 reps18_6 := by
    apply split_at [x27]
    have h : ends graph18_6.1 u18_6_0x0 [x27] = [u18_6_0x0x0,u18_6_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_0x0x0,List.forall_mem_cons.mpr ⟨end18_6_0x0x1,(by simp)⟩⟩
  private theorem end18_6_0x1x0 : Remainder graph18_6.1 u18_6_0x1x0 18 reps18_6 :=
    close reps18_6 [x9,x21,x23,x27,x28,x29,x30,x32,x36,x37,x41,x39,x43,x44,x47,x48,x45,x50,x60,x52,x61,x53,x64] [945993106194404299934416987619641, 945993106194404299934416987619385, 945993106194404299934416987619565, 945993106194404299934416987619562] sub18_6 (by decide +kernel)
  private theorem end18_6_0x1x1 : Remainder graph18_6.1 u18_6_0x1x1 18 reps18_6 :=
    close reps18_6 [x3,x21,x23,x27,x22,x28,x30,x32,x33,x36,x47,x45,x46,x60,x41] [] sub18_6 (by decide +kernel)
  private theorem end18_6_0x1x2 : Remainder graph18_6.1 u18_6_0x1x2 18 reps18_6 :=
    close reps18_6 [x3,x21,x23,x27,x22,x29,x36,x30,x32,x37,x47,x48,x45,x50,x60,x61,x41,x52,x53,x64,x43,x54] [945993106194404299934416987619490, 945993106194404299934416987619492, 945993106194404299934416987619639, 945993106194404299934416987619384] sub18_6 (by decide +kernel)
  private theorem end18_6_0x1 : Remainder graph18_6.1 u18_6_0x1 18 reps18_6 := by
    apply split_at [x1]
    have h : ends graph18_6.1 u18_6_0x1 [x1] = [u18_6_0x1x0,u18_6_0x1x1,u18_6_0x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_0x1x0,List.forall_mem_cons.mpr ⟨end18_6_0x1x1,List.forall_mem_cons.mpr ⟨end18_6_0x1x2,(by simp)⟩⟩⟩
  private theorem end18_6_0x2 : Remainder graph18_6.1 u18_6_0x2 18 reps18_6 :=
    close reps18_6 [x47,x1,x2,x3,x48,x23,x31,x45,x60,x41,x52,x56,x27,x53,x21,x22,x25,x28,x30,x32,x33,x39,x40,x43,x51,x58] [945993106194404299934416987619638, 945993106194404299934416987619640, 945993106194404299934416987619564, 945993106194404299934416987619491] sub18_6 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_6_0 : Remainder graph18_6.1 s18_6_0 18 reps18_6 := by
    apply split_at [x4]
    have h : ends graph18_6.1 s18_6_0 [x4] = [u18_6_0x0,u18_6_0x1,u18_6_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_0x0,List.forall_mem_cons.mpr ⟨end18_6_0x1,List.forall_mem_cons.mpr ⟨end18_6_0x2,(by simp)⟩⟩⟩
  theorem end18_6_1 : Remainder graph18_6.1 s18_6_1 18 reps18_6 :=
    close reps18_6 [x21,x22,x23,x27,x31,x34,x36,x32,x41,x43,x39,x48,x45,x46,x60,x53,x54,x58] [945993106194404299934416987619676, 945993105911062310962237268164957, 945993105911062310962237268164693, 945993105911062310962237268164959] sub18_6 (by decide +kernel)
  theorem end18_6_2 : Remainder graph18_6.1 s18_6_2 18 reps18_6 :=
    close reps18_6 [x21,x22,x23,x27,x31,x34,x32,x33,x41,x39,x40,x48,x45,x46] [] sub18_6 (by decide +kernel)
  theorem end18_6_3 : Remainder graph18_6.1 s18_6_3 18 reps18_6 :=
    close reps18_6 [x21,x22,x27,x31,x34,x38,x41,x48] [] sub18_6 (by decide +kernel)
  theorem end18_6_4 : Remainder graph18_6.1 s18_6_4 18 reps18_6 :=
    close reps18_6 [x28,x21,x23,x27,x31,x34,x32,x33,x38,x41,x43,x39,x40,x48,x60,x53,x57,x54] [945993106194404299934416987619674, 945993106194404299934416987619412, 945993106194404299934416987619415, 945993106194404299934416987619678] sub18_6 (by decide +kernel)
  theorem end18_6_5 : Remainder graph18_6.1 s18_6_5 18 reps18_6 :=
    close reps18_6 [x28,x21,x23,x27,x25,x34,x36,x32,x33,x38,x41,x43,x39,x40,x48,x45,x60,x57,x54] [945993106194404299934416987619675, 945993105911062310962237268164694] sub18_6 (by decide +kernel)
  private theorem end18_6_6x0x0 : Remainder graph18_6.1 u18_6_6x0x0 18 reps18_6 :=
    close reps18_6 [x9,x21,x27,x24,x28,x29,x30,x32,x36,x37,x38,x41,x43,x44,x47,x48,x45,x50,x60,x52,x53,x64,x54,x55] [945993106194404299934416987619550, 945993106194404299934416987619572, 945993106194404299934416987619553, 945993106194404299934416987619635, 945993106194404299934416987619527, 945993106194404299934416987619570, 945993106194404299934416987619633, 945993106194404299934416987619575] sub18_6 (by decide +kernel)
  private theorem end18_6_6x0x1 : Remainder graph18_6.1 u18_6_6x0x1 18 reps18_6 :=
    close reps18_6 [x3,x21,x27,x22,x24,x28,x30,x32,x33,x36,x47,x48,x38,x45,x46,x60,x41,x52,x56,x57,x40,x58] [945993106194404299934416987619569, 945993106194404299934416987619552, 945993106194404299934416987619330, 945993106194404299934416987619571] sub18_6 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_6_6x0x2 : Remainder graph18_6.1 u18_6_6x0x2 18 reps18_6 :=
    close reps18_6 [x3,x21,x27,x22,x24,x29,x36,x30,x32,x37,x47,x48,x38,x45,x50,x60,x61,x41,x52,x43,x54,x65] [945993106194404299934416987619568, 945993106194404299934416987619329, 945993106194404299934416987619331, 945993106194404299934416987619574, 945993106194404299934416987619328, 945993106194404299934416987619573] sub18_6 (by decide +kernel)
  private theorem end18_6_6x0 : Remainder graph18_6.1 u18_6_6x0 18 reps18_6 := by
    apply split_at [x1]
    have h : ends graph18_6.1 u18_6_6x0 [x1] = [u18_6_6x0x0,u18_6_6x0x1,u18_6_6x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_6x0x0,List.forall_mem_cons.mpr ⟨end18_6_6x0x1,List.forall_mem_cons.mpr ⟨end18_6_6x0x2,(by simp)⟩⟩⟩
  private theorem end18_6_6x1x0 : Remainder graph18_6.1 u18_6_6x1x0 18 reps18_6 :=
    close reps18_6 [x61,x1,x2,x6,x22,x30,x43,x47,x31,x45,x46,x27,x53,x57,x21,x24,x25,x28,x58] [945993106194404299934416987619555, 945993106194404299934416987619551] sub18_6 (by decide +kernel)
  private theorem end18_6_6x1x1 : Remainder graph18_6.1 u18_6_6x1x1 18 reps18_6 :=
    close reps18_6 [x9,x1,x2,x22,x30,x44,x47,x60,x52,x48,x31,x45,x50,x27,x53,x64,x28,x36,x54,x24,x32,x55] [945993106194404299934416987619361, 945993106194404299934416987619637, 945993106194404299934416987619634, 945993106194404299934416987619526, 945993106194404299934416987619360, 945993106194404299934416987619532] sub18_6 (by decide +kernel)
  private theorem end18_6_6x1 : Remainder graph18_6.1 u18_6_6x1 18 reps18_6 := by
    apply split_at [x41]
    have h : ends graph18_6.1 u18_6_6x1 [x41] = [u18_6_6x1x0,u18_6_6x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_6x1x0,List.forall_mem_cons.mpr ⟨end18_6_6x1x1,(by simp)⟩⟩
  private theorem end18_6_6x2x0 : Remainder graph18_6.1 u18_6_6x2x0 18 reps18_6 :=
    close reps18_6 [x3,x27,x22,x24,x25,x28,x31,x30,x32,x33,x36,x47,x48,x38,x45,x60,x41,x52,x56,x57,x51] [945993106194404299934416987619581, 945993106194404299934416987619556, 945993106194404299934416987619576, 945993106194404299934416987619332] sub18_6 (by decide +kernel)
  private theorem end18_6_6x2x1 : Remainder graph18_6.1 u18_6_6x2x1 18 reps18_6 :=
    close reps18_6 [x2,x27,x21,x24,x25,x28,x38,x41,x30,x40,x43,x47,x48,x31,x45,x60,x52,x56,x53,x57,x32,x33,x51,x54,x58] [945993106194404299934416987619636, 945993106194404299934416987619579, 945993106194404299934416987619557, 945993106194404299934416987619632, 945993106194404299934416987619577, 945993106194404299934416987619524, 945993106194404299934416987619333, 945993106194404299934416987619533, 945993106194404299934416987619554, 945993106194404299934416987619582] sub18_6 (by decide +kernel)
  private theorem end18_6_6x2x2 : Remainder graph18_6.1 u18_6_6x2x2 18 reps18_6 :=
    close reps18_6 [x2,x27,x21,x22,x47,x48,x31,x38,x60,x61,x41,x52,x57,x36,x43,x54,x51] [945993106194404299934416987619578, 945993106194404299934416987619580, 945993106194404299934416987619525, 945993106194404299934416987619583] sub18_6 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_6_6x2 : Remainder graph18_6.1 u18_6_6x2 18 reps18_6 := by
    apply split_at [x1]
    have h : ends graph18_6.1 u18_6_6x2 [x1] = [u18_6_6x2x0,u18_6_6x2x1,u18_6_6x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_6x2x0,List.forall_mem_cons.mpr ⟨end18_6_6x2x1,List.forall_mem_cons.mpr ⟨end18_6_6x2x2,(by simp)⟩⟩⟩
  theorem end18_6_6 : Remainder graph18_6.1 s18_6_6 18 reps18_6 := by
    apply split_at [x4]
    have h : ends graph18_6.1 s18_6_6 [x4] = [u18_6_6x0,u18_6_6x1,u18_6_6x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_6x0,List.forall_mem_cons.mpr ⟨end18_6_6x1,List.forall_mem_cons.mpr ⟨end18_6_6x2,(by simp)⟩⟩⟩
  theorem end18_6_7 : Remainder graph18_6.1 s18_6_7 18 reps18_6 :=
    close reps18_6 [x21,x22,x27,x31,x34,x36,x41,x43,x39,x40,x47,x48,x45,x46,x60,x53,x54,x58] [945993106194404299934416987619614, 945993105911062310962237268164720, 945993105911062310962237268164718, 945993106194404299934416987619613] sub18_6 (by decide +kernel)
  theorem end18_6_8 : Remainder graph18_6.1 s18_6_8 18 reps18_6 :=
    close reps18_6 [x21,x22,x27,x31,x34,x32,x33,x41,x39,x48,x45,x46] [] sub18_6 (by decide +kernel)
  theorem end18_6_9 : Remainder graph18_6.1 s18_6_9 18 reps18_6 :=
    close reps18_6 [x34,x21,x27,x28,x31,x32,x33,x38,x41,x43,x39,x40,x47,x48,x60,x53,x57,x54,x58] [945993106194404299934416987619618, 945993106194404299934416987619617, 945993106194404299934416987619619, 945993106194404299934416987619616, 945993106194404299934416987619439, 945993106194404299934416987619434, 945993106194404299934416987619432, 945993106194404299934416987619437] sub18_6 (by decide +kernel)
  theorem end18_6_10 : Remainder graph18_6.1 s18_6_10 18 reps18_6 :=
    close reps18_6 [x34,x21,x27,x28,x24,x25,x36,x32,x33,x38,x41,x43,x39,x40,x47,x48,x45,x46,x60,x53,x57] [945993105911062310962237268164721, 945993105911062310962237268164892, 945993105911062310962237268164713, 945993105911062310962237268164715, 945993105911062310962237268164895, 945993105911062310962237268164716] sub18_6 (by decide +kernel)
  private theorem end18_6_11x0x0 : Remainder graph18_6.1 u18_6_11x0x0 18 reps18_6 :=
    close reps18_6 [x61,x53,x27,x64,x3,x4,x1,x2,x9,x38,x30,x43,x44,x23,x31,x50,x24,x32,x54,x55,x21,x36,x37] [945993106194404299934416987619477, 945993106194404299934416987619476, 945993106194404299934416987619481, 945993106194404299934416987619479, 945993106194404299934416987619480, 945993106194404299934416987619478, 945993106194404299934416987619483, 945993106194404299934416987619482] sub18_6 (by decide +kernel)
  private theorem end18_6_11x0x1 : Remainder graph18_6.1 u18_6_11x0x1 18 reps18_6 :=
    close reps18_6 [x52,x27,x53,x57,x3,x4,x1,x2,x6,x38,x30,x39,x43,x23,x31,x46,x21,x24,x25,x28,x32,x36,x58] [945993106194404299934416987619561, 945993106194404299934416987619560, 945993106194404299934416987619559, 945993106194404299934416987619558] sub18_6 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_6_11x0x2 : Remainder graph18_6.1 u18_6_11x0x2 18 reps18_6 :=
    close reps18_6 [x52,x27,x53,x64,x3,x4,x9,x1,x2,x38,x30,x39,x44,x23,x31,x50,x28,x36,x54,x65,x21] [945993106194404299934416987619531, 945993106194404299934416987619530, 945993106194404299934416987619528, 945993106194404299934416987619529, 945993106194404299934416987619534, 945993106194404299934416987619535] sub18_6 (by decide +kernel)
  private theorem end18_6_11x0 : Remainder graph18_6.1 u18_6_11x0 18 reps18_6 := by
    apply split_at [x41]
    have h : ends graph18_6.1 u18_6_11x0 [x41] = [u18_6_11x0x0,u18_6_11x0x1,u18_6_11x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_11x0x0,List.forall_mem_cons.mpr ⟨end18_6_11x0x1,List.forall_mem_cons.mpr ⟨end18_6_11x0x2,(by simp)⟩⟩⟩
  private theorem end18_6_11x1x0 : Remainder graph18_6.1 u18_6_11x1x0 18 reps18_6 :=
    close reps18_6 [x61,x48,x27,x64,x3,x4,x1,x2,x9,x39,x30,x43,x44,x23,x31,x50,x24,x32,x54,x55,x21,x28,x36,x37] [945993106194404299934416987619342, 945993106194404299934416987619347, 945993106194404299934416987619344, 945993106194404299934416987619346, 945993106194404299934416987619341, 945993106194404299934416987619340, 945993106194404299934416987619343, 945993106194404299934416987619345] sub18_6 (by decide +kernel)
  private theorem end18_6_11x1x1 : Remainder graph18_6.1 u18_6_11x1x1 18 reps18_6 :=
    close reps18_6 [x41,x48,x27,x57,x4,x1,x2,x3,x6,x23,x31,x38,x24,x32,x39,x51,x54,x21,x25,x28,x30,x33,x36,x40,x58] [945993106194404299934416987619366, 945993106194404299934416987619367, 945993106194404299934416987619369, 945993106194404299934416987619368, 945993106194404299934416987619370, 945993106194404299934416987619371, 945993106194404299934416987619372, 945993106194404299934416987619373] sub18_6 (by decide +kernel)
  private theorem end18_6_11x1 : Remainder graph18_6.1 u18_6_11x1 18 reps18_6 := by
    apply split_at [x47]
    have h : ends graph18_6.1 u18_6_11x1 [x47] = [u18_6_11x1x0,u18_6_11x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_11x1x0,List.forall_mem_cons.mpr ⟨end18_6_11x1x1,(by simp)⟩⟩
  private theorem end18_6_11x2 : Remainder graph18_6.1 u18_6_11x2 18 reps18_6 :=
    close reps18_6 [x47,x52,x27,x48,x53,x1,x2,x3,x4,x6,x21,x23,x24,x25,x28,x30,x31,x32,x33,x36,x39,x40,x43,x46,x51,x58] [945993106194404299934416987619591, 945993106194404299934416987619593, 945993106194404299934416987619592, 945993106194404299934416987619590, 945993106194404299934416987619589, 945993106194404299934416987619584, 945993106194404299934416987619586, 945993106194404299934416987619588, 945993106194404299934416987619585, 945993106194404299934416987619587] sub18_6 (by decide +kernel)
  theorem end18_6_11 : Remainder graph18_6.1 s18_6_11 18 reps18_6 := by
    apply split_at [x60]
    have h : ends graph18_6.1 s18_6_11 [x60] = [u18_6_11x0,u18_6_11x1,u18_6_11x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_11x0,List.forall_mem_cons.mpr ⟨end18_6_11x1,List.forall_mem_cons.mpr ⟨end18_6_11x2,(by simp)⟩⟩⟩
  private theorem end18_6_12x0x0 : Remainder graph18_6.1 u18_6_12x0x0 18 reps18_6 :=
    close reps18_6 [x61,x27,x48,x64,x2,x3,x1,x4,x9,x21,x31,x36,x37,x39,x38,x43,x44,x24,x45,x54,x55] [945993106194404299934416987619391, 945993106194404299934416987619395, 945993106194404299934416987619388, 945993106194404299934416987619392, 945993106194404299934416987619390, 945993106194404299934416987619397, 945993106194404299934416987619389, 945993106194404299934416987619396, 945993106194404299934416987619394, 945993106194404299934416987619393] sub18_6 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_6_12x0x1 : Remainder graph18_6.1 u18_6_12x0x1 18 reps18_6 :=
    close reps18_6 [x41,x27,x48,x57,x2,x1,x3,x4,x6,x21,x30,x31,x36,x24,x39,x45,x51,x54,x40,x58] [945993106194404299934416987619399, 945993106194404299934416987619401, 945993106194404299934416987619398, 945993106194404299934416987619400] sub18_6 (by decide +kernel)
  private theorem end18_6_12x0x2 : Remainder graph18_6.1 u18_6_12x0x2 18 reps18_6 :=
    close reps18_6 [x41,x27,x48,x64,x2,x9,x1,x3,x4,x21,x30,x31,x37,x54,x24,x39,x45,x55,x28,x43,x65] [945993105911062310962237268164689, 945993105911062310962237268164685, 945993105911062310962237268164690, 945993105911062310962237268164688, 945993105911062310962237268164684, 945993105911062310962237268164682, 945993105911062310962237268164686, 945993105911062310962237268164691, 945993105911062310962237268164683, 945993105911062310962237268164687] sub18_6 (by decide +kernel)
  private theorem end18_6_12x0 : Remainder graph18_6.1 u18_6_12x0 18 reps18_6 := by
    apply split_at [x34]
    have h : ends graph18_6.1 u18_6_12x0 [x34] = [u18_6_12x0x0,u18_6_12x0x1,u18_6_12x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_12x0x0,List.forall_mem_cons.mpr ⟨end18_6_12x0x1,List.forall_mem_cons.mpr ⟨end18_6_12x0x2,(by simp)⟩⟩⟩
  private theorem end18_6_12x1x0 : Remainder graph18_6.1 u18_6_12x1x0 18 reps18_6 :=
    close reps18_6 [x52,x27,x48,x53,x2,x3,x1,x4,x6,x21,x31,x33,x36,x38,x39,x40,x43,x23,x24,x25,x28,x45,x46,x51,x58] [945993106194404299934416987619605, 945993106194404299934416987619604, 945993106194404299934416987619607, 945993106194404299934416987619608, 945993106194404299934416987619609, 945993106194404299934416987619606, 945993106194404299934416987619611, 945993106194404299934416987619610] sub18_6 (by decide +kernel)
  private theorem end18_6_12x1x1 : Remainder graph18_6.1 u18_6_12x1x1 18 reps18_6 :=
    close reps18_6 [x41,x27,x48,x53,x2,x9,x1,x3,x4,x21,x30,x31,x33,x28,x43,x54,x58,x23,x24,x25,x38,x40,x45,x46,x51] [945993105911062310962237268164952, 945993105911062310962237268164953, 945993105911062310962237268164951, 945993105911062310962237268164950, 945993105911062310962237268164948, 945993105911062310962237268164946, 945993105911062310962237268164949, 945993105911062310962237268164947] sub18_6 (by decide +kernel)
  private theorem end18_6_12x1 : Remainder graph18_6.1 u18_6_12x1 18 reps18_6 := by
    apply split_at [x34]
    have h : ends graph18_6.1 u18_6_12x1 [x34] = [u18_6_12x1x0,u18_6_12x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_12x1x0,List.forall_mem_cons.mpr ⟨end18_6_12x1x1,(by simp)⟩⟩
  theorem end18_6_12 : Remainder graph18_6.1 s18_6_12 18 reps18_6 := by
    apply split_at [x60]
    have h : ends graph18_6.1 s18_6_12 [x60] = [u18_6_12x0,u18_6_12x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_12x0,List.forall_mem_cons.mpr ⟨end18_6_12x1,(by simp)⟩⟩
  private theorem end18_6_13x0x0 : Remainder graph18_6.1 u18_6_13x0x0 18 reps18_6 :=
    close reps18_6 [x61,x27,x53,x64,x2,x3,x4,x1,x9,x21,x32,x36,x37,x38,x39,x43,x44,x23,x45,x50,x24,x28] [945993106194404299934416987619422, 945993106194404299934416987619423, 945993106194404299934416987619428, 945993106194404299934416987619430, 945993106194404299934416987619426, 945993106194404299934416987619431, 945993106194404299934416987619427, 945993106194404299934416987619429, 945993106194404299934416987619424, 945993106194404299934416987619425] sub18_6 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_6_13x0x1 : Remainder graph18_6.1 u18_6_13x0x1 18 reps18_6 :=
    close reps18_6 [x41,x27,x53,x57,x2,x4,x1,x3,x6,x21,x30,x32,x36,x23,x38,x45,x46,x24,x25,x28,x39,x40,x51,x54,x58] [945993106194404299934416987619443, 945993106194404299934416987619442, 945993106194404299934416987619446, 945993106194404299934416987619451, 945993106194404299934416987619448, 945993106194404299934416987619450, 945993106194404299934416987619449, 945993106194404299934416987619447, 945993106194404299934416987619444, 945993106194404299934416987619445] sub18_6 (by decide +kernel)
  private theorem end18_6_13x0x2x0x0 : Remainder graph18_6.1 u18_6_13x0x2x0x0 18 reps18_6 :=
    close reps18_6 [x57,x1,x2,x3,x4,x9,x21,x23,x28,x30,x32,x33,x38,x39,x43,x45,x54] [945993105911062310962237268164735, 945993105911062310962237268164734, 945993105911062310962237268164737, 945993105911062310962237268164732, 945993105911062310962237268164736, 945993105911062310962237268164733] sub18_6 (by decide +kernel)
  private theorem end18_6_13x0x2x0x1 : Remainder graph18_6.1 u18_6_13x0x2x0x1 18 reps18_6 :=
    close reps18_6 [x53,x1,x2,x3,x4,x6,x21,x23,x28,x30,x33,x38,x43,x46,x58] [945993105911062310962237268164755, 945993105911062310962237268164746, 945993105911062310962237268164745, 945993105911062310962237268164751, 945993105911062310962237268164752, 945993105911062310962237268164750, 945993105911062310962237268164749, 945993105911062310962237268164747, 945993105911062310962237268164748, 945993105911062310962237268164754, 945993105911062310962237268164753, 945993105911062310962237268164744] sub18_6 (by decide +kernel)
  private theorem end18_6_13x0x2x0x2 : Remainder graph18_6.1 u18_6_13x0x2x0x2 18 reps18_6 :=
    close reps18_6 [x53,x1,x2,x3,x4,x9,x21,x23,x28,x30,x37,x32,x38,x43,x50,x65] [945993105911062310962237268164739, 945993105911062310962237268164738, 945993105911062310962237268164742, 945993105911062310962237268164740, 945993105911062310962237268164743, 945993105911062310962237268164741] sub18_6 (by decide +kernel)
  private theorem end18_6_13x0x2x0 : Remainder graph18_6.1 u18_6_13x0x2x0 18 reps18_6 := by
    apply split_at [x27]
    have h : ends graph18_6.1 u18_6_13x0x2x0 [x27] = [u18_6_13x0x2x0x0,u18_6_13x0x2x0x1,u18_6_13x0x2x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_13x0x2x0x0,List.forall_mem_cons.mpr ⟨end18_6_13x0x2x0x1,List.forall_mem_cons.mpr ⟨end18_6_13x0x2x0x2,(by simp)⟩⟩⟩
  private theorem end18_6_13x0x2 : Remainder graph18_6.1 u18_6_13x0x2 18 reps18_6 := by
    apply split_at [x41]
    have h : ends graph18_6.1 u18_6_13x0x2 [x41] = [u18_6_13x0x2x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_13x0x2x0,(by simp)⟩
  private theorem end18_6_13x0 : Remainder graph18_6.1 u18_6_13x0 18 reps18_6 := by
    apply split_at [x34]
    have h : ends graph18_6.1 u18_6_13x0 [x34] = [u18_6_13x0x0,u18_6_13x0x1,u18_6_13x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_13x0x0,List.forall_mem_cons.mpr ⟨end18_6_13x0x1,List.forall_mem_cons.mpr ⟨end18_6_13x0x2,(by simp)⟩⟩⟩
  private theorem end18_6_13x1 : Remainder graph18_6.1 u18_6_13x1 18 reps18_6 :=
    close reps18_6 [x47,x34,x27,x48,x53,x1,x2,x3,x4,x6,x21,x23,x24,x25,x28,x30,x32,x33,x39,x40,x43,x45,x46,x54] [945993105911062310962237268164901, 945993105911062310962237268164902, 945993105911062310962237268164900, 945993105911062310962237268164903] sub18_6 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_6_13 : Remainder graph18_6.1 s18_6_13 18 reps18_6 := by
    apply split_at [x60]
    have h : ends graph18_6.1 s18_6_13 [x60] = [u18_6_13x0,u18_6_13x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_13x0,List.forall_mem_cons.mpr ⟨end18_6_13x1,(by simp)⟩⟩
  private theorem end18_6_14x0x0 : Remainder graph18_6.1 u18_6_14x0x0 18 reps18_6 :=
    close reps18_6 [x53,x1,x2,x3,x41,x52,x23,x31,x38,x45,x46,x21,x22,x24,x25,x28,x30,x32,x33,x36,x43,x58] [945993106194404299934416987619545, 945993106194404299934416987619548, 945993106194404299934416987619549, 945993106194404299934416987619546, 945993106194404299934416987619518, 945993106194404299934416987619519, 945993106194404299934416987619544, 945993106194404299934416987619547, 945993106194404299934416987619520, 945993106194404299934416987619521] sub18_6 (by decide +kernel)
  private theorem end18_6_14x0x1 : Remainder graph18_6.1 u18_6_14x0x1 18 reps18_6 :=
    close reps18_6 [x48,x1,x2,x3,x41,x47,x56,x24,x32,x45,x51,x54,x21,x22,x23,x25,x28,x30,x31,x33,x36,x40,x43] [945993106194404299934416987619337, 945993106194404299934416987619334, 945993106194404299934416987619335, 945993106194404299934416987619339, 945993106194404299934416987619364, 945993106194404299934416987619365, 945993106194404299934416987619336, 945993106194404299934416987619338, 945993106194404299934416987619362, 945993106194404299934416987619363] sub18_6 (by decide +kernel)
  private theorem end18_6_14x0 : Remainder graph18_6.1 u18_6_14x0 18 reps18_6 := by
    apply split_at [x60]
    have h : ends graph18_6.1 u18_6_14x0 [x60] = [u18_6_14x0x0,u18_6_14x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_14x0x0,List.forall_mem_cons.mpr ⟨end18_6_14x0x1,(by simp)⟩⟩
  theorem end18_6_14 : Remainder graph18_6.1 s18_6_14 18 reps18_6 := by
    apply split_at [x8]
    have h : ends graph18_6.1 s18_6_14 [x8] = [u18_6_14x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_14x0,(by simp)⟩
  theorem end18_6_15 : Remainder graph18_6.1 s18_6_15 18 reps18_6 :=
    close reps18_6 [x60,x53,x21,x28,x23,x24,x25,x34,x31,x32,x41,x38,x39,x40,x54,x58] [945993106194404299934416987619419, 945993106194404299934416987619418] sub18_6 (by decide +kernel)
  private theorem end18_6_16x0x0 : Remainder graph18_6.1 u18_6_16x0x0 18 reps18_6 :=
    close reps18_6 [x64,x2,x3,x9,x41,x52,x61,x23,x21,x24,x28,x29,x31,x38,x45,x50,x30,x32,x36,x37,x39,x43,x54] [945993106194404299934416987619536, 945993106194404299934416987619537, 945993106194404299934416987619507, 945993106194404299934416987619506, 945993106194404299934416987619495, 945993106194404299934416987619494, 945993106194404299934416987619538, 945993106194404299934416987619539, 945993106194404299934416987619496, 945993106194404299934416987619497, 945993106194404299934416987619508, 945993106194404299934416987619509] sub18_6 (by decide +kernel)
  private theorem end18_6_16x0x1 : Remainder graph18_6.1 u18_6_16x0x1 18 reps18_6 :=
    close reps18_6 [x48,x2,x3,x6,x41,x47,x52,x21,x23,x24,x25,x28,x30,x31,x32,x33,x36,x38,x39,x40,x43,x45,x51,x58] [945993106194404299934416987619599, 945993106194404299934416987619597, 945993106194404299934416987619653, 945993106194404299934416987619652, 945993106194404299934416987619595, 945993106194404299934416987619598, 945993106194404299934416987619596, 945993106194404299934416987619594, 945993106194404299934416987619650, 945993106194404299934416987619651] sub18_6 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_6_16x0 : Remainder graph18_6.1 u18_6_16x0 18 reps18_6 := by
    apply split_at [x60]
    have h : ends graph18_6.1 u18_6_16x0 [x60] = [u18_6_16x0x0,u18_6_16x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_16x0x0,List.forall_mem_cons.mpr ⟨end18_6_16x0x1,(by simp)⟩⟩
  private theorem end18_6_16x1 : Remainder graph18_6.1 u18_6_16x1 18 reps18_6 :=
    close reps18_6 [x60,x1,x2,x3,x27,x41,x52,x56,x21,x23,x24,x25,x30,x31,x32,x33,x36,x38,x39,x40,x43,x45,x46,x51,x54,x58] [945993106194404299934416987619503, 945993106194404299934416987619502, 945993106194404299934416987619543, 945993106194404299934416987619542, 945993106194404299934416987619501, 945993106194404299934416987619500, 945993106194404299934416987619541, 945993106194404299934416987619540, 945993106194404299934416987619514, 945993106194404299934416987619515] sub18_6 (by decide +kernel)
  theorem end18_6_16 : Remainder graph18_6.1 s18_6_16 18 reps18_6 := by
    apply split_at [x8]
    have h : ends graph18_6.1 s18_6_16 [x8] = [u18_6_16x0,u18_6_16x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_16x0,List.forall_mem_cons.mpr ⟨end18_6_16x1,(by simp)⟩⟩
  private theorem end18_6_17x0 : Remainder graph18_6.1 u18_6_17x0 18 reps18_6 :=
    close reps18_6 [x60,x1,x2,x9,x53,x64,x47,x23,x31,x38,x50,x41,x52,x61,x21,x22,x24,x28,x29,x30,x32,x36,x39,x43,x44,x54,x65] [946151871716341401575525464670378, 946151871716341401575525464670379, 946151871716341401575525464670390, 946151871716341401575525464670391, 946151871716341401575525464670393, 946151871716341401575525464670392, 945993106194404299934416987619349, 945993106194404299934416987619348, 945993106194404299934416987619375, 945993106194404299934416987619374, 946151871716341401575525464670384, 946151871716341401575525464670385, 946151871716341401575525464670396, 946151871716341401575525464670397, 945993106194404299934416987619600, 945993106194404299934416987619601] sub18_6 (by decide +kernel)
  private theorem end18_6_17x1x0x0 : Remainder graph18_6.1 u18_6_17x1x0x0 18 reps18_6 :=
    close reps18_6 [x48,x60,x53,x21,x28,x22,x24,x25,x31,x30,x32,x33,x47,x38,x46,x61,x41,x52,x43,x54,x58,x39,x40,x51] [945993106194404299934416987619485, 946151871716341401575525464670527, 946151871716341401575525464670529, 945993106194404299934416987619484, 946151871716341401575525464670528, 946151871716341401575525464670526, 946151871716341401575525464670541, 946151871716341401575525464670540, 946151871716341401575525464670543, 946151871716341401575525464670538, 946151871716341401575525464670536, 946151871716341401575525464670542, 946151871716341401575525464670539, 946151871716341401575525464670534, 946151871716341401575525464670545, 946151871716341401575525464670537, 946151871716341401575525464670544, 946151871716341401575525464670535] sub18_6 (by decide +kernel)
  private theorem end18_6_17x1x0 : Remainder graph18_6.1 u18_6_17x1x0 18 reps18_6 := by
    apply split_at [x2]
    have h : ends graph18_6.1 u18_6_17x1x0 [x2] = [u18_6_17x1x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_17x1x0x0,(by simp)⟩
  private theorem end18_6_17x1x1x0 : Remainder graph18_6.1 u18_6_17x1x1x0 18 reps18_6 :=
    close reps18_6 [x48,x60,x53,x21,x23,x22,x24,x25,x36,x30,x32,x33,x47,x38,x46,x61,x41,x52,x43,x54,x58,x39,x40,x51] [945993106194404299934416987619486, 945993106194404299934416987619523, 945993106194404299934416987619487, 946151871716341401575525464670482, 946151871716341401575525464670483, 945993106194404299934416987619522, 945993106194404299934416987619355, 945993106194404299934416987619354, 945993106194404299934416987619378, 945993106194404299934416987619380, 945993106194404299934416987619350, 945993106194404299934416987619351, 945993106194404299934416987619379, 945993106194404299934416987619377, 945993106194404299934416987619381, 945993106194404299934416987619376, 945993106194404299934416987619352, 945993106194404299934416987619353] sub18_6 (by decide +kernel)
  private theorem end18_6_17x1x1 : Remainder graph18_6.1 u18_6_17x1x1 18 reps18_6 := by
    apply split_at [x1]
    have h : ends graph18_6.1 u18_6_17x1x1 [x1] = [u18_6_17x1x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_17x1x1x0,(by simp)⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_6_17x1 : Remainder graph18_6.1 u18_6_17x1 18 reps18_6 := by
    apply split_at [x4]
    have h : ends graph18_6.1 u18_6_17x1 [x4] = [u18_6_17x1x0,u18_6_17x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_17x1x0,List.forall_mem_cons.mpr ⟨end18_6_17x1x1,(by simp)⟩⟩
  theorem end18_6_17 : Remainder graph18_6.1 s18_6_17 18 reps18_6 := by
    apply split_at [x8]
    have h : ends graph18_6.1 s18_6_17 [x8] = [u18_6_17x0,u18_6_17x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_6_17x0,List.forall_mem_cons.mpr ⟨end18_6_17x1,(by simp)⟩⟩
  theorem end18_6_18 : Remainder graph18_6.1 s18_6_18 18 reps18_6 :=
    close reps18_6 [x8,x1,x2,x4,x9,x60,x34,x41,x47,x61,x53,x21,x22,x23,x24,x28,x29,x30,x32,x37,x38,x39,x43,x44,x45,x50,x54,x65] [945993105911062310962237268164907, 945993105911062310962237268164908, 945993105911062310962237268164909, 945993105911062310962237268164906, 945993106194404299934416987619416, 945993106194404299934416987619417, 945993106194404299934416987619421, 945993106194404299934416987619420] sub18_6 (by decide +kernel)
  theorem end18_6_19 : Remainder graph18_6.1 s18_6_19 18 reps18_6 :=
    close reps18_6 [x4,x1,x2,x41,x47,x56,x21,x22,x23,x25,x55,x32,x39,x45,x51,x37,x44,x50,x59] [946151871716341401575525464670524, 946151871716341401575525464670525, 946151871716341401575525464670523, 946151871716341401575525464670522, 945993106194404299934416987619358, 945993106194404299934416987619359, 945993106194404299934416987619386, 945993106194404299934416987619387] sub18_6 (by decide +kernel)
  theorem end18_6_20 : Remainder graph18_6.1 s18_6_20 18 reps18_6 :=
    close reps18_6 [x4,x2,x6,x41,x47,x56,x29,x21,x22,x23,x25,x55,x32,x39,x45,x51,x37] [946151871716341401575525464670237, 946151871716341401575525464670236, 945993106194404299934416987619356, 945993106194404299934416987619357] sub18_6 (by decide +kernel)
  theorem end18_6_21 : Remainder graph18_6.1 s18_6_21 18 reps18_6 :=
    close reps18_6 [x60,x8,x2,x4,x9,x34,x41,x47,x53,x22,x23,x24,x28,x29,x30,x32,x37,x38,x39,x43,x44,x45,x50,x54,x65] [945993105911062310962237268164911, 945993105911062310962237268164910, 945993106194404299934416987619624, 945993106194404299934416987619625] sub18_6 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_6_0 : Remainder graph18_6.1 s18_6_22 18 reps18_6 := by
    apply branch18_6_0
    unfold kids18_6_0
    exact List.forall_mem_cons.mpr ⟨end18_6_1,List.forall_mem_cons.mpr ⟨end18_6_2,List.forall_mem_cons.mpr ⟨end18_6_3,List.forall_mem_cons.mpr ⟨end18_6_4,List.forall_mem_cons.mpr ⟨end18_6_5,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_6_1 : Remainder graph18_6.1 s18_6_23 18 reps18_6 := by
    apply branch18_6_1
    unfold kids18_6_1
    exact List.forall_mem_cons.mpr ⟨end18_6_7,List.forall_mem_cons.mpr ⟨end18_6_8,List.forall_mem_cons.mpr ⟨end18_6_9,List.forall_mem_cons.mpr ⟨end18_6_10,(by simp)⟩⟩⟩⟩
  private theorem joined18_6_2 : Remainder graph18_6.1 s18_6_24 18 reps18_6 := by
    apply branch18_6_2
    unfold kids18_6_2
    exact List.forall_mem_cons.mpr ⟨end18_6_15,(by simp)⟩
  private theorem joined18_6_3 : Remainder graph18_6.1 s18_6_25 18 reps18_6 := by
    apply branch18_6_3
    unfold kids18_6_3
    exact List.forall_mem_cons.mpr ⟨end18_6_19,List.forall_mem_cons.mpr ⟨end18_6_20,(by simp)⟩⟩
  private theorem joined18_6_4 : Remainder graph18_6.1 s18_6_26 18 reps18_6 := by
    apply branch18_6_4
    unfold kids18_6_4
    exact (by simp)
  private theorem joined18_6_5 : Remainder graph18_6.1 s18_6_27 18 reps18_6 := by
    apply branch18_6_5
    unfold kids18_6_5
    exact List.forall_mem_cons.mpr ⟨end18_6_0,List.forall_mem_cons.mpr ⟨joined18_6_0,List.forall_mem_cons.mpr ⟨end18_6_6,List.forall_mem_cons.mpr ⟨joined18_6_1,List.forall_mem_cons.mpr ⟨end18_6_11,List.forall_mem_cons.mpr ⟨end18_6_12,List.forall_mem_cons.mpr ⟨end18_6_13,List.forall_mem_cons.mpr ⟨end18_6_14,List.forall_mem_cons.mpr ⟨joined18_6_2,List.forall_mem_cons.mpr ⟨end18_6_16,List.forall_mem_cons.mpr ⟨end18_6_17,List.forall_mem_cons.mpr ⟨end18_6_18,List.forall_mem_cons.mpr ⟨joined18_6_3,List.forall_mem_cons.mpr ⟨end18_6_21,List.forall_mem_cons.mpr ⟨joined18_6_4,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_6 : Pack.Checked graph18_6.1 18 reps18_6 :=
  Orchard.Stage.finish joined18_6_5
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_6LLLL : passes 18 ((((reps18_6.take 176).take 88).take 44).take 22) = true := by decide +kernel
  private theorem good18_6LLLR : passes 18 ((((reps18_6.take 176).take 88).take 44).drop 22) = true := by decide +kernel
  private theorem good18_6LLL : passes 18 (((reps18_6.take 176).take 88).take 44) = true := divide 22 good18_6LLLL good18_6LLLR
  private theorem good18_6LLRL : passes 18 ((((reps18_6.take 176).take 88).drop 44).take 22) = true := by decide +kernel
  private theorem good18_6LLRR : passes 18 ((((reps18_6.take 176).take 88).drop 44).drop 22) = true := by decide +kernel
  private theorem good18_6LLR : passes 18 (((reps18_6.take 176).take 88).drop 44) = true := divide 22 good18_6LLRL good18_6LLRR
  private theorem good18_6LL : passes 18 ((reps18_6.take 176).take 88) = true := divide 44 good18_6LLL good18_6LLR
  private theorem good18_6LRLL : passes 18 ((((reps18_6.take 176).drop 88).take 44).take 22) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_6LRLR : passes 18 ((((reps18_6.take 176).drop 88).take 44).drop 22) = true := by decide +kernel
  private theorem good18_6LRL : passes 18 (((reps18_6.take 176).drop 88).take 44) = true := divide 22 good18_6LRLL good18_6LRLR
  private theorem good18_6LRRL : passes 18 ((((reps18_6.take 176).drop 88).drop 44).take 22) = true := by decide +kernel
  private theorem good18_6LRRR : passes 18 ((((reps18_6.take 176).drop 88).drop 44).drop 22) = true := by decide +kernel
  private theorem good18_6LRR : passes 18 (((reps18_6.take 176).drop 88).drop 44) = true := divide 22 good18_6LRRL good18_6LRRR
  private theorem good18_6LR : passes 18 ((reps18_6.take 176).drop 88) = true := divide 44 good18_6LRL good18_6LRR
  private theorem good18_6L : passes 18 (reps18_6.take 176) = true := divide 88 good18_6LL good18_6LR
  private theorem good18_6RLLL : passes 18 ((((reps18_6.drop 176).take 88).take 44).take 22) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_6RLLR : passes 18 ((((reps18_6.drop 176).take 88).take 44).drop 22) = true := by decide +kernel
  private theorem good18_6RLL : passes 18 (((reps18_6.drop 176).take 88).take 44) = true := divide 22 good18_6RLLL good18_6RLLR
  private theorem good18_6RLRL : passes 18 ((((reps18_6.drop 176).take 88).drop 44).take 22) = true := by decide +kernel
  private theorem good18_6RLRR : passes 18 ((((reps18_6.drop 176).take 88).drop 44).drop 22) = true := by decide +kernel
  private theorem good18_6RLR : passes 18 (((reps18_6.drop 176).take 88).drop 44) = true := divide 22 good18_6RLRL good18_6RLRR
  private theorem good18_6RL : passes 18 ((reps18_6.drop 176).take 88) = true := divide 44 good18_6RLL good18_6RLR
  private theorem good18_6RRLL : passes 18 ((((reps18_6.drop 176).drop 88).take 44).take 22) = true := by decide +kernel
  private theorem good18_6RRLR : passes 18 ((((reps18_6.drop 176).drop 88).take 44).drop 22) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_6RRL : passes 18 (((reps18_6.drop 176).drop 88).take 44) = true := divide 22 good18_6RRLL good18_6RRLR
  private theorem good18_6RRRL : passes 18 ((((reps18_6.drop 176).drop 88).drop 44).take 22) = true := by decide +kernel
  private theorem good18_6RRRR : passes 18 ((((reps18_6.drop 176).drop 88).drop 44).drop 22) = true := by decide +kernel
  private theorem good18_6RRR : passes 18 (((reps18_6.drop 176).drop 88).drop 44) = true := divide 22 good18_6RRRL good18_6RRRR
  private theorem good18_6RR : passes 18 ((reps18_6.drop 176).drop 88) = true := divide 44 good18_6RRL good18_6RRR
  private theorem good18_6R : passes 18 (reps18_6.drop 176) = true := divide 88 good18_6RL good18_6RR
  private theorem good18_6 : passes 18 reps18_6 = true := divide 176 good18_6L good18_6R
end
theorem valid18_6 : ∀ k ∈ reps18_6, Packing (Keys.row 18 k) := sound good18_6
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_6 : List Nat := []
def set18_6_0 : List Pair := (Classify.Pack.Term.reps18_6.drop 0).zip [.s 0xa00000002001100150400000209900209004100550001010000dc0381008404040112,.a 0x90218130240457a57283847a6f7b30463ab23a6b3a6b2 0x140000000 20 [0x9b44008c8605b6080208080d2c00005156,0x7e08054c0000259b,0x4da08074000002679],.a 0x90218130240457a5b283b3a478a467f46302376a376a2 0xe0020000 3 [0x38401f82024c10158000d430005156,0x382009c100b80000369b],.s 0x410082000610010605020000344004001201110209120902b009d8008000840400125e,.a 0x90218130240457a52378836a44736bf3ab026a7b6a7b2 0xe0000134 2 [0x1e04010020034300c810004156,0x2d420048100d800003679],.s 0x100000041000500440c02000601420003040310000008002805c80a1000080008015b,.s 0x10000800014098104000504010208010000000900880008018a0080040d0084055c,.s 0x120080001103400604060601c00a11003100990801010804cc0301001d04080159]
def set18_6_8 : List Pair := (Classify.Pack.Term.reps18_6.drop 8).zip [.s 0x601020010004005000202000c0008011108180089030000020504028c04800649,.a 0x9021681536130240457a4b367b276af735023a563a562 0xa0080000 11 [0x685027100b03031080981000548a,0xc3000159b,0xd400001789],.a 0x9021681534130240457a467abb2637f635023a573a572 0x60080132 13 [0xc4018302c201c10300000559b,0xc30081000268a],.s 0x10005010200040040040c0144000a060001020a040099021004020024029d04900013,.s 0x50021002112200803020a08c0010a030301800413180502e809b20085081c0000004b,.a 0x90218130250457a56378834a6f6b20b374a23a473a472 0x40020134 1 [0x4281c40002146,0xc2000159b,0xc00001679],.s 0x4000500050501020300260018000c030602030880000501f1003a008502050014004d,.s 0x400220002000a000a00c20600000000d50000010001000600001500000002]
def set18_6_16 : List Pair := (Classify.Pack.Term.reps18_6.drop 16).zip [.s 0x1000000000201420400014001000003020210d80020000800880635008800100613,.a 0x90218130250457a573688a347f7b20b346a2364a364a2 0x260020132 763 [0xe30e0016810d0083170c0154f20b01a1110a004c6b8901b6e448020296c70060b04600e3028500a9a584000692830023ddc2000b9e41000e146,0x55249001b49c80036f847002f67c60004e205002dfd8400226a830001b482000a59c100045840000a59b,0x635090020f18800454787003fb58600021ec5003b32c4002f0e4300030742000de6010005c880000a679],.s 0x406000500400820048204000812005a0410024300cd00000101012a03b4101508880004,.a 0x90218130250457a5b378836a472634f6ab023a4b3a4b2 0x20000134 1 [0x84020c0820003146],.a 0x9021681437130250457aab234b3546f56702364736472 0x100040000 1 [0x604014018164080940201380000568a,0x180601402000279b],.a 0x90216130250457a5b367b264a837a6f634023a473a472 0xa0040000 24 [0x51400c400a0809010004148,0x50401800002589,0x401000179b],.s 0x1001020100022503000000100601000002000304da08810248042a00350218009c0006,.a 0x90216814351302550467f07a17b234b3a462364a364a2 0xa0060000 42 [0x244020080283000368a,0x80402c00002789]]
def set18_6_24 : List Pair := (Classify.Pack.Term.reps18_6.drop 24).zip [.a 0x90216814351302550467f07a1ab234b36472374637462 0x40040132 2 [0x1000001789],.s 0x5000000011500010002090a0024031200070102000208840030008a0005028c00880501,.s 0x5180500080400250046000c1066021400040300120308041078010a0000209d008a0003,.s 0x402160415024100040048081202960a01000b0a380801020001aa0935029d00980102,.s 0x2001100120002000400020904028202000283049808000001053c008500841014045f,.s 0x10020c00000005010200080042080a10060881040710000004410a0094018000140059,.s 0x50000000002000a004400100206010200020000004100100005038100000004,.s 0x40405021501420004004808120194020100070a310001020015fe0935039c00980007]
def set18_6_32 : List Pair := (Classify.Pack.Term.reps18_6.drop 32).zip [.s 0x400010002000001050006000000d002000002028d000901280110019d0011040c000b,.s 0x24010000000001000002001104005a10130081000c0020010901c80109029100100859,.s 0x2000a000202040008001400840902021206930098000001010d1005900a8114140110,.s 0xc00000001000d0200064209080213008102080000000101de0500089100000153,.s 0x20006010000050500001603060010000b00c00a190089020801cc0011020110940652,.s 0x600020205050000100002010e000803420a1d00010008088e038500010404015c,.s 0x200060001020a04030210030a040a000002d3009000000080032e0499001010140442,.s 0x200000001000001030012024000000202031100800000008102a4008c001110140008]
def set18_6_40 : List Pair := (Classify.Pack.Term.reps18_6.drop 40).zip [.a 0x902181302504a575b3848a367a27b6f73402364b364b2 0xa0040132 4 [0x22c02ca0102401080231c05050101803440050c0082000a146,0xc5004100083007080080000579b],.a 0x902181302504a575b384836a772634f6ab023a4b3a4b2 0x60080000 1 [0x8500c402c30003146,0xc0000179b],.s 0x210003000100000005000410060100100003030801000400e900a2008502100804015c,.s 0x113001100400101080409060014080403030009002401a104a80811032908180441,.s 0x500210008020b0030020a140800da0012039008c1140400e90100008001800004005f,.s 0x240024000500050105100c0032001e1203010b18000005032901b8021500000000010c,.s 0x2020001000000040000020401020022000002410001020101320014002800040016,.a 0x90216814371302504a57a27b3f7460563b42346b346b2 0x40040000 4 [0x1810001589,0x10602040400182000468a,0xc2000179b]]
def set18_6_48 : List Pair := (Classify.Pack.Term.reps18_6.drop 48).zip [.s 0xc0108020204a802000582000a021004c306d5048109000028048c099000880408,.s 0xc00000002000b02000648000a0210008204dd0000090003020600099100000043,.s 0x402020000080123000a0044048202060081105b04000200020c028803a9000c0106,.s 0x4400852004200000041124011400120002010218000210021100102214002800980300,.s 0xa000a0000000700060006080200000a0000d800000a00030200040a0000000109,.s 0x20000020e010104050300000a000a02040019083a008008000182008d093800800440,.a 0x902181302604a5752368834a76a3b4f37b0247ab47ab2 0x140060132 11 [0x42600314b010494039f2409aa401324701ef8c022b1401e62000f43000a145,0x424801948003e8e005f18001c2802004005d0600980800a00800780000a679],.s 0x305000005000000060012000003000488000500a900140100000004000002]
def set18_6_56 : List Pair := (Classify.Pack.Term.reps18_6.drop 56).zip [.a 0x902181302604a575b283b3a46847a6f67302347a347a2 0x20000000 1 [0xc00001145],.s 0x20202000c00000504000a000e090a0106008408320001028100120384093110100050,.s 0x2000002010000010200000100010200210000001200010104125c0018002810100614,.s 0x20001000900050024000a01080a060203018008110411001500f00290001000140252,.s 0x123000a020800210201110002080005068d00801424013140c8008100850c180204,.s 0x600050006000000010009000800f00008000901010000005000c0000300500c000202,.a 0xb273aa07247368461425f403189135f31200152915290 0x2008d0152 1650 [0x3149820837b4410538a286b9a1142103e081cd5283083c9c18628e610203188622d90c209129a10607bc0842da28a0b0d58304d9da20281ac0811a4c0a0041543014dca2013f84080166a82135f84100029408606250011e1980109f800001a45b,0x5b760c34ad68610993c304113430a68181847c088c10a710718cc3038aee391c41daf8c18c60470cc8a2284ed20144782b0a1a60d4514252030cf6711040bde881fcb50408362620a173514658dc0c0b11d070a32fe2823ace10100c68c00d2647049f80281046510057d40601702431011b6102582b08341440410861420023579,0x2bf90408dec4510d57a286f5f51421b1b88103e1040c318220840680c30f780623c098308f46a282c4671013984060922d0501ab4a20008f10c02d12041344b02000a5010627a80410dfc021110f41001668a,0xa71050d734028403f61020948081b64b43082e6a1865b441412c680809862c3046932280a6e410002aa86022634205ad5a10003df0822c1582092a601001169b],.s 0x200000002000000030211004100000309008500900000008044cc0382000014100224]
def set18_6_64 : List Pair := (Classify.Pack.Term.reps18_6.drop 64).zip [.s 0x6002000020008000800c1060000000015000001000808060000d500000101,.s 0x110012001404210841040901010a81040501010888000500e802d800b1504904000102,.a 0xb2537a0726891457249561435f4031f31200152915290 0x41850000 1 [0x3820c040c002c0000438a,0x810c01678,0x2084a106810c0369b],.s 0x200120102020a0841060100090a0000290681008c0004052010d50081104114180432,.s 0x40600060012002200800c00001900c806100a4400180000010044450303088c0c880001,.s 0x24100400010602000803100029000c0a440044120001500605030002d400100122,.s 0x1100120006000500050a050305000509050098000503a903dd0300020004000100,.s 0x2101210022012208020201000103011014008108991825006041d4018200d80410190b]
def set18_6_72 : List Pair := (Classify.Pack.Term.reps18_6.drop 72).zip [.s 0x2000006010001060400000800640209020c008d01450020010905890088045a0c10081a,.s 0x2000000000000602000004110402151004001d030000000181000d030908d200000103,.s 0x800000000000a000c008500041402040000000015000003000909120000d100000202,.s 0x2020000000203020000000402060103001200b1021900010011005002a000400400043f,.s 0x900000000000a000c008500050c03000005000019000000d105050a00030000000202,.s 0x100009000a00100800120c00070c03000205000099000002d007000a03008800100024,.s 0x80009012100061105021c04241104000904000100122302610090180000cb0410001d,.s 0x2000a0202000a0004022c000609020400001b0038000001010781002b03ca0c000004]
def set18_6_80 : List Pair := (Classify.Pack.Term.reps18_6.drop 80).zip [.a 0xb2734a0423891353706174596f6250f41200152915290 0x101030000 38 [0x5a0c2160415ac108dc00477083b1021bb400c07468,0x16a104b3042190013b010c0459b,0x10f04015800588004036ab,0x5a041448009dc0080378a],.s 0x2020a000a000000010015040209020009001b003800010300019c1821039010100212,.a 0xb2347a0427891467039661325f3450f41200152915290 0x101030000 9 [0x6ec0080138a,0x904358820f1c013940067a0020c0220940165a084370010902004c0000b578,0x62088450432d0210901040459b,0x94008016ab],.s 0x801120012094603100911080100000901081a0105002004d808c8102101c80c10051c,.s 0x20008020200000503000200130080020008900012000105500011088b009a10100012,.s 0x202010005040600010401004a000300070016003100000319117a002b08c304800224,.s 0x40000080009000601090418050800410001090100010001068906d81803205a04910012,.s 0x50005000600060000000300090061000500190c050000005103eb01000c0004000100]
def set18_6_88 : List Pair := (Classify.Pack.Term.reps18_6.drop 88).zip [.a 0x90516814a312035572b4b376a62374f24a00347a347a0 0x20000596 1 [],.s 0x10008300530a0208000800004302120886449001440302010011bc0932109000d40568,.s 0x400082020a030a000022010040220000240418003a0208050a01460108010011ca0202,.s 0x40a080000130303000a008100060006053040f20108030a019a01080988010a0707,.s 0xa000000410002015008020003040a080804c2017e0000010010960580112a0004016b,.s 0x90000000300030126000000030006000000ba02260512111200bc01000000020a0505,.a 0xb2536a0723905188374572456f6140f51300123412340 0x20830000 1 [0x800001269,0xc0000168a],.s 0x80212004302200910080002000100041c0002018804040422109400b000380196044d]
def set18_6_96 : List Pair := (Classify.Pack.Term.reps18_6.drop 96).zip [.s 0x21002490002083300020403000000060032001c04020002002e093204200988004d,.s 0x1100120040000301200800090005000904000e0006042600e814200020082000100c47,.a 0xb293aa07249051883745f7250f5130614230123412340 0xa0810000 9 [0x1b04158000e040442000447b,0x1b04258004e041442040456b,0x6820db043b0108500258005f0821010500c28020409679,0x1a0816c106804014001f080403000668a],.a 0xb2937a07249051884756f7250f5130614230123412340 0x40810347 1 [0x50c1410381040338a,0x1420982140418005c0040545b,0xa082c00402679,0xa0818000026ab],.s 0x210005000000a00000200020a00000600201020006a00000002040009020918018a004c,.a 0xb2936a07269051884756f7230f6140513240123412340 0x340830000 398112 [0xdf2de80419e4fa690823aecce610232f8d4440c5a8cdc08110de0e80c309bfd8218405b26604045ff11486095d10520423a3abaa0820893d7410c0c38a,0x4c753e84081117330800d011a8080269947c104044ab,0x1793ee282137088ba0410bf73c40804c753e0308a14fb4860994d15d082170ecb410209f832c300a7e5e304026c73be00034dd28a0020893d740080c57b,0x1fae3c84116b28e0081197c6a220443783a03080b64cc8808bfe2280c18c970d0082893d70410808679],.s 0x283040302020042120003121400011001a6002200060038083c00220418004a0305,.a 0xb2936a07239051883745f724061425f51300123412340 0x60050000 2 [0x810542010100034ab,0x201000157b,0xc005410002679,0xc204c105430141000468a]]
def set18_6_104 : List Pair := (Classify.Pack.Term.reps18_6.drop 104).zip [.s 0xa0009000300030003000600000402001c0000050001d4000001000002020b,.s 0x200020006010b02280501000800080530001808180408031a04180422000001fa0024,.s 0x9008a080410120330000b0380120000000982011a040800b000560020080a059a0104,.s 0x2020005000903080029001106210000023405000002060000aa05c60400012a00420143,.s 0x200000f00010342002a0000062004140020081a0106060005a80416048000200916026c,.s 0x120003004b030910480a0306000414002200ca11180000003a05500480010000000021,.s 0xa0009008500110340080a000304000804002a00d2000000aa001c0180098004440060,.a 0xb2935905188a34661523f5240a0427f41300123712370 0x240850000 9162 [0x14a0e081237001063ba8020838a408080a8c103091502043208430838978618c3501002b02218211e541004c508210ccb20410abe21802d37c10c0f47b,0x49efc0c326b24184aa5643051b800620a66814325418284196405040a8c0a2199031021c4ba2089e69440c61a88a00ff6410108f2810411e5020423ca04021a310830abe02005a6f421013578,0x11b800419fb4508102a302061f0e0408712e8618ca050c21fc8010409c4040402bc8608b0750424c3880825a6f410c0c679,0x1429e82089bfb04003f4a1824f9c820457e48600533408029afc0002d378004086ab]]
def set18_6_112 : List Pair := (Classify.Pack.Term.reps18_6.drop 112).zip [.a 0xb2936905188354761524f5720a0423f41300123712370 0x281030000 493728 [0x12217821918d6410833cd610603df6082053408408c93041040645b,0x40c0900236bb3800d6af560056916700140c09822081c1c10d79a4c08437aa70412ed4002025b9000000a679,0x20604810c81813046ae370822a121c810e68b1410a01b430845e46702120604c3192c4b6106543db0c52f36d8220922a42084915218829a0108114d00861b24c041041068a,0x1030260886e24504310559821206048210dc48810620ab20821a040040af4300104087ab],.s 0x20000060084100002020323004a1206001609b40828020803120004022000220992030a,.s 0x205050a0209030000100003000a00000458014c0000055a048400000100095e0108,.a 0xb2534905188364561475f5130a0423f47200123712370 0x20030128 1 [0x820b0818104036ab,0xc10a041c0040378a],.s 0x2001701090209000300100023003802100c180118030404aa00080900000801da106a,.s 0x300030000000300030000018202000006003200ec000600ea00340100028000000045,.s 0xa0000000a020a0233000200030000000800d001d4040205020020042011020080014f,.s 0xa0000000a020a015000020003040a000800d00174000005020080058011020010016d]
def set18_6_120 : List Pair := (Classify.Pack.Term.reps18_6.drop 120).zip [.s 0x30003030000030000030000060000003a00ac000600aa003c0100000001000002,.s 0x3000300030003000000030006000000ba002c0006002a00bc0100000001000005,.s 0x1210010022104a104103000401040c18a2008a0012100201c2032204a001280010012e,.s 0x20000000087100100260026000110000902011c00200606032a03ac048000200892026e,.s 0x2000090005000011020009008302001108000a00c40006003205ee0102098001a00466,.s 0x30201000303000003002200120020000a001c0304002a01d602000000000c1025,.s 0x30003000500060182020000000102009c0000009a03060000008000020148,.s 0x100012004100051025000600000a0a010200080204002803060220000205520148]
def set18_6_128 : List Pair := (Classify.Pack.Term.reps18_6.drop 128).zip [.s 0xa00000003000302250000000300000512111200bc000600ba022601000000030a0500,.s 0x20a000800030000022001031101050c000a115a010a000600a001e00182110003780503,.s 0x9008100011013002200030301100a00000042009c0402009800e80020008001840040,.a 0xb253aa0426905188354661375f5140f42300123712370 0x100030126 24 [0x1c2010408012082248208bc20405279,0x2bc08725042158209dc009640021200309022a241100847b,0x5708206840c401056e084240430984214820c0778a],.s 0x30003000500060182020000000002009c0000009a00040000008003000045,.s 0x8000002020000000400061104000003000102002a0000008000020000112a00c00345,.s 0x20011001100010a01000500010020011403000002010605ba00e40820030a0052142f,.s 0x200200410088000140070007090000000006021200101002031a01b200200080038e0141]
def set18_6_136 : List Pair := (Classify.Pack.Term.reps18_6.drop 136).zip [.a 0xb293a905188354761325f5140a0427f42300123712370 0x61050000 2 [0x81080146b,0xc2080157b,0x82060201410103008105400006679,0x14208830d43080368a],.a 0xb2935905188a34661325f5140a0427f42300123712370 0x381050000 9456832 [0x29919db0845a15dc58418a64676c10ee0861bc08468aab8408209fd83f86220f2a89430d90940be18412fed010c102a9a0004088cfce001040b47b,0x1f2d3638315c432cae1887c6543c0c3783a5ff841e26afe0020894fa2581843bf117a1051bda3070823f9124ac40daae12be20412fed01101004280086089317a002040d578,0x53233b508311cc3d2041275461281089ce84ce082f80da4c08113fb07e861a3ecc55430902a61621820bb08010c00a4b100040012504041000b679,0x53233b404339a4e758210a64676c0088e29a8a0028f0f9d204113fb07e0418ff1bd702086705eb210205d8401080069b98002000c358040000b6ab],.a 0xb293aa04269051883546f613051472f42300123712370 0x21050000 1 [0xc0000147b,0xc0040156b,0xc10401679,0x820a081c1080378a],.s 0x11a09470310034108010103041209000918002e002405ba05da088a002201220720,.s 0x30003000300030000000300060000002a00bc000600ba002c0100000001000005,.s 0x30003030000030000030000060000003a00ac000600aa003c0100000001000002,.a 0xb293aa04269051883456f613051423f47200123712370 0xa0030128 3 [0x441089041201000357b,0x908330208a0423410cc0813810490802410008679,0x80835010d4082a8109a0023000cc0011020460410c0009080441000c78a],.a 0xb2934a04269051884657f613051423f47200123712370 0x1a0830128 63 [0x3f600c3a92020c2280c256602091650c12d04409b0010304804050630810994104a6404227c010c0c00023d84210751044240431007800303c40101238a,0x6c10c2048030415c08114a420824008303e410807804301981040856b,0x684030cde10c21714304d8010324044081201010e5c204df808300c410800d04115c421026508212043100f104405a010c0f679,0x2e8420096d04006940003e004104d0004057ab]]
def set18_6_144 : List Pair := (Classify.Pack.Term.reps18_6.drop 144).zip [.s 0x3008100051000004300051206000609a001080006033205ee0200000201820040,.a 0xb2934a0423905188354761324f4510f57200123712370 0x100830000 7 [0xf08208441000256b,0x28041e04208a20890104390820944012a2006a100220000e0410b0210209080368200380000e679,0x288211001040268a,0x50021204104027ab],.a 0xb2935905188345761325f5140a0423f47200123712370 0xc1010596 2 [0x8021a8042180821410048011500120006140000846b,0x8084481066011240218e081061001410448202e0821800674008d800900040e000b81080f679,0x60820c0040268a,0x808210004027ab],.s 0x30009000600240024000500000084080401080606002003e80200000204020048,.a 0x90518130250247a237aba364874586f6b5034b584b583 0x100040000 73 [0x60380d5180a10a0374300c2201020802480038c10008146,0x90200910c06c02005820004269,0xc2200c40c09082007c2000479b],.a 0x90518130250247a237abb364578456f68a034a584a583 0x160000132 6 [0xc4e00424d00b2cc0127cb011d4a002a49018308031c8703c78603468502160400f303004802000a81000e146,0xc08003407007006009805008804005003001c020004010008269,0x2208009387013e0601b00501830400e403005002000b81000879b],.s 0x300000305052800150400041000800202050204a9042400a8050a008000210882005d,.s 0x12004104000c21002a0014009002000201005106000400002c0a810411000e1010]
def set18_6_152 : List Pair := (Classify.Pack.Term.reps18_6.drop 152).zip [.s 0x500050004000000040004001c00010000060100010001019c0001000101c0005f,.a 0x90518130250247a23b6ab4a57fa380845673475647563 0xa0040000 2 [0x40502410008300b0407c20005146,0x4000001279,0x150407c0000269b],.s 0x500050000000400000004009400010000060100010001019c0000000101880017,.a 0x90518130250247a2376aa38b484756f7b503456b456b3 0x120000132 4 [0x74a007f2404548014d1c020c601141409804027a0c0660200a00400780000b146,0x4e1403a8401860c0618200ea0401380000629b,0x391402a4401190c0464200a90400e400006679],.s 0x2000100410014000008060506001001030c02003100800001049c0021009104000413,.s 0x200060048060c0140080e04c004c202000a800879000106000428052002914104014c,.s 0x102160088080001c504000906041600000103083800100011011805b00010014e024c,.s 0x1020e000d000c0064004e000e0506020301030a2806100a1001a80030049100040412]
def set18_6_160 : List Pair := (Classify.Pack.Term.reps18_6.drop 160).zip [.s 0x40300000114002404000500019002020100088800200088000800a0001000880513,.s 0x11001408100c040404000000000002082000040431000600100101000a005a,.s 0x215014300040124000608020016050800020a310424022914580930012108ca0115,.a 0x90518130260247a23a5bb374afa680746853485648563 0x1e0020000 1318 [0x622c9007cb08011308702c054600722050391f8402f1843009e4c201330810009145,0x622c4001a8830007182003d6c10004279,0xc4503007684200076c1011ed00000469b],.s 0x2040010050000240205060002220096000909900a3002050229148405300b2808021100,.s 0x1100000542080400000200084200120203001202010005102005d40020028100420048,.s 0xc04100000000900610032011210120002010200110d04004d000006110c2801800415,.a 0x9051281537130460247a72645f4b30635ab23a5b3a5b2 0x40000132 1 [0x810140000248a,0x610080000279b]]
def set18_6_168 : List Pair := (Classify.Pack.Term.reps18_6.drop 168).zip [.s 0x100012004602050044060603000194092a128806000a0002c408000c811811414e0602,.s 0x6000500840a00014104140024400c0a0a034114900010001110080521000140020011,.s 0x4040005000000040100001003c600c00212004000010085000800080380008000460458,.s 0x20003010002100105020205060186042a03800281038c0018180800b000104486074a,.s 0x90103000500090364000204001108000901800810001002d50894050104890204005f,.a 0x905128153413046672355b274b374af3a200247a247a0 0x20060000 1 [0x80000168a,0xc0000169b],.s 0xa000c008404000006048002000000001d0500060000000080000000080148,.s 0x100012004502050084060003000194092a0a8806001200025408000c211811111e0602]
def set18_6_176 : List Pair := (Classify.Pack.Term.reps18_6.drop 176).zip [.s 0x2005044101801009010400420114018212020603204004850a5c0118003000a903c40207,.a 0x9051281435130565b274b374a67234f3a200247a247a0 0xc0000000 20 [0xa0081280000268a,0x10440248601808060080e00000569b,0x21080180804800003789],.a 0x9051281534130460274aa26b373645f6b502354b354b2 0x20000132 1 [0x80000178a],.a 0x9051281534130460274a73645625abf5b3023a4b3a4b2 0xc0020132 1 [0x1a8601c080b40819400004689,0x6a3814060158a016100b81819c2000678a],.s 0x808020000002200120002000004020002011202960104110508000028000103a40059,.s 0x200022002011000004100408040182020203021413000001840800000000a800ae0149,.s 0x440088210500000009221214e00002000a00820450050111010028000011000002001f,.s 0x8000c000000030121010e0010120000040316100203081108080c0400110100ae065a]
def set18_6_184 : List Pair := (Classify.Pack.Term.reps18_6.drop 184).zip [.s 0xa00060006000604020006030300130005060000000000030005020109,.s 0x2000210008110011000000030001000004008000040981001800080001090900aa0301,.s 0x11000301060001000a0a820002020600830054000400dd000c08000181050a0011,.a 0x905128153413046625735b374f3a20b247a0274a274a0 0x40040135 3 [0x618080000268a,0x6281c4018602080c08080000669b],.s 0x18000a000a000600250006110208840206038300d10000180408041001098105060213,.a 0x9051281435130565b274b347a62473f3a200274a274a0 0xa0020000 7 [0x120c080203a040500000468a,0x12100c83024080481000469b],.s 0x1400000040030d104d0204054204c00703082000140289050924900489002900060041,.a 0x90516815a3130240274a4b357b567af73602356a356a2 0x1400a0000 2 [0x28c4000129b,0x168600630a04571006001801a420005468,0x43800001789]]
def set18_6_192 : List Pair := (Classify.Pack.Term.reps18_6.drop 192).zip [.s 0xc0009000601200014000c0586110c000002101809041003110050000810000008010a,.a 0x9051681534130240274a4576bb357af736023a563a562 0x40000132 1 [0x610141000229b,0x10a06100c18102000468a],.s 0x440090200410050442004e180c008226060201180002000200020c14880028200c0500,.a 0x9051681435130255746bb347a62473f3a200274a274a0 0x60020135 7 [0xc5010402c301020241000529b,0x8400c3028200c10200000568a],.s 0xa000c00050006000604020003000000150000050001c00000020005020009,.s 0xa000b01090009000006000c020011002302300109000900ca01210800040c0013,.a 0x90518130240274a23a5bab67883645f674034b574b573 0xc0040132 2 [0x8d0029800f2c0385008090259005a18004280d4400d8e0040c01c1000c0000d156,0x3280104000c70058c004140082000c3000779b],.s 0x20c000c000d0115010e0016090a00010003182000010608019e00011821101c071a]
def set18_6_200 : List Pair := (Classify.Pack.Term.reps18_6.drop 200).zip [.s 0x800000001002200120002000004020002010102900405002102140028000103a40059,.s 0x8000604090022001100100300000a001001210014050505a1010c0009000102a80448,.a 0x90518130250274a23a4bab67883645f67503475b475b3 0x80000132 2 [0x890163812180290040502e200d0c040401010009146,0x8500a20030c030400c0000579b],.s 0xc100800120044142301240914150403011209000a0004032802a20401112100480614,.s 0x300003008103011028080014000408001110024205040105a905920420008900020048,.a 0x90518130240274a2356aa38b784657f5b403476b476b3 0x60000132 7 [0x104028301c10003156,0x10301820081000329b],.s 0xc0000000c000a0012000a000a00520000000000d5000005000302000011000302000a,.s 0x40000004100020442080a000000c20402080202b40001010006340480002803c2001b]
def set18_6_208 : List Pair := (Classify.Pack.Term.reps18_6.drop 208).zip [.s 0x1200100000004100030902120a0104030002830481120400c51004100100150310075c,.s 0x4000600030006000200080062001000140107140600040010080c020503a11202005c,.a 0x90512815371304602a47ab367b2645f63502345734572 0x100040000 34 [0xc8500ca200970c0870401601000548a,0xcc00001689,0x1e8203380000279b],.s 0x404130033008414050822116000ca0b0002021c1f0814115d080c082d02a409800845,.s 0x1100030206000700040a1400020200038b001a000401d1000c080003890a020058,.s 0x20106000600020006000c016a0108021100090a0f00040205188c028c033c0a000211,.s 0xa00820400000a0002000203034093060000050000000000010380024b,.s 0x11010000030004000500060000009001020003040b1214004d009c1088010109000208]
def set18_6_216 : List Pair := (Classify.Pack.Term.reps18_6.drop 216).zip [.s 0xc000a000902610012000009080003020100ad0401000102da0508040901000111,.s 0x2000602000001003100100602010a000302b200380501050101d0050400bc0802015d,.s 0x80902001503050006020604080103028100340180000904d80089088c010a000a,.s 0xa0088140502a1100804c60902020302030a150401000102da0689080508100151,.s 0xa0202001400450006050400040409020200890408000820880189088109000417,.s 0x6000600050505001400000080000900010c0c0009000900d00100000008000003,.a 0x905181302402a47236577b38ab456af684034a584a583 0xa0000132 28 [0x18501c10078301f0809c10005156,0x1830100802810003679],.s 0x4000a00090045000c00060056081206030303001500000528218e0200088109120003]
def set18_6_224 : List Pair := (Classify.Pack.Term.reps18_6.drop 224).zip [.a 0x905181302402a4723b57b456aa3748f78603465846583 0x100020000 2 [0x2c8c02c040222180cd0801682032850006156,0x5882028800002269,0x2c8203280000279b],.a 0x905181302402a4723b57b456a7368af684034a584a583 0x40040000 2 [0x51004101000003156,0x1010001269,0xc0000179b],.s 0x30000050504010300002602840190010a031300b1002000b104ce010402a101800158,.a 0x905181302402a472365b6a478a38b7f845034b574b573 0x600a0000 2 [0xc6014501c30003156,0x105010402c303020004279,0x8301020180000369b],.s 0x20004020400010504001200260196020303000cb4020102800156002c00b8010a1315,.s 0x40200000505040016000601040008000308140008031100c60101001c0108035a,.s 0x210010140003410c0400240146110811010300001a002501b1041200010019000a0913,.s 0x20011000000080001010009000002010101110403002405a101a0080505b411100a4d]
def set18_6_232 : List Pair := (Classify.Pack.Term.reps18_6.drop 232).zip [.s 0x1200010211001100010000090200040002000300b20001025908bc10010118000a0517,.a 0x905181302502a472374b7568a83645f6ab034a5b4a5b3 0xc00a0000 14 [0x31c014300785020080400c058100a010007146,0x208022080180000379b],.s 0x4000900060400052300180092003a0008000344190601000006380301091100921046,.s 0x20119000500020540010a0000004806090a80043a0024013005a60b0c09b11212080b,.s 0x50504020500002002820012010900104482002501300012010400a103800058,.a 0x905181302602a472345bb374af46807568a3586a586a3 0x60000132 1 [0x8901880087034503460283018400c10008145,0x8600850144014300820081000669b],.s 0x11040300530c0000220946000201000100009a00201198054c000402a50100081c,.s 0x3000300060006000400020002030000b8000400b80604010102010300001c]
def set18_6_240 : List Pair := (Classify.Pack.Term.reps18_6.drop 240).zip [.s 0x60004000100240002002400080009002a0c090601000100d2050402a10102104c,.a 0x907181302402a45572838a467a37b6f7b403b246b2463 0x60060000 2 [0x30303c202010003156,0x18102c00002269],.s 0xc00060011002504020124080e050802020c050608012105c40001001c0108124a,.s 0x40209020500140300040003240844010a031a1448020000b9040400b4002100181205,.a 0x907181302402a4557283846a7736b4f6ab03b24ab24a3 0xa00c0000 42 [0xb830001156,0x810001269,0x200000159b],.a 0x907181302402a4557283847a6736abf6b403b24ab24a3 0x20060000 2 [0x820001156,0xc00001269],.a 0x907181302402a455837b847a6a37b4f463023b673b672 0x120020000 10 [0xc4401540c097c201b204023400005156,0x1904006800002259,0x610401580000269b],.a 0x907181302402a455837b846a7a36b4f473023b673b672 0x800a0000 4 [0x20806050002156,0x3c00001259,0x302000169b]]
def set18_6_248 : List Pair := (Classify.Pack.Term.reps18_6.drop 248).zip [.s 0x200210420001503840400050000920a1001010808080100b0055400310011088a044b,.s 0x20005000400060006010000030000001d0000010000c80000001c01000101,.a 0x907181302402a4552378f27b0b3a46a47683486748673 0x60000132 2 [0x24302420002156,0x2010001269],.s 0x200403040500240016017601120a03070108110409002905d80a3500a001100553,.a 0x907181302402a4552378f27b07a346ab4683486b486b3 0x80000132 2 [0x88604020002156,0x2410001269],.s 0x6000000010004052400160004000a001205100001000800290504050100190902005c,.s 0xa000a000604150021000802840904000b002302a80501000101cc000100810880015f,.s 0x3000a0001000103450400010008020003000200bc000801a905c80001009d0812021a]
def set18_6_256 : List Pair := (Classify.Pack.Term.reps18_6.drop 256).zip [.s 0x1105210400002200120a8201000013001140190c00001100a80500000800820203,.s 0x5000500010021002204100318002a061100110815060001d001ac0500000d00101453,.s 0x6000400040006000600a601040300020a0e0a000403210000000400b803000018,.s 0x80003020400250000000a0020110209261042062303050171250c0981008509101153,.s 0x5000100060006002201000300020306030005002100b80000001803000101,.s 0x220006000011050006100408040304000102180a0a0001031100100001000812080059,.a 0x907181302502a455837bb364aa3768f84702346734672 0x20000132 1 [],.s 0x25501340c0200420812034800420600021010b808040031090e0c34102003120409]
def set18_6_264 : List Pair := (Classify.Pack.Term.reps18_6.drop 264).zip [.s 0x81000403011401100c01820104000303020821000440a805a2000402bc0012031f,.s 0x50000403101404100c08400206000602220c21000410210506090402b400120018,.s 0x10100250000002110421410030a0288060a00831015000109c800280030000900080453,.s 0x2104000000000206000022110a0200000a0383081e0214011100181000011503120a03,.s 0x407000200010502002a000a00c0030a030a0819021000c90400000500b0091a0251,.s 0x100101000201c300010a0009000002090601820c99110101c80428003500a400120411,.s 0x200000110002000000000000201000905008100050000018000940880008411100145,.s 0x300030000000301020004000400150308000a030400d90808000101010308065b]
def set18_6_272 : List Pair := (Classify.Pack.Term.reps18_6.drop 272).zip [.s 0x40084081000820c0a000a00220000040240900200010001020014083100120401,.s 0x4000000050201000000080050001002000203002801010001043c0091000900100059,.s 0x600210082080408000a040052001300024888000100040014080008080992005d,.s 0x40100000a01000105010200120812030200030015010c081500a800b0001509120811,.s 0x300060006000106200001030800310014003100ad060001d1044d0500089408030101,.s 0x4000100c02044208110041001104050a0510050001000104dc0c81181102120136,.a 0x907181502302a342457b478aba3867f85603576b576b3 0xa0000152 1 [0x10c00f2c00ca0202402080211c054600e1402840009146,0x2c400a0c050200b0402c00005269,0x2060091404440080c0202000559b],.a 0x907181502302a342457b478aba3768f75603586b586b3 0x20000152 1 [0x308080000259b]]
def set18_6_280 : List Pair := (Classify.Pack.Term.reps18_6.drop 280).zip [.s 0x81000c10020020100900200261030900240501060508a806d40300001502930106,.a 0x907181502302a3424b574587aa38b6f86703567b567b3 0x120060152 2 [0x612c06a09025f200cfc700a8280ae86033814031c401430c00fc2000a146,0x901c01b4601ed1402d0402400c0034200e50400f400008269,0x31280030900ce2000307012718015c500881000f83000859b],.s 0x8020300460c090442003809200000020800341148030401e00414039112040011001f,.s 0x30005008208030031080104080059030c0408010d040400f904c50021089902900322,.s 0xa02080020002102020021060400240c5a000a060000020002058009000080002d,.s 0x8000002030009011104200303000c0024114e000202080582089e03a2111000320349,.s 0x90000008303210021080200210802050008060008060000a8010a0600009240880245,.s 0xc0002002000210013002102060402090600240600000201c20502010a00a8012d]
def set18_6_288 : List Pair := (Classify.Pack.Term.reps18_6.drop 288).zip [.s 0x6002100220a03052200110303001405000812098e0c0000b004dc0000010000020400,.s 0x2020020020305210010006102000602000601560c00011004880a8000120094022c,.s 0x9000002000322010a000300020006000000160014040805b2015400200100018a0208,.s 0x6020200030003000100200004002c0030090a0100010201d6032001020014126f,.s 0x900020001002000070001010601020a0600240006013201e40502030a00be072d,.s 0xa0201000100200202000105040024095a000a000601b20124058009000096042d,.s 0x300020900001203120003060100120008008a08980000040000dc0002000001a2002f,.s 0x120081121003000006000500801206080400f0038600000100005c0002000001aa0128]
def set18_6_296 : List Pair := (Classify.Pack.Term.reps18_6.drop 296).zip [.s 0xa004a002800420802004206000802043201b005000d00010206000032111c0345,.s 0x800090002000100260001120201060104003200260182090002760582111a00bc2762,.s 0x100010003000300020000000000020002009e000401aa01060002000200ba014f,.s 0x6000000020000030302010000000000360018101001000102100a0012000201320540,.s 0x1004100430003020000000c120082012200be090401aa010605020082003a070a,.s 0x2010400000041000400060300080c008002200910090000800a48008000380000046e,.a 0x9071581345120460354aa26b3b4756f67302345734572 0xc0020000 9 [0x1041000129b,0x844008860390804a080bc0000578a],.s 0x2000601040008000601260608000c0082073008180102000a0a280332001201a80309]
def set18_6_304 : List Pair := (Classify.Pack.Term.reps18_6.drop 304).zip [.s 0x2108000a1400300000050600020000050302a1040100a10c10092000000100040b,.s 0x8000500010028011100060000000a000205010801040104a9051a0020121100ae0009,.s 0x80006000c0005003000000424050c0011001108090401000000dc032010100008014a,.s 0x60000000c000000220504000a001203100808000804210102030100010004025a,.s 0x6022000050805000000040146081c021101120a490008022901c809910210208e065b,.s 0x205000c000c00250202052200180022011006000408003901020331002000020248,.s 0x114004205000010084000420600020004a90001000001360c100010010c0059,.s 0x4010015011100010c01021801480048002002830400000504a80178091100b900860445]
def set18_6_312 : List Pair := (Classify.Pack.Term.reps18_6.drop 312).zip [.s 0x20005000001140000080400420008020602a2081100010000017409910010010c0059,.s 0x600000000010005060108001c000000000011101000010201023e001000010006055a,.s 0x50005000905000012000a044800fa020300030c910210050500fa0280000003200200,.s 0x50000004200000010006000420600020000a90201000100300601001001200258,.s 0x40205011001080404000a091004840001040118800805002541d80030009902a80213,.s 0x2000c010d00040026012c00080a0c00040233081204050920032a0330091002aa0452,.s 0x42028a1001000000001006020001020022020040c110040800080400200aa80126014f,.s 0x905012110080144000400042060020003010a011084061c00901021000800a6015b]
def set18_6_320 : List Pair := (Classify.Pack.Term.reps18_6.drop 320).zip [.s 0x201000027110001020202000000100020000308cb100d020900b810900031020c014d,.s 0x204060202000c0424000a0044018c02050018003802040400081004910039000e0304,.a 0x90712815a3130460254aa27b67b356f53402364b364b2 0xe0080000 2 [0x885014c401d430003478,0x330201dc1000259b,0x88101d400002689],.s 0x110010000103050002090600140002030202120a10009100080001000100ac0658,.s 0x80104004411000006000a20e611080206000308030001011000b4103011180304011d,.a 0x9071281534130460254a56374726b3f6ab023a4b3a4b2 0x60000132 7 [0x14600c5014302820084000559b,0x10200c10002689,0x10400830182000378a],.s 0x2200201100000010060a00000a0004038110490801021000100801032101ac0115,.a 0x90712814a31305650234f04a1a27b67b3462364b364b2 0x60000132 3 [0x10202c103c00003578,0x2410240000259b]]
def set18_6_328 : List Pair := (Classify.Pack.Term.reps18_6.drop 328).zip [.s 0x24000112050006101203060010000203830e120885020400040001002109a4051b,.s 0x10000504250044000408140344018202040008060100850208001c08800339008a0410,.s 0x5002000440a0008140060080e0a04030100100200020800080a01032109ae031b,.s 0x2000501000500000000000336010c000401490011020d0018009c0281001100260709,.s 0x2010b080103400022021202800002020202d3001c00810901083c04b100980380005a,.s 0x801010000000000090000040000020000000204500401110100280030111101040017,.a 0x90712814351305650274f04a1ab236b34672374637462 0xa0000132 2 [0x901000159b,0xc080801000278a],.s 0x800000401000400030202002c00060002000800020205120800080031111102a4031a]
def set18_6_336 : List Pair := (Classify.Pack.Term.reps18_6.drop 336).zip [.s 0x201010044110800220000000200800002060108522001000100a81431001101a4001f,.s 0x2000001020100000402000000030e0214001100100201000908a400b000110026030d,.s 0x30003020a0000020c000100010500001005100028010202f806100020000000cc010f,.s 0x9008e0024001908050424040408080500021106010059041405000a9002890233,.s 0x100003004000050001020110240104000109800209020302e0009c00200090428c023f,.s 0x1b000c00290a0d020504000505000901810819000304e102dc050102884045032b,.s 0xb0212090000140900000502010009001008800288000000d9000500910a090a810528,.s 0xa000a000a020c0038020402050c00001805290059010302210c0100210a110a450113]
def set18_6_344 : List Pair := (Classify.Pack.Term.reps18_6.drop 344).zip [.s 0x2000003040005000102000224010400110088025102030621009c002000904048073f,.s 0x212020803050a20020000050004001100200a1004010281069100300021121d0122,.s 0x900050400052100080028008004590201000000010401060100f8002000814088000f,.a 0x90718150260234a247abb3745f46807568a3586a586a3 0xc0040152 1 [0xa4805480088e0361808c280ec4028860260803c0803c0000a134,0x52001638030600d0a013100221802820007259,0x880040e0051804a28018401d060130803e080380000969b],.s 0x201008e0501001008080600000808210000040400000c081059000000b808840003,.s 0x40d00820408041b0801054900710a010201010402010ec1025b002108a90a8d0226,.s 0x2560036004100030a0100090041060008240039080000d906030c21011130501100,.s 0x840006002100030a0900090021002408840028060000c806030500011140000100]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_6_0 : good 18 openCases18_6 set18_6_0 = true := by decide +kernel
  private theorem pass18_6_8 : good 18 openCases18_6 set18_6_8 = true := by decide +kernel
  private theorem pass18_6_16 : good 18 openCases18_6 set18_6_16 = true := by decide +kernel
  private theorem pass18_6_24 : good 18 openCases18_6 set18_6_24 = true := by decide +kernel
  private theorem pass18_6_32 : good 18 openCases18_6 set18_6_32 = true := by decide +kernel
  private theorem pass18_6_40 : good 18 openCases18_6 set18_6_40 = true := by decide +kernel
  private theorem pass18_6_48 : good 18 openCases18_6 set18_6_48 = true := by decide +kernel
  private theorem pass18_6_56 : good 18 openCases18_6 set18_6_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_6_64 : good 18 openCases18_6 set18_6_64 = true := by decide +kernel
  private theorem pass18_6_72 : good 18 openCases18_6 set18_6_72 = true := by decide +kernel
  private theorem pass18_6_80 : good 18 openCases18_6 set18_6_80 = true := by decide +kernel
  private theorem pass18_6_88 : good 18 openCases18_6 set18_6_88 = true := by decide +kernel
  private theorem pass18_6_96 : good 18 openCases18_6 set18_6_96 = true := by decide +kernel
  private theorem pass18_6_104 : good 18 openCases18_6 set18_6_104 = true := by decide +kernel
  private theorem pass18_6_112 : good 18 openCases18_6 set18_6_112 = true := by decide +kernel
  private theorem pass18_6_120 : good 18 openCases18_6 set18_6_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_6_128 : good 18 openCases18_6 set18_6_128 = true := by decide +kernel
  private theorem pass18_6_136 : good 18 openCases18_6 set18_6_136 = true := by decide +kernel
  private theorem pass18_6_144 : good 18 openCases18_6 set18_6_144 = true := by decide +kernel
  private theorem pass18_6_152 : good 18 openCases18_6 set18_6_152 = true := by decide +kernel
  private theorem pass18_6_160 : good 18 openCases18_6 set18_6_160 = true := by decide +kernel
  private theorem pass18_6_168 : good 18 openCases18_6 set18_6_168 = true := by decide +kernel
  private theorem pass18_6_176 : good 18 openCases18_6 set18_6_176 = true := by decide +kernel
  private theorem pass18_6_184 : good 18 openCases18_6 set18_6_184 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_6_192 : good 18 openCases18_6 set18_6_192 = true := by decide +kernel
  private theorem pass18_6_200 : good 18 openCases18_6 set18_6_200 = true := by decide +kernel
  private theorem pass18_6_208 : good 18 openCases18_6 set18_6_208 = true := by decide +kernel
  private theorem pass18_6_216 : good 18 openCases18_6 set18_6_216 = true := by decide +kernel
  private theorem pass18_6_224 : good 18 openCases18_6 set18_6_224 = true := by decide +kernel
  private theorem pass18_6_232 : good 18 openCases18_6 set18_6_232 = true := by decide +kernel
  private theorem pass18_6_240 : good 18 openCases18_6 set18_6_240 = true := by decide +kernel
  private theorem pass18_6_248 : good 18 openCases18_6 set18_6_248 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_6_256 : good 18 openCases18_6 set18_6_256 = true := by decide +kernel
  private theorem pass18_6_264 : good 18 openCases18_6 set18_6_264 = true := by decide +kernel
  private theorem pass18_6_272 : good 18 openCases18_6 set18_6_272 = true := by decide +kernel
  private theorem pass18_6_280 : good 18 openCases18_6 set18_6_280 = true := by decide +kernel
  private theorem pass18_6_288 : good 18 openCases18_6 set18_6_288 = true := by decide +kernel
  private theorem pass18_6_296 : good 18 openCases18_6 set18_6_296 = true := by decide +kernel
  private theorem pass18_6_304 : good 18 openCases18_6 set18_6_304 = true := by decide +kernel
  private theorem pass18_6_312 : good 18 openCases18_6 set18_6_312 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_6_320 : good 18 openCases18_6 set18_6_320 = true := by decide +kernel
  private theorem pass18_6_328 : good 18 openCases18_6 set18_6_328 = true := by decide +kernel
  private theorem pass18_6_336 : good 18 openCases18_6 set18_6_336 = true := by decide +kernel
  private theorem pass18_6_344 : good 18 openCases18_6 set18_6_344 = true := by decide +kernel
end
def table18_6 := set18_6_0 ++ set18_6_8 ++ set18_6_16 ++ set18_6_24 ++ set18_6_32 ++ set18_6_40 ++ set18_6_48 ++ set18_6_56 ++ set18_6_64 ++ set18_6_72 ++ set18_6_80 ++ set18_6_88 ++ set18_6_96 ++ set18_6_104 ++ set18_6_112 ++ set18_6_120 ++ set18_6_128 ++ set18_6_136 ++ set18_6_144 ++ set18_6_152 ++ set18_6_160 ++ set18_6_168 ++ set18_6_176 ++ set18_6_184 ++ set18_6_192 ++ set18_6_200 ++ set18_6_208 ++ set18_6_216 ++ set18_6_224 ++ set18_6_232 ++ set18_6_240 ++ set18_6_248 ++ set18_6_256 ++ set18_6_264 ++ set18_6_272 ++ set18_6_280 ++ set18_6_288 ++ set18_6_296 ++ set18_6_304 ++ set18_6_312 ++ set18_6_320 ++ set18_6_328 ++ set18_6_336 ++ set18_6_344
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_6 : Eliminate 18 Classify.Pack.Term.reps18_6 openCases18_6 := by
  exact Audit.Short.finish table18_6 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_6_0 pass18_6_8) pass18_6_16) pass18_6_24) pass18_6_32) pass18_6_40) pass18_6_48) pass18_6_56) pass18_6_64) pass18_6_72) pass18_6_80) pass18_6_88) pass18_6_96) pass18_6_104) pass18_6_112) pass18_6_120) pass18_6_128) pass18_6_136) pass18_6_144) pass18_6_152) pass18_6_160) pass18_6_168) pass18_6_176) pass18_6_184) pass18_6_192) pass18_6_200) pass18_6_208) pass18_6_216) pass18_6_224) pass18_6_232) pass18_6_240) pass18_6_248) pass18_6_256) pass18_6_264) pass18_6_272) pass18_6_280) pass18_6_288) pass18_6_296) pass18_6_304) pass18_6_312) pass18_6_320) pass18_6_328) pass18_6_336) pass18_6_344) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_6 : List Nat := []
theorem final18_6 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_6 retained18_6 :=
  finish18 _ _ _ screened18_6 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_7 : Certificate := ([(0,6),(0,8),(0,11),(1,7),(2,8),(3,9),(3,10),(3,11),(4,9),(5,10),(8,11),(9,10)],[1,7,3,11,0,6,8,2,4,5,9,10],1677468,16)
end Orchard.Orbit
namespace Orchard.Stage
def s18_7_0 : List Triple := Classify.Keys.row 8 0x371382363451ab29b47b56b
def s18_7_1 : List Triple := Classify.Keys.row 8 0x371382363451ab29b46b57b
def s18_7_2 : List Triple := Classify.Keys.row 8 0x371382363451ab27b46b59b
def s18_7_3 : List Triple := Classify.Keys.row 8 0x371382363451ab25b47b69b
def s18_7_4 : List Triple := Classify.Keys.row 8 0x371382363451ab25b46b79b
def s18_7_5 : List Triple := Classify.Keys.row 8 0x371382363451ab24b59b67b
def s18_7_6 : List Triple := Classify.Keys.row 8 0x371382363451ab24b57b69b
def s18_7_7 : List Triple := Classify.Keys.row 8 0x371382363451ab24b56b79b
def s18_7_8 : List Triple := Classify.Keys.row 8 0x3713823634516b2ab47b59b
def s18_7_9 : List Triple := Classify.Keys.row 8 0x3713823634516b27b4ab59b
def s18_7_10 : List Triple := Classify.Keys.row 8 0x3713823634515b2ab47b69b
def s18_7_11 : List Triple := Classify.Keys.row 8 0x3713823634515b29b4ab67b
def s18_7_12 : List Triple := Classify.Keys.row 8 0x3713823634515b29b47b6ab
def s18_7_13 : List Triple := Classify.Keys.row 8 0x3713823634512b4ab59b67b
def s18_7_14 : List Triple := Classify.Keys.row 8 0x371382353461ab29b47b56b
def s18_7_15 : List Triple := Classify.Keys.row 8 0x371382353461ab29b45b67b
def s18_7_16 : List Triple := Classify.Keys.row 8 0x371382353461ab27b45b69b
def s18_7_17 : List Triple := Classify.Keys.row 8 0x371382353461ab26b47b59b
def s18_7_18 : List Triple := Classify.Keys.row 8 0x371382353461ab26b45b79b
def s18_7_19 : List Triple := Classify.Keys.row 8 0x371382353461ab24b59b67b
def s18_7_20 : List Triple := Classify.Keys.row 8 0x371382353461ab24b57b69b
def s18_7_21 : List Triple := Classify.Keys.row 8 0x371382353461ab24b56b79b
def s18_7_22 : List Triple := Classify.Keys.row 8 0x3713823534619b2ab47b56b
def s18_7_23 : List Triple := Classify.Keys.row 8 0x3713823534619b2ab45b67b
def s18_7_24 : List Triple := Classify.Keys.row 8 0x3713823534619b27b4ab56b
def s18_7_25 : List Triple := Classify.Keys.row 8 0x3713823534619b27b45b6ab
def s18_7_26 : List Triple := Classify.Keys.row 8 0x3713823534619b26b4ab57b
def s18_7_27 : List Triple := Classify.Keys.row 8 0x3713823534619b26b45b7ab
def s18_7_28 : List Triple := Classify.Keys.row 8 0x3713823534619b24b57b6ab
def s18_7_29 : List Triple := Classify.Keys.row 8 0x3713823534619b24b56b7ab
def s18_7_30 : List Triple := Classify.Keys.row 8 0x3713823534616b2ab47b59b
def s18_7_31 : List Triple := Classify.Keys.row 8 0x3713823534616b29b4ab57b
def s18_7_32 : List Triple := Classify.Keys.row 8 0x3713823534616b27b4ab59b
def s18_7_33 : List Triple := Classify.Keys.row 8 0x3713823534615b2ab47b69b
def s18_7_34 : List Triple := Classify.Keys.row 8 0x3713823534615b29b4ab67b
def s18_7_35 : List Triple := Classify.Keys.row 8 0x3713823534615b29b47b6ab
def s18_7_36 : List Triple := Classify.Keys.row 8 0x3713823534614b2ab59b67b
def s18_7_37 : List Triple := Classify.Keys.row 8 0x3713823534614b2ab57b69b
def s18_7_38 : List Triple := Classify.Keys.row 8 0x3713823534614b29b57b6ab
def s18_7_39 : List Triple := Classify.Keys.row 8 0x3713823534612b4ab59b67b
def s18_7_40 : List Triple := Classify.Keys.row 4 0x37136235348
def s18_7_41 : List Triple := Classify.Keys.row 4 0x37135236348
def s18_7_42 : List Triple := Classify.Keys.row 4 0x37135234368
def s18_7_43 : List Triple := Classify.Keys.row 4 0x37123348356
def s18_7_44 : List Triple := Classify.Keys.row 7 0x3712334536801a024059
def s18_7_45 : List Triple := Classify.Keys.row 7 0x3712334536801502904a
def s18_7_46 : List Triple := Classify.Keys.row 8 0x351362373481ab29b47b56b
def s18_7_47 : List Triple := Classify.Keys.row 8 0x351362373481ab29b46b57b
def s18_7_48 : List Triple := Classify.Keys.row 8 0x351362373481ab29b45b67b
def s18_7_49 : List Triple := Classify.Keys.row 8 0x351362373481ab26b47b59b
def s18_7_50 : List Triple := Classify.Keys.row 8 0x351362373481ab26b45b79b
def s18_7_51 : List Triple := Classify.Keys.row 8 0x351362373481ab25b47b69b
def s18_7_52 : List Triple := Classify.Keys.row 8 0x351362373481ab25b46b79b
def s18_7_53 : List Triple := Classify.Keys.row 8 0x351362373481ab24b59b67b
def s18_7_54 : List Triple := Classify.Keys.row 8 0x351362373481ab24b57b69b
def s18_7_55 : List Triple := Classify.Keys.row 8 0x351362373481ab24b56b79b
def s18_7_56 : List Triple := Classify.Keys.row 8 0x3513623734819b2ab47b56b
def s18_7_57 : List Triple := Classify.Keys.row 8 0x3513623734819b2ab46b57b
def s18_7_58 : List Triple := Classify.Keys.row 8 0x3513623734819b2ab45b67b
def s18_7_59 : List Triple := Classify.Keys.row 8 0x3513623734819b26b4ab57b
def s18_7_60 : List Triple := Classify.Keys.row 8 0x3513623734819b26b45b7ab
def s18_7_61 : List Triple := Classify.Keys.row 8 0x3513623734819b25b4ab67b
def s18_7_62 : List Triple := Classify.Keys.row 8 0x3513623734819b25b47b6ab
def s18_7_63 : List Triple := Classify.Keys.row 8 0x3513623734819b25b46b7ab
def s18_7_64 : List Triple := Classify.Keys.row 8 0x3513623734819b24b57b6ab
def s18_7_65 : List Triple := Classify.Keys.row 8 0x3513623734819b24b56b7ab
def s18_7_66 : List Triple := Classify.Keys.row 8 0x3513623734815b2ab47b69b
def s18_7_67 : List Triple := Classify.Keys.row 8 0x3513623734815b29b4ab67b
def s18_7_68 : List Triple := Classify.Keys.row 8 0x3513623734815b29b47b6ab
def s18_7_69 : List Triple := Classify.Keys.row 8 0x3513623734814b2ab59b67b
def s18_7_70 : List Triple := Classify.Keys.row 8 0x3513623734814b2ab57b69b
def s18_7_71 : List Triple := Classify.Keys.row 8 0x3513623734814b29b57b6ab
def s18_7_72 : List Triple := Classify.Keys.row 8 0x3513623734812b4ab59b67b
def s18_7_73 : List Triple := Classify.Keys.row 4 0x35134237368
def s18_7_74 : List Triple := Classify.Keys.row 8 0x231353473681ab29b46b57b
def s18_7_75 : List Triple := Classify.Keys.row 8 0x231353473681ab29b45b67b
def s18_7_76 : List Triple := Classify.Keys.row 8 0x231353473681ab27b46b59b
def s18_7_77 : List Triple := Classify.Keys.row 8 0x231353473681ab26b45b79b
def s18_7_78 : List Triple := Classify.Keys.row 8 0x231353473681ab25b46b79b
def s18_7_79 : List Triple := Classify.Keys.row 8 0x2313534736819b2ab46b57b
def s18_7_80 : List Triple := Classify.Keys.row 8 0x2313534736819b2ab45b67b
def s18_7_81 : List Triple := Classify.Keys.row 8 0x2313534736819b27b4ab56b
def s18_7_82 : List Triple := Classify.Keys.row 8 0x2313534736819b26b4ab57b
def s18_7_83 : List Triple := Classify.Keys.row 8 0x2313534736819b26b45b7ab
def s18_7_84 : List Triple := Classify.Keys.row 8 0x2313534736819b25b46b7ab
def s18_7_85 : List Triple := Classify.Keys.row 8 0x2313534736816b29b4ab57b
def s18_7_86 : List Triple := Classify.Keys.row 8 0x2313534736816b27b4ab59b
def s18_7_87 : List Triple := Classify.Keys.row 8 0x2313534736814b2ab57b69b
def s18_7_88 : List Triple := Classify.Keys.row 4 0x37138236345
def s18_7_89 : List Triple := Classify.Keys.row 4 0x37138235346
def s18_7_90 : List Triple := Classify.Keys.row 4 0x37123345368
def s18_7_91 : List Triple := Classify.Keys.row 4 0x35136237348
def s18_7_92 : List Triple := Classify.Keys.row 4 0x23135347368
def s18_7_93 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_7_0 : List (List Triple) := [s18_7_0,s18_7_1,s18_7_2,s18_7_3,s18_7_4,s18_7_5,s18_7_6,s18_7_7,s18_7_8,s18_7_9,s18_7_10,s18_7_11,s18_7_12,s18_7_13]
private def maps18_7_0 : List Nat := [945985678554611309484148344619013,941231984270283608785161593683979,941231984270283608785161593683973,945985678554611309484148344619019,941231984270283608785161593683981,945985678554611309484148344619008,941231984270283608785161593683969,945985678554611309484148344619016,945985678554611309484148344619011,941398177715355689848718433189898,941231984270283608785161593683974,941398177715355689848718433189900,941398177715355689848718433189899,945985678554611309484148344619009,941231984270283608785161593683968,941231984270283608785161593683976,945985678554611309484148344619014,941231984270283608785161593683980,946151871999683390547705184124939,941231984270283608785161593683971,941231984270283608785161593683978,945985678554611309484148344619010,941231984270283608785161593683970,941231984270283608785161593683977,941398177715355689848718433189896,946151871999683390547705184124936,941398177715355689848718433189892,941398177715355689848718433189891,941398177715355689848718433189895,941398177715355689848718433189894,941398177715355689848718433189893,941398177715355689848718433189890,941398177715355689848718433189888,941398177715355689848718433189889,941231984270283608785161593683975,946151871999683390547705184124934,946151871999683390547705184124933,941231984270283608785161593683972,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_7_1 : List (List Triple) := [s18_7_14,s18_7_15,s18_7_16,s18_7_17,s18_7_18,s18_7_19,s18_7_20,s18_7_21,s18_7_22,s18_7_23,s18_7_24,s18_7_25,s18_7_26,s18_7_27,s18_7_28,s18_7_29,s18_7_30,s18_7_31,s18_7_32,s18_7_33,s18_7_34,s18_7_35,s18_7_36,s18_7_37,s18_7_38,s18_7_39]
private def maps18_7_1 : List Nat := [941231984270283608785161593683977,941231984270283608785161593683969,941231984270283608785161593683988,941231984270283608785161593683973,941231984270283608785161593683990,941231984270283608785161593683993,941231984270283608785161593683980,941231984270283608785161593683985,941231984270283608785161593683982,941231984270283608785161593683992,941231984270283608785161593683974,941231984270283608785161593683991,946151871999683390547705184124950,941231984270283608785161593683976,941231984270283608785161593683968,941231984270283608785161593683971,941231984270283608785161593683984,941231984270283608785161593683989,946151871999683390547705184124948,941231984270283608785161593683987,941231984270283608785161593683978,941231984270283608785161593683986,941231984270283608785161593683979,946151871999683390547705184124945,941231984270283608785161593683970,946151871999683390547705184124944,941231984270283608785161593683983,946151871999683390547705184124942,941231984270283608785161593683981,946151871999683390547705184124940,946151871999683390547705184124939,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,941231984270283608785161593683975,946151871999683390547705184124934,946151871999683390547705184124933,941231984270283608785161593683972,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_7_2 : List (List Triple) := [s18_7_44,s18_7_45]
private def maps18_7_2 : List Nat := [941398177715355689848718433189889,946151871999683390547705184124929,941398177715355689848718433189888,946151871999683390547705184124928]
def kids18_7_3 : List (List Triple) := [s18_7_46,s18_7_47,s18_7_48,s18_7_49,s18_7_50,s18_7_51,s18_7_52,s18_7_53,s18_7_54,s18_7_55,s18_7_56,s18_7_57,s18_7_58,s18_7_59,s18_7_60,s18_7_61,s18_7_62,s18_7_63,s18_7_64,s18_7_65,s18_7_66,s18_7_67,s18_7_68,s18_7_69,s18_7_70,s18_7_71,s18_7_72]
private def maps18_7_3 : List Nat := [941231984270283608785161593683980,941231984270283608785161593683970,941231984270283608785161593683983,941231984270283608785161593683989,941231984270283608785161593683975,941231984270283608785161593683991,941231984270283608785161593683994,941231984270283608785161593683979,941231984270283608785161593683969,941231984270283608785161593683981,941231984270283608785161593683986,941231984270283608785161593683993,941231984270283608785161593683976,941231984270283608785161593683992,946151871999683390547705184124951,941231984270283608785161593683978,941231984270283608785161593683968,941231984270283608785161593683971,941231984270283608785161593683984,941231984270283608785161593683990,946151871999683390547705184124949,941231984270283608785161593683973,941231984270283608785161593683988,941231984270283608785161593683987,946151871999683390547705184124946,941231984270283608785161593683985,946151871999683390547705184124944,946151871999683390547705184124943,941231984270283608785161593683982,946151871999683390547705184124941,946151871999683390547705184124940,946151871999683390547705184124939,946151871999683390547705184124938,941231984270283608785161593683977,946151871999683390547705184124936,946151871999683390547705184124935,941231984270283608785161593683974,946151871999683390547705184124933,941231984270283608785161593683972,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_7_4 : List (List Triple) := [s18_7_74,s18_7_75,s18_7_76,s18_7_77,s18_7_78,s18_7_79,s18_7_80,s18_7_81,s18_7_82,s18_7_83,s18_7_84,s18_7_85,s18_7_86,s18_7_87]
private def maps18_7_4 : List Nat := [941231984270283608785161593683974,941231984270283608785161593683969,941390750075562699398449790189575,941390750075562699398449790189570,945993106194404299934416987619339,945993106194404299934416987619340,941231984270283608785161593683973,941231984270283608785161593683968,941390750075562699398449790189576,941231984270283608785161593683979,941390750075562699398449790189573,945993106194404299934416987619341,941390750075562699398449790189568,941231984270283608785161593683981,941390750075562699398449790189579,941231984270283608785161593683975,941231984270283608785161593683970,941231984270283608785161593683980,941390750075562699398449790189574,946151871999683390547705184124939,941390750075562699398449790189569,945993106194404299934416987619338,945993106194404299934416987619333,941231984270283608785161593683978,945993106194404299934416987619335,941231984270283608785161593683977,945993106194404299934416987619336,945993106194404299934416987619334,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,945993106194404299934416987619332,945993106194404299934416987619328,945993106194404299934416987619330,941231984270283608785161593683972,941231984270283608785161593683971,945993106194404299934416987619329,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_7_5 : List (List Triple) := [s18_7_88,s18_7_89,s18_7_40,s18_7_41,s18_7_42,s18_7_43,s18_7_90,s18_7_91,s18_7_73,s18_7_92]
private def maps18_7_5 : List Nat := [945993106194404299934416987619329,946144444359890400097436541124612,941390750075562699398449790189570,941239411910076599235430236684289,941390750075562699398449790189572,946144444359890400097436541124610,945993106194404299934416987619328,941390750075562699398449790189571,946144444359890400097436541124611,946144444359890400097436541124614,941390750075562699398449790189573,946144444359890400097436541124613,941239411910076599235430236684292,941398177715355689848718433189897,945993106194404299934416987619336,945993106194404299934416987619332,941231984270283608785161593683977,941239411910076599235430236684296,945993106194404299934416987619334,945985678554611309484148344619016,941231984270283608785161593683976,945985678554611309484148344619014,945985678554611309484148344619012,941231984270283608785161593683972,945993106194404299934416987619330,941390750075562699398449790189576,945993106194404299934416987619335,945993106194404299934416987619331,941398177715355689848718433189896,945993106194404299934416987619333,941398177715355689848718433189895,945985678554611309484148344619013,945985678554611309484148344619011,945985678554611309484148344619010,941239411910076599235430236684290,946144444359890400097436541124616,941239411910076599235430236684295,941239411910076599235430236684291,946151871999683390547705184124936,941239411910076599235430236684293,941231984270283608785161593683975,941231984270283608785161593683973,941231984270283608785161593683971,941231984270283608785161593683970,941398177715355689848718433189894,941398177715355689848718433189893,946151871999683390547705184124933,941398177715355689848718433189892,941398177715355689848718433189891,946151871999683390547705184124932,946151871999683390547705184124931,941398177715355689848718433189890,946151871999683390547705184124930,941398177715355689848718433189889,941231984270283608785161593683969,941231984270283608785161593683968]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_7_0LL : allSteps graph18_7.1 kids18_7_0 (List.take 10 (List.take 21 (starPaths graph18_7.1 s18_7_88 0xa9876543210b 8))) (List.take 10 (List.take 21 maps18_7_0)) = true := by decide +kernel
  private theorem pass18_7_0LR : allSteps graph18_7.1 kids18_7_0 (List.drop 10 (List.take 21 (starPaths graph18_7.1 s18_7_88 0xa9876543210b 8))) (List.drop 10 (List.take 21 maps18_7_0)) = true := by decide +kernel
  private theorem pass18_7_0L : allSteps graph18_7.1 kids18_7_0 (List.take 21 (starPaths graph18_7.1 s18_7_88 0xa9876543210b 8)) (List.take 21 maps18_7_0) = true := divide 10 pass18_7_0LL pass18_7_0LR
  private theorem pass18_7_0RL : allSteps graph18_7.1 kids18_7_0 (List.take 10 (List.drop 21 (starPaths graph18_7.1 s18_7_88 0xa9876543210b 8))) (List.take 10 (List.drop 21 maps18_7_0)) = true := by decide +kernel
  private theorem pass18_7_0RR : allSteps graph18_7.1 kids18_7_0 (List.drop 10 (List.drop 21 (starPaths graph18_7.1 s18_7_88 0xa9876543210b 8))) (List.drop 10 (List.drop 21 maps18_7_0)) = true := by decide +kernel
  private theorem pass18_7_0R : allSteps graph18_7.1 kids18_7_0 (List.drop 21 (starPaths graph18_7.1 s18_7_88 0xa9876543210b 8)) (List.drop 21 maps18_7_0) = true := divide 10 pass18_7_0RL pass18_7_0RR
  private theorem pass18_7_0 : allSteps graph18_7.1 kids18_7_0 (starPaths graph18_7.1 s18_7_88 0xa9876543210b 8) maps18_7_0 = true := divide 21 pass18_7_0L pass18_7_0R
  theorem branch18_7_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_7_0, Remainder graph18_7.1 B m keys) :
      Remainder graph18_7.1 s18_7_88 m keys :=
    reduce 0xa9876543210b 8 maps18_7_0 pass18_7_0 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_7_1LL : allSteps graph18_7.1 kids18_7_1 (List.take 10 (List.take 21 (starPaths graph18_7.1 s18_7_89 0xa9876543210b 8))) (List.take 10 (List.take 21 maps18_7_1)) = true := by decide +kernel
  private theorem pass18_7_1LR : allSteps graph18_7.1 kids18_7_1 (List.drop 10 (List.take 21 (starPaths graph18_7.1 s18_7_89 0xa9876543210b 8))) (List.drop 10 (List.take 21 maps18_7_1)) = true := by decide +kernel
  private theorem pass18_7_1L : allSteps graph18_7.1 kids18_7_1 (List.take 21 (starPaths graph18_7.1 s18_7_89 0xa9876543210b 8)) (List.take 21 maps18_7_1) = true := divide 10 pass18_7_1LL pass18_7_1LR
  private theorem pass18_7_1RL : allSteps graph18_7.1 kids18_7_1 (List.take 10 (List.drop 21 (starPaths graph18_7.1 s18_7_89 0xa9876543210b 8))) (List.take 10 (List.drop 21 maps18_7_1)) = true := by decide +kernel
  private theorem pass18_7_1RR : allSteps graph18_7.1 kids18_7_1 (List.drop 10 (List.drop 21 (starPaths graph18_7.1 s18_7_89 0xa9876543210b 8))) (List.drop 10 (List.drop 21 maps18_7_1)) = true := by decide +kernel
  private theorem pass18_7_1R : allSteps graph18_7.1 kids18_7_1 (List.drop 21 (starPaths graph18_7.1 s18_7_89 0xa9876543210b 8)) (List.drop 21 maps18_7_1) = true := divide 10 pass18_7_1RL pass18_7_1RR
  private theorem pass18_7_1 : allSteps graph18_7.1 kids18_7_1 (starPaths graph18_7.1 s18_7_89 0xa9876543210b 8) maps18_7_1 = true := divide 21 pass18_7_1L pass18_7_1R
  theorem branch18_7_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_7_1, Remainder graph18_7.1 B m keys) :
      Remainder graph18_7.1 s18_7_89 m keys :=
    reduce 0xa9876543210b 8 maps18_7_1 pass18_7_1 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_7_2 : allSteps graph18_7.1 kids18_7_2 (starPaths graph18_7.1 s18_7_90 0xba9876543210 8) maps18_7_2 = true := by decide +kernel
  theorem branch18_7_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_7_2, Remainder graph18_7.1 B m keys) :
      Remainder graph18_7.1 s18_7_90 m keys :=
    reduce 0xba9876543210 8 maps18_7_2 pass18_7_2 h
  private theorem pass18_7_3LL : allSteps graph18_7.1 kids18_7_3 (List.take 10 (List.take 21 (starPaths graph18_7.1 s18_7_91 0xa9876543210b 8))) (List.take 10 (List.take 21 maps18_7_3)) = true := by decide +kernel
  private theorem pass18_7_3LR : allSteps graph18_7.1 kids18_7_3 (List.drop 10 (List.take 21 (starPaths graph18_7.1 s18_7_91 0xa9876543210b 8))) (List.drop 10 (List.take 21 maps18_7_3)) = true := by decide +kernel
  private theorem pass18_7_3L : allSteps graph18_7.1 kids18_7_3 (List.take 21 (starPaths graph18_7.1 s18_7_91 0xa9876543210b 8)) (List.take 21 maps18_7_3) = true := divide 10 pass18_7_3LL pass18_7_3LR
  private theorem pass18_7_3RL : allSteps graph18_7.1 kids18_7_3 (List.take 11 (List.drop 21 (starPaths graph18_7.1 s18_7_91 0xa9876543210b 8))) (List.take 11 (List.drop 21 maps18_7_3)) = true := by decide +kernel
  private theorem pass18_7_3RR : allSteps graph18_7.1 kids18_7_3 (List.drop 11 (List.drop 21 (starPaths graph18_7.1 s18_7_91 0xa9876543210b 8))) (List.drop 11 (List.drop 21 maps18_7_3)) = true := by decide +kernel
  private theorem pass18_7_3R : allSteps graph18_7.1 kids18_7_3 (List.drop 21 (starPaths graph18_7.1 s18_7_91 0xa9876543210b 8)) (List.drop 21 maps18_7_3) = true := divide 11 pass18_7_3RL pass18_7_3RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_7_3 : allSteps graph18_7.1 kids18_7_3 (starPaths graph18_7.1 s18_7_91 0xa9876543210b 8) maps18_7_3 = true := divide 21 pass18_7_3L pass18_7_3R
  theorem branch18_7_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_7_3, Remainder graph18_7.1 B m keys) :
      Remainder graph18_7.1 s18_7_91 m keys :=
    reduce 0xa9876543210b 8 maps18_7_3 pass18_7_3 h
  private theorem pass18_7_4LL : allSteps graph18_7.1 kids18_7_4 (List.take 10 (List.take 20 (starPaths graph18_7.1 s18_7_92 0xa9876543210b 8))) (List.take 10 (List.take 20 maps18_7_4)) = true := by decide +kernel
  private theorem pass18_7_4LR : allSteps graph18_7.1 kids18_7_4 (List.drop 10 (List.take 20 (starPaths graph18_7.1 s18_7_92 0xa9876543210b 8))) (List.drop 10 (List.take 20 maps18_7_4)) = true := by decide +kernel
  private theorem pass18_7_4L : allSteps graph18_7.1 kids18_7_4 (List.take 20 (starPaths graph18_7.1 s18_7_92 0xa9876543210b 8)) (List.take 20 maps18_7_4) = true := divide 10 pass18_7_4LL pass18_7_4LR
  private theorem pass18_7_4RL : allSteps graph18_7.1 kids18_7_4 (List.take 10 (List.drop 20 (starPaths graph18_7.1 s18_7_92 0xa9876543210b 8))) (List.take 10 (List.drop 20 maps18_7_4)) = true := by decide +kernel
  private theorem pass18_7_4RR : allSteps graph18_7.1 kids18_7_4 (List.drop 10 (List.drop 20 (starPaths graph18_7.1 s18_7_92 0xa9876543210b 8))) (List.drop 10 (List.drop 20 maps18_7_4)) = true := by decide +kernel
  private theorem pass18_7_4R : allSteps graph18_7.1 kids18_7_4 (List.drop 20 (starPaths graph18_7.1 s18_7_92 0xa9876543210b 8)) (List.drop 20 maps18_7_4) = true := divide 10 pass18_7_4RL pass18_7_4RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_7_4 : allSteps graph18_7.1 kids18_7_4 (starPaths graph18_7.1 s18_7_92 0xa9876543210b 8) maps18_7_4 = true := divide 20 pass18_7_4L pass18_7_4R
  theorem branch18_7_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_7_4, Remainder graph18_7.1 B m keys) :
      Remainder graph18_7.1 s18_7_92 m keys :=
    reduce 0xa9876543210b 8 maps18_7_4 pass18_7_4 h
  private theorem pass18_7_5LL : allSteps graph18_7.1 kids18_7_5 (List.take 14 (List.take 28 (starPaths graph18_7.1 s18_7_93 0xba9876542103 8))) (List.take 14 (List.take 28 maps18_7_5)) = true := by decide +kernel
  private theorem pass18_7_5LR : allSteps graph18_7.1 kids18_7_5 (List.drop 14 (List.take 28 (starPaths graph18_7.1 s18_7_93 0xba9876542103 8))) (List.drop 14 (List.take 28 maps18_7_5)) = true := by decide +kernel
  private theorem pass18_7_5L : allSteps graph18_7.1 kids18_7_5 (List.take 28 (starPaths graph18_7.1 s18_7_93 0xba9876542103 8)) (List.take 28 maps18_7_5) = true := divide 14 pass18_7_5LL pass18_7_5LR
  private theorem pass18_7_5RL : allSteps graph18_7.1 kids18_7_5 (List.take 14 (List.drop 28 (starPaths graph18_7.1 s18_7_93 0xba9876542103 8))) (List.take 14 (List.drop 28 maps18_7_5)) = true := by decide +kernel
  private theorem pass18_7_5RR : allSteps graph18_7.1 kids18_7_5 (List.drop 14 (List.drop 28 (starPaths graph18_7.1 s18_7_93 0xba9876542103 8))) (List.drop 14 (List.drop 28 maps18_7_5)) = true := by decide +kernel
  private theorem pass18_7_5R : allSteps graph18_7.1 kids18_7_5 (List.drop 28 (starPaths graph18_7.1 s18_7_93 0xba9876542103 8)) (List.drop 28 maps18_7_5) = true := divide 14 pass18_7_5RL pass18_7_5RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_7_5 : allSteps graph18_7.1 kids18_7_5 (starPaths graph18_7.1 s18_7_93 0xba9876542103 8) maps18_7_5 = true := divide 28 pass18_7_5L pass18_7_5R
  theorem branch18_7_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_7_5, Remainder graph18_7.1 B m keys) :
      Remainder graph18_7.1 s18_7_93 m keys :=
    reduce 0xba9876542103 8 maps18_7_5 pass18_7_5 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_7 : List Nat := [0x78969b56847b46a3573482ab26725918a15b13612407a045023019,0x78969b5674ab46835834727b26a25918a15b13612407a045023019,0x7896ab59b56846735734827b26924a18a14b13612507a045023019,0x78959b56847b46a3673482ab26925718a16b13512407a045023019,0x78957b5694ab46836735829b26a24718a16b13412507a045023019,0x7896ab57b56946835834729b26724a18a14b13612507a045023019,0x7ab68a67959b47835834625624b23718916b14512a05704a029013,0x78a6ab67959b45836834727b24623518915614b12a05704a029013,0x78a6ab67959b46835834727b24523618915614b12a05704a029013,0x7896ab59b56847b36734827a24623518a16914512b05704a029013,0x7896ab59b47b46836735827a25623418a16914512b05704a029013,0x78968a59b47b45636735827a26b2341ab16914812505704a029013,0x78968a67b59b45635834727a24b2361ab16914812505704a029013,0x78968a59b47b45636734827a26b2351ab16915812405704a029013,0x79b68a58946745b37835627a26b2341ab16914812505704a029013,0x79b68a58956b46737834527a24b2361ab16914812505704a029013,0x79b78a6ab58946736834525624b23716915b14812a05704a029013,0x79b67a58947846b3683452ab25623718a16915b12405704a029013,0x79b67a58956b4783683452ab24623718a16914b12505704a029013,0x67958956b4ab47836835727b26a23419b18a14612507a045029013,0x7896ab59b56746835834727b24a23618a16914b12507a045029013,0x7896ab59b56846735734827b24a23618a16914b12507a045029013,0x79b58956b47846a3683572ab26723418a16914b12507a045029013,0x78967b59b56846a3573482ab24723618a16914b12507a045029013,0x67959b57848a46b36834727b26a2351ab18915612407a045029013,0x78959b56748a46b36834727b26a2351ab16915812407a045029013,0x6ab67959b57848a36834727b24623518915614b12a07a045029013,0x7896ab59b48a46736835727b25623416915814b12a07a045029013,0x7896ab59b56748a36834727b24623516915814b12a07a045029013,0x68a67958957b4ab37834626b24723519b15614812a07a045029013,0x79b68a5894ab46737835626b25723416915b14812a07a045029013,0x79b68a5895674ab37834626b24723516915b14812a07a045029013,0x79b6ab57848a46736834526925b23718915614b12a07a059024013,0x79b57856b48a4673682ab26924523718916a14b13507a059034012,0x79b57856b48a4673683452ab26923718916a14b12507a059024013,0x79b68a57856b46734827a26924b2351ab18914513605904a037012,0x79b68a5784ab46735634826925b23718916b14512a07a059024013,0x79b68a56747846b35826925b24a2371ab18914513607a059034012,0x79b68a56747846b35827a26925b2341ab18914513605904a037012,0x79b68a5674ab47835834626925b23718916b14512a07a059024013,0x79b68a56746b4583782ab26924723518915b14a13607a059034012,0x79b78a56746b4583682ab26924723518916a15b13405904a037012,0x78a69b56747b4583682ab27924623518916a15b13405904a037012,0x78a69b56747b4683582ab27924523618916a15b13405904a037012,0x78a69b56747b46835827926a25b2341ab18914513605904a037012,0x78a69b57b46745836827926a24b2351ab18915613405904a037012,0x78a69b57b56846734827926a24b2351ab18914513605904a037012,0x69b68a56747b4583782ab27924623518915b14a13607a059034012,0x69b68a56747b45837827925b24a2361ab18914613507a059034012,0x69b57b56848a46737827926a24b2351ab18914513607a059034012,0x69b57b56848a4673782ab27924523618916a14b13507a059034012,0x69b57b56848a4673783452ab27923618916a14b12507a059024013,0x6ab67956848a47b37834529b25723618915b14612a07a059024013,0x6ab67957848a47b36834529b25623718915b14612a07a059024013,0x68a67956b47b45837829b25724a2361ab18914613507a059034012,0x67957856b48a47b36829b26a2452371ab18914613507a059034012,0x78a67956b47b46835829b26a2572341ab18914513605904a037012,0x68a67957856b47b34829b27a2462351ab18914513605904a037012,0x67957856b48a47b36834529b26a2371ab18914612507a059024013,0x68a67957b4ab47835834629b25623718916b14512a07a059024013,0x78a67957b46b45836829b26a2472351ab18915613405904a037012,0x78a67957b56846b34829b26a2472351ab18914513605904a037012,0x67957b56848a46b37829b26a2472351ab18914513607a059034012,0x68a67957b47846b35829b25624a2371ab18914513607a059034012,0x68a67957b47846b35829b27a2562341ab18914513605904a037012,0x68a67957b47846b35829b27a2452361ab18915613405904a037012,0x79b6895674ab47835834626a25b23718a16b14512907a059024013,0x79b6895784ab46735634826a25b23718a16b14512907a059024013,0x79b68956b48a4573783462ab26723516a15814b12907a059024013,0x79b68956b48a4673783452ab25723616a15814b12907a059024013,0x68967a57b47846b3582ab27924523619b18a15613405904a037012,0x6ab68956747b45837827925b24a23619b18a14613507a059034012,0x68957856b47b46a3673482ab27923519b18a14512607a059024013,0x68957856b48a47b3672ab27924623519b16a14513807a059034012,0x6ab68956748a47b37834527925b23619b15814612a07a059024013,0x78969b56748a45b36834727b26a2351ab15814612907a059024013,0x78969b5674ab45836834727b26a23518a15b14612907a059024013,0x78969b5684ab45736734827b26a23518a15b14612907a059024013,0x78969b56748a47b36834526a25b2371ab15814612907a059024013,0x78969b57b46a4583683472ab26723518a15614b12907a059024013,0x78969b57b48a4563683472ab26723516a15814b12907a059024013,0x78969b57b48a4673683452ab25623716a15814b12907a059024013,0x78969b5674ab46835834727b26a24518a15b13612907a059023014,0x78969b56847b46a3573482ab26724518a15b13612907a059023014,0x78969b5684ab46735734827b26a24518a15b13612907a059023014,0x7896ab57b46745836829b25624a23718a16914b13507a059034012,0x7896ab57b48a45636834729b26723516915814b12a07a059024013,0x7896ab57b48a46736834529b25623716915814b12a07a059024013,0x78968a67b4ab45635834729b25723616915b14812a07a059024013,0x78968a67b4ab45735834629b25623716915b14812a07a059024013,0x7896ab56747b45836829b27a24623518a16915b13405904a037012,0x7ab78956746b45836829b26a24723518a16915b13405904a037012,0x7896ab56747b46835829b27a24523618a16915b13405904a037012,0x78957b56848a46b36729b26a2472351ab16914513807a059034012,0x7896ab56747b45836826925b24a23719b18a14613507a059034012,0x7896ab56747b46835826925b24a23719b18a14513607a059034012,0x78967a57b46b4583682ab26924723519b18a15613405904a037012,0x7896ab57b46745836827a26924b23519b18a15613405904a037012,0x7896ab56748a45b36834727b26923519b15814612a07a059024013,0x7896ab56748a47b36834526925b23719b15814612a07a059024013,0x78957b56848a46b3672ab26924723519b16a14513807a059034012,0x78968a56b4ab45736734827b26923519b15814612a07a059024013,0x78968a67b4ab45735634826925b23719b15814612a07a059024013,0x78968a57b46b4583672ab26924723519b15614a13807a059034012,0x78968a67b4ab45735834626925b23719b15614812a07a059024013]
theorem sub18_7 : reps18_7 ⊆ reps18_7 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_7_0 : Remainder graph18_7.1 s18_7_0 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x4,x11,x13,x14,x15,x22] [] sub18_7 (by decide +kernel)
  theorem end18_7_1 : Remainder graph18_7.1 s18_7_1 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x4,x11,x13,x14,x15,x22,x25,x40,x41,x45,x47,x51,x52,x56] [941390750075562699398449790189637, 941239411910076599235430236684362] sub18_7 (by decide +kernel)
  theorem end18_7_2 : Remainder graph18_7.1 s18_7_2 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x14,x15,x23,x27] [] sub18_7 (by decide +kernel)
  theorem end18_7_3 : Remainder graph18_7.1 s18_7_3 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x13,x14,x15,x22] [] sub18_7 (by decide +kernel)
  theorem end18_7_4 : Remainder graph18_7.1 s18_7_4 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x13,x14,x15,x22,x25,x40,x41,x45,x46,x47,x51,x52] [246131291748332949271901712580622, 945993106194404299934416987619343] sub18_7 (by decide +kernel)
  theorem end18_7_5 : Remainder graph18_7.1 s18_7_5 18 reps18_7 :=
    close reps18_7 [x3,x0,x1,x4,x8,x11] [] sub18_7 (by decide +kernel)
  theorem end18_7_6 : Remainder graph18_7.1 s18_7_6 18 reps18_7 :=
    close reps18_7 [x3,x0,x1,x4,x8,x11,x13,x14,x15,x23] [] sub18_7 (by decide +kernel)
  theorem end18_7_7 : Remainder graph18_7.1 s18_7_7 18 reps18_7 :=
    close reps18_7 [x3,x0,x1,x4,x8,x11,x13,x14,x15,x25] [] sub18_7 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_7_8 : Remainder graph18_7.1 s18_7_8 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x14,x18] [] sub18_7 (by decide +kernel)
  theorem end18_7_9 : Remainder graph18_7.1 s18_7_9 18 reps18_7 :=
    close reps18_7 [x3,x0,x1,x4,x8] [] sub18_7 (by decide +kernel)
  theorem end18_7_10 : Remainder graph18_7.1 s18_7_10 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x13,x15,x18,x23,x25,x39,x41,x45,x47,x51,x56] [945993106194404299934416987619380, 941239411910076599235430236684339] sub18_7 (by decide +kernel)
  theorem end18_7_11 : Remainder graph18_7.1 s18_7_11 18 reps18_7 :=
    close reps18_7 [x3,x0,x1,x4,x8,x11] [] sub18_7 (by decide +kernel)
  theorem end18_7_12 : Remainder graph18_7.1 s18_7_12 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x13,x15,x18,x22] [] sub18_7 (by decide +kernel)
  theorem end18_7_13 : Remainder graph18_7.1 s18_7_13 18 reps18_7 :=
    close reps18_7 [x3,x0,x1,x4,x8] [] sub18_7 (by decide +kernel)
  theorem end18_7_14 : Remainder graph18_7.1 s18_7_14 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x4,x11,x13,x14,x15,x22] [] sub18_7 (by decide +kernel)
  theorem end18_7_15 : Remainder graph18_7.1 s18_7_15 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x13,x14] [] sub18_7 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_7_16 : Remainder graph18_7.1 s18_7_16 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x13,x14,x15,x22] [] sub18_7 (by decide +kernel)
  theorem end18_7_17 : Remainder graph18_7.1 s18_7_17 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x14,x15,x25,x38,x41,x45,x46,x51,x52,x56] [941239411910076599235430236684317, 941390750075562699398449790189598] sub18_7 (by decide +kernel)
  theorem end18_7_18 : Remainder graph18_7.1 s18_7_18 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x13,x14,x15,x22,x25,x40,x41,x45,x46,x47,x51,x52] [246131291748332949271901712580623, 945993106194404299934416987619342] sub18_7 (by decide +kernel)
  theorem end18_7_19 : Remainder graph18_7.1 s18_7_19 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x13] [] sub18_7 (by decide +kernel)
  theorem end18_7_20 : Remainder graph18_7.1 s18_7_20 18 reps18_7 :=
    close reps18_7 [x9,x0,x1,x3,x4,x11,x13,x14,x15,x24,x38,x40,x52,x56] [246104134437987733030878484267046] sub18_7 (by decide +kernel)
  theorem end18_7_21 : Remainder graph18_7.1 s18_7_21 18 reps18_7 :=
    close reps18_7 [x9,x0,x1,x3,x4,x11,x13,x14,x15,x24,x25,x27] [] sub18_7 (by decide +kernel)
  theorem end18_7_22 : Remainder graph18_7.1 s18_7_22 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x4,x11,x13,x14,x15,x22,x24,x25,x38,x41,x46,x51,x52,x56] [284133634310947320926435830284323, 946144444359890400097436541124676] sub18_7 (by decide +kernel)
  theorem end18_7_23 : Remainder graph18_7.1 s18_7_23 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x13,x15,x24] [] sub18_7 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_7_24 : Remainder graph18_7.1 s18_7_24 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x4,x11,x13,x14,x27] [] sub18_7 (by decide +kernel)
  theorem end18_7_25 : Remainder graph18_7.1 s18_7_25 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x13,x14,x15] [] sub18_7 (by decide +kernel)
  theorem end18_7_26 : Remainder graph18_7.1 s18_7_26 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x4,x11,x14,x25,x40,x47,x51,x52] [946144444359890400097436541124639] sub18_7 (by decide +kernel)
  theorem end18_7_27 : Remainder graph18_7.1 s18_7_27 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x13,x15,x25] [] sub18_7 (by decide +kernel)
  theorem end18_7_28 : Remainder graph18_7.1 s18_7_28 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x4,x11,x13,x14,x15] [] sub18_7 (by decide +kernel)
  theorem end18_7_29 : Remainder graph18_7.1 s18_7_29 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x4,x11,x13,x14,x15,x24,x25,x27] [] sub18_7 (by decide +kernel)
  theorem end18_7_30 : Remainder graph18_7.1 s18_7_30 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x14,x18] [] sub18_7 (by decide +kernel)
  theorem end18_7_31 : Remainder graph18_7.1 s18_7_31 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x4,x11,x14] [] sub18_7 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_7_32 : Remainder graph18_7.1 s18_7_32 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x14] [] sub18_7 (by decide +kernel)
  theorem end18_7_33 : Remainder graph18_7.1 s18_7_33 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x13,x15] [] sub18_7 (by decide +kernel)
  theorem end18_7_34 : Remainder graph18_7.1 s18_7_34 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x13,x15,x18,x24] [] sub18_7 (by decide +kernel)
  theorem end18_7_35 : Remainder graph18_7.1 s18_7_35 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x13,x15,x18,x22] [] sub18_7 (by decide +kernel)
  theorem end18_7_36 : Remainder graph18_7.1 s18_7_36 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x11,x14,x18] [] sub18_7 (by decide +kernel)
  theorem end18_7_37 : Remainder graph18_7.1 s18_7_37 18 reps18_7 :=
    close reps18_7 [x9,x0,x1,x3,x4,x11,x14,x18,x22,x24,x38,x40,x41,x45,x51,x52,x56] [246104134437987733030878484267045, 284160791621292537167459058597925] sub18_7 (by decide +kernel)
  theorem end18_7_38 : Remainder graph18_7.1 s18_7_38 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x4,x11,x14,x18] [] sub18_7 (by decide +kernel)
  theorem end18_7_39 : Remainder graph18_7.1 s18_7_39 18 reps18_7 :=
    close reps18_7 [x4,x0,x1,x3,x8,x13] [] sub18_7 (by decide +kernel)
end
private def u18_7_40x0 := Classify.Keys.row 5 0x037136235348015
private def u18_7_40x1 := Classify.Keys.row 5 0x037136235348045
private def u18_7_40x1x0 := Classify.Keys.row 6 0x037136235348045019
private def u18_7_40x1x1 := Classify.Keys.row 6 0x037136235348045029
private def u18_7_40x2 := Classify.Keys.row 5 0x037136235348059
private def u18_7_40x2x0 := Classify.Keys.row 6 0x037136235348059012
private def u18_7_40x2x1 := Classify.Keys.row 6 0x037136235348059014
private def u18_7_40x2x2 := Classify.Keys.row 6 0x03713623534805901a
private def u18_7_41x0 := Classify.Keys.row 5 0x037135236348025
private def u18_7_41x1 := Classify.Keys.row 5 0x037135236348045
private def u18_7_41x1x0 := Classify.Keys.row 6 0x037135236348045019
private def u18_7_41x1x1 := Classify.Keys.row 6 0x037135236348045029
private def u18_7_41x2 := Classify.Keys.row 5 0x037135236348059
private def u18_7_42x0 := Classify.Keys.row 5 0x037135234368014
private def u18_7_42x1 := Classify.Keys.row 5 0x037135234368045
private def u18_7_42x1x0 := Classify.Keys.row 6 0x037135234368045019
private def u18_7_42x1x1 := Classify.Keys.row 6 0x037135234368045029
private def u18_7_42x2 := Classify.Keys.row 5 0x03713523436804a
private def u18_7_43x0 := Classify.Keys.row 5 0x037123348356019
private def u18_7_43x0x0 := Classify.Keys.row 6 0x037123348356019025
private def u18_7_43x0x1 := Classify.Keys.row 6 0x037123348356019045
private def u18_7_43x1 := Classify.Keys.row 5 0x037123348356029
private def u18_7_43x2 := Classify.Keys.row 5 0x037123348356059
private def u18_7_73x0 := Classify.Keys.row 5 0x035134237368012
private def u18_7_73x1 := Classify.Keys.row 5 0x035134237368019
private def u18_7_73x2 := Classify.Keys.row 5 0x03513423736801a
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_7_40x0 : Remainder graph18_7.1 u18_7_40x0 18 reps18_7 :=
    close reps18_7 [x8,x3,x17,x11,x13,x18,x19,x47,x38,x45,x46,x48,x52,x56,x22,x24,x25,x28,x39,x40,x51,x53,x54,x57,x58] [246131291748332949271901712580630, 284153363981499546717190415597639, 246131291748332949271901712580626, 284153363981499546717190415597642, 946144444359890400097436541124617, 946144444359890400097436541124621] sub18_7 (by decide +kernel)
  private theorem end18_7_40x1x0 : Remainder graph18_7.1 u18_7_40x1x0 18 reps18_7 :=
    close reps18_7 [x1,x13,x14,x17,x11,x19,x22,x39,x40,x43,x47,x48,x45,x46,x60,x52,x56,x27,x24,x25,x54,x58] [284133634310947320926435830284337, 246131291748332949271901712580642, 246104134437987733030878484267069, 246104134437987733030878484267068, 246131291748332949271901712580641, 246111562077780723481147127267419] sub18_7 (by decide +kernel)
  private theorem end18_7_40x1x1 : Remainder graph18_7.1 u18_7_40x1x1 18 reps18_7 :=
    close reps18_7 [x0,x22,x11,x24,x25,x28,x13,x39,x40,x43,x47,x48,x14,x45,x46,x60,x17,x52,x56,x18,x53,x57] [284133634310947320926435830284334, 284153363981499546717190415597663, 246104134437987733030878484267070, 246104134437987733030878484267101, 284133634310947320926435830284333, 284153363981499546717190415597662, 284160791621292537167459058597920, 284153363981499546717190415597667] sub18_7 (by decide +kernel)
  private theorem end18_7_40x1 : Remainder graph18_7.1 u18_7_40x1 18 reps18_7 := by
    apply split_at [x8]
    have h : ends graph18_7.1 u18_7_40x1 [x8] = [u18_7_40x1x0,u18_7_40x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_7_40x1x0,List.forall_mem_cons.mpr ⟨end18_7_40x1x1,(by simp)⟩⟩
  private theorem end18_7_40x2x0 : Remainder graph18_7.1 u18_7_40x2x0 18 reps18_7 :=
    close reps18_7 [x3,x14,x17,x18,x13,x19,x27,x22,x24,x25,x28,x47,x45,x46,x60,x52,x56,x53,x57,x39,x40,x51,x54,x58] [946151871999683390547705184124963, 946151871999683390547705184124974, 946151871999683390547705184124985, 946151871999683390547705184124989, 941398177715355689848718433189944, 941398177715355689848718433189932, 941398177715355689848718433189952, 941398177715355689848718433189926] sub18_7 (by decide +kernel)
  private theorem end18_7_40x2x1 : Remainder graph18_7.1 u18_7_40x2x1 18 reps18_7 :=
    close reps18_7 [x1,x14,x17,x18,x11,x19,x38,x22,x39,x40,x43,x47,x45,x46,x60,x52,x56,x53,x57,x24,x25,x51,x54,x58] [246104134437987733030878484267072, 246131291748332949271901712580676, 246104134437987733030878484267073, 246131291748332949271901712580677, 941390750075562699398449790189579, 246123864108539958821633069580361, 941390750075562699398449790189578, 246123864108539958821633069580360] sub18_7 (by decide +kernel)
  private theorem end18_7_40x2x2 : Remainder graph18_7.1 u18_7_40x2x2 18 reps18_7 :=
    close reps18_7 [x1,x14,x17,x18,x11,x13,x47,x38,x45,x46,x60,x61,x27,x53,x57,x28,x43,x24,x39] [946144444359890400097436541124685, 946144444359890400097436541124709, 246104134437987733030878484267071, 946144444359890400097436541124680] sub18_7 (by decide +kernel)
  private theorem end18_7_40x2 : Remainder graph18_7.1 u18_7_40x2 18 reps18_7 := by
    apply split_at [x0]
    have h : ends graph18_7.1 u18_7_40x2 [x0] = [u18_7_40x2x0,u18_7_40x2x1,u18_7_40x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_7_40x2x0,List.forall_mem_cons.mpr ⟨end18_7_40x2x1,List.forall_mem_cons.mpr ⟨end18_7_40x2x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_7_40 : Remainder graph18_7.1 s18_7_40 18 reps18_7 := by
    apply split_at [x4]
    have h : ends graph18_7.1 s18_7_40 [x4] = [u18_7_40x0,u18_7_40x1,u18_7_40x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_7_40x0,List.forall_mem_cons.mpr ⟨end18_7_40x1,List.forall_mem_cons.mpr ⟨end18_7_40x2,(by simp)⟩⟩⟩
  private theorem end18_7_41x0 : Remainder graph18_7.1 u18_7_41x0 18 reps18_7 :=
    close reps18_7 [x8,x3,x11,x22,x25,x27,x28,x47,x38,x45,x46,x48,x17,x52,x56,x60,x13,x15,x19,x40,x51,x54] [941390750075562699398449790189656, 945993106194404299934416987619378] sub18_7 (by decide +kernel)
  private theorem end18_7_41x1x0 : Remainder graph18_7.1 u18_7_41x1x0 18 reps18_7 :=
    close reps18_7 [x1,x13,x17,x11,x15,x19,x22,x39,x40,x43,x47,x48,x23,x45,x46,x60,x52,x56,x27,x53,x57,x51] [945993106194404299934416987619376, 945993106194404299934416987619382, 941390750075562699398449790189588, 284133634310947320926435830284363] sub18_7 (by decide +kernel)
  private theorem end18_7_41x1x1 : Remainder graph18_7.1 u18_7_41x1x1 18 reps18_7 :=
    close reps18_7 [x0,x22,x23,x11,x25,x28,x13,x39,x40,x43,x47,x48,x45,x60,x17,x52,x56,x18,x53,x57,x15,x54] [946144444359890400097436541124631, 945993106194404299934416987619399, 284153363981499546717190415597666, 946144444359890400097436541124629] sub18_7 (by decide +kernel)
  private theorem end18_7_41x1 : Remainder graph18_7.1 u18_7_41x1 18 reps18_7 := by
    apply split_at [x8]
    have h : ends graph18_7.1 u18_7_41x1 [x8] = [u18_7_41x1x0,u18_7_41x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_7_41x1x0,List.forall_mem_cons.mpr ⟨end18_7_41x1x1,(by simp)⟩⟩
  private theorem end18_7_41x2 : Remainder graph18_7.1 u18_7_41x2 18 reps18_7 :=
    close reps18_7 [x47,x0,x1,x3,x23,x38,x45,x46,x60,x17,x52,x56,x18,x27,x53,x57,x11,x13,x15,x19,x22,x25,x28,x39,x40,x43,x51,x54] [941398177715355689848718433189980, 941398177715355689848718433189931, 941390750075562699398449790189576, 941398177715355689848718433189958, 941398177715355689848718433189953, 941390750075562699398449790189580] sub18_7 (by decide +kernel)
  theorem end18_7_41 : Remainder graph18_7.1 s18_7_41 18 reps18_7 := by
    apply split_at [x4]
    have h : ends graph18_7.1 s18_7_41 [x4] = [u18_7_41x0,u18_7_41x1,u18_7_41x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_7_41x0,List.forall_mem_cons.mpr ⟨end18_7_41x1,List.forall_mem_cons.mpr ⟨end18_7_41x2,(by simp)⟩⟩⟩
  private theorem end18_7_42x0 : Remainder graph18_7.1 u18_7_42x0 18 reps18_7 :=
    close reps18_7 [x9,x4,x17,x11,x15,x18,x19,x41,x38,x39,x40,x43,x47,x56,x23,x24,x25,x27,x45,x46,x51,x53,x57,x58] [246131291748332949271901712580674, 246131291748332949271901712580675, 246111562077780723481147127267334, 941390750075562699398449790189575, 284153363981499546717190415597587, 246104134437987733030878484267020] sub18_7 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_7_42x1x0 : Remainder graph18_7.1 u18_7_42x1x0 18 reps18_7 :=
    close reps18_7 [x1,x13,x17,x11,x15,x19,x41,x39,x40,x43,x47,x48,x23,x45,x46,x60,x56,x27,x53,x57,x51,x58] [941390750075562699398449790189596, 941390750075562699398449790189593, 246131291748332949271901712580647, 246131291748332949271901712580644, 941390750075562699398449790189594, 941390750075562699398449790189592, 246123864108539958821633069580392, 246123864108539958821633069580390] sub18_7 (by decide +kernel)
  private theorem end18_7_42x1x1 : Remainder graph18_7.1 u18_7_42x1x1 18 reps18_7 :=
    close reps18_7 [x0,x23,x11,x24,x25,x28,x41,x13,x39,x40,x43,x47,x48,x45,x46,x60,x17,x56,x18,x53,x57,x54] [946144444359890400097436541124635, 946144444359890400097436541124630, 946144444359890400097436541124627, 284153363981499546717190415597669] sub18_7 (by decide +kernel)
  private theorem end18_7_42x1 : Remainder graph18_7.1 u18_7_42x1 18 reps18_7 := by
    apply split_at [x8]
    have h : ends graph18_7.1 u18_7_42x1 [x8] = [u18_7_42x1x0,u18_7_42x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_7_42x1x0,List.forall_mem_cons.mpr ⟨end18_7_42x1x1,(by simp)⟩⟩
  private theorem end18_7_42x2 : Remainder graph18_7.1 u18_7_42x2 18 reps18_7 :=
    close reps18_7 [x0,x1,x4,x41,x13,x38,x39,x40,x61,x17,x47,x56,x19,x28,x54,x58,x11,x15,x18,x23,x24,x25,x27,x45,x46,x48,x51,x53,x57] [941398177715355689848718433189933, 941398177715355689848718433189948, 941398177715355689848718433189984, 941398177715355689848718433189985, 941398177715355689848718433189929, 941398177715355689848718433189930, 941398177715355689848718433189978, 941398177715355689848718433189979, 941390750075562699398449790189644, 941390750075562699398449790189647, 941390750075562699398449790189666, 941390750075562699398449790189643, 941390750075562699398449790189648, 941390750075562699398449790189654] sub18_7 (by decide +kernel)
  theorem end18_7_42 : Remainder graph18_7.1 s18_7_42 18 reps18_7 := by
    apply split_at [x3]
    have h : ends graph18_7.1 s18_7_42 [x3] = [u18_7_42x0,u18_7_42x1,u18_7_42x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_7_42x0,List.forall_mem_cons.mpr ⟨end18_7_42x1,List.forall_mem_cons.mpr ⟨end18_7_42x2,(by simp)⟩⟩⟩
  private theorem end18_7_43x0x0 : Remainder graph18_7.1 u18_7_43x0x0 18 reps18_7 :=
    close reps18_7 [x3,x14,x17,x13,x15,x19,x27,x22,x24,x25,x28,x47,x48,x38,x46,x60,x52,x56,x53,x57,x39,x40,x51,x54,x58] [945993106194404299934416987619390, 945993106194404299934416987619377, 941390750075562699398449790189657, 941390750075562699398449790189672, 941390750075562699398449790189634, 941390750075562699398449790189607, 284133634310947320926435830284336, 941390750075562699398449790189627, 945985678554611309484148344619108, 945985678554611309484148344619101] sub18_7 (by decide +kernel)
  private theorem end18_7_43x0x1 : Remainder graph18_7.1 u18_7_43x0x1 18 reps18_7 :=
    close reps18_7 [x1,x13,x14,x17,x15,x19,x22,x39,x40,x43,x47,x48,x23,x46,x60,x52,x56,x27,x53,x57,x24,x51,x54,x58] [246104134437987733030878484267064, 246123864108539958821633069580384, 284133634310947320926435830284366, 246123864108539958821633069580388, 945985678554611309484148344619111, 246131291748332949271901712580649, 945993106194404299934416987619375, 945993106194404299934416987619368] sub18_7 (by decide +kernel)
  private theorem end18_7_43x0 : Remainder graph18_7.1 u18_7_43x0 18 reps18_7 := by
    apply split_at [x4]
    have h : ends graph18_7.1 u18_7_43x0 [x4] = [u18_7_43x0x0,u18_7_43x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_7_43x0x0,List.forall_mem_cons.mpr ⟨end18_7_43x0x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_7_43x1 : Remainder graph18_7.1 u18_7_43x1 18 reps18_7 :=
    close reps18_7 [x4,x0,x3,x22,x23,x24,x25,x28,x60,x17,x47,x52,x56,x18,x48,x53,x57,x13,x15,x19,x38,x39,x40,x43,x51,x54,x58] [246131291748332949271901712580625, 945985678554611309484148344619081, 246104134437987733030878484267063, 284153363981499546717190415597665, 246104134437987733030878484267066, 284133634310947320926435830284332] sub18_7 (by decide +kernel)
  private theorem end18_7_43x2 : Remainder graph18_7.1 u18_7_43x2 18 reps18_7 :=
    close reps18_7 [x0,x1,x47,x14,x23,x38,x46,x60,x17,x52,x56,x18,x27,x53,x57,x13,x15,x19,x22,x24,x25,x28,x39,x40,x43,x51] [284160791621292537167459058597904, 246104134437987733030878484267065, 246123864108539958821633069580358, 941390750075562699398449790189574, 246104134437987733030878484267062, 946144444359890400097436541124675, 946144444359890400097436541124644, 946144444359890400097436541124710] sub18_7 (by decide +kernel)
  theorem end18_7_43 : Remainder graph18_7.1 s18_7_43 18 reps18_7 := by
    apply split_at [x8]
    have h : ends graph18_7.1 s18_7_43 [x8] = [u18_7_43x0,u18_7_43x1,u18_7_43x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_7_43x0,List.forall_mem_cons.mpr ⟨end18_7_43x1,List.forall_mem_cons.mpr ⟨end18_7_43x2,(by simp)⟩⟩⟩
  theorem end18_7_44 : Remainder graph18_7.1 s18_7_44 18 reps18_7 :=
    close reps18_7 [x47,x13,x14,x17,x18,x23,x27,x28,x41,x43,x39,x40,x45,x46,x60,x53,x57,x54,x58] [946144444359890400097436541124642, 946144444359890400097436541124640, 946144444359890400097436541124661, 946144444359890400097436541124666, 946144444359890400097436541124689, 946144444359890400097436541124695, 946144444359890400097436541124707, 946144444359890400097436541124686] sub18_7 (by decide +kernel)
  theorem end18_7_45 : Remainder graph18_7.1 s18_7_45 18 reps18_7 :=
    close reps18_7 [x41,x13,x17,x18,x19,x22,x23,x28,x39,x40,x47,x48,x45,x46,x60,x61,x53,x57,x54,x58] [246131291748332949271901712580638, 246131291748332949271901712580639, 946144444359890400097436541124626, 946144444359890400097436541124625, 946144444359890400097436541124624, 246123864108539958821633069580317, 284133634310947320926435830284301, 284133634310947320926435830284299] sub18_7 (by decide +kernel)
  theorem end18_7_46 : Remainder graph18_7.1 s18_7_46 18 reps18_7 :=
    close reps18_7 [x6,x0,x1,x3,x11,x13,x17,x22,x23,x38] [] sub18_7 (by decide +kernel)
  theorem end18_7_47 : Remainder graph18_7.1 s18_7_47 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x6,x11,x13,x14,x17,x22,x23,x38] [] sub18_7 (by decide +kernel)
  theorem end18_7_48 : Remainder graph18_7.1 s18_7_48 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x6,x11,x13,x14,x17,x22,x23,x39,x40,x45,x46,x52,x56] [284133634310947320926435830284338, 246123864108539958821633069580331] sub18_7 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_7_49 : Remainder graph18_7.1 s18_7_49 18 reps18_7 :=
    close reps18_7 [x6,x0,x1,x3,x11,x13,x14,x17,x22,x38,x39,x45,x46,x51,x52,x56] [246131291748332949271901712580689, 246111562077780723481147127267381] sub18_7 (by decide +kernel)
  theorem end18_7_50 : Remainder graph18_7.1 s18_7_50 18 reps18_7 :=
    close reps18_7 [x6,x0,x1,x3,x8,x11,x13,x14,x17,x22,x23,x39,x45,x46,x52,x56] [246131291748332949271901712580659, 246111562077780723481147127267380] sub18_7 (by decide +kernel)
  theorem end18_7_51 : Remainder graph18_7.1 s18_7_51 18 reps18_7 :=
    close reps18_7 [x6,x0,x1,x3,x11,x13,x14,x17,x22,x27,x38] [] sub18_7 (by decide +kernel)
  theorem end18_7_52 : Remainder graph18_7.1 s18_7_52 18 reps18_7 :=
    close reps18_7 [x6,x0,x1,x3,x8,x11,x14,x24,x38] [] sub18_7 (by decide +kernel)
  theorem end18_7_53 : Remainder graph18_7.1 s18_7_53 18 reps18_7 :=
    close reps18_7 [x13,x0,x1,x3,x6,x8,x11,x14,x17,x23,x24,x27,x38,x39,x40,x45,x46,x52,x56] [246123864108539958821633069580330, 246131291748332949271901712580687, 246131291748332949271901712580688] sub18_7 (by decide +kernel)
  theorem end18_7_54 : Remainder graph18_7.1 s18_7_54 18 reps18_7 :=
    close reps18_7 [x13,x0,x1,x3,x6,x8,x11,x14,x17,x23,x24,x27,x38,x39,x40,x45,x56] [941398177715355689848718433189983] sub18_7 (by decide +kernel)
  theorem end18_7_55 : Remainder graph18_7.1 s18_7_55 18 reps18_7 :=
    close reps18_7 [x6,x0,x1,x3,x8,x11,x13,x17,x24,x38,x39] [] sub18_7 (by decide +kernel)
  theorem end18_7_56 : Remainder graph18_7.1 s18_7_56 18 reps18_7 :=
    close reps18_7 [x6,x0,x1,x3,x11,x13,x17,x22,x23,x38,x46,x51,x52] [941398177715355689848718433189951] sub18_7 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_7_57 : Remainder graph18_7.1 s18_7_57 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x6,x11,x13,x14,x17,x22,x23,x38] [] sub18_7 (by decide +kernel)
  theorem end18_7_58 : Remainder graph18_7.1 s18_7_58 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x6,x11,x13,x14,x17,x22,x23,x39,x40,x46,x52,x56] [284153363981499546717190415597660] sub18_7 (by decide +kernel)
  theorem end18_7_59 : Remainder graph18_7.1 s18_7_59 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x6,x11,x13,x14,x17,x22,x23,x39,x45,x52,x56] [284160791621292537167459058597975] sub18_7 (by decide +kernel)
  theorem end18_7_60 : Remainder graph18_7.1 s18_7_60 18 reps18_7 :=
    close reps18_7 [x6,x0,x1,x3,x8,x11,x13,x14,x17,x22,x23] [] sub18_7 (by decide +kernel)
  theorem end18_7_61 : Remainder graph18_7.1 s18_7_61 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x6,x11,x14,x22,x24,x38,x45,x46,x52,x56] [284160791621292537167459058597974, 284153363981499546717190415597658] sub18_7 (by decide +kernel)
  theorem end18_7_62 : Remainder graph18_7.1 s18_7_62 18 reps18_7 :=
    close reps18_7 [x6,x0,x1,x3,x11,x13,x14,x17,x22,x27,x38] [] sub18_7 (by decide +kernel)
  theorem end18_7_63 : Remainder graph18_7.1 s18_7_63 18 reps18_7 :=
    close reps18_7 [x6,x0,x1,x3,x8,x11,x13,x14,x17,x22,x24,x38] [] sub18_7 (by decide +kernel)
  theorem end18_7_64 : Remainder graph18_7.1 s18_7_64 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x6,x11,x13,x14,x17,x23,x24,x27,x38,x40,x47,x51] [246123864108539958821633069580335] sub18_7 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_7_65 : Remainder graph18_7.1 s18_7_65 18 reps18_7 :=
    close reps18_7 [x6,x0,x1,x3,x8,x11,x13,x17,x23,x24,x38,x39,x46,x47,x51,x52] [941398177715355689848718433189925, 945985678554611309484148344619045] sub18_7 (by decide +kernel)
  theorem end18_7_66 : Remainder graph18_7.1 s18_7_66 18 reps18_7 :=
    close reps18_7 [x6,x0,x1,x3,x11,x13] [] sub18_7 (by decide +kernel)
  theorem end18_7_67 : Remainder graph18_7.1 s18_7_67 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x6,x11,x13,x17,x23,x38] [] sub18_7 (by decide +kernel)
  theorem end18_7_68 : Remainder graph18_7.1 s18_7_68 18 reps18_7 :=
    close reps18_7 [x6,x0,x1,x3,x11,x13] [] sub18_7 (by decide +kernel)
  theorem end18_7_69 : Remainder graph18_7.1 s18_7_69 18 reps18_7 :=
    close reps18_7 [x14,x0,x1,x3,x6,x8,x11,x17,x18,x22,x23,x24,x38,x39,x40,x45,x46,x52,x56] [284160791621292537167459058597893, 246104134437987733030878484267093, 284141061950740311376704473284608, 284141061950740311376704473284691] sub18_7 (by decide +kernel)
  theorem end18_7_70 : Remainder graph18_7.1 s18_7_70 18 reps18_7 :=
    close reps18_7 [x19,x0,x1,x3,x6,x8,x11,x14,x17,x22,x23,x24,x38] [] sub18_7 (by decide +kernel)
  theorem end18_7_71 : Remainder graph18_7.1 s18_7_71 18 reps18_7 :=
    close reps18_7 [x8,x0,x1,x3,x6,x11,x14,x17,x18,x22,x23,x24,x38] [] sub18_7 (by decide +kernel)
  theorem end18_7_72 : Remainder graph18_7.1 s18_7_72 18 reps18_7 :=
    close reps18_7 [x13,x0,x1,x3,x6,x14,x17,x18,x22,x23,x27] [] sub18_7 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_7_73x0 : Remainder graph18_7.1 u18_7_73x0 18 reps18_7 :=
    close reps18_7 [x8,x3,x17,x14,x15,x18,x19,x22,x23,x24,x27,x28,x41,x47,x56,x60,x39,x40,x45,x46,x51,x53,x58] [941398177715355689848718433189982, 941398177715355689848718433189973, 941398177715355689848718433189943, 941398177715355689848718433189921] sub18_7 (by decide +kernel)
  private theorem end18_7_73x1 : Remainder graph18_7.1 u18_7_73x1 18 reps18_7 :=
    close reps18_7 [x1,x3,x6,x17,x11,x14,x15,x19,x60,x41,x27,x48,x53,x57,x22,x23,x24,x28,x38,x39,x40,x43,x45,x46,x51,x58] [284133634310947320926435830284311, 945985678554611309484148344619090, 284160791621292537167459058597892, 945985678554611309484148344619009, 945985678554611309484148344619013, 941239411910076599235430236684291, 246111562077780723481147127267338, 246111562077780723481147127267337, 246104134437987733030878484267016, 246104134437987733030878484267015, 246123864108539958821633069580364, 246123864108539958821633069580370, 246123864108539958821633069580365, 246123864108539958821633069580372] sub18_7 (by decide +kernel)
  private theorem end18_7_73x2 : Remainder graph18_7.1 u18_7_73x2 18 reps18_7 :=
    close reps18_7 [x1,x3,x6,x17,x11,x14,x15,x18,x61,x41,x47,x56,x28,x43,x54,x58,x22,x23,x24,x27,x38,x39,x40,x45,x46,x48,x51,x53,x57] [246104134437987733030878484267029, 941231984270283608785161593684052, 941231984270283608785161593683970, 284141061950740311376704473284611, 941231984270283608785161593684051, 941231984270283608785161593683968, 246104134437987733030878484267028, 945993106194404299934416987619332, 284160791621292537167459058597947, 246104134437987733030878484267034, 246104134437987733030878484267035, 284153363981499546717190415597656, 284153363981499546717190415597657, 246104134437987733030878484267036] sub18_7 (by decide +kernel)
  theorem end18_7_73 : Remainder graph18_7.1 s18_7_73 18 reps18_7 := by
    apply split_at [x0]
    have h : ends graph18_7.1 s18_7_73 [x0] = [u18_7_73x0,u18_7_73x1,u18_7_73x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_7_73x0,List.forall_mem_cons.mpr ⟨end18_7_73x1,List.forall_mem_cons.mpr ⟨end18_7_73x2,(by simp)⟩⟩⟩
  theorem end18_7_74 : Remainder graph18_7.1 s18_7_74 18 reps18_7 :=
    close reps18_7 [x0,x3,x4,x6,x11,x13,x15,x17,x22,x23,x25] [] sub18_7 (by decide +kernel)
  theorem end18_7_75 : Remainder graph18_7.1 s18_7_75 18 reps18_7 :=
    close reps18_7 [x0,x3,x4,x6,x8,x11,x13,x15,x17,x22,x23,x39] [] sub18_7 (by decide +kernel)
  theorem end18_7_76 : Remainder graph18_7.1 s18_7_76 18 reps18_7 :=
    close reps18_7 [x0,x3,x4,x6,x8,x11,x13,x15,x22,x23,x27] [] sub18_7 (by decide +kernel)
  theorem end18_7_77 : Remainder graph18_7.1 s18_7_77 18 reps18_7 :=
    close reps18_7 [x0,x3,x4,x6,x8,x11,x15] [] sub18_7 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_7_78 : Remainder graph18_7.1 s18_7_78 18 reps18_7 :=
    close reps18_7 [x0,x3,x4,x6,x8,x11,x13,x15,x17,x22,x25] [] sub18_7 (by decide +kernel)
  theorem end18_7_79 : Remainder graph18_7.1 s18_7_79 18 reps18_7 :=
    close reps18_7 [x0,x3,x4,x6,x11,x13,x15,x17,x22,x25,x41] [] sub18_7 (by decide +kernel)
  theorem end18_7_80 : Remainder graph18_7.1 s18_7_80 18 reps18_7 :=
    close reps18_7 [x0,x3,x4,x6,x8,x11,x17,x22] [] sub18_7 (by decide +kernel)
  theorem end18_7_81 : Remainder graph18_7.1 s18_7_81 18 reps18_7 :=
    close reps18_7 [x0,x3,x4,x6,x8,x11,x13,x15,x17,x22,x27] [] sub18_7 (by decide +kernel)
  theorem end18_7_82 : Remainder graph18_7.1 s18_7_82 18 reps18_7 :=
    close reps18_7 [x0,x3,x4,x6,x11,x15] [] sub18_7 (by decide +kernel)
  theorem end18_7_83 : Remainder graph18_7.1 s18_7_83 18 reps18_7 :=
    close reps18_7 [x0,x3,x4,x6,x8] [] sub18_7 (by decide +kernel)
  theorem end18_7_84 : Remainder graph18_7.1 s18_7_84 18 reps18_7 :=
    close reps18_7 [x0,x3,x4,x6,x8,x11,x13,x15,x22,x25] [] sub18_7 (by decide +kernel)
  theorem end18_7_85 : Remainder graph18_7.1 s18_7_85 18 reps18_7 :=
    close reps18_7 [x3,x0,x4,x6,x11,x13,x17,x22,x23,x24,x25,x39] [] sub18_7 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_7_86 : Remainder graph18_7.1 s18_7_86 18 reps18_7 :=
    close reps18_7 [x3,x0,x4,x6,x8,x11,x13,x17,x22,x23,x27] [] sub18_7 (by decide +kernel)
  theorem end18_7_87 : Remainder graph18_7.1 s18_7_87 18 reps18_7 :=
    close reps18_7 [x0,x3,x4,x6,x11,x15,x17,x22] [] sub18_7 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_7_0 : Remainder graph18_7.1 s18_7_88 18 reps18_7 := by
    apply branch18_7_0
    unfold kids18_7_0
    exact List.forall_mem_cons.mpr ⟨end18_7_0,List.forall_mem_cons.mpr ⟨end18_7_1,List.forall_mem_cons.mpr ⟨end18_7_2,List.forall_mem_cons.mpr ⟨end18_7_3,List.forall_mem_cons.mpr ⟨end18_7_4,List.forall_mem_cons.mpr ⟨end18_7_5,List.forall_mem_cons.mpr ⟨end18_7_6,List.forall_mem_cons.mpr ⟨end18_7_7,List.forall_mem_cons.mpr ⟨end18_7_8,List.forall_mem_cons.mpr ⟨end18_7_9,List.forall_mem_cons.mpr ⟨end18_7_10,List.forall_mem_cons.mpr ⟨end18_7_11,List.forall_mem_cons.mpr ⟨end18_7_12,List.forall_mem_cons.mpr ⟨end18_7_13,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_7_1 : Remainder graph18_7.1 s18_7_89 18 reps18_7 := by
    apply branch18_7_1
    unfold kids18_7_1
    exact List.forall_mem_cons.mpr ⟨end18_7_14,List.forall_mem_cons.mpr ⟨end18_7_15,List.forall_mem_cons.mpr ⟨end18_7_16,List.forall_mem_cons.mpr ⟨end18_7_17,List.forall_mem_cons.mpr ⟨end18_7_18,List.forall_mem_cons.mpr ⟨end18_7_19,List.forall_mem_cons.mpr ⟨end18_7_20,List.forall_mem_cons.mpr ⟨end18_7_21,List.forall_mem_cons.mpr ⟨end18_7_22,List.forall_mem_cons.mpr ⟨end18_7_23,List.forall_mem_cons.mpr ⟨end18_7_24,List.forall_mem_cons.mpr ⟨end18_7_25,List.forall_mem_cons.mpr ⟨end18_7_26,List.forall_mem_cons.mpr ⟨end18_7_27,List.forall_mem_cons.mpr ⟨end18_7_28,List.forall_mem_cons.mpr ⟨end18_7_29,List.forall_mem_cons.mpr ⟨end18_7_30,List.forall_mem_cons.mpr ⟨end18_7_31,List.forall_mem_cons.mpr ⟨end18_7_32,List.forall_mem_cons.mpr ⟨end18_7_33,List.forall_mem_cons.mpr ⟨end18_7_34,List.forall_mem_cons.mpr ⟨end18_7_35,List.forall_mem_cons.mpr ⟨end18_7_36,List.forall_mem_cons.mpr ⟨end18_7_37,List.forall_mem_cons.mpr ⟨end18_7_38,List.forall_mem_cons.mpr ⟨end18_7_39,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_7_2 : Remainder graph18_7.1 s18_7_90 18 reps18_7 := by
    apply branch18_7_2
    unfold kids18_7_2
    exact List.forall_mem_cons.mpr ⟨end18_7_44,List.forall_mem_cons.mpr ⟨end18_7_45,(by simp)⟩⟩
  private theorem joined18_7_3 : Remainder graph18_7.1 s18_7_91 18 reps18_7 := by
    apply branch18_7_3
    unfold kids18_7_3
    exact List.forall_mem_cons.mpr ⟨end18_7_46,List.forall_mem_cons.mpr ⟨end18_7_47,List.forall_mem_cons.mpr ⟨end18_7_48,List.forall_mem_cons.mpr ⟨end18_7_49,List.forall_mem_cons.mpr ⟨end18_7_50,List.forall_mem_cons.mpr ⟨end18_7_51,List.forall_mem_cons.mpr ⟨end18_7_52,List.forall_mem_cons.mpr ⟨end18_7_53,List.forall_mem_cons.mpr ⟨end18_7_54,List.forall_mem_cons.mpr ⟨end18_7_55,List.forall_mem_cons.mpr ⟨end18_7_56,List.forall_mem_cons.mpr ⟨end18_7_57,List.forall_mem_cons.mpr ⟨end18_7_58,List.forall_mem_cons.mpr ⟨end18_7_59,List.forall_mem_cons.mpr ⟨end18_7_60,List.forall_mem_cons.mpr ⟨end18_7_61,List.forall_mem_cons.mpr ⟨end18_7_62,List.forall_mem_cons.mpr ⟨end18_7_63,List.forall_mem_cons.mpr ⟨end18_7_64,List.forall_mem_cons.mpr ⟨end18_7_65,List.forall_mem_cons.mpr ⟨end18_7_66,List.forall_mem_cons.mpr ⟨end18_7_67,List.forall_mem_cons.mpr ⟨end18_7_68,List.forall_mem_cons.mpr ⟨end18_7_69,List.forall_mem_cons.mpr ⟨end18_7_70,List.forall_mem_cons.mpr ⟨end18_7_71,List.forall_mem_cons.mpr ⟨end18_7_72,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_7_4 : Remainder graph18_7.1 s18_7_92 18 reps18_7 := by
    apply branch18_7_4
    unfold kids18_7_4
    exact List.forall_mem_cons.mpr ⟨end18_7_74,List.forall_mem_cons.mpr ⟨end18_7_75,List.forall_mem_cons.mpr ⟨end18_7_76,List.forall_mem_cons.mpr ⟨end18_7_77,List.forall_mem_cons.mpr ⟨end18_7_78,List.forall_mem_cons.mpr ⟨end18_7_79,List.forall_mem_cons.mpr ⟨end18_7_80,List.forall_mem_cons.mpr ⟨end18_7_81,List.forall_mem_cons.mpr ⟨end18_7_82,List.forall_mem_cons.mpr ⟨end18_7_83,List.forall_mem_cons.mpr ⟨end18_7_84,List.forall_mem_cons.mpr ⟨end18_7_85,List.forall_mem_cons.mpr ⟨end18_7_86,List.forall_mem_cons.mpr ⟨end18_7_87,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_7_5 : Remainder graph18_7.1 s18_7_93 18 reps18_7 := by
    apply branch18_7_5
    unfold kids18_7_5
    exact List.forall_mem_cons.mpr ⟨joined18_7_0,List.forall_mem_cons.mpr ⟨joined18_7_1,List.forall_mem_cons.mpr ⟨end18_7_40,List.forall_mem_cons.mpr ⟨end18_7_41,List.forall_mem_cons.mpr ⟨end18_7_42,List.forall_mem_cons.mpr ⟨end18_7_43,List.forall_mem_cons.mpr ⟨joined18_7_2,List.forall_mem_cons.mpr ⟨joined18_7_3,List.forall_mem_cons.mpr ⟨end18_7_73,List.forall_mem_cons.mpr ⟨joined18_7_4,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_7 : Pack.Checked graph18_7.1 18 reps18_7 :=
  Orchard.Stage.finish joined18_7_5
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_7LL : passes 18 ((reps18_7.take 52).take 26) = true := by decide +kernel
  private theorem good18_7LR : passes 18 ((reps18_7.take 52).drop 26) = true := by decide +kernel
  private theorem good18_7L : passes 18 (reps18_7.take 52) = true := divide 26 good18_7LL good18_7LR
  private theorem good18_7RL : passes 18 ((reps18_7.drop 52).take 26) = true := by decide +kernel
  private theorem good18_7RR : passes 18 ((reps18_7.drop 52).drop 26) = true := by decide +kernel
  private theorem good18_7R : passes 18 (reps18_7.drop 52) = true := divide 26 good18_7RL good18_7RR
  private theorem good18_7 : passes 18 reps18_7 = true := divide 52 good18_7L good18_7R
end
theorem valid18_7 : ∀ k ∈ reps18_7, Packing (Keys.row 18 k) := sound good18_7
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_7 : List Nat := []
def set18_7_0 : List Pair := (Classify.Pack.Term.reps18_7.drop 0).zip [.a 0xb152aa07188345672635f613050492f41200192319230 0x20030198 1 [0x810b04080080346a,0xc207080c1040347b,0x82000169b,0x82070c0810403789],.s 0x11004001040004010500c0020009010801000a088202c400430a810295080f0804,.s 0x9020100050300010100050011008008010003080204c9209f00050289000d0480,.s 0x500120040010008850124015004090a0900410a210c110014405b0195041404051000,.s 0x200900001091205430840010900050205003004130c81044500120a34401d04030414,.s 0x2000a03100281030701050101080009b0092801040810021a281e0020029d000f0498,.s 0x30003000300030000030000060310000600880014001403b51818000000000c000300,.s 0x30004000900270324000800000091020606080115050c0808000800010008140b]
def set18_7_8 : List Pair := (Classify.Pack.Term.reps18_7.drop 8).zip [.a 0xb1427a0412891354527370596f5610f62300132913290 0x61830000 1 [0x830242050108c208810cc10406468,0xc000016ab,0x810881040278a],.s 0x3000500010303040003c60202032503180013013500150130000c0084012110040410,.s 0x2000f00030511030204ca0202022b02500c520111000401200c1e031d093014100016,.s 0x500090008010001a101220012010205000055003006100918010c0288091100040006,.a 0xb1a24a04278143570534f4560f5120691230132913290 0x121010000 7 [0x80020c8004b2041568209ec0422b82043908003c000390400b810c5d00322820c0c59b,0x3c00433041568208640422b82040e0400e42000f00017410c8a0831740080b67b,0x2440055b0422bc105b70020e01003800022c10c0768a,0x7f00085e0014a81055a082c60108ae08118c100390800ac000b804322820c0b789],.s 0x800090800004901a10206180200110580001901110400010805c8051d0880009c0015,.s 0x100000001010b0103010004000102000302cc00240011001103b8049901110014080b,.s 0x2010000030000010306010a002100030090001100000218050e0204002800000803]
def set18_7_16 : List Pair := (Classify.Pack.Term.reps18_7.drop 16).zip [.s 0x2000a000300030005030601000014000f029100080109120c180a0085100014100409,.s 0xb020309030030001106041000000a015300c40010003801110084018d001014100015,.s 0x1000010084020000020186080002030013000100010200413a081d008900040016,.a 0xb1927a07188364773596f614050412f42300132913290 0x1ca001013a 74818271518056160736249604187476073848053909260729138229658661454012 [0x28dba9bb1b08f7951b9dbf1fbc6688e7cc275f2b472ca7e010d3b698083040ee04af23fb718f26e8ab213abf5f7d9a787ce0e23c3e204eec83ac410c00f12d635b8f61f2fd3fe5ed864eb131bedefeebd428154c5e468ecc70843f79918964f968dd8aeee4747f12bc84b99eb0bd09a0dc28ef2d32afe830e774768444b2d5d2a1d8412e2fd5340cb83eaee89e4146261a313ab5ca0c2aaebc94907527b18fbc61923e1248e1e445fbb27922b137574061b7de02089e719093eeec1eb3f0e347d591593f7b018d1fcab5dafed5e438fd600042763f274edc251c5b79ae20fc626ac1d13b44d957dba924e0d4e6ed61d44085164f316477be5d5b8dbe6ef721bb846c99212e59af48ce8eded42f8b0c409be722cd577effc8f63c048614fbbbea49cdfad89a0c01dbf82096bc440c2000f6302610e614ec18380f145880794bc7ac8bdbe5cfd22d5e0d14e1042bbc086b557d1174ec9e90798c649ea78d412c55192f94e02568e82fdc50d062550115fefc2d487804eb942fb76e127c292b5b79ccc12c62647f9d142878889de4fb399228df71e9e0c4d34069fedb653dc9cd11e5e73ef57e0204fbecf8efb93144b73f01048a7fd654b4ad70e6f689bcac61ae5e7c8ba0413b8b1cae16fc4970af6662171359d6e30036c6df5109633f3d08a2efb4304f6a2dda84f0280d64777ab274ccd25af36414c6e6bff71bdb2ec3042b10117d3d598cc6212574d2bd5c5b3eecb0e43dc18e0c3f99ec7ccbfb64a085040146767f9a304fa9373ba1505393b41ced70951605c2a8d1bf526be511440baa2cda7ad805d71eddacf556d61cae3fa3ea4970ed083346f971818060c4e5951ae4a7c551ad963a80080f9e3a31b550dc23aa1d75eec101245c18208b6ce1246878739db6498b5460a0fead1177ef8e08a0f246392b855b46041626a,0x48776fca0076812710e7da8d6d34e90b9170743f837ce8834120fa0f410cda00ffc911c863ec2a4f97404dab53b8dd20df8691f9b8699731311f6042193bd1b34034a5dba14b2e9b920f6c4dd767f7991affe2369ed6a5c3f020de95bc2cae081d3fa10113e067b06e48c2b46f3d0b4113ac733fe4a2f60820b0e03737aec50d3ccca04eecd4ca4a3d07eb676814380d6bbc58dc9343103a875ee0f319be36beb0232603f3242e595d083fa87a6b92ef880f23e0c3003c4b58d6e3d87cbf4ff97b6193ac4c6fb7bfbaf50a05531791a3b31c210da7e9f58d278da2c99aebd163732fcd255e3b5db74d478af0ec04b9f60c24a5da7972f43c6b16124a21248aadd1c75d33b897d548d7bd8559d68d8104cb3f322f7753c8ac3dcfc833a0b71f17228acf0ebd6e5ce05e6bcdf300810fb0137670fc2be667223e1352d1a37e3eb2ce505ee47e86f0f956a8843040626b40d23f816d5dd3dbecec04ffb5e5b2e1a6a39e72e4e135153ba010409151f412f8a40c5911daf091406ac6ea28bea736659b457dda6993cf440c52f1b12da3895b62843bb017a86126797ac6b10616494e7b2a72d7e7110208b6ce1246878739db6498b5460a0fead1177ef8e08a0f246392b855b04040f4ab,0x1ab2a7207495fa478e6c61319f3c8b4914a124946ccc7690dac68d44e0c42a2cf2f6a999bb92756243d3d6e3cce1201dbfc5783262bc620c62db00210e12a5bceed563d1d9eb4012b9c5af7358fa2374b5a60992dbc1e54be804306c3b9cd0465003c12edd5f87588280f6ed6dc8823655722cd75d10a7820d23d9033974a870182d1caf0768f7d313262f1af60d9835fab630aa5d1042005944080e283689ae8e67843b7be3a8e68faae057f7e0b7165db12ed030f1e47f21c40c9937fc8e3cfdf3b4522b52fc3b758725c368f33f3f16bf08242c3c6e5678b8fc4c8bd3b2283a08c4df46e4b7dc11bc63ba37c63c62840c2b2641e50f030773a4fe16d019e2acbfd6d50bdac9b7a21c9e7238fa30c212e7119e8c75bb368aeb43448c31263b1eb8e6f5a137d9258b217d30a0510393d002e000d91e6895ec261c12b7808653371793407222e9e241cae61041c6b65b1ff7acb7459c9baa6c21cd93c65d0006061d791ebbdcbc91f5850caa0aab6c46c9740e9b8af33e2a71cf2c36d69332659a91da4dcf6e7981024fe50d43f8698a573453ce82aef2a5a02b6ce03df326ed3b707677d0cc1047ea0db3da0596e4e950fdb052f2d12fd314f35d4d7912f0cc43369f700814255df629757ede70a9b060c2f17dc2367bc2a5c77e28d4e24599eaf8830439e8532d1b6a4932ac08188107e0ac10a45049a64a905e2fcd5d3dc3b1420154aca17ced0ea5e76012140a256da58d45f2a9e7dd58134b119efd204040c4d681a47f02dabba7b7d9d809ff6bcb65c34d473ce5c9c26a2a7741184052a1b32969b8a231b7ffbd8859ee07f3a2fffac1526a7b6d2a5b0892460c0930befeb21a0c8f55b0102e4ece85acbee34687b74eee387cc58b428182012617dfd6434191eab60205c9d9d0b597dc68d0f6e9ddc70f98b168505041656b,0x141cf16cbafb20f8aee700407af341c542acc4fe71b31de723e9ad0b1041913e93c51826ff68ed3e89fbaa3fac3e1d26c9278a85f036b52d0af347105003c4b58d6e3d87cbf4ff97b6193ac4c6fb7bfbaf50a05531791a3b318318121ddbf2801da049c439f6a35b4d3a42e45c1d0fe0df3a20d0483e83d085007896b1adc7b0f97e9ff2f6c3275898df6f7f75ea140aa62f234766341104aea6d3d924f7adc3a5bf5cdedaa51fbbdfb0b342e36215d3072734ef0432b0c0c87371eb985c814c0d211a26b066819723d4d513c27be7f5112a831437990a2f447797705d410c64e93f8f4e7242d5a9c0241e06e96ed9afb0841040dbd40eb15dd80be7876c4da3e494c0a4e8f5903eb0aebd41134fe020e4da4cf60a619ff25160bbe65e2f65accbd216be14c2d325c974a7a888082190dbc1194e4a3a9f61a80cae0fe205860f321589365f7ab1f78d3e19810924c53f06390f4c01cfb3a0a70cb1f3860306eaf09feebe3a427a614050c46f388084ac1e8cabdd756f7158f140c66af3a24f745ee65815d77ea54c410089ca1515849f266cb934bbcf841cbbfa48f064fb760754c504a25b87145306c66a34f5609dfc3e71d1642bd58194fe8f0e1e9d688704c3db1c200510b92fe5f158d1cca65123c44f666a65400014cf8159d3d05d6082cf3210c304fdc6cb7820d6fcacb0c103af057c9badf64fb33754f874c1d14f7eec30833a5385aa9d9a9ce47a173da4916420a8a99895a44b7da7ac1b9f6c3c1861f64b2854aa4c5dfc66dc5e9d992bad86038db8dcb6b70aeb77a73ec606144b47d69ab632c771220065dcc33c61d6cee3877a0ccbbde0be2db56d51464970e4773def45adcb0bd119c8462a6c250cbafefd11f105b68d7b1e2840c218868f3f36408f0d0882bdd95d634fb61c738f84202633020d199e5e18454819c268e9f84fe1abdb3cf1265c3a75455fc2dcecfc565a3a8fa4d7c4096ad8b4385ed40c71bc29a663feb6a55bfc2ce84c08c1bf042b087642e0411a433d2fccf542350466d2d97ea439e6299d032c2fee1f3a8837fded6c20410c4ec31d943d60fa4470a672bfaa203d4134b5fc061b153f566070a51434df03baeca8c6d175df11a2e956d988bd7e2e83c652a1cf12447cb53bc3041b3c560379e35f2bfaa616795bdee7a9df8d5f99f4df20b642d30291b18317d3d598cc6212574d2bd5c5b3eecb0e43dc18e0c3f99ec7ccbfb64a084040626b40d23f816d5dd3dbecec04ffb5e5b2e1a6a39e72e4e135153ba11c6041eba9c944bcac7050f6d9ff2e36f1733e38670990d1f6eee272d331471405bbd6e5d42a0dfe8c27ef99e3d67e2814ee5c144ea5d85166e89b7111c42470e4a0348c82f177c71a67c765b0639d160cf9d447a53cfa5d1c88a850804985f7f590d0647aad80817276742d65f71a343dba7771c3e62c5a141c308b6ce1246878739db6498b5460a0fead1177ef8e08a0f246392b855b450423589],.s 0x3011100840305000600c40a07031206d3001408040348088403000000008c0101,.a 0xb1427a07188345673546f4501f5120691230132913290 0x40810137 1 [0x1820a0408002c0000424a,0x81000159b],.s 0x1000100020002000200020003000000dd00010001010001b4000400940004001e,.s 0xa000100400a050006014000030a0002c90a050001080001b00000069400041115]
def set18_7_24 : List Pair := (Classify.Pack.Term.reps18_7.drop 24).zip [.s 0x1000200410a10000406000080021204b1008401000009012814020994108c040c0009,.s 0x100c00300090103000102081109b1000d011800080048119a0980048800040508,.s 0x6002100600901002000880a05020b000c0a090101030500320804100c08001114,.s 0x100000103010003020008010200080209000800150215004400200020001d0494001c,.s 0x12000100c00003030001020900009300080008000c01140a120800008800040508,.s 0x102000001020102000000020006000a008800210008000002820081008008180005,.s 0x200090001010300420000008203030083008d0009030c080c02980485001010140200,.s 0x10000000003030102000000020006000a008800100111000002820081008000100005]
def set18_7_32 : List Pair := (Classify.Pack.Term.reps18_7.drop 32).zip [.s 0x10103010001010105000000860001030802000021030c021d08a200b0001100c4030b,.s 0x3010100820101004100210906030600e400e002320c20009000340522012000484402,.s 0x1000050095000008040004049608010000060100010800020040b800901010008a0115,.s 0xa0000000300030225000300000512109200bc0104000600ba022601000180030a4481,.s 0x1010801000110010500a209000301030102000035061400a800a200b002110184050c,.s 0x1001b0944031103030803002800080988051201260124042000de0880013001025180,.s 0x10001010003010203020002000a0000018a00d8014600a0008a00c6008201a800304281,.s 0x100104020601040200000601d601091108041800110305008100a200b01118098c050c]
def set18_7_40 : List Pair := (Classify.Pack.Term.reps18_7.drop 40).zip [.s 0x1010b010b030300280100011400220402012e0520001209a200ca00b00510000a514a,.s 0x10024800021028050101040102000800240410080a008004500528018a005844aa,.s 0x80211020b030202330302010400840478011a0410010a0898014a0ca8108a015c4483,.a 0xb152aa0416905188354662375f5240f41300123712370 0xc21830126 88258059614304281076348316 [0x259c3bbc375fc2e91a0cbaf01080ab161e48404cee6a46429dd441c2212908bc2b2bc5b07bf598410604cf019e4c425577c80a304a44140976e513e1530651d202e39c10408d1e83ae8720e398b85ba76831c1e18a110c8d16b042a8041970c6015e4360c91183e3ef84882f431022d867989865ccbdf170e1050c8048d8f2950aa3c912f2d6b2a03141b7d91e8eb420ea2d2a0f35c0c9c0b136359a056b09860dfd1c821dc6bb7fcda9a4a075a31905650862ad4390cca019f6a7ba64cd002142507569a78d3965a7c41a443084010e84819f6316f5e2406b9d020c004e77a71b19c9c9b28df6890c30000ad7d4d8ded73920cbf218308040d5423855425be443f9517082012f0a0f2421743e33e5255e440c0266a5d993de79f8c7918e60102007fe54425b9acb876d3de70052003246b2307adce24b3972bf114700fca53a79212825114a2170051804256d326928ba2a34234dd114500bab1b56ae37287d9484b98051016e47e65d75d46a39ea27acd109005a3049a90b6873b4d65868450c00ab46bf8c1ee880f31ee5501420002aa54dcaa52c7e74451d00618002aa54dcaa52c7e74451d01185000aa95372a94b1f9d1147400610001552a6e552963f3a228e811830002aa54dcaa52c7e74451d00608a3c872bf2991e723ca5ccd2504619422ed5bb3b39a1d481a87381142b63d5eca4da52bbf51fe7a9044032b5e12675e7fbf7ffad813810c001bb262d6f2fa6554d1dbf60422ea6de8afddd8cf91447ed1c811c00509c7dce5d52efe664ac200cd0073aebfb250928a0f3e03b34330066025dd4b7fcff00e9eef4e0cb03eb539a70cb6dce667dda84c328253ec0e2af670eeef1f7ba7308c2626c78f3a96ecd851aace2a022eca29e076fed033baa7336e9a089014d213a62bfae04d783347c023590a4b00675707da6334b2c3708a0014211c5dd722f76f1d0ec4423800508471775c8bddbc743b1104c0110bde5493a451e8a2c0830012c181f1574fa44ae6bf7981b8504a12db2183ff829e9e77fab8c18124920e6f1d7a0f36c38b8d002b048de0650671e5b70a8a980acbd422000078048f8731bdb516d352510d001a2ca991b9b176ddad83ff0430028cff8dac5ceab670ed14e510b025c9d3f08fb4b7c64479c0704280006403ccf0a9736c3db019f0ce000128d9c2648509fc872cb4452c00321612dd23961ea2cbff9014a00361adc69c00c5c3e8399e4452440279,0x1ec8c98aeb07a22812ab610431411d86a46f4b351a2e8fa51cb084036b9d97130c356292948a4f0214092a3ff53b50872d43ac6a4f086172bb5fa7c73c4881c04b0e1411002f1be979da58926e41accbc04203f0db353fce0f5ba359b9e9020c1015034c8b152be4c1681d00043000e1b5aed7279284682a09c030c059a03476a5ed29c6da570f9082002c9e3e8995249fb66b0b50441403365aa6aa0ad1b7489645200c4024fb41ae8e5b803e79a4d82031800b9a9df5d21bd54712913801040035a7656e1392e1a25b9ce8440c00064329a2257005e0b2da290c2000554a9b954a58fce88a3a0450c001aa7509ea73bcf08ab322010202654dc3d1de8ce6bb12ca87400c0013bf93c1488e823a1e495a00206d7ee0e728a19aea807b7250010006f37152465ec29adf14b5108a0a4ffff174a31a97c5144d10012407e4e6475b191138d877cb6104a00284238bbae45eede3a1d88012c001a57b7ca5618031b0a2d0d00902bf136e9ec4dc3873698e09401c77a51c4bab51a1485a212b91048007b06eafec7301804a5bebe00200408c7e73052e19d60b48a63088365a784c0fc53179e2531b61011c000f0091f0e637b6a2da6a480ca006ab5e78317a7017ea712358224000c80799e152e6d87b6033c08b002558c1328d2b3718809db64324028870c06c4e4320ce66a5480c801b7b3e5d200787b50733a9b821c000946ce1324284fe43965a010801947adcc432cda544fc7d24431c1bdc22a12f9cb0fbbb74d59400640e8d70784e6078403186fa14118003f10ed6db68afdb4b268a11070923910195e51f2c351f7e084014c860bb4f71b7e4fb4dca2af40450023ddfd52a5656ae41b658804182d47b,0xf1ca8cad039063e411ee57430c04b1ddcba5ad89424a9f37a908200f7316ab8006c742a4dfa21020c0397ce47248b449fb7c7fc01084025362c89a60e797af126b7541080273a325b29bc8051749ae3a081002b84708a304d00de096985810001ccc45d46141f1232a4f551041000d692374f0711316f8d4a0030400debb52349269da5a71208008000164f1f44ca924fdb3585a8440c0184de34103ad68bc9159ce80c20125e186090527aa0627937c0310005cd4efae90deaa389489c0102001ad3b2b709c970d12dce7444040080a171c179bc027ed9c8500c00002aa54dcaa52c7e74451d04504000aa95372a94b1f9d11474010000db0c894ba78b6ce811a91dc00400e7982ef216fd7be1f108fb002000bdc7da60ee239e3bc0954400000379b8a9232f614d6f8a5a9088050cb8a386f0af4193cdcddc811c03f27323ad8c889c6c3be5b10480014211c5dd722f76f1d0ec4012400508471775c8bddbc743b100070dd79f9581d6bb790706d318c11809dd89889992183de7643e7200500bb2147a0ddea87f1965085c018021807b4536e7547e4608ea3086167af97d6d51a9e695905bcc011400078048f8731bdb516d35240c80035d2f85113053e746a5c6d021c0006403ccf0a9736c3db019e0890012ac609946959b8c404edb431c0144386036272190673352a40c600e082429a5189ab685c143c02140004a36709921427f21cb2d010600c9f337f1804590235c736543140eb8601700c6c0968951ffbb00416098a0dcffb2a76e98862bc4110001f8876b6db457eda593451105026245333f835f1b97ec27f6800c2f816b4d5206a3f7c837a5720430011eefea952b2b5720db2c404102d69b,0x68bb8569911a7684987d8d305201a7c1d4d688739f7afc4bdb11470410795492b280ebf7c2cb3b05184206eee12f302a93c0c9072f108123ea8af8d096e13ee5a9893041c3def9ec3c66f017916e6d3571060105c71166434bf6bcf9f9cd4515af53a259e2b4073d461396260c72bd8f35b8ec8ceb366e103b7431804e5c0cacbea063e0efb108e0c590daa835e862f35b2915278e43202ceddefc73cdbd493f0951ae1097ec54aa14a9e441411608aa80324b87cdad086efcb8c239feddd085de3b0e5819c40da07160a91f82231aac5de208db6efccfda0f0d0877a01efdb67466d9c700c91680218257db5ea9388bac71c9b804e1050808225c30def0f0c5235718031019884b2aab42df9ce8954ab808402069421a7d2641c738cb274020c0d1cb81dc6c085e9f6a3dc2b104003f7f7c75f10129261b515a840c00736fd6a7c5722b68170a59144001d0783ee7d5ea78df11600450c0cd37de279198cc72d23a1b90c30064eb4e0c4ba39951a8b1e40620025f46cd8ecb6068b214632118700b2a56e14fe874d980727b006180291abb25b5675290d858b9118504524e20734555bc0ed8f3e9452401896ea95db3b9b4cc97a8b01840020285c705e6f009fb67214460c000aa95372a94b1f9d1147401c60007fefe95fef857b5ccf5704714001ffbfa57fbe15ed733d5c01c40002aa54dcaa52c7e74451d0470c0051d166e7fa6e2e932d464e043414da016396d966d127c4e3cc118764efa392a57367cb44a3a2a045068b3f018ee92eb1e5a5b3f9c1116bfd88d0404d82fabe8c879e047001477227df175e51cfdb7e9843401f991ddaeeb82b818da778310c01f7df82d2b18d0f191f0817042c049363fa4544d945bb33eac00cd07c7d3723e6f7f4e9dc1d5094330792c50547d8971dbc3e370a80cb058e2889126ac3f906472ecbc42824f464a1b0145335cf6e0ff008c25c41fd09458636eda1874b0422d8bda5184e096b612d329017608a014b912b2efd0837268c7414c234004a4434a851f4a6f89939730ce0014211c5dd722f76f1d0ec4023863dc1ff66fabb4c393f7399b04a0014211c5dd722f76f1d0ec4013404937c069c45a057e5245bd104c0718834287cb70b988120f11012d2dff6ed5936938a1872a36350cab09cc4c85a6ab3f758e5c063c224e09da705a897cf37d33b334a04955e1f71124dc9b295df4ce8b412000078048f8731bdb516d352514d00184c97539cea80095236b6053002362a5b453d6444fc61f18514b01ea7d2f6cc540fe412c2b5605280006403ccf0a9736c3db019f10e000128d9c2648509fc872cb4462c002d72abd39181f6b0af4cc018a002d0fe4f9a4b5f28b66201c46244778a],.a 0xb1a25a0426905188354661375f5140f42300123712370 0x321830126 1461704 [0x2fb2561082d4424c41cb72e32106027f960414553e0e0c717eece43189386610c586ffc88310bea6f10851ee34d42103dc25e083a423bcc30e540ea40821fcf6b4410aea5d81034387c9430807bd6114805c61c051c0294b0146097570451423a02014408d830450c5871e010262fc9c82191714d30453bcc6a01102d1e95043232da2c10897c76c04600f7ac03301d154f0cb14a2740328716fdd0c90018cbc22c07efcc08a0b0fc7c22496a1940880018cbc12402e7920480849af411d4ec45d0870e31d5032000f7ad10c017284842c0b3d9910a01398204242e279,0x7016600c501257d831149f0a30840cfc5e0110a0737e043b524bd410a604f920838bc97902090d87790c33d8172430817382110503f674441034d1c010308d83004088cb68a00202ebcdc00c0b9c1008908c068c22025ed1304803deb040206391e000743d4b2c018a9294a0473795a94118054072087095ee5821802e7050c901ae74832003d6da0c703e18dc31982d35e005114efd81142584f90854012ffc0102247b,0xa21a5430c22c60708210a171c2041d88f10400f4e5103044ec9f408001ef58040c3349a60c20007ec040811b061101046c18430006c73f041019673c00403deb10870018cb811806c6430450018cb80101660b708506c12b011000f7ac0c7045e4f821802e30f0c6002945831402a632084004a62c00c2cab73043012fab83101afc84083004a628008251ed4042004a62c0001f69b,0xc57b6c52081581c1471290bb4519261ba8105214db8431501e3a4085496535421890470a0c70906c8831851e3650c40d09fe021206d98508314e9cac41901c56d104957165030c5e415314513a2a50510af444910301ef5806200f5b11187028c98461823807018508c15f441c11b06118408d830050c81adda043084d20811003deb110c060fbc842c39572910a18b66283242ce11308900d2b0412400632e04a00f7ac422c14f4c008a0681ce822014f6bc04815ba40411c20bf470ca2e258f43207748d40870e9c6d042403defc108003deb053004d26714b01d8b78528009174149014e62832ca1dc8804622bd9d41143378a],.s 0x100030309020b00090501011000040498010a0120002800b0051e00020082017a48e4,.s 0xa0012001200010804110000320014000a00aa0000010005120206092011000008112b,.s 0x10101080000003004210000020204020122060000000022014c0030051008060026]
def set18_7_48 : List Pair := (Classify.Pack.Term.reps18_7.drop 48).zip [.s 0x300030003000000000003000a0002000200f40004000600f2002c00000100010000c5,.a 0xb1a24a07269051883756f7460f6130514230123412340 0xe0810000 68 [0x6410444208600041810804279,0x741089420a641048030c843084020410004c000280100180083420c0b48a,0x74108c01048020824004180080557b,0x11410884208e400540104780080569b],.s 0x900000012011308320d000004050004120004003004240908080000320000094a09c5,.s 0x500050000000000040098000100010400000100010200019c000100010080011f,.s 0x1920006000011010304011810080b100408002001140808000000000998008e091d,.s 0x8102410801110500061086100003230215000c0214082d0012082101810046020a,.s 0x300010008b000a08311401000809020090080209020402010201ee11000d28091643a4,.s 0x203004100000a0002030300001601a2102201e001040006007a013809900110010a44e3]
def set18_7_56 : List Pair := (Classify.Pack.Term.reps18_7.drop 56).zip [.s 0x3011909820310002202030000090a09d2015e08220426056800e6082a018000220700,.s 0x3000300030003000300060000002a00bc0000000600ba002c0100000001000005,.s 0x500050000000400040094000100000601000000010001019c0000000101880017,.s 0x50120010001041100002408d6000802830200122003110009008a008003190084140e,.s 0x11010b038900481021000004140080088a0008092804200420010004aa00000026406e,.s 0x2001a001300030943030204160184095a01be01020000059801c60988008a005c4486,.s 0x92001101010981080001020504004008a80c460084047200c609220180004224c5,.s 0x3012a0001110003420200040c01b60108010800061020018a00ce000200b80042026c]
def set18_7_64 : List Pair := (Classify.Pack.Term.reps18_7.drop 64).zip [.s 0x3002309001000031102010008010a01f8004600261002090801ec00280102015a0bac,.s 0x2209031003031102010006010409ba00aa00221008009000da0120010201520940,.s 0x20011000101000241090201060002000300d104140081021c100c05a0081109460213,.a 0xb1625a07188345772346f635090512f51400132413240 0x1e0830000 6669 [0xc93c2007e843040dc430058fc1003b542040526a,0xb9d420b0d4820637642007e84309ec403043700300ff701040f6c1003b54108094ab,0x1346420be0302050714200fd04308e1803041b8030123d0104098010058fc10809689,0x2d0841043f40108d6540041da80080479b],.s 0x10000008b000c0155050404480802024100c40b0000100414001005900010008e0c19,.s 0x2000300060101000001020082010101830414000800580281180800a1001001c00914,.s 0x3000300030300030000060000009a00ca0000000a00ca005c0000010001000001,.s 0x2100009000a080102430020044401100010010002040002000e032209a800502164]
def set18_7_72 : List Pair := (Classify.Pack.Term.reps18_7.drop 72).zip [.s 0x40300110850019508040052042104800c18050502040899014405b0001149061019,.s 0x3009300010800080008020002010004fc0004080408aa010600920100005e01ab,.a 0xb1925a07129052781537f7560f5340614230132413240 0xe0830000 56 [0x4020808204b42007830828304543014410110105641080947b,0x7c30850305d4204b0209601040548a,0x1d02040c10a2c10478304f4208543009020194004e4000e0102100080b689,0x402087830854305302046010564108066ab],.s 0x11010a03040904030405c0021001b1000d010c004002dd000c0391080010d6041c,.s 0x10003010800080044000405020013011000800424050506cd08180130001101c0001d,.s 0x5000500090109004501a00510020301000080002c058104cc00180491000000460515,.s 0x1000110103020002850304019201220a0202c40400120402d8000805b01810189e061e,.s 0x200000109010800440304050a010102130004040c05550495100000b1001101c00514]
def set18_7_80 : List Pair := (Classify.Pack.Term.reps18_7.drop 80).zip [.s 0x109008a000c0174050404480903020200c9040400080c8800840a1004880008041d,.s 0x200030084010102440002008409080381061904090040028818080c30001005cc0114,.a 0xb1527a07188354673456f613090512f52400142314230 0x1a0030147 1379 [0x9f00c1228430230f0818d50201b1b082024030c5d00c2100c20d3e1040700010554a0420dc810c0c26a,0x6900c06bcc20066208102443083910c149d81006e40410dc8208084ab,0x12104123441006e400165680000469b,0x6900c07dcc2005d208102443083910c17a98100a560410dc820808789],.s 0x104001100010102011001240011010004040281002b099200c1002804910a3001000dca,.a 0xb1527a07188345673546f613090512f52400142314230 0x41010148 1 [0x2020a040800300000426a,0x800801789],.s 0x80109010a022300120000000800260920010e010005000c98000a00b00010010815ef,.s 0xa0309000c004500060540000000830019000005000c1408100201000000060101,.s 0x100000000501100040050400920001000104010009120d020500300421101101c4071f]
def set18_7_88 : List Pair := (Classify.Pack.Term.reps18_7.drop 88).zip [.s 0x9018b1001028000040806000b030102ad0109051d0a08001a10800109028c0117,.s 0x50006000d0044000401d0000100800a09000105050008001a0401000101cc0116,.s 0x80103020a0043031100020402000004ea01b8000a0108018a01d8018a0188013a0687,.a 0xb1529a04189051683645f6750f5230413720123712370 0x40830000 1 [0x1420a02120416081c2040526a,0x50026001c0040346b,0xa005c004027ab],.s 0x100000104000300000001000401040022040000220018000201c801020102047c08e3,.s 0x20002004208030003000001060904003200ba0014008411200100002001900010256d,.s 0x80011004100480012000000080c40012201400504010000c2000c09220010014031a7,.s 0x1000109080302110003010001080002082200c6004601a0043800a401b20128004a14a9]
def set18_7_96 : List Pair := (Classify.Pack.Term.reps18_7.drop 96).zip [.a 0xb192aa04189052683645f6150f5230413720123712370 0x20830000 1 [0x81000167a,0xc106001c00003789],.s 0x100000300010100000001010400000010010800200022000a004800020102017a08c2,.s 0x202001203420005080003060142000000b1001901000100061c08020a0100b0010a0409,.s 0x3001200430000030100020100010b084a00b5012400100025081008010089088a0115,.a 0xb192aa07169052681356f6730f7240514230123412340 0x300830000 227696 [0x5e3a1e1804839af0819dfa6f0401efbc70304ce8e84104ae7cb8040080c0402086cc5501080846b,0x1742c6510108b7fb06127f8348306c12a7c102202dc50825c313e04194a7da0408529f681864cc8a40422a6d040208b6bc2010c0b48a,0x5d0b19060ab9cd60204fae694104294fb50c227972802088f93d01080657b,0x2e858cc4072f4d321823bf5300812cd1580208e45de42092ace5808435e9e604313e5c30610f7de3c20c529f6820406f2e0001304ac8001049f6d000c0d789],.s 0x801010000000002210106110000000002002900000005020900280030051102040404,.s 0x201010084110802400080000200020601083400000001400100a81431001101c4001f,.a 0xb192aa07149052672436f615081345f52300123412340 0x60850000 3 [0x810cc109810501000446b,0xc004810cc00cc1098105010140000757b,0x820cc20882040368a,0x1c10a0104810d010004789]]
def set18_7_104 : List Pair := (Classify.Pack.Term.reps18_7.drop 104).zip [.s 0x200125000500040104000401d0100900010a090009018c000100381031011801cc0116]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_7_0 : good 18 openCases18_7 set18_7_0 = true := by decide +kernel
  private theorem pass18_7_8 : good 18 openCases18_7 set18_7_8 = true := by decide +kernel
  private theorem pass18_7_16 : good 18 openCases18_7 set18_7_16 = true := by decide +kernel
  private theorem pass18_7_24 : good 18 openCases18_7 set18_7_24 = true := by decide +kernel
  private theorem pass18_7_32 : good 18 openCases18_7 set18_7_32 = true := by decide +kernel
  private theorem pass18_7_40 : good 18 openCases18_7 set18_7_40 = true := by decide +kernel
  private theorem pass18_7_48 : good 18 openCases18_7 set18_7_48 = true := by decide +kernel
  private theorem pass18_7_56 : good 18 openCases18_7 set18_7_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_7_64 : good 18 openCases18_7 set18_7_64 = true := by decide +kernel
  private theorem pass18_7_72 : good 18 openCases18_7 set18_7_72 = true := by decide +kernel
  private theorem pass18_7_80 : good 18 openCases18_7 set18_7_80 = true := by decide +kernel
  private theorem pass18_7_88 : good 18 openCases18_7 set18_7_88 = true := by decide +kernel
  private theorem pass18_7_96 : good 18 openCases18_7 set18_7_96 = true := by decide +kernel
  private theorem pass18_7_104 : good 18 openCases18_7 set18_7_104 = true := by decide +kernel
end
def table18_7 := set18_7_0 ++ set18_7_8 ++ set18_7_16 ++ set18_7_24 ++ set18_7_32 ++ set18_7_40 ++ set18_7_48 ++ set18_7_56 ++ set18_7_64 ++ set18_7_72 ++ set18_7_80 ++ set18_7_88 ++ set18_7_96 ++ set18_7_104
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_7 : Eliminate 18 Classify.Pack.Term.reps18_7 openCases18_7 := by
  exact Audit.Short.finish table18_7 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_7_0 pass18_7_8) pass18_7_16) pass18_7_24) pass18_7_32) pass18_7_40) pass18_7_48) pass18_7_56) pass18_7_64) pass18_7_72) pass18_7_80) pass18_7_88) pass18_7_96) pass18_7_104) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_7 : List Nat := []
theorem final18_7 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_7 retained18_7 :=
  finish18 _ _ _ screened18_7 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_8 : Certificate := ([(0,6),(0,8),(0,11),(1,7),(2,9),(3,9),(4,10),(5,10),(6,8),(6,11),(8,11),(9,10)],[1,7,9,10,2,3,4,5,0,6,8,11],2535372,384)
end Orchard.Orbit
namespace Orchard.Stage
def s18_8_0 : List Triple := Classify.Keys.row 8 0x7919b48956903a18a2ab67a
def s18_8_1 : List Triple := Classify.Keys.row 8 0x7919b48956903a18a26a7ab
def s18_8_2 : List Triple := Classify.Keys.row 8 0x7919b48956901a28a36a7ab
def s18_8_3 : List Triple := Classify.Keys.row 4 0x7919b489569
def s18_8_4 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_8_0 : List (List Triple) := [s18_8_0,s18_8_1,s18_8_2]
private def maps18_8_0 : List Nat := [946151871981974516236943951659010,53718421799264459455822517157889,53678957909331539953735631290370,53678957927040414264496863756289,53718421781555585145061284691969,53678957909331539953735631290369,946112408109750471045618298257409,946112408109750471045618298257408,946151871981974516236943951659009,946151871981974516236943951659008,946112408127459345356379530723329,946112408127459345356379530723328,946151871999683390547705184124929,53678957909331539953735631290368]
def kids18_8_1 : List (List Triple) := [s18_8_3]
private def maps18_8_1 : List Nat := [53725844905585626351215648882688,702604495897410551453446834618368,53725849439057449906091160158208,702722873913667215942783819153408,702604500430882375008322345893888,702722878447139039497659330428928,53726231761826573983067060748288,702604882753651499085298246483968,53785420769955482547475490193408,702821909116789293775493802590208,945993565883715618963900756000768,946151403238724505089687882661888,53726236295298397537942572023808,702604887287123322640173757759488,53785425303427306102351001468928,702821913650261117330369313865728,945993570417187442518776267276288,946151407772196328644563393937408,702723724997395225477777021206528,702723729530867049032652532482048,702822373344276355678635592777728,702822377877748179233511104053248,946151867466211566992829672849408,53678957909331539953735631290368]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_8_0 : allSteps graph18_8.1 kids18_8_0 (starPaths graph18_8.1 s18_8_3 0xb9876543210a 8) maps18_8_0 = true := by decide +kernel
  theorem branch18_8_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_8_0, Remainder graph18_8.1 B m keys) :
      Remainder graph18_8.1 s18_8_3 m keys :=
    reduce 0xb9876543210a 8 maps18_8_0 pass18_8_0 h
  private theorem pass18_8_1L : allSteps graph18_8.1 kids18_8_1 (List.take 12 (starPaths graph18_8.1 s18_8_4 0xba8765432109 8)) (List.take 12 maps18_8_1) = true := by decide +kernel
  private theorem pass18_8_1R : allSteps graph18_8.1 kids18_8_1 (List.drop 12 (starPaths graph18_8.1 s18_8_4 0xba8765432109 8)) (List.drop 12 maps18_8_1) = true := by decide +kernel
  private theorem pass18_8_1 : allSteps graph18_8.1 kids18_8_1 (starPaths graph18_8.1 s18_8_4 0xba8765432109 8) maps18_8_1 = true := divide 12 pass18_8_1L pass18_8_1R
  theorem branch18_8_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_8_1, Remainder graph18_8.1 B m keys) :
      Remainder graph18_8.1 s18_8_4 m keys :=
    reduce 0xba8765432109 8 maps18_8_1 pass18_8_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_8 : List Nat := [0x79b56747846938a35b26a25824b2371ab18914513607a059034012,0x79b78a46945836735b26a25724b2381ab18915613405904703a012,0x79b78a56746935834b26a25b2482371ab18914513605904703a012,0x79b78a56746935b34826a25824b2371ab18914513605904703a012,0x67957b49b45837836a28a25624723b1ab18914613507a059034012,0x78a59b47b46936735826a25724823b1ab18915613407904503a012]
theorem sub18_8 : reps18_8 ⊆ reps18_8 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_8_0 : Remainder graph18_8.1 s18_8_0 18 reps18_8 :=
    close reps18_8 [x0,x1,x3,x15,x24,x32,x56,x26,x34,x59,x37,x44,x11,x12,x13,x25] [540338178266945493533694686527492, 702821913650261117330369313865732] sub18_8 (by decide +kernel)
  theorem end18_8_1 : Remainder graph18_8.1 s18_8_1 18 reps18_8 :=
    close reps18_8 [x15,x0,x1,x3,x51,x56,x26,x34,x29,x37,x44,x11,x12,x13,x25,x40] [702822373344276355678635592777733, 945985983501426940792571407761408] sub18_8 (by decide +kernel)
  theorem end18_8_2 : Remainder graph18_8.1 s18_8_2 18 reps18_8 :=
    close reps18_8 [x15,x1,x2,x3,x51,x17,x56,x29,x37,x44,x11,x12,x13,x25,x33,x40] [945985983483718066481810175295489, 702722878447139039497659330428931, 702722878447139039497659330428929, 702722878447139039497659330428930, 946104366051155428836783903571969, 702604495879701677142685602152449, 946104366051155428836783903571970, 946104366051155428836783903571971] sub18_8 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_8_0 : Remainder graph18_8.1 s18_8_3 18 reps18_8 := by
    apply branch18_8_0
    unfold kids18_8_0
    exact List.forall_mem_cons.mpr ⟨end18_8_0,List.forall_mem_cons.mpr ⟨end18_8_1,List.forall_mem_cons.mpr ⟨end18_8_2,(by simp)⟩⟩⟩
  private theorem joined18_8_1 : Remainder graph18_8.1 s18_8_4 18 reps18_8 := by
    apply branch18_8_1
    unfold kids18_8_1
    exact List.forall_mem_cons.mpr ⟨joined18_8_0,(by simp)⟩
end
theorem checked18_8 : Pack.Checked graph18_8.1 18 reps18_8 :=
  Orchard.Stage.finish joined18_8_1
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxHeartbeats 4000000 in
private theorem good18_8 : passes 18 reps18_8 = true := by decide +kernel
theorem valid18_8 : ∀ k ∈ reps18_8, Packing (Keys.row 18 k) := sound good18_8
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_8 : List Nat := []
def set18_8_0 : List Pair := (Classify.Pack.Term.reps18_8.drop 0).zip [.s 0x100010142010104090082000002240002000202200122012a002404a0013a10221189,.s 0x500010400000201280312010001000006000200280020024804000008001e00180616,.s 0x1000101020001000001040008038001000104012000240282000e000000bc009043cf,.s 0x100010001010100060103000000020202000200200026020a0024000801b60010009b,.s 0x2008a010900000012013303000122040e008409440080014200440a10058a012e5308,.s 0x1000503030010050801220100030201020492012a022802480490042400160198479e]
set_option maxHeartbeats 4000000 in
private theorem pass18_8_0 : good 18 openCases18_8 set18_8_0 = true := by decide +kernel
def table18_8 := set18_8_0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_8 : Eliminate 18 Classify.Pack.Term.reps18_8 openCases18_8 := by
  exact Audit.Short.finish table18_8 pass18_8_0 (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_8 : List Nat := []
theorem final18_8 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_8 retained18_8 :=
  finish18 _ _ _ screened18_8 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_9 : Certificate := ([(0,6),(0,10),(0,11),(1,7),(2,8),(2,9),(2,11),(3,8),(4,9),(5,10),(8,10),(9,11)],[9,4,10,5,0,2,3,6,8,11,1,7],1517340,4)
end Orchard.Orbit
namespace Orchard.Stage
def s18_9_0 : List Triple := Classify.Keys.row 4 0x8919a379569
def s18_9_1 : List Triple := Classify.Keys.row 7 0x8919a36957927a3ab46a
def s18_9_2 : List Triple := Classify.Keys.row 7 0x8919a36957927a34a6ab
def s18_9_3 : List Triple := Classify.Keys.row 7 0x8919a36957926a3ab47a
def s18_9_4 : List Triple := Classify.Keys.row 7 0x8919a36957926a37a4ab
def s18_9_5 : List Triple := Classify.Keys.row 7 0x8919a36957924a37a6ab
def s18_9_6 : List Triple := Classify.Keys.row 7 0x8919a36957923a47a6ab
def s18_9_7 : List Triple := Classify.Keys.row 4 0x8916939a579
def s18_9_8 : List Triple := Classify.Keys.row 4 0x7919a369589
def s18_9_9 : List Triple := Classify.Keys.row 4 0x7919a359689
def s18_9_10 : List Triple := Classify.Keys.row 4 0x7918939a569
def s18_9_11 : List Triple := Classify.Keys.row 4 0x7916939a589
def s18_9_12 : List Triple := Classify.Keys.row 4 0x7915939a689
def s18_9_13 : List Triple := Classify.Keys.row 4 0x7913958969a
def s18_9_14 : List Triple := Classify.Keys.row 4 0x5919a379689
def s18_9_15 : List Triple := Classify.Keys.row 7 0x3919a57968927a3ab46a
def s18_9_16 : List Triple := Classify.Keys.row 7 0x3919a57968927a36a4ab
def s18_9_17 : List Triple := Classify.Keys.row 7 0x3919a57968927a34a6ab
def s18_9_18 : List Triple := Classify.Keys.row 7 0x3919a57968926a3ab47a
def s18_9_19 : List Triple := Classify.Keys.row 7 0x3919a57968926a37a4ab
def s18_9_20 : List Triple := Classify.Keys.row 7 0x3919a57968924a37a6ab
def s18_9_21 : List Triple := Classify.Keys.row 7 0x3919a57968923a47a6ab
def s18_9_22 : List Triple := Classify.Keys.row 4 0x8919a369579
def s18_9_23 : List Triple := Classify.Keys.row 4 0x3919a579689
def s18_9_24 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_9_0 : List (List Triple) := [s18_9_1,s18_9_2,s18_9_3,s18_9_4,s18_9_5,s18_9_6]
private def maps18_9_0 : List Nat := [215826437896765381833495656398849,215826437896765381833495656398853,215826437896765381833495656398852,946151871999683390547705184124932,215826437896765381833495656398851,215826437896765381833495656398848,946151871999683390547705184124931,215826437896765381833495656398850,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_9_1 : List (List Triple) := [s18_9_15,s18_9_16,s18_9_17,s18_9_18,s18_9_19,s18_9_20,s18_9_21]
private def maps18_9_1 : List Nat := [215826437896765381833495656398850,215826437896765381833495656398854,215826437896765381833495656398853,215826437896765381833495656398849,946151871999683390547705184124933,215826437896765381833495656398852,215826437896765381833495656398848,946151871999683390547705184124932,215826437896765381833495656398851,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_9_2 : List (List Triple) := [s18_9_0,s18_9_22,s18_9_7,s18_9_8,s18_9_9,s18_9_10,s18_9_11,s18_9_12,s18_9_13,s18_9_14,s18_9_23]
private def maps18_9_2 : List Nat := [946144444359890400097436541124612,215826437896765381833495656398853,946144444359890400097436541124611,946144444359890400097436541124616,946144444359890400097436541124613,946144444359890400097436541124615,946144444359890400097436541124614,946144444359890400097436541124618,215826437896765381833495656398855,215819010256972391383227013398537,215819010256972391383227013398532,215819010256972391383227013398535,215826437896765381833495656398852,215826437896765381833495656398858,215826437896765381833495656398857,946144444359890400097436541124617,215826437896765381833495656398854,215826437896765381833495656398856,215819010256972391383227013398531,215819010256972391383227013398534,215819010256972391383227013398536,215826437896765381833495656398851,946151871999683390547705184124937,946151871999683390547705184124936,946151871999683390547705184124935,946151871999683390547705184124934,215819010256972391383227013398533,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946144444359890400097436541124608,215826437896765381833495656398850,946144444359890400097436541124609,215819010256972391383227013398530,946144444359890400097436541124610,215819010256972391383227013398528,946151871999683390547705184124930,215826437896765381833495656398848,215826437896765381833495656398849,946151871999683390547705184124928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_9_0 : allSteps graph18_9.1 kids18_9_0 (starPaths graph18_9.1 s18_9_22 0xb9876543210a 8) maps18_9_0 = true := by decide +kernel
  theorem branch18_9_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_9_0, Remainder graph18_9.1 B m keys) :
      Remainder graph18_9.1 s18_9_22 m keys :=
    reduce 0xb9876543210a 8 maps18_9_0 pass18_9_0 h
  private theorem pass18_9_1 : allSteps graph18_9.1 kids18_9_1 (starPaths graph18_9.1 s18_9_23 0xb9876543210a 8) maps18_9_1 = true := by decide +kernel
  theorem branch18_9_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_9_1, Remainder graph18_9.1 B m keys) :
      Remainder graph18_9.1 s18_9_23 m keys :=
    reduce 0xb9876543210a 8 maps18_9_1 pass18_9_1 h
  private theorem pass18_9_2LL : allSteps graph18_9.1 kids18_9_2 (List.take 10 (List.take 20 (starPaths graph18_9.1 s18_9_24 0xba8765432109 8))) (List.take 10 (List.take 20 maps18_9_2)) = true := by decide +kernel
  private theorem pass18_9_2LR : allSteps graph18_9.1 kids18_9_2 (List.drop 10 (List.take 20 (starPaths graph18_9.1 s18_9_24 0xba8765432109 8))) (List.drop 10 (List.take 20 maps18_9_2)) = true := by decide +kernel
  private theorem pass18_9_2L : allSteps graph18_9.1 kids18_9_2 (List.take 20 (starPaths graph18_9.1 s18_9_24 0xba8765432109 8)) (List.take 20 maps18_9_2) = true := divide 10 pass18_9_2LL pass18_9_2LR
  private theorem pass18_9_2RL : allSteps graph18_9.1 kids18_9_2 (List.take 10 (List.drop 20 (starPaths graph18_9.1 s18_9_24 0xba8765432109 8))) (List.take 10 (List.drop 20 maps18_9_2)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_9_2RR : allSteps graph18_9.1 kids18_9_2 (List.drop 10 (List.drop 20 (starPaths graph18_9.1 s18_9_24 0xba8765432109 8))) (List.drop 10 (List.drop 20 maps18_9_2)) = true := by decide +kernel
  private theorem pass18_9_2R : allSteps graph18_9.1 kids18_9_2 (List.drop 20 (starPaths graph18_9.1 s18_9_24 0xba8765432109 8)) (List.drop 20 maps18_9_2) = true := divide 10 pass18_9_2RL pass18_9_2RR
  private theorem pass18_9_2 : allSteps graph18_9.1 kids18_9_2 (starPaths graph18_9.1 s18_9_24 0xba8765432109 8) maps18_9_2 = true := divide 20 pass18_9_2L pass18_9_2R
  theorem branch18_9_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_9_2, Remainder graph18_9.1 B m keys) :
      Remainder graph18_9.1 s18_9_24 m keys :=
    reduce 0xba8765432109 8 maps18_9_2 pass18_9_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_9 : List Nat := [0x7896ab57b56948b36734a27a24623519a16814513b058047039012,0x7896ab57b56948b37a34626724a23519a16814513b058047039012,0x78967b56948b46a3ab35727a24523619a16815b134058047039012,0x7ab78956948b46a36b35726724523a19a16815b134058047039012,0x7ab78968b56946a35734b26724523a19a15b148136058047039012,0x78968b67a5694ab37b34525724623a19a15b148136058047039012,0x78967b58b5694ab36a34727a24623519a16814513b057048039012,0x7896ab58b56947b36734a27a24623519a16814513b057048039012,0x78967b58b5694ab37a34626a24723519a16814513b057048039012,0x7ab78958b56946b36734a26a24723519a16814513b057048039012,0x7896ab58b56947b37a34626724a23519a16814513b057048039012,0x7ab78958b56946b36a34726724a23519a16814513b057048039012,0x7ab78968b56945b36734a26a24723519a15814613b057048039012,0x7ab78968b56945b36a34726724a23519a15814613b057048039012,0x78967b58b56946a3ab34727a24523619a16814b135057048039012,0x7896ab58b56946737b34a27a24523619a16814b135057048039012,0x78967b58b56947a3ab34626a24523719a16814b135057048039012,0x7ab78958b56946736b34a26a24523719a16814b135057048039012,0x7896ab58b56947a37b34626724523a19a16814b135057048039012,0x7ab78958b56946a36b34726724523a19a16814b135057048039012,0x7ab78968b56946735b34a26a24523719a15814b136057048039012,0x7ab78968b56946a35b34726724523a19a15814b136057048039012,0x78b68957946a45b3ab36727a25623419a16b148135058047039012,0x78b68967a57945b3ab34625624a23719a16b148135058047039012,0x78b6ab68957945637a34b26724a23519a15b148136058047039012,0x78b68967a57946b3ab34525624a23719a15b148136058047039012,0x78b6ab68957945b37a34626724a23519a15614813b058047039012,0x68967b58b5794ab36a34727a24623519a15614813b078045039012,0x6ab68958b57947b36734a27a24623519a15614813b078045039012,0x68967b58b5794ab37a34626a24723519a15614813b078045039012,0x7ab68958b57946b36734a26a24723519a15614813b078045039012,0x6ab68958b57947b37a34626724a23519a15614813b078045039012,0x7ab68958b57946b36a34726724a23519a15614813b078045039012,0x7ab68957956b48b36734a26a24723519a15814613b078045039012,0x7ab68957956b48b36a34726724a23519a15814613b078045039012,0x68958b57947b46a3ab36727a25623419a16b148135078045039012,0x68958b5794ab46737b36a27a25623419a16b148135078045039012,0x68967a58b57947b3ab34625624a23719a16b148135078045039012,0x7ab68958b57946736a34b25624a23719a16b148135078045039012,0x68967a58b5794ab37b34625624723a19a16b148135078045039012,0x7ab68958b57946a36734b25624723a19a16b148135078045039012,0x7ab68957948b46736a35b25624a23719a16b158134078045039012,0x7ab68957948b46a36735b25624723a19a16b158134078045039012,0x7ab68957948b45636735b34a26a24719a16b158123078039025014,0x7ab68957948b45636a35b34726724a19a16b158123078039025014,0x7ab68957956b48b46736a34524a23719a15813b126078039025014,0x7ab68957956b48b46a36734524723a19a15813b126078039025014,0x68b67958957b4ab36a34727a24623519a15614813b078045039012,0x68b67958957b4ab37a34626a24723519a15614813b078045039012,0x6ab67958948b47a37b35625724623a19a16815b134078045039012,0x7ab67958948b46a36b35725624723a19a16815b134078045039012,0x68b67958947b46a3ab35727a25623419a15b148136078045039012,0x7ab68b67958946a35734b25624723a19a15b148136078045039012,0x78967b58b46a4573ab36927a25623419a16814b135059048037012,0x78967b58b47a4563ab36926a25723419a16814b135059048037012,0x7896ab58b56747b36934a27a24623519a16814513b059048037012,0x7ab78958b56746b36934a26a24723519a16814513b059048037012,0x7ab78968b56745b36934a26a24723519a15814613b059048037012,0x78968b67a57b4ab36934525624723a19a15814613b059048037012,0x68958b56747b46a3ab37934527a23619a16b148125078059024013,0x7ab68958b46a45737935634b26723a19a16b148125078059024013,0x6ab68957b48b46737935634a27a24519a15813b126078059023014,0x7ab68956b48b46737936a34525724a19a15813b126078059023014,0x68967a56b47b4583ab37925724a23619a18b146135078059034012,0x68967a57b4ab45837936b25624723a19a18b146135078059034012,0x68958b56747b46a3ab37927a24523619a16b148135078059034012,0x68967a58b47b4563ab37925724a23619a16b148135078059034012,0x7ab68956b48b45737936a26724a23519a15814613b078059034012,0x6ab68957b48b47a37935626724523a19a15814613b078059034012,0x68967b58b4ab45737936a27a24623519a15614813b078059034012,0x7ab68958b46b45737936a26724a23519a15614813b078059034012,0x68967a57b47846b3ab35925624a23719a18b145136079058034012,0x68967a56b4ab47837b35925724623a19a18b145136079058034012,0x78b68956747a46b3ab35926a24523719a15b148136079058034012,0x78b68967a46b4573ab35925624a23719a15b148136079058034012,0x78b6ab68946745b37a35925724a23619a15614813b079058034012,0x78b6ab68947a45b36735925724623a19a15614813b079058034012,0x78b58956747a46b3ab36926a24523719a16815b134079048035012,0x78b67a58946b4573ab36925624a23719a16815b134079048035012,0x78b58956b4ab46737a36926a25723419a16814513b079048035012,0x78b67a58956b4ab36934725724623a19a16814513b079048035012,0x67858957b47a46b3ab36926a24523719a18b156134079048035012,0x6ab67858947a45b37b36925724623a19a18b156134079048035012,0x68b67957b47846a3ab35927a25623419a15814b136089045037012,0x68b67957b4ab47836a35927a25623419a15814613b089045037012,0x7ab67958b47846b36a35925624a23719a16814513b089057034012,0x7ab68b67947845b36a35925624a23719a15814613b089057034012,0x7ab67958b47845636b35934a26a23719a16814b125089057024013,0x6ab67958b47845637b35934a27a23619a16814b125089057024013,0x68b6795784ab45637b36a35927a23419a15b148126089047025013,0x7ab68b67957845636a35934b24a23719a15b148126089047025013,0x7ab67957848b46a36b35925624723a19a16815b134089045037012,0x68b67957847b46a3ab35927a25623419a15b148136089045037012,0x7ab68b67957846a35934b25624723a19a15b148136089045037012,0x78b67956847a46b3ab35926a24523719a15b148136089057034012,0x78b67956b47a4683ab35926a24523719a15814b136089057034012,0x7ab67857956b48b36934a26a24723519a15814613b089045037012,0x6ab67858b57947b36934a27a24623519a15614813b089045037012,0x7ab67858b57946b36934a26a24723519a15614813b089045037012,0x67858b57947b46a3ab36927a25623419a16b148135089045037012,0x67b58b57947846a3ab36927a25623419a16814b135089045037012,0x7ab67857948b46a36935b25624723a19a16b158134089045037012,0x7ab67858b57946a36934b25624723a19a16b148135089045037012,0x7ab67857956b48b36934a26a24523719a15814613b089047035012,0x7ab67858b57946b36934a26a24523719a15614813b089047035012,0x78b67a57946b4583ab36925624a23719a16815b134089047035012,0x67857b56948b46a3ab37927a24523619a16b158134089047035012,0x6ab67857b56948b37934a27a24523619a15814613b089047035012,0x67b57856948b46a3ab37927a24523619a16815b134089047035012,0x7ab57856948b46a37936b26724523a19a16815b134089047035012,0x7ab68b57856946a37934b26724523a19a15b148136089047035012,0x78b67a56946b4583ab37925724a23619a16815b134089047035012,0x78b67a5694ab45837936b25724623a19a16815b134089047035012,0x67b58b5694ab47837936a27a24623519a16814513b089057034012,0x7ab58b56947846b37936a26724a23519a16814513b089057034012,0x7ab68b56947845b37936a26724a23519a15814613b089057034012,0x67858b56947b46a3ab37927a24523619a16b148135089057034012,0x67b58b56947846a3ab37927a24523619a16814b135089057034012,0x7ab58b56947846a37936b26724523a19a16814b135089057034012,0x78b6ab56947a46837935b26724523a19a15814b136089057034012,0x7ab68b56947846a37935b26724523a19a15814b136089057034012,0x67858b56947b46a3ab37934527a23619a16b148125089057024013,0x67b58b56947846a3ab37934527a23619a16814b125089057024013,0x7ab58b56947846a37936b34526723a19a16814b125089057024013,0x78968b56747b46a39a35b27a2452361ab169158134059048037012,0x78968b67a47b45639a35b25724a2361ab169158134059048037012,0x7ab78968b46745b39a35626a25723416915814a13b059048037012,0x7ab78968b56745b39a34626a24723516915814a13b059048037012,0x7ab68b67957845639a34b26a24723518915b14a136059048037012,0x7ab68b67957845b39a34626a24723518915614a13b059048037012,0x68b67957847b46a39a35b27a2452361ab189156134059048037012,0x68b67957847b46a39a35b27a2562341ab189145136059048037012,0x67957b56848b47a39a36b26a2452371ab189146135078059034012,0x7ab67958b46845739a36b25624a23718916a14b135078059034012,0x6ab67956848b45739a37b27a24623518915b14a136078059034012,0x6ab67958b47b46839a35727a24523618915614a13b078059034012,0x67957b56848b47a39a36b34526a2371ab189146125078059024013,0x68b67957b47a45839a35634b26a2371ab189146125078059024013,0x7ab67956848b45739a35b34626a23718916b14a125078059024013,0x7ab67958b46845739a35634b26a23718916b14a125078059024013,0x67957b56848b46a39a36b34727a2351ab189145126078059024013,0x6ab67956848b45739a37b34627a23518915b14a126078059024013,0x6ab67956848b47a39a37b34525723618915b14612a078059024013,0x6ab67958b47a46839a37b34525723618915614b12a078059024013,0x7ab67956848b46a39a35b34725723618916b14512a078059024013,0x7ab68b67946a45839a35b34725723618915614b12a078059024013,0x68b67957b4ab45839a35634727a24618916a13b125078059023014,0x67957b56848b46a39a36b34727a2451ab189135126078059023014,0x6ab67956848b47a39a37b34525724618915b13612a078059023014,0x7ab68b67946a45839a35734b25624718915b13612a078059023014,0x68957856b4ab46739a37b27a24523618b16a159134079048035012,0x7ab68957846745b39a36b25624a23718b16a159134079048035012,0x68b5785694ab46739a37b27a24523618916a15b134079048035012,0x6ab68957846745b39a37b27a25623418b15914a136079048035012,0x7ab68957856b46739a34b26a24523718b15914a136079048035012,0x67858b56947a46b39a37b26a2572341ab189145136079048035012,0x7ab68b57856946739a34b26a24523718915b14a136079048035012,0x7ab67858b56946b39a34725724a23618916a14513b079048035012,0x68b5785694ab46739a37b34527a23618916a15b124079048025013,0x68b57856947b46a39a36735b27a2341ab189145126079048025013,0x68b67a57856947b39a35b34624a2371ab189145126079048025013,0x7ab67858b56946a39a35734b24723618916b14512a079048025013,0x68b67a5785694ab39a37b34524723618915b14612a079048025013,0x7ab68b57856946a39a35b34726724518914b13612a079048023015,0x78b68956747a46b39a35b26a2452371ab159148136079058034012,0x78b68967a46b45739a35b25624a2371ab159148136079058034012,0x78b68956b4ab45739a36727a24623516a15914813b079058034012,0x78b68956b4ab46739a35727a24523616a15914813b079058034012,0x6ab68956747845b39a37b27a24623518b15914a136079058034012,0x7ab68956747846b39a35b26a24523718b15914a136079058034012,0x68b67a56947845b39a37b25724a2361ab189146135079058034012,0x67857b56948b47a39a36b26a2452371ab189146135079058034012,0x6ab67856948b45739a37b27a24623518915b14a136079058034012,0x68b57b5694ab47839a36727a24623518916a14513b079058034012,0x67857b56948b47a39a36b34526a2371ab189146125079058024013,0x7ab67856948b45739a35b34626a23718916b14a125079058024013,0x68b57b56947846a39a36734b27a2351ab189145126079058024013,0x7ab67856948b46a39a35b34725723618916b14512a079058024013,0x68b67a5694ab47839a37b34525723618915b14612a079058024013,0x7ab68b56947845b39a35734626724a18916a13b125079058023014,0x68b67a56947845b39a37b34625724a1ab189135126079058023014,0x7ab68b56947846a39a35734b26724518915b13612a079058023014,0x78b67956847a46b39a35b26a2452371ab159148136089057034012,0x6ab67956847845b39a37b27a24623518b15914a136089057034012,0x7ab67956847846b39a35b26a24523718b15914a136089057034012,0x7ab67958b47846b39a35626a24523716815914a13b089057034012,0x7ab67957856b48b39a34626a24523716815914a13b089047035012,0x7ab68b67957845b39a34625624a23716a15914813b089047035012,0x67957856b48b46a39a37b27a2452361ab168159134089047035012,0x68b67957846a45b39a37b27a2562341ab159148136089047035012,0x68b67957847b46a39a35b27a2562341ab159148136089045037012,0x7ab67958b47846b39a35626a25723416815914a13b089045037012,0x7ab67957856b48b39a34626a24723516815914a13b089045037012,0x7ab67958b47846a39a36b34525623716815914b12a089057024013,0x68b67957846a45b39a37b35627a2341ab159148126089047025013,0x7ab67857956b48b39a34626a24723516915814a13b089045037012,0x67858b57947b46a39a36b27a2562341ab169148135089045037012,0x7ab67857956b48b39a34626a24523716915814a13b089047035012,0x67857956b48b46a39a37b27a2452361ab169158134089047035012,0x78969a58b56747b36b34a27a2462351ab168145139059048037012,0x78969a67b58b47a35634b25724623a1ab168145139059048037012,0x78969a68b56747b35b34a27a2452361ab158146139059048037012,0x78969a68b57b47a35634b26724523a1ab158146139059048037012,0x78b69a58956b46737a34b25724a2361ab168145139079048035012,0x78b69a58956b47a36734b25724623a1ab168145139079048035012,0x78b69a58946b4573ab36727a25623416815b14a139079048035012,0x78b69a58956746b3ab34727a24523616815b14a139079048035012,0x69a67858957b46b3ab34727a24523618b15614a139079048035012,0x7ab69a67858945b36b34725724623a18b15614a139079048035012,0x78b69a57946b4583ab36727a25623416815b14a139089047035012,0x69a67857956b48b37b34a27a2452361ab158146139089047035012,0x69a67858b57946b37b34a27a2452361ab156148139089047035012,0x7ab69a67857948b35b34625624723a16b15814a139089045037012,0x69a67858b57947b36b34a27a2462351ab156148139089045037012,0x78969a68b56745b37b34a27a2462351ab159148136058047039012,0x78969a68b57b45637a34b26724a2351ab159148136058047039012,0x78969a57b48b45637a36b26724a2351ab168159134058047039012,0x78969a67b48b45637a35b25724a2361ab168159134058047039012,0x7ab78969a56b48b35734626724523a16815914a13b058047039012,0x7ab78969a56b48b36734525724623a16815914a13b058047039012,0x78969a58b47b45637a36b26724a2351ab168159134057048039012,0x78969a58b47a46b37b35626724523a1ab168159134057048039012,0x7ab78969a58b45636b34726724a23516815914b13a057048039012,0x7ab78969a58b46736b34525624a23716815914b13a057048039012,0x7ab78969a58b46b35634726724523a16815914a13b057048039012,0x7ab78969a58b46b36734525624723a16815914a13b057048039012,0x78b69a56847a46b37935b26724523a1ab159148136089057034012,0x69a67856b47b4583ab37927a24623518b15914a136089057034012,0x69a67b56847845b3ab37927a24623518b15914a136089057034012,0x7ab69a56847846b37935b26724523a18b15914a136089057034012,0x7ab69a67846b45837935b25624723a18b15914a136089057034012,0x7ab69a56847845b37936b26724a23518b15914613a089057034012,0x7ab69a58b47845637936b26724a23516815914b13a089057034012,0x69a67b5684ab47837935b27a24523618b15914613a089057034012,0x78b69a5684ab46737935b27a24523616b15914813a089057034012,0x7ab69a58b47846b37935626724523a16815914a13b089057034012,0x69a67857b46b4583ab37927a25623418b15914a136089047035012,0x69a67857b4ab45837936b27a25623418b15914613a089047035012,0x7ab69a67856b45837934b25724a23618b15914613a089047035012,0x7ab69a67858b45637934b25724a23616b15914813a089047035012,0x7ab69a67856b45837934b25724623a18b15914a136089047035012,0x7ab69a57856b48b37934626724523a16815914a13b089047035012,0x69a67858b47b45637936b34a27a2351ab159148126089057024013,0x7ab69a58b47845637936b34a26723516815914b12a089057024013,0x69a67858b46b45737b35934a27a2361ab189156124079048025013,0x69a68b57846745b37b35934a27a2361ab189156124079048025013,0x69a68b57847a45b37b35934626723a1ab189156124079048025013,0x69a68b57847b4563ab36735927a23418915b14a126079048025013,0x7ab69a68b57845636735934b24723a18915b14a126079048025013,0x69a68b57846745b37b35934a27a2561ab189136124079048023015,0x7ab69a67857948b35b34625624a23718916b14513a058047039012,0x7ab69a67857948b36b34525624a23718915b14613a058047039012,0x69a67857956b48b37b34a27a2452361ab189146135058047039012,0x69a67857956b48b37b34a27a2462351ab189145136058047039012,0x69a67856b48b47a37b35925724623a1ab189145136079058034012,0x69a68b5674ab47837b35927a24523618915b14613a079058034012,0x7ab69a67848b45736b35925624a23718915b14613a079058034012,0x7ab69a68b47845b36735925724623a18915614a13b079058034012,0x69a67856b48b45737b35934a27a2361ab189146125079058024013,0x69a68b56747845b37b35934a27a2361ab189146125079058024013,0x69a67856b48b47a37b35934625723a1ab189145126079058024013,0x7ab69a67848b45636b35934725723a18915b14a126079058024013,0x7ab69a68b47845636735934b25723a18915b14a126079058024013,0x69a68b56747845b37b35934a27a2461ab189136125079058023014,0x69a68b57b47845637a35934b26724a1ab189136125079058023014,0x7ab69a68b47845636735934b25724a18915b13a126079058023014,0x69a58b57947b46837a36b26724a2351ab189156134078045039012,0x7ab69a58b57946836b34726724a23518915614b13a078045039012,0x69a67b57956848b3ab34727a24623518915b14a136078045039012,0x7ab69a57956848b36b34726724a23518915b14613a078045039012,0x69a58b57947b4683ab36727a25623418916b14a135078045039012,0x7ab69a58b57946836734b25624723a18916b14a135078045039012,0x69a68b57947b45836735b34a27a2461ab189156123078039025014,0x69a58b57947b46837a36b34526724a1ab189156123078039025014,0x69a68b57947b45837a35b34626724a1ab189156123078039025014,0x69a68b5794ab46745837b35627a23418915b13a126078039025014,0x7ab69a57956848b46736b34524a23718915b13a126078039025014,0x7ab69a68b57946745835634b24a23718915b13a126078039025014,0x69a67b57956848b47a3ab34524623718915b13612a078039025014,0x69a67b58b5794ab46837a34524723618915613b12a078039025014,0x69a68b57947b45836735b34a27a2561ab189146123078039024015,0x69a58b57947b4683ab36734527a25618916b14a123078039024015,0x69a67b58b57947a4683ab34525623718914b13612a078039024015,0x7ab69a68b57946745835b34a25623718914b13612a078039024015,0x7ab69a56848b45737936b26724a23518915b14613a078059034012,0x7ab69a58b46845737936b26724a23518915614b13a078059034012,0x7ab69a56848b46737935b25724a23618916b14513a078059034012,0x7ab69a68b46745837935b25724a23618915614b13a078059034012,0x69a57b56848b4673ab37927a24523618916b14a135078059034012,0x69a58b56747b4683ab37927a24523618916b14a135078059034012,0x69a67b56848b4573ab37927a24623518915b14a136078059034012,0x69a68b56747b4583ab37927a24623518915b14a136078059034012,0x69a57b56848b47a37936b26724523a1ab189146135078059034012,0x69a67b56848b47a37935b25724623a1ab189145136078059034012,0x69a67b56848b45737935b34a27a2361ab189146125078059024013,0x69a68b56747b45837935b34a27a2361ab189146125078059024013,0x69a57b56848b47a37936b34526723a1ab189146125078059024013,0x69a68b57b47a45837935634b26723a1ab189146125078059024013,0x69a57b56848b4673ab37934527a23618916b14a125078059024013,0x69a58b56747b4683ab37934527a23618916b14a125078059024013,0x7ab69a56848b45737935b34626723a18916b14a125078059024013,0x7ab69a58b46845737935634b26723a18916b14a125078059024013,0x69a57b56848b46737936b34a27a2351ab189145126078059024013,0x69a58b56747b46837936b34a27a2351ab189145126078059024013,0x69a67b56848b47a37935b34625723a1ab189145126078059024013,0x69a67b58b47a46837935634b25723a1ab189145126078059024013,0x69a67b56848b4573ab37934627a23518915b14a126078059024013,0x69a68b56747b4583ab37934627a23518915b14a126078059024013,0x7ab69a56848b46737936b34525723a18915b14a126078059024013,0x7ab69a68b46745837935634b25723a18915b14a126078059024013,0x69a57b56848b47a3ab37934626723518916b14512a078059024013,0x69a68b57b47a4583ab37934626723518915614b12a078059024013,0x7ab69a56848b45737936b34a26723518915b14612a078059024013,0x7ab69a58b46845737936b34a26723518915614b12a078059024013,0x69a67b56848b47a3ab37934525723618915b14612a078059024013,0x69a67b58b47a4683ab37934525723618915614b12a078059024013,0x7ab69a56848b46737935b34a25723618916b14512a078059024013,0x7ab69a68b46745837935b34a25723618915614b12a078059024013,0x69a67b56848b45737935b34a27a2461ab189136125078059023014,0x69a68b56747b45837935b34a27a2461ab189136125078059023014,0x7ab69a56848b45737935b34626724a18916b13a125078059023014,0x7ab69a58b46845737935634b26724a18916b13a125078059023014,0x69a57b56848b46737936b34a27a2451ab189135126078059023014,0x69a58b56747b46837936b34a27a2451ab189135126078059023014,0x7ab69a56848b46737936b34525724a18915b13a126078059023014,0x7ab69a68b46745837935634b25724a18915b13a126078059023014,0x69a57b56848b47a3ab37934626724518916b13512a078059023014,0x69a67b56848b47a3ab37934525724618915b13612a078059023014,0x79a68958b56746b37b34a26a2472351ab159148136078045039012,0x79a68967b58b46a35734b25624723a1ab159148136078045039012,0x79a68958b4ab46737b35626a25723416b15914813a078045039012,0x79a68958b5674ab37b34626a24723516b15914813a078045039012,0x79a68967b58b4ab35634725724623a16a15914813b078045039012,0x79a68967b58b4ab35734625624723a16a15914813b078045039012,0x79a78b68956b46a35734b26724523a1ab159148136058047039012,0x79a68b58957b46736a34b25624a2371ab169148135078045039012,0x79a68b58957b46a36734b25624723a1ab169148135078045039012,0x79a68b5894ab46737b35626a25723416915b14813a078045039012,0x79a68b5895674ab37b34626a24723516915b14813a078045039012,0x79a58b56947b4683ab36726a25723418916b14a135078045039012,0x79a67b58b5694683ab34725724a23618916a14b135078045039012,0x79a67857b56948b36b34a26a2452371ab189146135058047039012,0x79a67857b56948b3ab34626a24523718916b14a135058047039012,0x79a6ab67856948b37b34525724623a18915b14a136058047039012,0x79a6ab67856948b37b34525724a23618915b14613a058047039012,0x79a67858b56947b36b34a26a2452371ab189146135057048039012,0x79a67858b56947b3ab34626a24523718916b14a135057048039012,0x79a67858b56946b37b34a26a2472351ab189145136057048039012,0x79a67858b5694ab37b34626a24723518916b14513a057048039012,0x79a67b58b56946845736a34b24a2371ab189135126078039025014,0x79a68b57b56946745836a34b24a2371ab189135126078039025014,0x79a68b57b56946a45836734b24723a1ab189135126078039025014,0x79a58b5694ab46845737b36a26723418916b13512a078039025014,0x79a68b56947b4583ab35734626724a18916a15b123078039025014,0x79a68b56947b46a4583ab35726723418915b13612a078039025014,0x79a68b57b56946a4583ab34726723518914b13612a078039024015,0x79a68b57b5694ab45836a34726723518914613b12a078039024015,0x79a58b5694ab46845737b36a26723518916b13412a078039024015,0x79a6ab58b56946845737b34a26723518914b13612a078039024015,0x79a58b56947b4683ab36734526a25718916b14a123078039024015,0x79a6ab58b56947b46836734525723a18914a13b126078039024015,0x79a68b56947b45836735b34a26a2571ab189146123078039024015,0x79a68b56947b46a45836735b25723a1ab189134126078039024015,0x79a68958b46b45737b36a26724a2351ab156148139078059034012,0x79a68958b47b46a36b35726724523a1ab156148139078059034012,0x79a68956b48b45737b36a26724a2351ab158146139078059034012,0x79a68967b48b45736a35b25624a2371ab158146139078059034012,0x79a68957b48b4563ab36726a24723516b15814a139078059034012,0x79a68957b48b4673ab35626a24523716b15814a139078059034012,0x79a6ab68947b45836735b25724623a18b15614a139078059034012,0x79a68957b46b4583ab36726a24723518b15614a139078059034012,0x79a78b68956745b36b34a26a2472351ab158146139059048037012,0x79a78b68956b45736a34b26724a2351ab158146139059048037012,0x79a78b68946745b3ab35626a25723416b15814a139059048037012,0x79a78b68956745b3ab34626a24723516b15814a139059048037012,0x79a78b68956b4573ab34626724a23516a15814b139059048037012,0x79a78b68956b4673ab34525724a23616a15814b139059048037012,0x79a68957856b47b3ab34626724a23518b16a145139059048037012,0x79a68967b5784ab35b34625624723a18b16a145139059048037012,0x79a68967b57845b3ab34626a24723518b15614a139059048037012,0x79a6ab68957847b35b34626724523a18b15614a139059048037012,0x79a68956b48b46737b36a34525724a1ab158139126078059023014,0x79a68967b48b45636a35b34725724a1ab158139126078059023014,0x79a68957b48b46a3ab35634726724516b15813912a078059023014,0x79a68957b48b46a3ab36734525624716b15813912a078059023014,0x79a67858b47b4563ab36926a25723418916b14a135059048037012,0x79a68b57847b4563ab36926724a23518916a15b134059048037012,0x79a68b57847b46a36935b26724523a1ab189156134059048037012,0x79a6ab67858b47b36934525724623a18915614a13b059048037012,0x79a57b56848b4673ab36926a24523718916b14a135078059034012,0x79a58b56747b4683ab36926a24523718916b14a135078059034012,0x79a67b58b4684573ab36925624a23718916a14b135078059034012,0x79a68b57b4674583ab36925624a23718916a14b135078059034012,0x79a58b5674ab46837b36926a24723518916b14513a078059034012,0x79a68b5674ab45837b36926a24723518915b14613a078059034012,0x79a6ab56848b45737b36926724a23518915b14613a078059034012,0x79a6ab58b46845737b36926724a23518915614b13a078059034012,0x79a67b58b4ab46836935725624723a18916a14513b078059034012,0x79a6ab58b47b46836935726724523a18915614a13b078059034012,0x79a67b56848b45736935b34a26a2371ab189146125078059024013,0x79a68b56747b45836935b34a26a2371ab189146125078059024013,0x79a57b56848b4673ab36934526a23718916b14a125078059024013,0x79a58b56747b4683ab36934526a23718916b14a125078059024013,0x79a67b56848b46a36935b34725723a1ab189145126078059024013,0x79a6ab56848b46737b36934525723a18915b14a126078059024013,0x79a57b56848b46a3ab36934726723518916b14512a078059024013,0x79a68b57b46a4583ab36934726723518915614b12a078059024013,0x79a6ab56848b45737b36934a26723518915b14612a078059024013,0x79a6ab58b46845737b36934a26723518915614b12a078059024013,0x79a58b5674ab46837b36934526a24718916b13a125078059023014,0x79a6ab56848b46737b36934525724a18915b13a126078059023014,0x79a57b56848b46a3ab36934726724518916b13512a078059023014,0x79a6ab58b47b46836935734a26724518915613b12a078059023014,0x79a78b56946b4583ab36726a24723516815b14a139089057034012,0x79a58b56947846b37b36a26724a2351ab168145139089057034012,0x79a68b56947845b37b36a26724a2351ab158146139089057034012,0x79a67857b56948b36b34a26a2452371ab158146139089047035012,0x79a67857b56948b3ab34626a24523716b15814a139089047035012,0x79a68b5785694ab37b34626724523a16a15b148139089047035012,0x79a67b57856948b3ab34626a24523716815b14a139089047035012,0x79a6ab57856948b37b34626724523a16815b14a139089047035012,0x79a78b56946b4583ab36726a25723416815b14a139089047035012,0x79a78b6ab56945836734b25724623a16815b14a139089047035012,0x79a67857b56948b36b34a26a2472351ab158146139089045037012,0x79a67857b56948b3ab34626a24723516b15814a139089045037012,0x79a68b57b56947836a34b26724a2351ab158146139089045037012,0x79a68b57b5694783ab34626724a23516a15814b139089045037012,0x79a68b57856947b3ab34626724a23516a15b148139089045037012,0x79a67b57856948b3ab34626a24723516815b14a139089045037012,0x79a67856b4ab45837b36926a24723518b15914613a089057034012,0x79a67858b4ab45637b36926a24723516b15914813a089057034012,0x79a6ab56847845b37b36926724a23518b15914613a089057034012,0x79a6ab58b47845637b36926724a23516815914b13a089057034012,0x79a67b5684ab47836935b26a24523718b15914613a089057034012,0x79a78b5684ab46736935b26a24523716b15914813a089057034012,0x79a6ab67847b45836935b25624a23718b15914613a089057034012,0x79a78b6ab46745836935b25624a23716815914b13a089057034012,0x79a67857b46b4583ab36925624a23718b16a159134089047035012,0x79a6ab67857b45836934b25624a23718b15914613a089047035012,0x79a57856b48b46a37b36926724523a1ab168159134089047035012,0x79a67856b4ab45837b36925724623a18b16a159134089047035012,0x79a67856b4ab45837b36926a25723418b15914613a089047035012,0x79a67858b4ab45637b36926a25723416b15914813a089047035012,0x79a67b57848b46a36935b25624723a1ab168159134089045037012,0x79a6ab58b47845637b36934a26723516815914b12a089057024013,0x79a67858b47b46a3ab36934525623716b15914812a089057024013,0x79a67b58b47846a3ab36934525623716815914b12a089057024013,0x79a78b5684ab46736b35926a24523716915b14813a089057034012,0x79a67858b47b45636b35934a26a2371ab169148125089057024013,0x79a68b5784ab45637b36a35926723416915b14812a089047025013,0x79a67857b48b46a36b35925624723a1ab169158134089045037012,0x79a6ab67857b48b35934625624723a16915814a13b089045037012]
theorem sub18_9 : reps18_9 ⊆ reps18_9 := fun _ h => h
private def u18_9_0x0 := Classify.Keys.row 5 0x08919a379569027
private def u18_9_0x0x0 := Classify.Keys.row 6 0x08919a379569027013
private def u18_9_0x0x1 := Classify.Keys.row 6 0x08919a379569027014
private def u18_9_0x0x2 := Classify.Keys.row 6 0x08919a379569027015
private def u18_9_0x1 := Classify.Keys.row 5 0x08919a379569047
private def u18_9_0x1x0 := Classify.Keys.row 6 0x08919a379569047012
private def u18_9_0x1x1 := Classify.Keys.row 6 0x08919a379569047013
private def u18_9_0x1x2 := Classify.Keys.row 6 0x08919a379569047015
private def u18_9_0x2 := Classify.Keys.row 5 0x08919a379569057
private def u18_9_0x2x0 := Classify.Keys.row 6 0x08919a379569057012
private def u18_9_0x2x1 := Classify.Keys.row 6 0x08919a379569057013
private def u18_9_0x2x2 := Classify.Keys.row 6 0x08919a379569057014
private def u18_9_7x0 := Classify.Keys.row 5 0x08916939a579027
private def u18_9_7x0x0 := Classify.Keys.row 6 0x08916939a579027013
private def u18_9_7x0x1 := Classify.Keys.row 6 0x08916939a579027014
private def u18_9_7x0x2 := Classify.Keys.row 6 0x08916939a579027015
private def u18_9_7x1 := Classify.Keys.row 5 0x08916939a579037
private def u18_9_7x1x0 := Classify.Keys.row 6 0x08916939a579037012
private def u18_9_7x1x1 := Classify.Keys.row 6 0x08916939a579037014
private def u18_9_7x1x2 := Classify.Keys.row 6 0x08916939a579037015
private def u18_9_7x2 := Classify.Keys.row 5 0x08916939a579047
private def u18_9_8x0 := Classify.Keys.row 5 0x07919a369589018
private def u18_9_8x0x0 := Classify.Keys.row 6 0x07919a369589018023
private def u18_9_8x0x1 := Classify.Keys.row 6 0x07919a369589018024
private def u18_9_8x0x2 := Classify.Keys.row 6 0x07919a369589018025
private def u18_9_8x1 := Classify.Keys.row 5 0x07919a369589048
private def u18_9_8x1x0 := Classify.Keys.row 6 0x07919a369589048168
private def u18_9_8x1x1 := Classify.Keys.row 6 0x07919a36958904818b
private def u18_9_9x0 := Classify.Keys.row 5 0x07919a359689018
private def u18_9_9x0x0 := Classify.Keys.row 6 0x07919a359689018023
private def u18_9_9x0x1 := Classify.Keys.row 6 0x07919a359689018034
private def u18_9_9x1 := Classify.Keys.row 5 0x07919a359689048
private def u18_9_9x1x0 := Classify.Keys.row 6 0x07919a359689048013
private def u18_9_9x1x1 := Classify.Keys.row 6 0x07919a359689048023
private def u18_9_9x2 := Classify.Keys.row 5 0x07919a359689058
private def u18_9_9x2x0 := Classify.Keys.row 6 0x07919a359689058148
private def u18_9_9x2x1 := Classify.Keys.row 6 0x07919a35968905818b
private def u18_9_10x0 := Classify.Keys.row 5 0x07918939a569048
private def u18_9_10x0x0 := Classify.Keys.row 6 0x07918939a569048578
private def u18_9_10x0x1 := Classify.Keys.row 6 0x07918939a56904858b
private def u18_9_10x1 := Classify.Keys.row 5 0x07918939a569058
private def u18_9_10x1x0 := Classify.Keys.row 6 0x07918939a569058012
private def u18_9_10x1x1 := Classify.Keys.row 6 0x07918939a569058013
private def u18_9_10x1x2 := Classify.Keys.row 6 0x07918939a569058014
private def u18_9_11x0 := Classify.Keys.row 5 0x07916939a589018
private def u18_9_11x0x0 := Classify.Keys.row 6 0x07916939a589018023
private def u18_9_11x0x1 := Classify.Keys.row 6 0x07916939a589018024
private def u18_9_11x0x1x0 := Classify.Keys.row 7 0x07916939a589018024035
private def u18_9_11x0x1x0x0 := Classify.Keys.row 8 0x07916939a589018024035468
private def u18_9_11x0x1x0x1 := Classify.Keys.row 8 0x07916939a589018024035478
private def u18_9_11x0x1x0x2 := Classify.Keys.row 8 0x07916939a58901802403548b
private def u18_9_11x0x2 := Classify.Keys.row 6 0x07916939a589018025
private def u18_9_11x1 := Classify.Keys.row 5 0x07916939a589048
private def u18_9_12x0 := Classify.Keys.row 5 0x07915939a689018
private def u18_9_12x0x0 := Classify.Keys.row 6 0x07915939a689018023
private def u18_9_12x0x1 := Classify.Keys.row 6 0x07915939a689018024
private def u18_9_12x0x2 := Classify.Keys.row 6 0x07915939a689018025
private def u18_9_12x1 := Classify.Keys.row 5 0x07915939a689048
private def u18_9_12x2 := Classify.Keys.row 5 0x07915939a689058
private def u18_9_12x2x0 := Classify.Keys.row 6 0x07915939a689058148
private def u18_9_12x2x1 := Classify.Keys.row 6 0x07915939a68905818b
private def u18_9_13x0 := Classify.Keys.row 5 0x07913958969a018
private def u18_9_13x0x0 := Classify.Keys.row 6 0x07913958969a018023
private def u18_9_13x0x1 := Classify.Keys.row 6 0x07913958969a018024
private def u18_9_13x0x2 := Classify.Keys.row 6 0x07913958969a018025
private def u18_9_13x1 := Classify.Keys.row 5 0x07913958969a048
private def u18_9_14x0 := Classify.Keys.row 5 0x05919a379689018
private def u18_9_14x0x0 := Classify.Keys.row 6 0x05919a379689018023
private def u18_9_14x0x1 := Classify.Keys.row 6 0x05919a379689018034
private def u18_9_14x1 := Classify.Keys.row 5 0x05919a379689048
private def u18_9_14x2 := Classify.Keys.row 5 0x05919a379689078
private def u18_9_14x2x0 := Classify.Keys.row 6 0x05919a379689078012
private def u18_9_14x2x1 := Classify.Keys.row 6 0x05919a379689078013
private def u18_9_14x2x2 := Classify.Keys.row 6 0x05919a379689078014
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_9_0x0x0 : Remainder graph18_9.1 u18_9_0x0x0 18 reps18_9 :=
    close reps18_9 [x4,x11,x17,x14,x15,x20,x21,x28,x23,x24,x36,x31,x32,x37,x56,x58,x46,x51,x59,x52,x62] [946144444359890400097436541125036, 946144444359890400097436541125031, 946144444359890400097436541125032, 946144444359890400097436541125033, 946144444359890400097436541125034, 946144444359890400097436541125035] sub18_9 (by decide +kernel)
  private theorem end18_9_0x0x1 : Remainder graph18_9.1 u18_9_0x0x1 18 reps18_9 :=
    close reps18_9 [x2,x11,x17,x12,x14,x15,x28,x21,x22,x23,x56,x58,x40,x46,x51,x41,x47,x52,x36,x43,x54,x30,x32,x38,x39] [946144444359890400097436541125027, 946144444359890400097436541125025, 946144444359890400097436541125024, 946144444359890400097436541125030, 215826437896765381833495656398942, 946144444359890400097436541125029, 946144444359890400097436541125026, 946144444359890400097436541125028] sub18_9 (by decide +kernel)
  private theorem end18_9_0x0x2 : Remainder graph18_9.1 u18_9_0x0x2 18 reps18_9 :=
    close reps18_9 [x2,x11,x17,x12,x15,x20,x23,x28,x46,x47,x31,x50,x56,x58,x51,x59,x52,x62,x36,x55] [215826437896765381833495656398943, 946144444359890400097436541125021, 946144444359890400097436541125022, 946144444359890400097436541125023] sub18_9 (by decide +kernel)
  private theorem end18_9_0x0 : Remainder graph18_9.1 u18_9_0x0 18 reps18_9 := by
    apply split_at [x0]
    have h : ends graph18_9.1 u18_9_0x0 [x0] = [u18_9_0x0x0,u18_9_0x0x1,u18_9_0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_0x0x0,List.forall_mem_cons.mpr ⟨end18_9_0x0x1,List.forall_mem_cons.mpr ⟨end18_9_0x0x2,(by simp)⟩⟩⟩
  private theorem end18_9_0x1x0 : Remainder graph18_9.1 u18_9_0x1x0 18 reps18_9 :=
    close reps18_9 [x2,x17,x12,x13,x14,x15,x25,x28,x21,x22,x23,x56,x58,x46,x51,x41,x47,x52,x36,x43,x54,x30,x32,x38,x39] [946151871999683390547705184125038, 215819010256972391383227013398975, 946151871999683390547705184125034, 946151871999683390547705184125035, 946151871999683390547705184125040, 946151871999683390547705184125039, 946151871999683390547705184125037, 946151871999683390547705184125036] sub18_9 (by decide +kernel)
  private theorem end18_9_0x1x1 : Remainder graph18_9.1 u18_9_0x1x1 18 reps18_9 :=
    close reps18_9 [x1,x17,x11,x13,x14,x15,x36,x21,x30,x31,x32,x56,x58,x25,x46,x51,x41,x43] [215819010256972391383227013398976, 215826437896765381833495656398936, 215826437896765381833495656398935, 215826437896765381833495656398933] sub18_9 (by decide +kernel)
  private theorem end18_9_0x1x2 : Remainder graph18_9.1 u18_9_0x1x2 18 reps18_9 :=
    close reps18_9 [x1,x17,x11,x12,x46,x47,x23,x31,x56,x58,x25,x51,x41,x28,x36,x43,x39] [215819010256972391383227013398977, 215826437896765381833495656398931, 215826437896765381833495656398932, 215826437896765381833495656398934] sub18_9 (by decide +kernel)
  private theorem end18_9_0x1 : Remainder graph18_9.1 u18_9_0x1 18 reps18_9 := by
    apply split_at [x0]
    have h : ends graph18_9.1 u18_9_0x1 [x0] = [u18_9_0x1x0,u18_9_0x1x1,u18_9_0x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_0x1x0,List.forall_mem_cons.mpr ⟨end18_9_0x1x1,List.forall_mem_cons.mpr ⟨end18_9_0x1x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_9_0x2x0 : Remainder graph18_9.1 u18_9_0x2x0 18 reps18_9 :=
    close reps18_9 [x2,x14,x17,x12,x15,x20,x23,x25,x28,x21,x24,x47,x31,x50,x56,x58,x51,x59,x52,x62,x36,x54,x65,x32,x55] [946151871999683390547705184125044, 946151871999683390547705184125046, 946151871999683390547705184125045, 946151871999683390547705184125042, 946151871999683390547705184125041, 946151871999683390547705184125048, 946151871999683390547705184125047, 946151871999683390547705184125043] sub18_9 (by decide +kernel)
  private theorem end18_9_0x2x1 : Remainder graph18_9.1 u18_9_0x2x1 18 reps18_9 :=
    close reps18_9 [x1,x14,x17,x11,x15,x20,x31,x36,x21,x32,x37,x47,x23,x50,x56,x58,x25,x51,x59,x54] [946151871999683390547705184125049, 946151871999683390547705184125051, 946151871999683390547705184125050, 215819010256972391383227013398979, 215819010256972391383227013398978, 215826437896765381833495656398939] sub18_9 (by decide +kernel)
  private theorem end18_9_0x2x2 : Remainder graph18_9.1 u18_9_0x2x2 18 reps18_9 :=
    close reps18_9 [x1,x14,x17,x11,x12,x47,x23,x31,x56,x58,x25,x40,x51,x28,x36,x43,x54,x22,x39] [215826437896765381833495656398938, 215826437896765381833495656398937, 215826437896765381833495656398941, 215826437896765381833495656398940] sub18_9 (by decide +kernel)
  private theorem end18_9_0x2 : Remainder graph18_9.1 u18_9_0x2 18 reps18_9 := by
    apply split_at [x0]
    have h : ends graph18_9.1 u18_9_0x2 [x0] = [u18_9_0x2x0,u18_9_0x2x1,u18_9_0x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_0x2x0,List.forall_mem_cons.mpr ⟨end18_9_0x2x1,List.forall_mem_cons.mpr ⟨end18_9_0x2x2,(by simp)⟩⟩⟩
  theorem end18_9_0 : Remainder graph18_9.1 s18_9_0 18 reps18_9 := by
    apply split_at [x6]
    have h : ends graph18_9.1 s18_9_0 [x6] = [u18_9_0x0,u18_9_0x1,u18_9_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_0x0,List.forall_mem_cons.mpr ⟨end18_9_0x1,List.forall_mem_cons.mpr ⟨end18_9_0x2,(by simp)⟩⟩⟩
  theorem end18_9_1 : Remainder graph18_9.1 s18_9_1 18 reps18_9 :=
    close reps18_9 [x6,x1,x2,x0,x3,x21,x24,x11,x22,x33,x12,x30,x51,x52,x55,x56,x59,x62,x17,x41,x20,x44] [946151871999683390547705184125027, 946151871999683390547705184125028, 946144444359890400097436541125054, 946144444359890400097436541125053, 215826437896765381833495656398944, 215826437896765381833495656398951, 215826437896765381833495656398946, 215826437896765381833495656398952] sub18_9 (by decide +kernel)
  theorem end18_9_2 : Remainder graph18_9.1 s18_9_2 18 reps18_9 :=
    close reps18_9 [x6,x1,x2,x0,x3,x21,x24,x11,x22,x33,x37,x12,x51,x52,x15,x39,x56,x59,x62,x17,x41,x20,x44] [946151871999683390547705184125025, 215819010256972391383227013398971, 215826437896765381833495656398949, 215819010256972391383227013398967, 946144444359890400097436541125052, 215826437896765381833495656398950] sub18_9 (by decide +kernel)
  theorem end18_9_3 : Remainder graph18_9.1 s18_9_3 18 reps18_9 :=
    close reps18_9 [x6,x1,x2,x0,x3,x21,x25,x11,x22,x33] [] sub18_9 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_9_4 : Remainder graph18_9.1 s18_9_4 18 reps18_9 :=
    close reps18_9 [x6,x1,x2,x0,x3,x21,x25,x11,x22,x37,x51,x52,x55,x15,x39,x56,x62,x17,x41] [215819010256972391383227013398965, 215826437896765381833495656398953, 946144444359890400097436541125041, 946144444359890400097436541125042, 946144444359890400097436541125037, 946144444359890400097436541125038, 946144444359890400097436541125049, 946144444359890400097436541125050] sub18_9 (by decide +kernel)
  theorem end18_9_5 : Remainder graph18_9.1 s18_9_5 18 reps18_9 :=
    close reps18_9 [x6,x1,x2,x0,x3,x21,x24,x25,x11,x37,x51,x52,x15,x39,x56,x59,x62,x17,x41,x20,x44] [215819010256972391383227013398968, 946144444359890400097436541125043, 946144444359890400097436541125044, 946144444359890400097436541125039, 946144444359890400097436541125040, 946144444359890400097436541125046] sub18_9 (by decide +kernel)
  theorem end18_9_6 : Remainder graph18_9.1 s18_9_6 18 reps18_9 :=
    close reps18_9 [x6,x1,x2,x0,x3,x24,x25,x11,x22,x33,x12,x30] [] sub18_9 (by decide +kernel)
  private theorem end18_9_7x0x0 : Remainder graph18_9.1 u18_9_7x0x0 18 reps18_9 :=
    close reps18_9 [x4,x11,x17,x19,x14,x20,x21,x28,x23,x24,x33,x31,x32,x37,x56,x58,x47,x52,x62,x54,x65,x45,x55] [215819010256972391383227013398755, 946144444359890400097436541124800, 215819010256972391383227013398764, 946144444359890400097436541124799, 215819010256972391383227013398765, 215826437896765381833495656399057, 215819010256972391383227013398766, 215819010256972391383227013398768, 946144444359890400097436541124798, 215819010256972391383227013398758] sub18_9 (by decide +kernel)
  private theorem end18_9_7x0x1 : Remainder graph18_9.1 u18_9_7x0x1 18 reps18_9 :=
    close reps18_9 [x2,x11,x17,x19,x12,x28,x21,x22,x23,x56,x58,x33,x41,x52,x43,x54,x30,x32,x38,x45] [946144444359890400097436541124795, 215819010256972391383227013398761, 946144444359890400097436541124794, 215819010256972391383227013398756, 946144444359890400097436541124797, 215819010256972391383227013398757, 946144444359890400097436541124796, 215819010256972391383227013398759] sub18_9 (by decide +kernel)
  private theorem end18_9_7x0x2 : Remainder graph18_9.1 u18_9_7x0x2 18 reps18_9 :=
    close reps18_9 [x2,x11,x17,x19,x12,x23,x28,x21,x24,x47,x31,x45,x50,x56,x58,x33,x54,x55] [946144444359890400097436541124792, 946144444359890400097436541124793, 946144444359890400097436541124790, 946144444359890400097436541124791] sub18_9 (by decide +kernel)
  private theorem end18_9_7x0 : Remainder graph18_9.1 u18_9_7x0 18 reps18_9 := by
    apply split_at [x0]
    have h : ends graph18_9.1 u18_9_7x0 [x0] = [u18_9_7x0x0,u18_9_7x0x1,u18_9_7x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_7x0x0,List.forall_mem_cons.mpr ⟨end18_9_7x0x1,List.forall_mem_cons.mpr ⟨end18_9_7x0x2,(by simp)⟩⟩⟩
  private theorem end18_9_7x1x0 : Remainder graph18_9.1 u18_9_7x1x0 18 reps18_9 :=
    close reps18_9 [x4,x12,x17,x19,x21,x25,x28,x23,x24,x31,x32,x56,x58,x51,x59,x47,x62,x54,x45] [946151871999683390547705184125124, 946151871999683390547705184125123] sub18_9 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_9_7x1x1 : Remainder graph18_9.1 u18_9_7x1x1 18 reps18_9 :=
    close reps18_9 [x1,x12,x17,x19,x21,x30,x31,x32,x56,x58,x25,x40,x51,x41,x47,x52,x28,x43,x54,x38,x45] [215826437896765381833495656399059, 215826437896765381833495656399061, 946144444359890400097436541124802, 215819010256972391383227013398763, 215819010256972391383227013398771, 215819010256972391383227013398760] sub18_9 (by decide +kernel)
  private theorem end18_9_7x1x2 : Remainder graph18_9.1 u18_9_7x1x2 18 reps18_9 :=
    close reps18_9 [x1,x12,x17,x19,x31,x21,x32,x37,x47,x23,x45,x50,x56,x58,x25,x59,x54] [946144444359890400097436541124801, 215826437896765381833495656399060, 215826437896765381833495656399058, 215819010256972391383227013398769] sub18_9 (by decide +kernel)
  private theorem end18_9_7x1 : Remainder graph18_9.1 u18_9_7x1 18 reps18_9 := by
    apply split_at [x0]
    have h : ends graph18_9.1 u18_9_7x1 [x0] = [u18_9_7x1x0,u18_9_7x1x1,u18_9_7x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_7x1x0,List.forall_mem_cons.mpr ⟨end18_9_7x1x1,List.forall_mem_cons.mpr ⟨end18_9_7x1x2,(by simp)⟩⟩⟩
  private theorem end18_9_7x2 : Remainder graph18_9.1 u18_9_7x2 18 reps18_9 :=
    close reps18_9 [x56,x0,x1,x2,x58,x25,x33,x17,x41,x47,x19,x28,x43,x54,x11,x12,x13,x14,x21,x22,x23,x30,x32,x38,x45] [946151871999683390547705184125126, 946151871999683390547705184125125, 215819010256972391383227013398770, 215819010256972391383227013398754, 215819010256972391383227013398762, 215819010256972391383227013398767] sub18_9 (by decide +kernel)
  theorem end18_9_7 : Remainder graph18_9.1 s18_9_7 18 reps18_9 := by
    apply split_at [x6]
    have h : ends graph18_9.1 s18_9_7 [x6] = [u18_9_7x0,u18_9_7x1,u18_9_7x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_7x0,List.forall_mem_cons.mpr ⟨end18_9_7x1,List.forall_mem_cons.mpr ⟨end18_9_7x2,(by simp)⟩⟩⟩
  private theorem end18_9_8x0x0 : Remainder graph18_9.1 u18_9_8x0x0 18 reps18_9 :=
    close reps18_9 [x4,x52,x56,x62,x11,x12,x14,x15,x20,x28,x23,x24,x25,x36,x31,x33,x37,x54,x58,x65,x45,x46] [215819010256972391383227013398920, 215819010256972391383227013398922, 215819010256972391383227013398928, 215819010256972391383227013398934] sub18_9 (by decide +kernel)
  private theorem end18_9_8x0x1 : Remainder graph18_9.1 u18_9_8x0x1 18 reps18_9 :=
    close reps18_9 [x2,x41,x52,x56,x11,x12,x13,x14,x15,x28,x21,x23,x24,x36,x43,x54,x58,x30,x33,x38,x45,x46] [215819010256972391383227013398917, 215819010256972391383227013398923, 215819010256972391383227013398939, 215819010256972391383227013398938, 215819010256972391383227013398927, 215819010256972391383227013398931, 215819010256972391383227013398929, 215819010256972391383227013398933, 215819010256972391383227013398932, 215819010256972391383227013398935] sub18_9 (by decide +kernel)
  private theorem end18_9_8x0x2 : Remainder graph18_9.1 u18_9_8x0x2 18 reps18_9 :=
    close reps18_9 [x2,x52,x56,x62,x11,x14,x12,x15,x20,x28,x21,x24,x25,x31,x45,x46,x50,x36,x54,x58,x65] [215819010256972391383227013398919, 215819010256972391383227013398925, 215819010256972391383227013398918, 215819010256972391383227013398926, 215819010256972391383227013398921, 215819010256972391383227013398924, 215819010256972391383227013398930, 215819010256972391383227013398936, 215819010256972391383227013398940, 215819010256972391383227013398937] sub18_9 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_9_8x0 : Remainder graph18_9.1 u18_9_8x0 18 reps18_9 := by
    apply split_at [x1]
    have h : ends graph18_9.1 u18_9_8x0 [x1] = [u18_9_8x0x0,u18_9_8x0x1,u18_9_8x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_8x0x0,List.forall_mem_cons.mpr ⟨end18_9_8x0x1,List.forall_mem_cons.mpr ⟨end18_9_8x0x2,(by simp)⟩⟩⟩
  private theorem end18_9_8x1x0 : Remainder graph18_9.1 u18_9_8x1x0 18 reps18_9 :=
    close reps18_9 [x56,x0,x1,x2,x11,x12,x13,x14,x54,x24,x39,x45,x51,x28,x36,x43,x58,x21,x22,x23,x30,x31,x38] [946151871999683390547705184125005, 946151871999683390547705184125006, 946151871999683390547705184125007, 946151871999683390547705184125008, 215819010256972391383227013398913, 215819010256972391383227013398916, 215819010256972391383227013398914, 215819010256972391383227013398915] sub18_9 (by decide +kernel)
  private theorem end18_9_8x1x1 : Remainder graph18_9.1 u18_9_8x1x1 18 reps18_9 :=
    close reps18_9 [x52,x0,x1,x2,x11,x12,x13,x14,x65,x28,x36,x43,x54,x37,x44,x50,x55,x21,x22,x23,x24,x30,x31,x38] [946151871999683390547705184125009, 946151871999683390547705184125010, 215826437896765381833495656398902, 215826437896765381833495656398901, 215826437896765381833495656398904, 215826437896765381833495656398903, 215826437896765381833495656398905, 215826437896765381833495656398906] sub18_9 (by decide +kernel)
  private theorem end18_9_8x1 : Remainder graph18_9.1 u18_9_8x1 18 reps18_9 := by
    apply split_at [x17]
    have h : ends graph18_9.1 u18_9_8x1 [x17] = [u18_9_8x1x0,u18_9_8x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_8x1x0,List.forall_mem_cons.mpr ⟨end18_9_8x1x1,(by simp)⟩⟩
  theorem end18_9_8 : Remainder graph18_9.1 s18_9_8 18 reps18_9 := by
    apply split_at [x7]
    have h : ends graph18_9.1 s18_9_8 [x7] = [u18_9_8x0,u18_9_8x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_8x0,List.forall_mem_cons.mpr ⟨end18_9_8x1,(by simp)⟩⟩
  private theorem end18_9_9x0x0 : Remainder graph18_9.1 u18_9_9x0x0 18 reps18_9 :=
    close reps18_9 [x4,x47,x56,x62,x11,x12,x14,x15,x20,x28,x23,x24,x25,x36,x32,x33,x37,x54,x58,x65,x45,x51,x55] [215819010256972391383227013398890, 215819010256972391383227013398889, 215819010256972391383227013398884, 215819010256972391383227013398883, 215819010256972391383227013398882, 215819010256972391383227013398881, 215819010256972391383227013398878, 215819010256972391383227013398879] sub18_9 (by decide +kernel)
  private theorem end18_9_9x0x1 : Remainder graph18_9.1 u18_9_9x0x1 18 reps18_9 :=
    close reps18_9 [x1,x41,x47,x56,x12,x11,x13,x14,x15,x36,x21,x32,x33,x28,x43,x54,x58,x22,x24,x38,x39,x45,x51] [215819010256972391383227013398868, 215819010256972391383227013398867, 215819010256972391383227013398877, 215819010256972391383227013398880, 215819010256972391383227013398888, 215819010256972391383227013398887, 215819010256972391383227013398886, 215819010256972391383227013398885] sub18_9 (by decide +kernel)
  private theorem end18_9_9x0 : Remainder graph18_9.1 u18_9_9x0 18 reps18_9 := by
    apply split_at [x2]
    have h : ends graph18_9.1 u18_9_9x0 [x2] = [u18_9_9x0x0,u18_9_9x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_9x0x0,List.forall_mem_cons.mpr ⟨end18_9_9x0x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_9_9x1x0 : Remainder graph18_9.1 u18_9_9x1x0 18 reps18_9 :=
    close reps18_9 [x1,x17,x47,x56,x11,x13,x14,x15,x36,x21,x30,x32,x33,x28,x43,x54,x58,x22,x24,x38,x39,x40,x45,x51] [215819010256972391383227013398873, 215819010256972391383227013398874, 215819010256972391383227013398875, 215819010256972391383227013398876, 215826437896765381833495656398866, 215826437896765381833495656398863, 215826437896765381833495656398867, 215826437896765381833495656398862, 215826437896765381833495656398865, 215826437896765381833495656398864, 215826437896765381833495656398858, 215826437896765381833495656398855, 215826437896765381833495656398859, 215826437896765381833495656398854, 215826437896765381833495656398857, 215826437896765381833495656398856] sub18_9 (by decide +kernel)
  private theorem end18_9_9x1x1 : Remainder graph18_9.1 u18_9_9x1x1 18 reps18_9 :=
    close reps18_9 [x0,x17,x47,x28,x11,x22,x23,x36,x12,x30,x32,x33,x43,x54,x38,x39,x40,x45,x51] [215826437896765381833495656398869, 215826437896765381833495656398868, 215826437896765381833495656398861, 215826437896765381833495656398860] sub18_9 (by decide +kernel)
  private theorem end18_9_9x1 : Remainder graph18_9.1 u18_9_9x1 18 reps18_9 := by
    apply split_at [x2]
    have h : ends graph18_9.1 u18_9_9x1 [x2] = [u18_9_9x1x0,u18_9_9x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_9x1x0,List.forall_mem_cons.mpr ⟨end18_9_9x1x1,(by simp)⟩⟩
  private theorem end18_9_9x2x0 : Remainder graph18_9.1 u18_9_9x2x0 18 reps18_9 :=
    close reps18_9 [x56,x0,x1,x2,x14,x11,x12,x15,x23,x38,x45,x46,x28,x36,x43,x54,x58,x21,x22,x24,x30,x32,x39] [946151871999683390547705184125004, 946151871999683390547705184125003, 946151871999683390547705184125001, 946151871999683390547705184125002, 215819010256972391383227013398870, 215819010256972391383227013398869, 215819010256972391383227013398871, 215819010256972391383227013398872] sub18_9 (by decide +kernel)
  private theorem end18_9_9x2x1 : Remainder graph18_9.1 u18_9_9x2x1 18 reps18_9 :=
    close reps18_9 [x56,x0,x1,x2,x14,x11,x12,x15,x50,x23,x45,x46,x65,x28,x36,x54,x58,x37,x55,x59,x21,x24,x32] [946151871999683390547705184125000, 946151871999683390547705184124999, 215826437896765381833495656398851, 215826437896765381833495656398850, 215826437896765381833495656398849, 215826437896765381833495656398848, 215826437896765381833495656398852, 215826437896765381833495656398853] sub18_9 (by decide +kernel)
  private theorem end18_9_9x2 : Remainder graph18_9.1 u18_9_9x2 18 reps18_9 := by
    apply split_at [x17]
    have h : ends graph18_9.1 u18_9_9x2 [x17] = [u18_9_9x2x0,u18_9_9x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_9x2x0,List.forall_mem_cons.mpr ⟨end18_9_9x2x1,(by simp)⟩⟩
  theorem end18_9_9 : Remainder graph18_9.1 s18_9_9 18 reps18_9 := by
    apply split_at [x7]
    have h : ends graph18_9.1 s18_9_9 [x7] = [u18_9_9x0,u18_9_9x1,u18_9_9x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_9x0,List.forall_mem_cons.mpr ⟨end18_9_9x1,List.forall_mem_cons.mpr ⟨end18_9_9x2,(by simp)⟩⟩⟩
  private theorem end18_9_10x0x0 : Remainder graph18_9.1 u18_9_10x0x0 18 reps18_9 :=
    close reps18_9 [x52,x4,x0,x1,x14,x23,x31,x58,x25,x33,x40,x51,x19,x28,x43,x54,x11,x12,x13,x15,x21,x30] [215819010256972391383227013398777, 946151871999683390547705184125091, 946151871999683390547705184125087, 946151871999683390547705184125088, 946151871999683390547705184125086, 946151871999683390547705184125090, 946151871999683390547705184125080, 946151871999683390547705184125084] sub18_9 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_9_10x0x1 : Remainder graph18_9.1 u18_9_10x0x1 18 reps18_9 :=
    close reps18_9 [x52,x4,x0,x1,x14,x23,x31,x65,x19,x28,x43,x54,x20,x37,x44,x55,x11,x12,x21,x22,x30] [215819010256972391383227013398773, 215819010256972391383227013398774, 215819010256972391383227013398775, 215819010256972391383227013398776, 215819010256972391383227013398772, 946151871999683390547705184125089, 946151871999683390547705184125083, 946151871999683390547705184125085] sub18_9 (by decide +kernel)
  private theorem end18_9_10x0 : Remainder graph18_9.1 u18_9_10x0 18 reps18_9 := by
    apply split_at [x47]
    have h : ends graph18_9.1 u18_9_10x0 [x47] = [u18_9_10x0x0,u18_9_10x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_10x0x0,List.forall_mem_cons.mpr ⟨end18_9_10x0x1,(by simp)⟩⟩
  private theorem end18_9_10x1x0 : Remainder graph18_9.1 u18_9_10x1x0 18 reps18_9 :=
    close reps18_9 [x2,x52,x56,x62,x14,x19,x12,x15,x20,x23,x28,x21,x24,x25,x31,x46,x50,x54,x58,x65,x32,x33] [946151871999683390547705184125099, 946151871999683390547705184125100, 946151871999683390547705184125098, 946151871999683390547705184125101] sub18_9 (by decide +kernel)
  private theorem end18_9_10x1x1 : Remainder graph18_9.1 u18_9_10x1x1 18 reps18_9 :=
    close reps18_9 [x1,x52,x56,x62,x14,x19,x11,x15,x20,x31,x21,x32,x33,x37,x23,x46,x50,x28,x54,x58,x65] [215819010256972391383227013398784, 215819010256972391383227013398782, 946151871999683390547705184125103, 946151871999683390547705184125102, 946151871999683390547705184125105, 215819010256972391383227013398786, 215819010256972391383227013398789, 215819010256972391383227013398788, 946151871999683390547705184125104, 946151871999683390547705184125106] sub18_9 (by decide +kernel)
  private theorem end18_9_10x1x2 : Remainder graph18_9.1 u18_9_10x1x2 18 reps18_9 :=
    close reps18_9 [x1,x41,x52,x56,x14,x19,x11,x12,x15,x23,x31,x38,x46,x28,x43,x54,x58,x22,x24,x30,x32,x33] [215819010256972391383227013398783, 215819010256972391383227013398785, 215819010256972391383227013398792, 946151871999683390547705184125107, 215819010256972391383227013398791, 946151871999683390547705184125108, 946151871999683390547705184125109, 215819010256972391383227013398793, 215819010256972391383227013398787, 215819010256972391383227013398790] sub18_9 (by decide +kernel)
  private theorem end18_9_10x1 : Remainder graph18_9.1 u18_9_10x1 18 reps18_9 := by
    apply split_at [x0]
    have h : ends graph18_9.1 u18_9_10x1 [x0] = [u18_9_10x1x0,u18_9_10x1x1,u18_9_10x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_10x1x0,List.forall_mem_cons.mpr ⟨end18_9_10x1x1,List.forall_mem_cons.mpr ⟨end18_9_10x1x2,(by simp)⟩⟩⟩
  theorem end18_9_10 : Remainder graph18_9.1 s18_9_10 18 reps18_9 := by
    apply split_at [x7]
    have h : ends graph18_9.1 s18_9_10 [x7] = [u18_9_10x0,u18_9_10x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_10x0,List.forall_mem_cons.mpr ⟨end18_9_10x1,(by simp)⟩⟩
  private theorem end18_9_11x0x0 : Remainder graph18_9.1 u18_9_11x0x0 18 reps18_9 :=
    close reps18_9 [x4,x52,x56,x62,x11,x12,x19,x14,x20,x28,x23,x24,x25,x31,x32,x33,x37,x54,x58,x65,x45,x46] [215819010256972391383227013398819, 215819010256972391383227013398815, 215819010256972391383227013398835, 215819010256972391383227013398823, 215819010256972391383227013398839, 215819010256972391383227013398825, 215819010256972391383227013398845, 215819010256972391383227013398837, 215819010256972391383227013398847, 215819010256972391383227013398853] sub18_9 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_9_11x0x1x0x0 : Remainder graph18_9.1 u18_9_11x0x1x0x0 18 reps18_9 :=
    close reps18_9 [x56,x11,x12,x13,x14,x19,x21,x23,x24,x28,x30,x32,x33,x38,x43,x45,x54] [215819010256972391383227013398818, 215819010256972391383227013398821, 215819010256972391383227013398816, 215819010256972391383227013398820, 215819010256972391383227013398814, 215819010256972391383227013398812] sub18_9 (by decide +kernel)
  private theorem end18_9_11x0x1x0x1 : Remainder graph18_9.1 u18_9_11x0x1x0x1 18 reps18_9 :=
    close reps18_9 [x52,x11,x12,x13,x14,x19,x21,x23,x25,x28,x30,x33,x32,x38,x43,x46,x58] [215819010256972391383227013398846, 215819010256972391383227013398855, 215819010256972391383227013398850, 215819010256972391383227013398854, 215819010256972391383227013398852, 215819010256972391383227013398848] sub18_9 (by decide +kernel)
  private theorem end18_9_11x0x1x0x2 : Remainder graph18_9.1 u18_9_11x0x1x0x2 18 reps18_9 :=
    close reps18_9 [x52,x11,x12,x13,x14,x19,x21,x23,x28,x30,x37,x38,x43,x50,x65] [215819010256972391383227013398822, 215819010256972391383227013398834, 215819010256972391383227013398832, 215819010256972391383227013398842, 215819010256972391383227013398830, 215819010256972391383227013398826, 215819010256972391383227013398824, 215819010256972391383227013398838, 215819010256972391383227013398836, 215819010256972391383227013398844, 215819010256972391383227013398840, 215819010256972391383227013398828] sub18_9 (by decide +kernel)
  private theorem end18_9_11x0x1x0 : Remainder graph18_9.1 u18_9_11x0x1x0 18 reps18_9 := by
    apply split_at [x41]
    have h : ends graph18_9.1 u18_9_11x0x1x0 [x41] = [u18_9_11x0x1x0x0,u18_9_11x0x1x0x1,u18_9_11x0x1x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_11x0x1x0x0,List.forall_mem_cons.mpr ⟨end18_9_11x0x1x0x1,List.forall_mem_cons.mpr ⟨end18_9_11x0x1x0x2,(by simp)⟩⟩⟩
  private theorem end18_9_11x0x1 : Remainder graph18_9.1 u18_9_11x0x1 18 reps18_9 := by
    apply split_at [x2]
    have h : ends graph18_9.1 u18_9_11x0x1 [x2] = [u18_9_11x0x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_11x0x1x0,(by simp)⟩
  private theorem end18_9_11x0x2 : Remainder graph18_9.1 u18_9_11x0x2 18 reps18_9 :=
    close reps18_9 [x2,x52,x56,x62,x11,x14,x19,x12,x20,x28,x21,x24,x25,x31,x45,x46,x50,x54,x58,x65,x32,x33] [215819010256972391383227013398817, 215819010256972391383227013398813, 215819010256972391383227013398843, 215819010256972391383227013398833, 215819010256972391383227013398827, 215819010256972391383227013398831, 215819010256972391383227013398841, 215819010256972391383227013398829, 215819010256972391383227013398851, 215819010256972391383227013398849] sub18_9 (by decide +kernel)
  private theorem end18_9_11x0 : Remainder graph18_9.1 u18_9_11x0 18 reps18_9 := by
    apply split_at [x1]
    have h : ends graph18_9.1 u18_9_11x0 [x1] = [u18_9_11x0x0,u18_9_11x0x1,u18_9_11x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_11x0x0,List.forall_mem_cons.mpr ⟨end18_9_11x0x1,List.forall_mem_cons.mpr ⟨end18_9_11x0x2,(by simp)⟩⟩⟩
  private theorem end18_9_11x1 : Remainder graph18_9.1 u18_9_11x1 18 reps18_9 :=
    close reps18_9 [x17,x0,x1,x2,x52,x19,x28,x43,x54,x58,x11,x12,x13,x21,x22,x23,x24,x30,x31,x32,x33,x38,x45,x46] [215826437896765381833495656399047, 215826437896765381833495656399048, 215826437896765381833495656399049, 215826437896765381833495656399050] sub18_9 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_9_11 : Remainder graph18_9.1 s18_9_11 18 reps18_9 := by
    apply split_at [x7]
    have h : ends graph18_9.1 s18_9_11 [x7] = [u18_9_11x0,u18_9_11x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_11x0,List.forall_mem_cons.mpr ⟨end18_9_11x1,(by simp)⟩⟩
  private theorem end18_9_12x0x0 : Remainder graph18_9.1 u18_9_12x0x0 18 reps18_9 :=
    close reps18_9 [x4,x47,x56,x62,x11,x12,x19,x15,x20,x28,x23,x24,x25,x31,x32,x33,x37,x54,x58,x65,x51,x55] [215819010256972391383227013398808, 215819010256972391383227013398811, 215819010256972391383227013398800, 215819010256972391383227013398802, 215819010256972391383227013398803, 215819010256972391383227013398805] sub18_9 (by decide +kernel)
  private theorem end18_9_12x0x1 : Remainder graph18_9.1 u18_9_12x0x1 18 reps18_9 :=
    close reps18_9 [x2,x41,x47,x56,x11,x19,x12,x13,x15,x28,x21,x23,x43,x54,x58,x30,x32,x33,x38,x45] [215819010256972391383227013398796, 215819010256972391383227013398797, 215819010256972391383227013398806, 215819010256972391383227013398804] sub18_9 (by decide +kernel)
  private theorem end18_9_12x0x2 : Remainder graph18_9.1 u18_9_12x0x2 18 reps18_9 :=
    close reps18_9 [x2,x47,x56,x62,x11,x19,x12,x15,x20,x28,x21,x24,x25,x31,x45,x46,x50,x54,x58,x65,x32,x51,x55] [215819010256972391383227013398794, 215819010256972391383227013398798, 215819010256972391383227013398799, 215819010256972391383227013398795, 215819010256972391383227013398810, 215819010256972391383227013398809, 215819010256972391383227013398807, 215819010256972391383227013398801] sub18_9 (by decide +kernel)
  private theorem end18_9_12x0 : Remainder graph18_9.1 u18_9_12x0 18 reps18_9 := by
    apply split_at [x1]
    have h : ends graph18_9.1 u18_9_12x0 [x1] = [u18_9_12x0x0,u18_9_12x0x1,u18_9_12x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_12x0x0,List.forall_mem_cons.mpr ⟨end18_9_12x0x1,List.forall_mem_cons.mpr ⟨end18_9_12x0x2,(by simp)⟩⟩⟩
  private theorem end18_9_12x1 : Remainder graph18_9.1 u18_9_12x1 18 reps18_9 :=
    close reps18_9 [x17,x0,x1,x2,x47,x19,x28,x43,x54,x58,x11,x12,x13,x21,x22,x23,x24,x30,x31,x32,x33,x38,x39,x40,x45,x51] [946151871999683390547705184125082, 946151871999683390547705184125081, 946151871999683390547705184125079, 946151871999683390547705184125078, 215826437896765381833495656399069, 215826437896765381833495656399068, 215826437896765381833495656399072, 215826437896765381833495656399073, 215826437896765381833495656399070, 215826437896765381833495656399071] sub18_9 (by decide +kernel)
  private theorem end18_9_12x2x0 : Remainder graph18_9.1 u18_9_12x2x0 18 reps18_9 :=
    close reps18_9 [x56,x0,x1,x2,x19,x11,x12,x15,x23,x31,x38,x45,x46,x28,x43,x54,x58,x21,x22,x24,x30,x32,x39] [946151871999683390547705184125094, 946151871999683390547705184125095, 946151871999683390547705184125092, 946151871999683390547705184125093, 215819010256972391383227013398778, 215819010256972391383227013398779, 215819010256972391383227013398781, 215819010256972391383227013398780] sub18_9 (by decide +kernel)
  private theorem end18_9_12x2x1 : Remainder graph18_9.1 u18_9_12x2x1 18 reps18_9 :=
    close reps18_9 [x56,x0,x1,x2,x19,x11,x12,x15,x50,x23,x31,x45,x46,x65,x28,x54,x58,x37,x55,x59,x21,x24,x32] [946151871999683390547705184125097, 946151871999683390547705184125096, 215826437896765381833495656399064, 215826437896765381833495656399065, 215826437896765381833495656399066, 215826437896765381833495656399067, 215826437896765381833495656399062, 215826437896765381833495656399063] sub18_9 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_9_12x2 : Remainder graph18_9.1 u18_9_12x2 18 reps18_9 := by
    apply split_at [x17]
    have h : ends graph18_9.1 u18_9_12x2 [x17] = [u18_9_12x2x0,u18_9_12x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_12x2x0,List.forall_mem_cons.mpr ⟨end18_9_12x2x1,(by simp)⟩⟩
  theorem end18_9_12 : Remainder graph18_9.1 s18_9_12 18 reps18_9 := by
    apply split_at [x7]
    have h : ends graph18_9.1 s18_9_12 [x7] = [u18_9_12x0,u18_9_12x1,u18_9_12x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_12x0,List.forall_mem_cons.mpr ⟨end18_9_12x1,List.forall_mem_cons.mpr ⟨end18_9_12x2,(by simp)⟩⟩⟩
  private theorem end18_9_13x0x0 : Remainder graph18_9.1 u18_9_13x0x0 18 reps18_9 :=
    close reps18_9 [x4,x52,x56,x62,x11,x19,x14,x15,x20,x28,x23,x24,x25,x36,x31,x32,x33,x37,x58,x46] [215819010256972391383227013398665, 215819010256972391383227013398673, 215819010256972391383227013398674, 215819010256972391383227013398677] sub18_9 (by decide +kernel)
  private theorem end18_9_13x0x1 : Remainder graph18_9.1 u18_9_13x0x1 18 reps18_9 :=
    close reps18_9 [x2,x41,x52,x56,x11,x19,x13,x14,x15,x28,x21,x23,x24,x36,x43,x58,x30,x32,x33,x38,x45,x46] [215819010256972391383227013398660, 215819010256972391383227013398662, 215819010256972391383227013398675, 215819010256972391383227013398676, 215819010256972391383227013398664, 215819010256972391383227013398668, 215819010256972391383227013398670, 215819010256972391383227013398669, 215819010256972391383227013398666, 215819010256972391383227013398672] sub18_9 (by decide +kernel)
  private theorem end18_9_13x0x2 : Remainder graph18_9.1 u18_9_13x0x2 18 reps18_9 :=
    close reps18_9 [x2,x52,x56,x62,x11,x14,x19,x15,x20,x28,x21,x24,x25,x31,x45,x46,x50,x36,x58,x65,x32] [215819010256972391383227013398663, 215819010256972391383227013398661, 215819010256972391383227013398671, 215819010256972391383227013398667] sub18_9 (by decide +kernel)
  private theorem end18_9_13x0 : Remainder graph18_9.1 u18_9_13x0 18 reps18_9 := by
    apply split_at [x1]
    have h : ends graph18_9.1 u18_9_13x0 [x1] = [u18_9_13x0x0,u18_9_13x0x1,u18_9_13x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_13x0x0,List.forall_mem_cons.mpr ⟨end18_9_13x0x1,List.forall_mem_cons.mpr ⟨end18_9_13x0x2,(by simp)⟩⟩⟩
  private theorem end18_9_13x1 : Remainder graph18_9.1 u18_9_13x1 18 reps18_9 :=
    close reps18_9 [x0,x1,x2,x17,x52,x56,x19,x28,x36,x43,x58,x11,x13,x14,x21,x22,x23,x24,x30,x31,x32,x38,x39,x40,x45,x46] [946151871999683390547705184125133, 946151871999683390547705184125134, 946151871999683390547705184125132, 946151871999683390547705184125131, 946151871999683390547705184125136, 946151871999683390547705184125135, 215819010256972391383227013398657, 215819010256972391383227013398656, 215819010256972391383227013398658, 215819010256972391383227013398659, 215826437896765381833495656398972, 215826437896765381833495656398973, 215826437896765381833495656398975, 215826437896765381833495656398974] sub18_9 (by decide +kernel)
  theorem end18_9_13 : Remainder graph18_9.1 s18_9_13 18 reps18_9 := by
    apply split_at [x7]
    have h : ends graph18_9.1 s18_9_13 [x7] = [u18_9_13x0,u18_9_13x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_13x0,List.forall_mem_cons.mpr ⟨end18_9_13x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_9_14x0x0 : Remainder graph18_9.1 u18_9_14x0x0 18 reps18_9 :=
    close reps18_9 [x6,x47,x56,x62,x11,x12,x14,x15,x20,x28,x23,x24,x25,x36,x31,x32,x37,x54,x58,x65,x45,x51,x55] [215819010256972391383227013398863, 215819010256972391383227013398864, 215819010256972391383227013398865, 215819010256972391383227013398866, 946144444359890400097436541124992, 946144444359890400097436541124990, 946144444359890400097436541124989, 946144444359890400097436541124991] sub18_9 (by decide +kernel)
  private theorem end18_9_14x0x1 : Remainder graph18_9.1 u18_9_14x0x1 18 reps18_9 :=
    close reps18_9 [x1,x41,x47,x56,x12,x11,x13,x14,x15,x36,x21,x31,x32,x28,x43,x54,x58,x22,x23,x38,x39,x45,x51] [946144444359890400097436541124978, 946144444359890400097436541124977, 946144444359890400097436541124972, 946144444359890400097436541124971, 946144444359890400097436541124974, 946144444359890400097436541124976, 946144444359890400097436541124975, 946144444359890400097436541124973] sub18_9 (by decide +kernel)
  private theorem end18_9_14x0 : Remainder graph18_9.1 u18_9_14x0 18 reps18_9 := by
    apply split_at [x2]
    have h : ends graph18_9.1 u18_9_14x0 [x2] = [u18_9_14x0x0,u18_9_14x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_14x0x0,List.forall_mem_cons.mpr ⟨end18_9_14x0x1,(by simp)⟩⟩
  private theorem end18_9_14x1 : Remainder graph18_9.1 u18_9_14x1 18 reps18_9 :=
    close reps18_9 [x6,x0,x17,x47,x56,x28,x36,x43,x54,x58,x11,x13,x14,x15,x21,x22,x23,x30,x31,x32,x38,x39,x40,x45,x51] [946144444359890400097436541124988, 946144444359890400097436541124986, 946144444359890400097436541124985, 946144444359890400097436541124987, 946144444359890400097436541124980, 946144444359890400097436541124984, 946144444359890400097436541124983, 946144444359890400097436541124979, 946144444359890400097436541124982, 946144444359890400097436541124981] sub18_9 (by decide +kernel)
  private theorem end18_9_14x2x0 : Remainder graph18_9.1 u18_9_14x2x0 18 reps18_9 :=
    close reps18_9 [x2,x17,x47,x62,x12,x14,x15,x20,x25,x28,x21,x23,x24,x58,x46,x51,x59,x36,x54,x65,x31,x32,x45,x55] [946151871999683390547705184124994, 946151871999683390547705184124993, 946151871999683390547705184124998, 946151871999683390547705184124997, 946151871999683390547705184124996, 946151871999683390547705184124995, 946151871999683390547705184124992, 946151871999683390547705184124991] sub18_9 (by decide +kernel)
  private theorem end18_9_14x2x1 : Remainder graph18_9.1 u18_9_14x2x1 18 reps18_9 :=
    close reps18_9 [x1,x17,x47,x62,x11,x14,x15,x20,x36,x21,x31,x32,x37,x58,x25,x46,x59,x54] [946151871999683390547705184124988, 946151871999683390547705184124987, 215826437896765381833495656398897, 215826437896765381833495656398898] sub18_9 (by decide +kernel)
  private theorem end18_9_14x2x2 : Remainder graph18_9.1 u18_9_14x2x2 18 reps18_9 :=
    close reps18_9 [x1,x17,x41,x11,x12,x58,x25,x40,x46,x51,x28,x36,x43,x54,x22,x30,x31,x39,x45] [946151871999683390547705184124989, 946151871999683390547705184124990, 215826437896765381833495656398900, 215826437896765381833495656398899, 215826437896765381833495656398896, 215826437896765381833495656398895] sub18_9 (by decide +kernel)
  private theorem end18_9_14x2 : Remainder graph18_9.1 u18_9_14x2 18 reps18_9 := by
    apply split_at [x0]
    have h : ends graph18_9.1 u18_9_14x2 [x0] = [u18_9_14x2x0,u18_9_14x2x1,u18_9_14x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_14x2x0,List.forall_mem_cons.mpr ⟨end18_9_14x2x1,List.forall_mem_cons.mpr ⟨end18_9_14x2x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_9_14 : Remainder graph18_9.1 s18_9_14 18 reps18_9 := by
    apply split_at [x7]
    have h : ends graph18_9.1 s18_9_14 [x7] = [u18_9_14x0,u18_9_14x1,u18_9_14x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_9_14x0,List.forall_mem_cons.mpr ⟨end18_9_14x1,List.forall_mem_cons.mpr ⟨end18_9_14x2,(by simp)⟩⟩⟩
  theorem end18_9_15 : Remainder graph18_9.1 s18_9_15 18 reps18_9 :=
    close reps18_9 [x6,x1,x7,x0,x3,x21,x24,x11,x22,x32,x33,x12,x30,x55,x56,x59,x62,x17,x41,x20,x44] [946151871999683390547705184124950, 215819010256972391383227013398856, 946151871999683390547705184124963, 215826437896765381833495656398891, 215826437896765381833495656398881, 215826437896765381833495656398878] sub18_9 (by decide +kernel)
  theorem end18_9_16 : Remainder graph18_9.1 s18_9_16 18 reps18_9 :=
    close reps18_9 [x6,x1,x7,x0,x3,x21,x24,x33,x37,x12,x30,x51,x55,x15,x39,x62,x17,x41] [946151871999683390547705184124964, 946151871999683390547705184124955, 215826437896765381833495656398889, 215826437896765381833495656398892, 215826437896765381833495656398893, 215826437896765381833495656398882, 215826437896765381833495656398886, 215826437896765381833495656398880] sub18_9 (by decide +kernel)
  theorem end18_9_17 : Remainder graph18_9.1 s18_9_17 18 reps18_9 :=
    close reps18_9 [x6,x1,x7,x0,x3,x21,x24,x11,x22,x32,x33,x37,x12,x51,x15,x39,x56,x59,x62,x17,x41,x20,x44] [215819010256972391383227013398862, 215819010256972391383227013398857, 946151871999683390547705184124956, 215826437896765381833495656398890, 215826437896765381833495656398894, 215826437896765381833495656398888] sub18_9 (by decide +kernel)
  theorem end18_9_18 : Remainder graph18_9.1 s18_9_18 18 reps18_9 :=
    close reps18_9 [x6,x1,x7,x0,x3,x21,x25,x11,x22,x32,x33,x12,x30] [] sub18_9 (by decide +kernel)
  theorem end18_9_19 : Remainder graph18_9.1 s18_9_19 18 reps18_9 :=
    close reps18_9 [x25,x1,x6,x7,x0,x3,x21,x11,x22,x32,x37,x12,x30,x51,x55,x15,x39,x56,x62,x17,x41] [946144444359890400097436541124938, 946144444359890400097436541124939, 215826437896765381833495656398871, 215826437896765381833495656398873, 946151871999683390547705184124957, 215826437896765381833495656398885] sub18_9 (by decide +kernel)
  theorem end18_9_20 : Remainder graph18_9.1 s18_9_20 18 reps18_9 :=
    close reps18_9 [x25,x1,x6,x7,x0,x3,x21,x24,x11,x32,x37,x12,x30,x51,x15,x39,x56,x59,x62,x17,x41,x20,x44] [946151871999683390547705184124952, 946151871999683390547705184124954, 946151871999683390547705184124959, 215819010256972391383227013398861, 215819010256972391383227013398860, 215826437896765381833495656398887] sub18_9 (by decide +kernel)
  theorem end18_9_21 : Remainder graph18_9.1 s18_9_21 18 reps18_9 :=
    close reps18_9 [x6,x1,x7,x0,x3,x24,x25,x11,x22,x32,x33,x37,x12,x30,x51,x15,x39] [] sub18_9 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_9_0 : Remainder graph18_9.1 s18_9_22 18 reps18_9 := by
    apply branch18_9_0
    unfold kids18_9_0
    exact List.forall_mem_cons.mpr ⟨end18_9_1,List.forall_mem_cons.mpr ⟨end18_9_2,List.forall_mem_cons.mpr ⟨end18_9_3,List.forall_mem_cons.mpr ⟨end18_9_4,List.forall_mem_cons.mpr ⟨end18_9_5,List.forall_mem_cons.mpr ⟨end18_9_6,(by simp)⟩⟩⟩⟩⟩⟩
  private theorem joined18_9_1 : Remainder graph18_9.1 s18_9_23 18 reps18_9 := by
    apply branch18_9_1
    unfold kids18_9_1
    exact List.forall_mem_cons.mpr ⟨end18_9_15,List.forall_mem_cons.mpr ⟨end18_9_16,List.forall_mem_cons.mpr ⟨end18_9_17,List.forall_mem_cons.mpr ⟨end18_9_18,List.forall_mem_cons.mpr ⟨end18_9_19,List.forall_mem_cons.mpr ⟨end18_9_20,List.forall_mem_cons.mpr ⟨end18_9_21,(by simp)⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_9_2 : Remainder graph18_9.1 s18_9_24 18 reps18_9 := by
    apply branch18_9_2
    unfold kids18_9_2
    exact List.forall_mem_cons.mpr ⟨end18_9_0,List.forall_mem_cons.mpr ⟨joined18_9_0,List.forall_mem_cons.mpr ⟨end18_9_7,List.forall_mem_cons.mpr ⟨end18_9_8,List.forall_mem_cons.mpr ⟨end18_9_9,List.forall_mem_cons.mpr ⟨end18_9_10,List.forall_mem_cons.mpr ⟨end18_9_11,List.forall_mem_cons.mpr ⟨end18_9_12,List.forall_mem_cons.mpr ⟨end18_9_13,List.forall_mem_cons.mpr ⟨end18_9_14,List.forall_mem_cons.mpr ⟨joined18_9_1,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_9 : Pack.Checked graph18_9.1 18 reps18_9 :=
  Orchard.Stage.finish joined18_9_2
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_9LLLLL : passes 18 (((((reps18_9.take 226).take 113).take 56).take 28).take 14) = true := by decide +kernel
  private theorem good18_9LLLLR : passes 18 (((((reps18_9.take 226).take 113).take 56).take 28).drop 14) = true := by decide +kernel
  private theorem good18_9LLLL : passes 18 ((((reps18_9.take 226).take 113).take 56).take 28) = true := divide 14 good18_9LLLLL good18_9LLLLR
  private theorem good18_9LLLRL : passes 18 (((((reps18_9.take 226).take 113).take 56).drop 28).take 14) = true := by decide +kernel
  private theorem good18_9LLLRR : passes 18 (((((reps18_9.take 226).take 113).take 56).drop 28).drop 14) = true := by decide +kernel
  private theorem good18_9LLLR : passes 18 ((((reps18_9.take 226).take 113).take 56).drop 28) = true := divide 14 good18_9LLLRL good18_9LLLRR
  private theorem good18_9LLL : passes 18 (((reps18_9.take 226).take 113).take 56) = true := divide 28 good18_9LLLL good18_9LLLR
  private theorem good18_9LLRLL : passes 18 (((((reps18_9.take 226).take 113).drop 56).take 28).take 14) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_9LLRLR : passes 18 (((((reps18_9.take 226).take 113).drop 56).take 28).drop 14) = true := by decide +kernel
  private theorem good18_9LLRL : passes 18 ((((reps18_9.take 226).take 113).drop 56).take 28) = true := divide 14 good18_9LLRLL good18_9LLRLR
  private theorem good18_9LLRRL : passes 18 (((((reps18_9.take 226).take 113).drop 56).drop 28).take 14) = true := by decide +kernel
  private theorem good18_9LLRRR : passes 18 (((((reps18_9.take 226).take 113).drop 56).drop 28).drop 14) = true := by decide +kernel
  private theorem good18_9LLRR : passes 18 ((((reps18_9.take 226).take 113).drop 56).drop 28) = true := divide 14 good18_9LLRRL good18_9LLRRR
  private theorem good18_9LLR : passes 18 (((reps18_9.take 226).take 113).drop 56) = true := divide 28 good18_9LLRL good18_9LLRR
  private theorem good18_9LL : passes 18 ((reps18_9.take 226).take 113) = true := divide 56 good18_9LLL good18_9LLR
  private theorem good18_9LRLLL : passes 18 (((((reps18_9.take 226).drop 113).take 56).take 28).take 14) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_9LRLLR : passes 18 (((((reps18_9.take 226).drop 113).take 56).take 28).drop 14) = true := by decide +kernel
  private theorem good18_9LRLL : passes 18 ((((reps18_9.take 226).drop 113).take 56).take 28) = true := divide 14 good18_9LRLLL good18_9LRLLR
  private theorem good18_9LRLRL : passes 18 (((((reps18_9.take 226).drop 113).take 56).drop 28).take 14) = true := by decide +kernel
  private theorem good18_9LRLRR : passes 18 (((((reps18_9.take 226).drop 113).take 56).drop 28).drop 14) = true := by decide +kernel
  private theorem good18_9LRLR : passes 18 ((((reps18_9.take 226).drop 113).take 56).drop 28) = true := divide 14 good18_9LRLRL good18_9LRLRR
  private theorem good18_9LRL : passes 18 (((reps18_9.take 226).drop 113).take 56) = true := divide 28 good18_9LRLL good18_9LRLR
  private theorem good18_9LRRLL : passes 18 (((((reps18_9.take 226).drop 113).drop 56).take 28).take 14) = true := by decide +kernel
  private theorem good18_9LRRLR : passes 18 (((((reps18_9.take 226).drop 113).drop 56).take 28).drop 14) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_9LRRL : passes 18 ((((reps18_9.take 226).drop 113).drop 56).take 28) = true := divide 14 good18_9LRRLL good18_9LRRLR
  private theorem good18_9LRRRL : passes 18 (((((reps18_9.take 226).drop 113).drop 56).drop 28).take 14) = true := by decide +kernel
  private theorem good18_9LRRRR : passes 18 (((((reps18_9.take 226).drop 113).drop 56).drop 28).drop 14) = true := by decide +kernel
  private theorem good18_9LRRR : passes 18 ((((reps18_9.take 226).drop 113).drop 56).drop 28) = true := divide 14 good18_9LRRRL good18_9LRRRR
  private theorem good18_9LRR : passes 18 (((reps18_9.take 226).drop 113).drop 56) = true := divide 28 good18_9LRRL good18_9LRRR
  private theorem good18_9LR : passes 18 ((reps18_9.take 226).drop 113) = true := divide 56 good18_9LRL good18_9LRR
  private theorem good18_9L : passes 18 (reps18_9.take 226) = true := divide 113 good18_9LL good18_9LR
  private theorem good18_9RLLLL : passes 18 (((((reps18_9.drop 226).take 113).take 56).take 28).take 14) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_9RLLLR : passes 18 (((((reps18_9.drop 226).take 113).take 56).take 28).drop 14) = true := by decide +kernel
  private theorem good18_9RLLL : passes 18 ((((reps18_9.drop 226).take 113).take 56).take 28) = true := divide 14 good18_9RLLLL good18_9RLLLR
  private theorem good18_9RLLRL : passes 18 (((((reps18_9.drop 226).take 113).take 56).drop 28).take 14) = true := by decide +kernel
  private theorem good18_9RLLRR : passes 18 (((((reps18_9.drop 226).take 113).take 56).drop 28).drop 14) = true := by decide +kernel
  private theorem good18_9RLLR : passes 18 ((((reps18_9.drop 226).take 113).take 56).drop 28) = true := divide 14 good18_9RLLRL good18_9RLLRR
  private theorem good18_9RLL : passes 18 (((reps18_9.drop 226).take 113).take 56) = true := divide 28 good18_9RLLL good18_9RLLR
  private theorem good18_9RLRLL : passes 18 (((((reps18_9.drop 226).take 113).drop 56).take 28).take 14) = true := by decide +kernel
  private theorem good18_9RLRLR : passes 18 (((((reps18_9.drop 226).take 113).drop 56).take 28).drop 14) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_9RLRL : passes 18 ((((reps18_9.drop 226).take 113).drop 56).take 28) = true := divide 14 good18_9RLRLL good18_9RLRLR
  private theorem good18_9RLRRL : passes 18 (((((reps18_9.drop 226).take 113).drop 56).drop 28).take 14) = true := by decide +kernel
  private theorem good18_9RLRRR : passes 18 (((((reps18_9.drop 226).take 113).drop 56).drop 28).drop 14) = true := by decide +kernel
  private theorem good18_9RLRR : passes 18 ((((reps18_9.drop 226).take 113).drop 56).drop 28) = true := divide 14 good18_9RLRRL good18_9RLRRR
  private theorem good18_9RLR : passes 18 (((reps18_9.drop 226).take 113).drop 56) = true := divide 28 good18_9RLRL good18_9RLRR
  private theorem good18_9RL : passes 18 ((reps18_9.drop 226).take 113) = true := divide 56 good18_9RLL good18_9RLR
  private theorem good18_9RRLLL : passes 18 (((((reps18_9.drop 226).drop 113).take 56).take 28).take 14) = true := by decide +kernel
  private theorem good18_9RRLLR : passes 18 (((((reps18_9.drop 226).drop 113).take 56).take 28).drop 14) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_9RRLL : passes 18 ((((reps18_9.drop 226).drop 113).take 56).take 28) = true := divide 14 good18_9RRLLL good18_9RRLLR
  private theorem good18_9RRLRL : passes 18 (((((reps18_9.drop 226).drop 113).take 56).drop 28).take 14) = true := by decide +kernel
  private theorem good18_9RRLRR : passes 18 (((((reps18_9.drop 226).drop 113).take 56).drop 28).drop 14) = true := by decide +kernel
  private theorem good18_9RRLR : passes 18 ((((reps18_9.drop 226).drop 113).take 56).drop 28) = true := divide 14 good18_9RRLRL good18_9RRLRR
  private theorem good18_9RRL : passes 18 (((reps18_9.drop 226).drop 113).take 56) = true := divide 28 good18_9RRLL good18_9RRLR
  private theorem good18_9RRRLL : passes 18 (((((reps18_9.drop 226).drop 113).drop 56).take 28).take 14) = true := by decide +kernel
  private theorem good18_9RRRLR : passes 18 (((((reps18_9.drop 226).drop 113).drop 56).take 28).drop 14) = true := by decide +kernel
  private theorem good18_9RRRL : passes 18 ((((reps18_9.drop 226).drop 113).drop 56).take 28) = true := divide 14 good18_9RRRLL good18_9RRRLR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_9RRRRL : passes 18 (((((reps18_9.drop 226).drop 113).drop 56).drop 28).take 14) = true := by decide +kernel
  private theorem good18_9RRRRR : passes 18 (((((reps18_9.drop 226).drop 113).drop 56).drop 28).drop 14) = true := by decide +kernel
  private theorem good18_9RRRR : passes 18 ((((reps18_9.drop 226).drop 113).drop 56).drop 28) = true := divide 14 good18_9RRRRL good18_9RRRRR
  private theorem good18_9RRR : passes 18 (((reps18_9.drop 226).drop 113).drop 56) = true := divide 28 good18_9RRRL good18_9RRRR
  private theorem good18_9RR : passes 18 ((reps18_9.drop 226).drop 113) = true := divide 56 good18_9RRL good18_9RRR
  private theorem good18_9R : passes 18 (reps18_9.drop 226) = true := divide 113 good18_9RL good18_9RR
  private theorem good18_9 : passes 18 reps18_9 = true := divide 226 good18_9L good18_9R
end
theorem valid18_9 : ∀ k ∈ reps18_9, Packing (Keys.row 18 k) := sound good18_9
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_9 : List Nat := [0x78b68967a46b45739a35b25624a2371ab159148136079058034012,0x69a67b56848b45737935b34a27a2361ab189146125078059024013,0x7ab69a56848b46737936b34525723a18915b14a126078059024013]
def set18_9_0 : List Pair := (Classify.Pack.Term.reps18_9.drop 0).zip [.s 0x1700120141000308060008000401d00588081001040002090a000803080048054d,.s 0x60201000101040000005300860308010800040206002c0a24008801800004014e,.s 0x1001101050011038205090841030600000140003a04120a884098000c011604180805,.s 0x10007034100100902050001110134040400420930051800180508020001dc1110200b,.s 0x100010018000400040107080501020012024001200a120910050e090402dc0554254a,.s 0x20000008100061200110300180336410400800002001202000c4a0300031204100346,.s 0x117001000000006000600090006009a000a0000090401040a180988010400000503,.s 0x5000001030005020603090004000a002c0016000000280a0a0108000001080048]
def set18_9_8 : List Pair := (Classify.Pack.Term.reps18_9.drop 8).zip [.s 0x100050000000300050305021b0004004201260026021401260a0a0006021801100146,.s 0x40011000009000012000300020002000000020a040416000c000400101010004d,.s 0x6010100000204000600420086000a00000000000200020a24008000800000000c,.s 0x20011024209000a0702080234030a0522080609040534000c0008001001580408,.a 0x903a18041501257523b42476aa34b7f736013b463b461 0x160080124 88 [0x90a004b89011488024a8703330603370502970401a20300a2020009569,0x946004745007c44006a43000468b,0x943001ec2002b410019400004789],.a 0x903a18041501257523b424a67a36b7f734013b463b461 0xa00a0000 2 [0x8820001569,0x101002c3000268b,0x4800001789],.s 0x1010103000201000000000601420302009201880020002403180104008e01060038094a,.s 0x40003040101010005012700000002010202c000100000021811b200860090101c014a]
def set18_9_16 : List Pair := (Classify.Pack.Term.reps18_9.drop 16).zip [.s 0x10100000200010306000502120006009202400022021003120124008c031c0014010a,.s 0x80003090102200005000903000490000800120002030000b0000e111000140508,.s 0x100170012014003060300028a038401980a5a093008140318002a01060118011c2401,.a 0x903a180416012571354bb367a72634f6a4023a453a452 0xa0060000 42 [0x80808810002569,0x3040240000258b],.a 0x903a18041501257524b32376aa34b7f74601364b364b1 0x1a00a0000 232 [0x4b05002ff100070030003569,0x70c90097820064a47025421808324500fce100129c3000768b,0x7082000af04002a800003789],.s 0x300070012024109060900011101b6040c0212082208140014074a010802141058040b,.a 0x903a180514012477a236ab3464235bf25601356b356b1 0x320020000 689619 [0x483abe03013a9d310801d2043010003579,0x689361020150f24104045d9ae800003689,0x116de59140ac5a5a040334ada90c0aea749020168916704023768200000678b],.s 0x10001010601010002030001430106028a080a0032009000180124000c01d8001c0243]
def set18_9_24 : List Pair := (Classify.Pack.Term.reps18_9.drop 24).zip [.s 0x200030002020201060000010000b00008022200020006000002c4000c0092011c004d,.s 0x100000009000500070305001100020a820500000a00960214034a0200089004000006,.a 0x903a18051401247726a3a24b6f23504635b13b563b561 0xa0060000 84 [0xa0409000002579,0x150805c1000278b],.a 0x903a1807140124513b56b4a67a2736f73402354635462 0x20060000 4 [0x3040c00002579,0x81000158b],.s 0x30001002000410902010500100a0402c2010c0808016e001800180814089e0048024c,.s 0x1271000000003050005000a0084001800060000110001040a9a1180011000000309,.s 0x1000200010000000300020002012c00020104000400060004009c0104024f,.s 0x300070000024103000a01021101b20018080e080a016c021800180114010e0858060f]
def set18_9_32 : List Pair := (Classify.Pack.Term.reps18_9.drop 32).zip [.s 0x1030001020000010306021a0234030a000c000c0166022400060312009c00300300,.s 0x30300150012030100020813000903800090052c000408040274009c031000940908044e,.a 0x903a180715012455236b24a67a36b7f734013b463b461 0x40020123 2 [0x2100618142000348b,0x6081000002579],.s 0x10000210000090000030000010200020000004400040012003a00920812080800200048,.a 0x903a180714012451356bb374aa2736f74602345634562 0xa0060000 14 [0x13080b010002579,0x370407c0000258b],.s 0x500210000090603050042000000820a0200000090001200920800080800000008,.s 0x30000000101000300000001030006000201c8002000140002019a0004019a00100048,.s 0x50021000003050906010a010000120a8200000096010208940904000e0000030a]
def set18_9_40 : List Pair := (Classify.Pack.Term.reps18_9.drop 40).zip [.a 0x903a1807140124551362f16b0b347a673a423a473a472 0x80040000 20 [0xc10001579,0x20805020480000358b],.s 0x1200010045001002100301100a0300000a00c808120600001801040414008a044c0208,.s 0x60004000400030003021300110000019a105201020000000200dc031000080d4c2149,.a 0x903a180715014255b364472a3a26b7f73601236b236b1 0x40040142 1 [0xa080c0000248b,0x1410001579],.s 0x600030204000c01860305000002d400b000180011050004080560030104110a35040d,.s 0xa0011001409000004098400050011120306c300030a01030100b90000040001010490,.s 0x600040000000000060002011300110093105301010200120003080311094800100044,.s 0x1211000008009010303021009060042000c00281160020400821202409800300a00]
def set18_9_48 : List Pair := (Classify.Pack.Term.reps18_9.drop 48).zip [.s 0x261000008009010a0200090046025a09040102110201040082110240980868234f,.a 0x903a180716012451345bb376a725a4f563023a463a462 0x80020000 1 [0x60c09040281000348b,0x208040202000003589,0x105018200608050601410005679],.a 0x903a180716012451345bb367a625a4f573023a473a472 0xe0000123 7 [0x20500704007830010200441004c00006589,0x206009050148401f830208201501008000007679],.s 0x3010201020000030300090041030a00fa014200240300002601d800020102003c0a01,.a 0x903a180714012451365b625a4f5730b347a23a473a472 0x80020123 15 [0x810001589,0x30c0a0201420003679,0x2020300000268b],.s 0x1010c0000004100090013044001020402048206260010091200020008000209f80944,.a 0x905a180416012371354bb3a67a2647f64502345734572 0x60040123 2 [0x144014302020003369,0x8301c100c20180000458b],.s 0x60111028308020002030a000202ca002800040802082a08240102008c008c004b]
def set18_9_56 : List Pair := (Classify.Pack.Term.reps18_9.drop 56).zip [.s 0x100011001109000003000300020100002200020004051e000c1102000200360047,.a 0x905a1804150123713b46b457aa2634f67502354735472 0x160020000 169 [0x8b8101a6000002369,0x1b0500df8401348300ff8200a64100e140000668b,0x51410232c00002789],.s 0x100003008712031103000400210994018e090a00001104425e008e1200000209360107,.s 0x140011001100140004010000900500020000200c040210000808010010091009cc,.a 0x905a180714013241256bb347a56374f46a023a673a672 0x40080000 1 [0x20808080c00003379,0x80000158b],.s 0x9000c0000001005260408003d0a000005020000000200000102c9000800110026049e,.s 0x9000000050014009401000000021d0214100000200300061400040500001003080047,.a 0x905a1807b101234135465726bb3a47f7a602364a364a2 0x40020000 2 [0xc50208020c06081400005379,0x4101400002458,0x2080e081000003689]]
def set18_9_64 : List Pair := (Classify.Pack.Term.reps18_9.drop 64).zip [.a 0x905a1807b101234135465627bb364af67a023a473a472 0x200060000 121 [0x2bc238052591806f8c8a0518fc4029d9a180d0470802927820038ec00008379,0x8c220012390c009c4840012fc10004458,0x2bc218026990801b0482005edc00004689],.s 0x1000011011303100093060201000584000a008600240912003a009c0818003040880c04,.s 0x1010048000a0609010b002110400096090008001206000604300106010a003a08140108,.s 0x50010000000010000010300110202000000200022080400061012001a091800900008,.s 0x50002010601030042060301090230019809420506011200460c3a019a00080912230e,.s 0x2001271000000200001001000100040188010000021006000408180098001a00c40149,.a 0x905a1807140123413b56b467a72645f6a302354a354a2 0x60040126 1 [0x840203028200810004379,0x14100c0000258b,0x800001689],.s 0x20000a000010000000000001020102090800280004000000200004111a00180008034d]
def set18_9_72 : List Pair := (Classify.Pack.Term.reps18_9.drop 72).zip [.s 0x1203820a030101030300000884008e008800000024400200840000001201120002,.a 0x907a180514012341365bb3a46a2647f67502374537452 0xc0040123 21 [0xa2803840040601d0800a0803800006359,0x4140121801010003689,0x20a006120192007a38018602a0a01c1004a1804c2000978b],.a 0x907a180514012341365bb3a466257af57402374a374a2 0x80020123 1 [0x71c068c028503020030c068400c10007359,0x71c080a010401e18090802020100000778b],.s 0xa010101020008020a01410300091000c40204052c0020010000500020008a0145,.s 0x102000000010001020106010400500100012a00080000005a0008000c2106,.a 0x907a180416012351345bb3a46a2647f67502374537452 0x40040123 2 [0x20a05100a181020004369,0x850288060806180c0000578b],.a 0x907a180416012351345bb3a466257af57402374a374a2 0x20040123 2 [0x20c0c203040800004369,0x30c08202040c0000478b],.s 0x9001003810a1101e104110d50098201020c4002120814400e001e0652100a053a0609]
def set18_9_80 : List Pair := (Classify.Pack.Term.reps18_9.drop 80).zip [.s 0x500050101030100030001011a010202960902001601300128101e0004032801ae0748,.s 0x10020002102410380060001010580000201420408080000fa406c0c50008a01380447,.s 0x5000504010200010000100023010600040950010a000001da00020044002211ae2007,.s 0x3002900061000034100090060000800d0000406040302000001f812100002041a024f,.s 0x21000012050303110000030000008208020182000000140810058e0000010605000005,.s 0xa0002000500100011030303210126110800ca00160424013405060210000a011a0245,.s 0x210021012500000000110300290302000201000026020400760018121a002201000247,.s 0x2000c00000411000c002400480341000803110420060000000210000900022110]
def set18_9_88 : List Pair := (Classify.Pack.Term.reps18_9.drop 88).zip [.s 0x3000b00000109013d000204020002000002e9001004140008010400180019000c00ed,.s 0x10c00090303042103020012050803820081002800940404010a00040c2800040aaa,.a 0xb1534a1924908358145770423f4560f61200132513250 0x61050134 1 [0x1440d0408c30cc30903058208c205c10d810881054210c1100c36a,0x1450d45094308c40dc40944048306c20cc2054312430cc10cc212c208c1080f679,0x203090204820941048006800a010c800e01080968b,0x1030482050200c10200048001010880090104097ab],.a 0xb1536a19239083581657f6250f5041413720123712370 0x21850000 2 [0x81000146a,0x2081c1080248b,0xc00801679],.s 0x3000000060002030300030020000800d001c800040100002200d0020200800502024f,.s 0x9000a00000047020308050024080803420506020008020090000403a200022009,.s 0x801030001031000900509014000420100004a0328028210040024000200ba415a2109,.s 0x10b008103110120090000610c420104004a0322020200840036061a00200102210a]
def set18_9_96 : List Pair := (Classify.Pack.Term.reps18_9.drop 96).zip [.s 0x12021400420010000200270042000600d8002a0a000820020600000200019409180003,.s 0x841101000210040023030300060802002a0006100200260224020601b60a840007,.s 0x201010000000000060101000b030601c00002000a0064001802000012010000d20502,.s 0x20006308020042000206000800002204ce0c000000002000080800098001c20008,.a 0xb143aa19279083681647f625050413f42300123712370 0x120810129 280 [0xec0822103028f0406482040d0c22f030483080580108020020100040704413010c0708414820cac0410080001046a,0x15710447c40c6d0832f83098a101504508851415c0408820c172c2059c0c35c42080c1442c450ce80c41b02117e04301c318520c501c1140708512811006106134414ee0421041041a579,0x840410241083a003014010800021080040658b,0x210305cb08103430cbc0c204810cf808301c21452084388208f504241c1040b67b],.a 0xb1635a19239083681567f6250f5041413720123712370 0x80010129 1 [0x10184d0c1486054205210090824020901000846a,0xa286c14258814040ca20860c248a0a4400a180608040412c204818881012821101041048b,0x818830c240602430c810090834040942104104304020218c1040c579,0x1430501808080204094100057ab],.s 0x100020047060301000024000403420506000600020090000400b200042009,.s 0x200000200000200020002010a0300009600e40000010003400100000600e2009c0700]
def set18_9_104 : List Pair := (Classify.Pack.Term.reps18_9.drop 104).zip [.s 0x10004000301010002012101030002019609000026012001240014021600e801260245,.s 0x60008050000290011002105040008080a00020602000a05120602050000280246,.a 0xb163aa19279083781567f7041f6230413520123512350 0x61010478 2 [0x3c009c004c011010a800f8001c1040746a,0x1400980040248b,0x810cc011800cc10a400805569,0xc1090008810540040457b],.s 0x2100101000010000010101000311020100010a002608040160000a001600aa001e0849,.s 0x110113004000120a82050001410306049801420a280c18098841040006003200360a02,.s 0x103005100030a00080200010906049e00480900001a010001900004003009ae2602,.s 0x1000000110071090709020100010204000342092400140024034c080200c808122409,.s 0x40111004003020100032201610800018001840a38002800880046020400fa013e0142]
def set18_9_112 : List Pair := (Classify.Pack.Term.reps18_9.drop 112).zip [.s 0x30300010102010003002600060082000a000a00820058000601200110000b,.s 0x30900006300220182001209530606009a042e0a120932111800280800011200080502,.a 0xb1346a19249083781647f6720f7051514230123412340 0x21050123 1 [0xc0040136a,0x3040800002569],.s 0x50011004100000901011109520000010205000a2008040450101e0008002201c60140,.a 0xb163aa19279083781467f7051f6230513240123412340 0x61810578 2 [0x8014c2108114c20c8110c00c8208c10c8008c1080a46a,0x1000c810cc109c005c10501000647b,0x8015c00cc11a410d4008c10881110104c01009569,0x810c8108c10480040458b],.s 0x90003006001330a00000005400302049800400a200c16090a00bc0c020112081a094c,.s 0x300000260010009000303030001a20404005009300830001800240810001a000a240a,.s 0x3110041004200030400090300040012008a0c04010400840586000800200800024c]
def set18_9_120 : List Pair := (Classify.Pack.Term.reps18_9.drop 120).zip [.s 0x9000900010032001205000000010400100002002001221812009e040800080908064b,.a 0xb163aa19279083781467f7051f6230512340132413240 0x4e0010578 13451578344 [0x1dc76226e9420937f40dd824108c7815ae9f4104a1b99e22e4006143a4133e00095d2a12ac402112b6104c44011125b57a742010c8a2bdf2fc000d247d31b304010c574f5168420cf2b423cb0431032414eec0430d3344e18dc03096767561d20204322f956ae010039550d85e400001f2df248430401f2df24842001346a,0x624715ef420cfc36b7acac109625746180410c3ebf222ea80045eb0580f0c00806b3b96d1400c237ca4f5c0214b0175c5ac01104a9a9d99c011400cb2068c401029c8bdf504014a0220d1f8021050e6b6990431410c06fa404310666c4b2f4030cbc1e0f3ae420986a2740b581044366e5d24000000a64a6184308014c94c30020402adf2d2341001547b,0x3865c04af430c0027a7a054214399733d4cc10df8336f30b410a65c5467a0811107c0ba49e020c0436a50e801154081f237e0104506e1bc718208e435881ee0004916bf6757c00a3129d0be9c00c7adc504a8801101682d2b1001442efa63984314237ca4f5c421cb0175c5ac41184a9a9d99c411cbefd1961a021000cb2068c001829c8bdf50001c51ebcc4a04310a0220d1f8421850e6b6990441450e6b6990031c10c06fa40441010c06fa400318666c4b2f4040d230dfff7542047726d252e0308337c2a2de41004037e28a6000000a64a618440801f2df248020000a64a618430423569,0x3865c04af42083f52b04964108479933f2ac1049e3dc528dc0049f29cc82f0008237ca4f5c02104a9a9d99c011064863063c010ca657d76b4000c29c8bdf504010529216ab8420c50e6b6990431010c06fa40430c666c4b2f403087726d252e020410dd2bf7f010015df33176400000a64a618430400a64a61842001358b],.a 0xb143aa19279083781647f7051f6230512340132413240 0x80030138 8 [0x34107e002b040b8000c2000546a,0xc106d0821020f800ac002c04068211420408569,0x3020882000258b,0x3020082000267b],.s 0x502000034030406000004009004220208001004210001049004100009014c00c4,.s 0x1100440003090000010a000800048a0002001200020808008c000200040440000e,.a 0x905168041501237134abb3547725a6f56402364a364a2 0x40060123 1 [0x21c0a28083000339a,0x31c04301c4020a060806180c0000768b],.s 0x8000a0005002b00110001041100020032024c040a030c1102080a010a100000c2034d,.s 0x1100110014014018050003051009020502002600121814001a0a12110002000108054d]
def set18_9_128 : List Pair := (Classify.Pack.Term.reps18_9.drop 128).zip [.a 0x905188045701237724abb153452364f26a01364a364a1 0x4c0000128 14872 [0x14dab42008000ecb110a00e003c9b73aa0180078a44136028007e38552c0400042ce1bb8060000e1c93e008000000084020800000011e040000939a,0x22c1d6e08000067b34188e0017944283318009e4dc0c662801c6a1e3ddc4002af652cd0860023f733db308000fd475a1e080002ddb58bc00009679,0x4583adc160003f80d6f028001003f6f3648023a2335b8c80105134ad588e03c6eac36851808397be99ba280b2100dc23c400979055b9786004ef53085d080016feb892a080002ddaa5fc0000c68b],.s 0x5000400080005000600720302040202260008011400080a0a01080604090e064c,.s 0x3000300030300000303000000009a006a000a000a006a009c0000010001000001,.s 0x128000b1001110200c3050b00820100082821ce066000420118013a030a088e015a0909,.s 0x50293009008230a83001000020306188209c20c060004016801c80c80000200c40508,.s 0x20800000021000a0002000004020102002a04000004000001000008003a0040014c,.s 0x41000001000083110304031102000a01a2000c05220052212800820100081a0a48,.s 0x30002000000010100000a00400300000201ec000801100018010a00100208018c0a07]
def set18_9_136 : List Pair := (Classify.Pack.Term.reps18_9.drop 136).zip [.s 0x400050105000500040014000000b603010e0100050001025000b800100208004c0109,.s 0x210200110903010030000a09440500030104680021040002d10184140806300846020a,.a 0xb1635a14269051880756f634072345f51200132413240 0x60830000 2 [0xc20501040239a,0xc1040148b,0x8205410402679,0x1c200830082048001000541060100077ab],.s 0x210204000000000105000a0166000812030a21000012100011010c0000001801020683,.s 0x205000001800900008103120c80000a00420401064000411000093e0018001001026086,.s 0x404000105008400060406003a000206a100080524020000000091010800500108,.s 0x201050005000400060004013000020428000800040010010000100208004a018f,.s 0x300030105000500050006010601b0010002a900000029003c090a008802000102090c]
def set18_9_144 : List Pair := (Classify.Pack.Term.reps18_9.drop 144).zip [.s 0x5030011000705000004000803a0005008910601001000350095108003080a000144026a,.s 0x2400210021110500210000000408c6030200001400002d0008000a00000400010a0083,.a 0xb134aa16279051880745f734062435f51200142314230 0x220030000 14934 [0x3652c20173c004047e5010498d90810bc201081da90820f0140009305001045840080939a,0x3be20c0add982005d880c118ff42041da80c264d341001161041045842080857b,0xa440203152a0404dd901053a490002d9c400405679,0x86983043be20c05cc4c205a23a0802918c2080ed40c219b60105aef504016ce01080968b],.s 0x300030002000200010000000100040098000200020098060400000001006801d5,.s 0x3040002010102050000200100020803010094000000320884081800980011036e1882,.a 0xb1534905188074572435f5620a1246f61300142314230 0xc0010145 5 [0x2604088000202000339a,0x5c105d02022000121026020005679,0x1810124100b840ad00020180243040668b,0x501096820170432c0828c0088041110801210620204097ab],.a 0x90715804b1012355246bb374a7a246f23601346a346a1 0x20020123 1 [0x80000139a],.s 0x9000a010000030001040400020022000a000200120012010004000084004d]
def set18_9_152 : List Pair := (Classify.Pack.Term.reps18_9.drop 152).zip [.s 0x30051001209c308210501070604980140000a0912011208180a42010020ae0e0f,.a 0x90715804b101235562b4b376a7a246f23401364a364a1 0x20020123 1 [0x80000139a],.a 0x90715804b1012355246bb347a72346f26a01364a364a1 0x20060000 1 [0xc0000139a],.s 0x1000100000003000000020000000200860000000401b201060002000200b6010b,.s 0x9000000010001000600001100000401020002000800141110020400020002013e004e,.a 0x90718804b50123551472734ab4a26bf236013b6a3b6a1 0x1a0020128 11 [0x5124005f080036b1c012f86003d514003e840019c0c0092c20015e04001b40000a39a,0xa0f0014b3801570d00e973007140b0288b280a900901d4b2001e38700ac81804614500df41001c34300236080015c1000f678],.s 0x10011030009000020030004000381020000080019009041440a0000010012086d,.s 0x109001000640010090009000c0000000000040000410840041001c0000508a9003e2001]
def set18_9_160 : List Pair := (Classify.Pack.Term.reps18_9.drop 160).zip [.s 0x500050000050100000004000400f40000080100010005002001f800010200002400ee,.s 0x3041100140100000300000816030602800c83001009140000121200100010000c0108,.s 0x810004030011030002120000180380082300040005412c038a0000020104180065,.s 0x1100000020000300010800020000040000080200020492020300050020016511a5,.s 0x101440800000201000301090008840502000a00400002047c00520008018e0409,.k,.s 0x50005000a000902630100003204000400018e000c044a00181112064a0000010e0009,.s 0x5000000840900000101090250020640180440090c024001101490004a0302001e050f]
def set18_9_168 : List Pair := (Classify.Pack.Term.reps18_9.drop 168).zip [.s 0x10020100010220002000020304000a00860400081001100000021a0c8a00da094a,.s 0x10103000200020003022000020094012602000010000201380110038a019c0045,.s 0x1100030301002909030023008105020180006e0300040405f800aa06020c220152424e,.s 0x100100211010000030300090000440004002200440040009a04240910008a0110000b,.s 0x10010100000802000100000004040200000008000001020120001a0808014c014c,.s 0x3000300010001000200000002000200ae00040004012e01060002000200da014f,.s 0x840305000508040206008008b6034304000a0400050261047000400200014641ac,.s 0xa0000004d000900a1090200020404090100e0000500041049053605000400004420e6]
def set18_9_176 : List Pair := (Classify.Pack.Term.reps18_9.drop 176).zip [.s 0x3000300010001000200000002000200a80004000400a8040600000001015c00e1,.s 0x604000201000500050002030000d200810a240004000000a511020018001000000260,.s 0x21000000030505100500201184011001220804000800110894008003000210000e096c,.s 0x140144000c090409010500045d0201020100000a430a01008900110c00056402c4,.a 0xb1a37a24399071880547f7250f5130612340142314230 0x2001058a 1 [0x2081c102041c0000445b,0x2041c102001c00004569,0x204080000268b],.s 0x50000180004001200060008024108840501021900000a01040c02900009090003660083,.s 0x2000021002001011000302010005420016000c000a0042010000c20012099a01580501,.s 0x30000010109000801010001020100800442000a000a0000018001780012058a00de014b]
def set18_9_184 : List Pair := (Classify.Pack.Term.reps18_9.drop 184).zip [.s 0x220202010700121123030003231142019400ea060c0006004204d0001800200186050a,.s 0x200000300020003000b014203060092002a00080202010a00060002002a0058050b,.s 0x20000101111100000100000141120000000008081c00080200000a001000da00080008,.a 0xb1345a1624908158145770423f4630f62500123512350 0x240810124 29400 [0x1302e000815a904528e000882b50401a1594002e06e100400018006a7bf410cc862801029d404211a7a082467801000c39a,0x53d400828cf000040235801015a80852994008a0ad44118e86e8224008d004056a200c790e00142b40001963e108442aba0867eed020ce22902115834082354c01028cf0010012679,0xc4bb8209124c001233c0080056a02156428822d431c0442aae2108ce8b40102b500233a171006103e000fc96d001471a90019d1e104349ab0106bc3d4008e97b021097300822379c102233c42001468b,0x53a96082395ac0090ed7000815a9085056a008c5892411584b6022462bd0041b12200cec4000149bdc001963e00841b68a0867eed420c6cbd82115835082354c2102233c4100127ab],.s 0x800120331091100c00500098303001018018406280480004020c40010090809860800,.a 0xb1a37a27399081581457f7041f4230613250123512350 0x160030000 231 [0x56c300844405fb020480c200790308e242082085041304082084000d450806840c1d430c2e020d55c104bf010022410c59010873c0003e400442000844c30402000c1645b,0x3603009984049105084b840aa743099283047fc40c20c60841450413450c20c4000d060c06c5101d0410eb830d7f8208ea820021431023420c54c1005b810480c10802021006010ddbc2041946a,0x434504b6c300de44043644007e45082d8409b183088f830462840ccac30c13860820860419850c2085000d460c0685101d44102783105a020537c2082bc20012421034820c1f410002c1042e01081e810c0101101c679,0x13820006c20810010813c10416410024c0044b80000140080868b],.s 0x3000300020002000000000203000000b8018800000102000200b8000400b001060200,.s 0xa0107000302110011030a0062034801d8014a040c001e114800060012010009360702]
def set18_9_192 : List Pair := (Classify.Pack.Term.reps18_9.drop 192).zip [.s 0x2000002000002000200020142030200d200ac0000010003080100000600a600d40744,.a 0xb1436a12399081581647f625070523f53400132413240 0xe0810138 2 [0x16c5031840144301fc40580200b42044c104f03049430844100342080b46a,0x7c5001c4049c3042430154200382053040060308302085410520100340040c58b,0x7c500ec300b8400ac40410307702019c204180044010434309841000b679,0x78400bc300a8304842001420430104080043020820100097ab],.s 0x20900080548008306080182044203412681062402010400086a00050ca9023c4a6b,.s 0x3000014001003030005000500310080014201820a0208040310038e0004013009060044,.s 0x10001000200000000000300000002008a00000002000200ba000401b201060006,.s 0x2100010311110000000003010011020002012e081a0008001a00180010010a00000446,.s 0x1031103100000000103030902014200080184003008580008004c001001480984080a,.s 0x140111004300010900000808000200042600000880018809000900008c00460109]
def set18_9_200 : List Pair := (Classify.Pack.Term.reps18_9.drop 200).zip [.s 0xa09030200010600470013010401b22028030a00140280021800440100108c038e0201,.s 0x1001100000141010000010303090600080100002200100048001c0802000201ba0803,.s 0x2000004100820200000000040002108402080080110000000302000800040022009c4146,.s 0xa000a0003000300210006110001b20a00006600000000009e0104050210000008020a,.s 0x901000001000101000106110101020212000000220114009c004c0052110a01bc0608,.s 0x9000001010009018800000500000000020400001600140000002400061020012a0006,.a 0x90713804160123514a5bb3a46fa270734562364536452 0xe0040000 64 [0xf4101f000002589,0x11c302c82000269a,0x78502644031030130202dc1000578b],.s 0x20112000a20307090700400a0200820280080a1080008000201802008a41b4004c]
def set18_9_208 : List Pair := (Classify.Pack.Term.reps18_9.drop 208).zip [.s 0x300050104000002040025010a0180010609100222010a001a080800020098028c0149,.a 0xb153aa1427908138164570436f6250f42300123512350 0x61030000 7 [0x200090005c0000346b,0x1010d420cc208c1098205810406579,0x1000980040269a,0x1000980040278b],.s 0x3000000020000020002010100120342009a01240022010000000148000603a2009c0a01,.s 0x3000900030001000701050103010000920266002e014e090c010c00000ac0002c0b0b,.s 0x101105000600460005110400132114000e0800000c0104000a0c400004023009c40009,.s 0x210005052310220804002603021006020a11b8000c084e008a0128080008860ae60009,.s 0x1000011000209040105001003000500022e00280140000601b208000086014c0b00,.s 0x101090109000b012600010c030102090000aa000c0552089001ce0088041c01580708]
def set18_9_216 : List Pair := (Classify.Pack.Term.reps18_9.drop 216).zip [.s 0x1010c000b010002b1001005030306090000ae000a049a055805500488051409580703,.s 0x10103018200080213110b05820302000008ee1228041000520302000800980158020a,.s 0x2010600010100000601090232030208080106000e004000240088001a0858054b,.s 0x400050004010500100015000003020900020a0008000a06220288001218100105,.s 0x20003010801080001030000000034001800280030018a010a001e058604980114060e,.s 0x8080c000000500000000000090604000808000000000200020010030210100858000d,.s 0x600020003000900020300028300b2001a0002010c0008060c11080000041800100443,.a 0x903158041601257562346b374723abf24a013a4b3a4b1 0xe0080000 2 [0x487013c60278503144029030184200801000758b,0x184002c300182000369a,0x48200ac1005000003789]]
def set18_9_224 : List Pair := (Classify.Pack.Term.reps18_9.drop 224).zip [.s 0x300010105000003000005010b03840308081000100016005800180100001008580541,.s 0x1010100000500050002011c0302020201000004003c00420606020402020078020e,.s 0x2030303010000030000030100019201040048000a0042000600da000000980002050a,.a 0xb183aa14279081584567f7051f5230613240123412340 0x40050128 1 [0x31814200850686021016182810007379,0xc401060a0c061028201820a0404002c0000956b,0x108030c0610081000469a],.s 0x12000800080a02000200020006008800a00000010001000000000a0c0000d80300,.s 0x300030002012203020601030101a40096001800280020001201ea0402001a099c0408,.a 0xb1835908158456770524f5620f6130a14230123412340 0xe0810128 2 [0x2a410a74009501053800404379,0xe4208e42042c104d4108a8200481000646b,0xe0208e010c841095420488004d000d3c008cc1047020014000681000b69a,0x230206b01051c2015c100047ab],.a 0xb1836908158475670526f6140f5230a13240123412340 0x101010578 1 [0xc002ba0026380204c111ca086f1003df82104410408379,0x404262021b64115d6108d9044de8418442080745b,0xcd0036380201c0080369a,0xd8044e1021838108037ab]]
def set18_9_232 : List Pair := (Classify.Pack.Term.reps18_9.drop 232).zip [.s 0x900090109002900000001050008020000001c0408040601080008001201ce0440,.a 0xb1835a13279081584756f7051f5240614230123412340 0xa081034a 1 [0x1400450404800003379,0x80422400880821420700016c104064ab,0x8002d40040267b,0x400040169a],.s 0x40000000200130242002102130506019a018c05060006012001120200039801d60c07,.s 0x5030000000021000106020002002201021042000c002c015010120402000008d60002,.a 0xb183aa14279081584567f7041f4230613250123512350 0xa0030128 52 [0x2514018408c0c25c406d0c1544024080d01007042581040a379,0x4830070812820070416c1006001200000746b,0x483007081b82007041281006001740000757b,0x250c04020060825c2051040181097041d00007002580040a69a],.a 0xb1836a13279081584567f704161425f42300123512350 0x100850000 4 [0x402022a181038e11ac505fc28424183308a19146084a280d91024808007c30478184750c00d8408f040c10379,0x1c4080e2022d0c105040b98208c2106210c212061890300da101150429602087410078004ad0013a0000f010c114ab,0x2a101038a11ac305fc18424103308619144084a180d90820d040a40200360823c0423a8200f020c0f69a],.a 0xb1834a1324908158456770425f4610f62300123512350 0xc0810358 15 [0x1c30480411f0811e0821c10c10212c00114006bc00809379,0x60204a000b6002300080456b,0x1e002360021400c0369a,0x70412600210008037ab],.a 0xb1634a1324908158146770425f4560f62300123512350 0x24081047a 80 [0x2a4e8620e66e0c2082a418602300410a092841288ed0835b7ce081d2edc106a4b08211e5fa0812820010001e143040e0c08182a790c002a7a20420bb010debfd000927ec0022c9220060f50021803ab0420d9a80850230018c7e5401103d4002287a810040562018a717f80001c379,0x230030c09dd04105d5d08303a5e08690a9c1087c178208b1fa0811563c080070603080a9e8608153d080361120025719000808c004288b980440578008a0f50401438548021870a00305620108549ec0001558b,0x152703102509861808c1104678d0107455c01044739021f1e8a0420e564104a0804204788386101c191030a9e0182054f040912068010578b00307a8210c3aca421408c08630a64104507a8000a2daa001116b482200f670840562218a54c6c004197ab]]
def set18_9_240 : List Pair := (Classify.Pack.Term.reps18_9.drop 240).zip [.a 0xb1834a1423908158456770425f4620f61300123512350 0x160830358 49 [0x14c020c5301101e010c1f42085e41092d420413410407379,0x7d4109a801047c810d3cc205a7c1013c82000656b,0xa6410c5e800d4c01083c0008534010a6410447c0040769a,0x1c700047c800e6f40093cc1042b80013c8100067ab],.s 0x1000500010000000101040022000000000902000c0018011a0012000602e200180140,.s 0x500090008040c000900120014000a00030020000001010c0100780008008101080000,.s 0x600090109010902100004000a07220000001c00000604090000080039050a01a4,.s 0x5030c00a5050e0530001003000280002002080480050c0604002000041ac5,.s 0x4b0088000c002c00090004003209820000006012011208003001c206000c00010251a2,.s 0x30205000c0595060e0020000a0390028105010200009900c000040030080810ea,.a 0x9071880457013255b164b3a477a236f34201264a264a1 0x100080000 1 [0x5418098080a38202180000468b,0x158401141000269a]]
def set18_9_248 : List Pair := (Classify.Pack.Term.reps18_9.drop 248).zip [.s 0x3090009000000250002040209000002004200050005094121d0000108000122012c,.s 0x14101820006020c06150509002100800101049812631242020104810050008800450306,.s 0x5000000050100010000040300000204020014002402ae0908008401020c000248,.a 0x90318805b401247723abb153656234f24a013a463a461 0x180020128 1 [0x2404005121803600800d8820012000005579,0x1209004fa40091c1c091a8c055b8501d122005240c0061840001010009678,0x188c0038050028a2000c00c001884000101000669a],.s 0x300000000000300030000000300000092006400060006006200940100000001000005,.s 0x300010101000930001080601811000010a08860a00000001d20006080c03c80014000a,.s 0x4010002040000810622000101800006008005000002010a09180002009819124348,.s 0x303002300230508003105060198000806020314000801120602030208d20b04]
def set18_9_256 : List Pair := (Classify.Pack.Term.reps18_9.drop 256).zip [.s 0x30026040000220028062102340008080a12060200003200081400038813180047,.s 0x3000000050429030100110010068200000010040000120010081e060a043208980040,.s 0x4000021000c0000018505080016004001002401002010000409000a12580020000c08e3,.s 0x500081034d002900000004083000900a0000081204160004c90c0a0600062100165080,.s 0x50430000704050085062e0014002e09800a800500100100980074120808b100580008,.s 0x30009040d0400013500200420091201810010020101100811007c000006b9015011a6,.s 0x210000440481042d010c441800380024000000001600020500900084060806b800001228,.s 0x141018101050020010000050011009102010001124114420499008806500088084c1313]
def set18_9_264 : List Pair := (Classify.Pack.Term.reps18_9.drop 264).zip [.s 0x41008203090200000e030000000481059102111223100202380a8000080030090400cf,.s 0xc000c04200034001c0439080900000801060200020801020106080610004411dd,.s 0x300200221091301000311058107200098000e0328080001f805840016099c0030464a,.s 0x1210050020004200040305021000820010002a00002024020a08080a00019c09480042,.a 0x90318807b4012455b123b3a677a234f24601364a364a1 0x40020128 1 [0x2100e181020003568,0x6080800002579,0x618082000269a],.a 0x90318807b4012455b123b367a72634f24a013a463a461 0x40020128 1 [0x3100c181420003568,0x6080800002579],.s 0xa000000230011003100110041030a016000420c0206060912013e0c04010400040b03,.a 0x9031880746012455136223a47736abf34b014a6b4a6b1 0x1200c0000 26 [0x2a08004810002579,0x2a070109180258502231004843000558b,0x12704050c0000269a]]
def set18_9_272 : List Pair := (Classify.Pack.Term.reps18_9.drop 272).zip [.a 0x903188074501425561b3624737a2b4f4a30123ab23ab1 0xe0040000 3 [0x70200a41008c00003579,0x704026430118200c01000468b,0xe420060100540000369a],.a 0x90318807460142556134672b37a3b4f4a20123ab23ab1 0xa0040142 5 [0x2040090403430003579,0x446030140603029080240025100181000758b,0x80c0442009000181000469a],.s 0x500060005030a0014030c058402dc039400900328000002680d4805000c000005080c,.s 0x440081000c11020548002000030408050006c9140000010990018900000c00010554d2,.s 0x9000000110024000409800505041710000103080800130010008800020020010005df,.s 0x900090005080900200520001710091800030204090013001103f1000200300108139f,.a 0x90318807b4014255b134b3a67723a4f462012a362a361 0x120020000 1 [0x2581803c050169100844300f508002410006568,0x964400f00c03c02022804001000005579,0x4b0502581009603012c08000c1000569a],.a 0x903188074601425561346237b724a3f4ab012a3b2a3b1 0x180000148 11 [0x7a68050d2c00be9802de4a0257648168f200a198e03324600a962800a910003806001582000c58b,0x3c3000be1601250a01268480cda2006850e024d86008942800c210002386001042000b69a]]
def set18_9_280 : List Pair := (Classify.Pack.Term.reps18_9.drop 280).zip [.s 0x500080000003000110009010000010200000504000091028d060200200049012c,.a 0x903188074601524562346b173b3a47f7a201234a234a1 0x380020000 2805583 [0x206b80c50020589962000c6a3a10c003d100f84000234db810005579,0x30a140c180694106c0a06253c8584032bd9324180ce09bb0080255e74b02000eac08c0000758b,0xdc749d4400da0219e18067f16010801b171158200143eb380000569a],.s 0x2100030006102011050314000500920891030d0802000003ba001b0c0200300409102d,.s 0xa000000090004000100080003100004010681000218000091100000010400035d012f,.a 0xb1536905188075672645f6140f5230a13240123412340 0x20810598 1 [0x800001379,0x810208081040348b],.s 0x9000900290022040200010006080200260408052404060108000a053208d60240,.s 0x50003000605110313000200330314000004ec00100536010a1118050200021006070c,.s 0x5000a0009002b0029040200100606080200600408001408181010000a043209d00040]
def set18_9_288 : List Pair := (Classify.Pack.Term.reps18_9.drop 288).zip [.s 0x30211000001110a120300002300800408006a02120c22008a008c068a0022011a004a,.s 0x9001200810a1209330303002100840c900080061205060988000c0600000000080504,.a 0xb153aa14279051880756f7450f5230613240123412340 0x20810000 1 [0xc0000148b],.s 0x30303090031030300230080000801a80602051200800008060205020018024d,.s 0x3000012019109030003022200000120108a004200440244003801100a1000300002040a,.s 0x21101040401000100090a200b84000c010000060006002a009c009a020010c80202,.k,.s 0x1100090000081100200900010000010400000502000091018e06000020004a1325]
def set18_9_296 : List Pair := (Classify.Pack.Term.reps18_9.drop 296).zip [.s 0x500000014000500000030000400160a00080000040204006105000a080020010010cf,.a 0xb1a34a23479051880745f726061435f51200132413240 0xe1050137 8 [0x306042850554405283054c409503086c208605095420409379,0x347045c60434500f46089450898505c4404bc40048409383041c30018309d840c7430d002083c2044c20d2450c702001357b,0x305049450858405ac4087c30584308b830c182084820d2440e302040b68b,0x944053c305d0206bc10658209d41084c00924308700040969a],.a 0xb163aa14279051880756f7460f6230512340132413240 0x300030132 22326 [0x19b33504100af51020019a70c000334cf600200ed09004034dca00189a0c9000809236008691302d04202b3e00420fb594420c01b3a00883002880820cd3a0040809cd102000f379,0x7746b00c21e787704102cd2dc2044bce30084067c060410037a502001104c00001ab19400218d1cb0020089bc04281237c01145eac6208800ed090050614e2002056041400c3283fa10815669d043402158062235ceb020c159f0220a0f37010c53814a00825c71fe030c585d0020603eba010204a7ce06080db8b42001b48b,0x4e6d082081104c400027851a002058e310041e0214001959018410c01a962004159f000840467800223814a0420cb4c962084585d0108203eba0840803eba01000e69a],.a 0xb163aa14279051880746f7560f6230512340132413240 0xa0010000 24 [0x30402800002379,0x5040500000247b,0x830420801810430810c1038000280040758b,0x80000169a],.a 0xb1635905188075672645f6340f5120a14230132413240 0x1c0030598 543 [0x1ad78208e7d040003c208025840c00f04301860851044108555020c04a86202e50c349ea08646d411002782303f704500f22044f68208128061385d042034a20215c020440c0608169100082a1001bc030018379,0xfaa0819e8a08489741041ef0200c79002439e0060a9000400f8a2001f105016e208030c40c07e86284ad0c3003e18c0b7c311cf504180ea046006e08a4aec110045043063e085365c108ffdc10c00f023a07100422ce00a0fdc01802780380d31430426204103030987a041012d14205ba2022ee030405a8a0821d100120018025842002748b,0x19e7040930e080b512085047c1047268200c79002439e0060a9000400f8a200f1143003e20a035441008f88180fd0c5069a186007c31809c02303c004504fe08851902118ac04184b808559b608601b021800f02382730c440e2008459c0141fb803004f00703fe2840014408164861420008203c228204304040c486080b5140015020001e43002869a],.a 0xb1634905188074672645f6350f5120a14230132413240 0x60810138 1 [0xc1088104c00403379,0xc1088104c0040358b,0x8108c10480040369a,0xc2090206c1050108c201810140010004087ab],.a 0xb1a36a27349051880756f7460f6120514230132413240 0xe0030000 30 [0x1204012c30264200ac10004379,0x4c302782004c4043830548204cc104a81019c000740040948b,0xd840464305f8302ac20664202fc100e41040769a],.s 0x30001110093080000000220000001000040000800440240088824240a800030004a1129]
def set18_9_304 : List Pair := (Classify.Pack.Term.reps18_9.drop 304).zip [.a 0xb1a35a23479051880756f7250f5140612340132413240 0xe0010000 3 [0x802008420434101141045c0007400406379,0x8430154200803051020470000701049c1000748b,0x10420224100e40000369a],.s 0x5010c0405030001140020002c092c030308110020020500b8017a06900220080c11e5,.a 0xb153aa14279051880756f7450f5230612340132413240 0xc0010137 15 [0x50006700006042380825810005379,0x18008c0423808234100180006082201025c2000848b,0x9000ae00018082b01000469a],.a 0xb153aa14279051880745f7560f5230612340132413240 0x60810000 2 [0xc00001379,0xc009c005c0000347b,0x81048100c00a4006c0000568b],.k,.s 0xc000c002c043904200034090800000801060000040801010206080610004411ed,.a 0xb163aa12479051880756f7260f6340514230132413240 0xa0010137 4 [0x2420090001410940411410005379,0x20305904134204d040202030042e000440831000c9043840095082340000d48b,0x804064004c000100080469a],.s 0x30003030a0005003100060202010a03b000a1040800390618090a05090530011c0021]
def set18_9_312 : List Pair := (Classify.Pack.Term.reps18_9.drop 312).zip [.a 0xb1536905188075672645f6140f5230a12340132413240 0xe1010598 3 [0x15030824305dc3026840458400b440d604082830c8420998200402042410c20108601042020c2431010379,0x7c405dc4026850458500b450d605095c3040c30c143081440998300d840c2c2086020420310244101048b,0x150408d4405dc4026850458500b450d605082840ca430998300d83042420c40208602042030c244101069a],.s 0x600090108002406120004000a0220022400000515060409000011050000120186,.s 0x3000000060005000400040022011802120424020400040020080803080020004a11cd,.s 0x1000105000501050004000401b001000201000800190034000200980200010601ec,.a 0xb1635905188075672546f6230f5140a12340132413240 0xe0810789 9 [0x2050878408e030864304d02094c2059c0041810a0c10409379,0x24609d440820304bc509bc208382069430830104341080948b,0x2440420400bc304b8301b4205b02023c1063810154005500000a69a],.s 0x3000900000025000004080300080002800001000000240014101800000210004c0223,.s 0x100010d040c00200401052400100301040100210003041902b0009804110864001d,.a 0xb1a35a27349051880745f7560f5120613240142314230 0x60850000 5 [0x181074004800003379,0x840083048204c2014303410481000747b,0xc30102000268b,0xc20501040269a]]
def set18_9_320 : List Pair := (Classify.Pack.Term.reps18_9.drop 320).zip [.a 0xb1635905188075672645f6340f5120a13240142314230 0x21030598 1 [0x820401379,0xc106040c0040348b,0x8308017ab],.s 0x3000f00090120003c0629052c040907a4081906130313081900b5061004010c6615db,.s 0x3050012018009020d0002100000020800451489004000410000225c00180011096014d4,.s 0x500030102051201120030051100180300009900210201009106fc0618002008080c0c,.s 0x500050107001401160014051402340115000000090011181106f80518020001000402,.a 0xb1534905188074572546f5630f6120a13240142314230 0x81010148 1 [0x160812021ac104a182508358402030007379,0xa08440823020a42040468b,0xa08440823020a42040469a,0x9061142088108b042288114310808630c15840a04040a7ab],.s 0x501000192080000000005002500e80b00101002120a12000800090a90002104200012,.a 0xb153aa12479051880756f7250f5340613240142314230 0x40070000 1 [0xc3050604040600081040548b,0x4180c2000267b,0x83000169a]]
def set18_9_328 : List Pair := (Classify.Pack.Term.reps18_9.drop 328).zip [.s 0x100010018200070a05030300060282080c000608000000020a00140094000c0001,.s 0x2100210109010011000106090000020212000000220012018603f21180021a0000010f,.s 0x500000100001100820400000305020100090a000000120084111a0084011810000647,.s 0x1000111019000060b050203000602900802001e000401a803000992011e0020010a,.s 0x300040021110000001017001001220202001000100112020600281214020c080c0046,.s 0x2100210022110600050110000311840018030811160018010e06220304010800000749,.s 0x1000100100006000401030205010602960300002208100110070c090801de001c0506,.s 0x9000100010004030308000104000a030000120002080a00be0000019e00040205]
def set18_9_336 : List Pair := (Classify.Pack.Term.reps18_9.drop 336).zip [.s 0xf0003000303030013090900b00016000a00140102090a00ba0300010000080506,.s 0x6000901020000008105000303000a0172080200060018083c11000106010a1024020a,.s 0x140000001300060303029000060092018c00000912030003000900000600000303,.s 0x21001208000012040203020000048a08020600000801340012050200200444,.s 0x3000900000123090400050812002603100104083200160a0a003002060502002c014e,.s 0x130104039200100406092201820000019009e20a2400220088045a0188015601140102,.s 0x1010500010000010500050112000001000902002000240212008a0080015e00100108,.s 0x200030080000210021005008300261084001a00000200010209c0008803c80014014a]
def set18_9_344 : List Pair := (Classify.Pack.Term.reps18_9.drop 344).zip [.s 0x20003008000021001100600830020011209c4000002001080000a008803c80014010e,.s 0x2101000002110001060005000912000190020e0022002400280106098a01140000010a,.s 0x4011301210202000601d303020092088008120a22000801b4008a038a0028044e,.s 0x2101190011100209060305030311060a8a012400240022049202d000040818010c0409,.s 0x240011001111030006030000821104008a012400140a1400b61208000200001100044d,.s 0x100001d05110101090c081800070828020308010043006310a000b904000059002904cb,.a 0x9031880745014255137b723464a2b3f36a0126ab26ab1 0x160040147 1 [0x14444017b42027603004881000468b,0x5143009d82005781004940000479a],.s 0x18001100010004090809030800000303000002000204b9010d00000001002502d7]
def set18_9_352 : List Pair := (Classify.Pack.Term.reps18_9.drop 352).zip [.s 0x1800000010080801800500050001020c0000000c10000c000800100000000806d8,.s 0x120008030a083003000101000000910081040000090c90404805030021003c1a0a,.a 0x9031880745014255b173b3a47f72604236a12a362a361 0x60020145 8 [0x20100800002569,0x240000168b,0x1410280000279a],.s 0x50003030a000000010000000605400091028000220612009301120100100001450a01,.s 0x1400120398001a09090825000504510092002c040002020013008103031120001c0abc,.s 0x90010000a0009080900f9051100000701002400220a10089c001204100100040d0690,.s 0x3000a000002020108021d0305080304a0022900220a1202111911041101080659022b,.s 0x601000311011400140105009903010291001006140209060c05100008084c050c]
def set18_9_360 : List Pair := (Classify.Pack.Term.reps18_9.drop 360).zip [.s 0x60020030508140407041200920000080000000612010105120020090d1126,.s 0x140100000c081100150c0c000000000001000000040621000d0600000800080416,.s 0x9010c001100010028050b0000020300010003040304d901bb000204280045040d,.s 0x6000201090003018304110390013000980026030a014e04901104019a01080918464d,.s 0x301030000030000830603010301b4010201920522000c00120038011800200446454e,.s 0x60003000a000900130003001303320112008600060000041810080500000200460507,.s 0x30006000900020001060903b40100080a000605000114000c00000100034e0003,.s 0x500090109010003b3001103400000050800260612048c00121118008a050001140109]
def set18_9_368 : List Pair := (Classify.Pack.Term.reps18_9.drop 368).zip [.s 0x30001020601020203000b02400304019405ea000a018c011a01180098000a01c6064e,.s 0x10200018101020600018600060000040001180000000800980008030a0008,.s 0x40003030100020302011200840010008e00000188018208000312000a01d60301,.s 0x104010014010900040025000100000500022200220810060c09100902008610e80102,.s 0x100010010000a0103000405020106030002a600240810070c01100908000e01fc0406,.s 0xa000a000c0023031100000311000a04f2004c000c030011000804010218000004030b,.s 0x100002000500420303000200120902009200a8000c0008000809081102030200f4044c,.s 0x100080015000a0001000204100102000202a40010080814000918090a120e01f80449]
def set18_9_376 : List Pair := (Classify.Pack.Term.reps18_9.drop 376).zip [.s 0x300000010000501060005009300200310070200160a0400060010090802080208014d,.s 0x101050000001208050007011109000302008000060016080008380004022802e20543,.s 0x2020000020006000401010134008c030200000002020600040108000c008c024f,.s 0x10500211008000400050150030004000206100a0998000a0828000606ae00120601,.s 0x10004000203210103000601860000020a0114000000080008008c05060302,.s 0x50000008401040006011109940299020402010a2a02801010024100880001026c11c3,.s 0x500000124100405140000000c005c02010200002004001010000c12880001032800c0,.s 0x5000101030102000400000105024001010299001001881018001000980009002a10ce]
def set18_9_384 : List Pair := (Classify.Pack.Term.reps18_9.drop 384).zip [.s 0x91200080181011000c20c000105024502042221001000800015124000901008020611c6,.s 0x40000000a00800012002103020400008a020206000008010000040028090c0447,.s 0x900080000018a0003010004000002018200100002050a000000080c04000c0245,.s 0x50000001200810029030a0404018000800500020a00900006020600200008414a,.s 0x80100010040004012200060b04000000081104000002000202008c03880304,.s 0x30203000201130011001301020304009601e000300624011a01880488000a01c8054c,.s 0x800a0000210012040003020802008004000a0000080104000800280502044e,.s 0x30003000a032101120001050200940102016a04300016040a00080408002204ca0146]
def set18_9_392 : List Pair := (Classify.Pack.Term.reps18_9.drop 392).zip [.s 0x3000c030003090039001300220000010801ec062203160812012a0400040000ca0548,.s 0x110111005100130001020101000c060182000400340c2200a80112088a100801dc0103,.s 0x5050a000100200010002300020502042e06020000049e01020002050200d4014f,.s 0x500000000000800130002001003060002008200200500010811100402000200960741,.s 0x50009002901000010040203000002002004080408040c0908000a012a05960441,.s 0x200010000030100010901020204018a000200160004013a002200980208000e004c,.s 0x600020112000800100404019400000008031400000400061002020086030a,.a 0xb1a35a26349051880756f614072345f51200132413240 0x8003013a 15 [0x30c040402c100a10440425040ac10407369,0x608100002801180040448b,0xc0811860441050100f0001800a41008086508220011c1080b67b,0x18608c300c101208158209c100a10660822021ac1080a79a]]
def set18_9_400 : List Pair := (Classify.Pack.Term.reps18_9.drop 400).zip [.s 0x1100040000080001000900000a030304000005000406f00182000800080102070c,.a 0xb163aa14269051880756f6740f7230512340132413240 0x240810000 127993 [0x249aa840a075d0420644408282d742083456821987f000100d6e00406ae000c08369,0x5c360101134a41002c2a0208d1590814c006000023a40040648b,0x775c83031628040d7fc60808fe9808355c68101e5bd0210ea4410092d08182fe8d020826fa021868ac1011a2b01841a2b020c6ad8800a1d170000c85600406ae400c1157b,0x400ac0823a9102045b50021068ac0821e9f80020d5c40080679a],.s 0x500850a0000250016040408b40302068104010a01020801b800090228095605e3,.s 0x22000909030014110411000004001a0031021000010005063004f803000100004405c3,.s 0x300050100011104950410010001020022081100290025001001f604910108011e05c6,.s 0x5000000910900008105000106006a0a03002400340c21103000920808010801024404,.s 0x9000300040008000600020008030200ac000805190a0c0100000101000056012d,.s 0x50003000100090115030201120012038102a1002c051000ac09180408010800000c8e]
def set18_9_408 : List Pair := (Classify.Pack.Term.reps18_9.drop 408).zip [.s 0x9000900290108000004020802050000250408010c0c0c010800090128055c0060,.s 0x190001408220905040004090501001004000c12020900010918002800441407,.s 0x300090003000000800500000002080334081100280011001006c4010001000302004e,.s 0x1120102010200840500000002090b00009900000c31000900810098000005001589,.s 0x60003030600220408010d0008038002950408010a0a14080000080229056a1903,.s 0x30300020202000a000b00000000004401d000220404040000120140001a0092011a0108,.s 0x300010220010000020110008303260192000e03240816019c00300818019200ce444c,.s 0x3000100020010008103000080012603000004000e010400020000019a4443]
def set18_9_416 : List Pair := (Classify.Pack.Term.reps18_9.drop 416).zip [.s 0x2200010012100000030900000a12000090006e00000100029a01000012010805140209,.a 0xb163aa14269081381567f634070423f45200123512350 0x40030128 1 [0x80000148b,0xc00001569,0x2041808080040379a],.s 0x2000500010301030201070091002401840090000c019a020c000c000603e200be0300,.s 0x20001701031020000303050081118200900804081e090a028800200816007001380608,.s 0x11000012000300500003030001000886019c0008000c0914000200500000000800020349,.s 0x500000000030001000300004203820000010c0008000c009a10100002010000120401,.s 0x400020003000902200003020100900580110a0002010a010a1024040600f000900205,.s 0x300015009210110504092200811100010805880a0c088001da000400100096090e0408]
def set18_9_424 : List Pair := (Classify.Pack.Term.reps18_9.drop 424).zip [.a 0xb163aa14269081381567f634050423f47200123712370 0x80830128 3 [0x14208408440c23060b42040548b,0x604114005608450c2e0409c304c10070409800641040a569,0x12184e082382110408c20330c1c040e41040857b,0x60412c108a18470c1c040e41040679a],.s 0x100120310000303010004010008940300012a002408140300011400000190016e000b,.s 0x10005010200010104000201920102000201880010001802180014000600a602f80449,.s 0x10005000100030101000700910102030200a40016011e020c01140000009201ec074b,.s 0x101060100000000000304008200860108000200100014039200100002010208fe004f,.s 0x2100150088090808210001102118020108010400000412011a01920618080800de004e,.s 0x4000800020183021001220006008200220600010c042001000218008800d40200,.s 0x503030009010801130701001303800082012a00280112048e1190000a01920894060c]
def set18_9_432 : List Pair := (Classify.Pack.Term.reps18_9.drop 432).zip [.s 0x900090109002900000420050008020000021404200c0c0108021a0012054e0440,.s 0x301000001000001000003010000020102016400280012000e001000000198010a014c,.s 0x801020012008301000200050400960002000000081108000800100092000c054c,.s 0x3030003000b02010008060103960080000e00000200019c0080000a0502039e034b,.s 0x30000000c000a00080022000803020802016206080030080008100200040200d0024e,.a 0xb183aa16249081584567f625070423f41300123512350 0x40830000 2 [0x1010106120c16106c10805369,0x408080040246b,0x2080608481000357b,0xc1040179a],.s 0x300000086100902050122042108160002096e120a0034013200100210058a001c014c,.s 0x200120302000203010201020008a0009c00180012080000000048001401e800840005]
def set18_9_440 : List Pair := (Classify.Pack.Term.reps18_9.drop 440).zip [.a 0xb1837a16239081584567f624070425f41300123512350 0x81010128 19 [0x5021ac10402369,0x18018c008024ab,0x800318012c0040356b,0x204320212000f600590011020a80000779a],.s 0x2000405030002000102120121000a00e000c4000c012601a00000021600ea0422030b,.a 0xb1637a13269081581467f645070425f42300123512350 0x2e0810128 192 [0x12cb3d8308b2a92c304e6b740404234d00400234700300c0e4c44086a09e020400060420074a3e420845fc9820cc0e4c430c46c2e010800060410461524810c0e369,0x600004f819a4305e27848308bd85f0208bce41040411a6805003ff8904002357e43005c8c20205417d44408809880504ead91c1082362c4104000600201373ab820df5982010dc215c430d6abd1c00c2368c4008134ab,0xb205430411a6844001cab943010131043088098844040f93e82040004e02005eff2020880988420c2c3f781080004e01045878f010c0c58b,0x6040041fe9b830b0d956030483b6f0208444cf040411a6845005caf0030247c3542041cab94401417d4040880988450539b53c108235900104000fc42003609bc20ea68a0410dc215c030d6abd1800c2368c00081379a],.s 0x101050001001103820028000b00020002018a05300602023000d00206003009ec404f,.s 0x500000109003100100400000803020008041404000008000800180510000c00cd,.a 0xb163aa12469081581467f625070523f53400132413240 0x80030138 3 [0x11103c08160309218650824840a41056084808320218c0080b369,0x80c1245062204c101c0a158306a184d0c048801c2044100b0412041101080e47b,0x8101c060a4300a100304068208c0040758b,0x101014060a0300a10070404840941040779a],.a 0xb143aa12469081581647f625070523f53400132413240 0x41010138 1 [0x408340040258b,0x3040600300000367b],.s 0x30001000100130101050100030504008001640012011e0014011a0000019804c8064d]
def set18_9_448 : List Pair := (Classify.Pack.Term.reps18_9.drop 448).zip [.s 0x3000d0509030501ac05260522000803030ae1003104150ca801ac02100409090006d5,.a 0xb1537a1236908168145770426f6450f42300132513250 0x40830136 1 [0x800401359,0x60810000024ab],.s 0x100004008205000081062110280382000401000c0a020802a01416021601300c680208,.s 0x801000110500051020080000040000020200020000022200100306008c000a]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_9_0 : good 18 openCases18_9 set18_9_0 = true := by decide +kernel
  private theorem pass18_9_8 : good 18 openCases18_9 set18_9_8 = true := by decide +kernel
  private theorem pass18_9_16 : good 18 openCases18_9 set18_9_16 = true := by decide +kernel
  private theorem pass18_9_24 : good 18 openCases18_9 set18_9_24 = true := by decide +kernel
  private theorem pass18_9_32 : good 18 openCases18_9 set18_9_32 = true := by decide +kernel
  private theorem pass18_9_40 : good 18 openCases18_9 set18_9_40 = true := by decide +kernel
  private theorem pass18_9_48 : good 18 openCases18_9 set18_9_48 = true := by decide +kernel
  private theorem pass18_9_56 : good 18 openCases18_9 set18_9_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_9_64 : good 18 openCases18_9 set18_9_64 = true := by decide +kernel
  private theorem pass18_9_72 : good 18 openCases18_9 set18_9_72 = true := by decide +kernel
  private theorem pass18_9_80 : good 18 openCases18_9 set18_9_80 = true := by decide +kernel
  private theorem pass18_9_88 : good 18 openCases18_9 set18_9_88 = true := by decide +kernel
  private theorem pass18_9_96 : good 18 openCases18_9 set18_9_96 = true := by decide +kernel
  private theorem pass18_9_104 : good 18 openCases18_9 set18_9_104 = true := by decide +kernel
  private theorem pass18_9_112 : good 18 openCases18_9 set18_9_112 = true := by decide +kernel
  private theorem pass18_9_120 : good 18 openCases18_9 set18_9_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_9_128 : good 18 openCases18_9 set18_9_128 = true := by decide +kernel
  private theorem pass18_9_136 : good 18 openCases18_9 set18_9_136 = true := by decide +kernel
  private theorem pass18_9_144 : good 18 openCases18_9 set18_9_144 = true := by decide +kernel
  private theorem pass18_9_152 : good 18 openCases18_9 set18_9_152 = true := by decide +kernel
  private theorem pass18_9_160 : good 18 openCases18_9 set18_9_160 = true := by decide +kernel
  private theorem pass18_9_168 : good 18 openCases18_9 set18_9_168 = true := by decide +kernel
  private theorem pass18_9_176 : good 18 openCases18_9 set18_9_176 = true := by decide +kernel
  private theorem pass18_9_184 : good 18 openCases18_9 set18_9_184 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_9_192 : good 18 openCases18_9 set18_9_192 = true := by decide +kernel
  private theorem pass18_9_200 : good 18 openCases18_9 set18_9_200 = true := by decide +kernel
  private theorem pass18_9_208 : good 18 openCases18_9 set18_9_208 = true := by decide +kernel
  private theorem pass18_9_216 : good 18 openCases18_9 set18_9_216 = true := by decide +kernel
  private theorem pass18_9_224 : good 18 openCases18_9 set18_9_224 = true := by decide +kernel
  private theorem pass18_9_232 : good 18 openCases18_9 set18_9_232 = true := by decide +kernel
  private theorem pass18_9_240 : good 18 openCases18_9 set18_9_240 = true := by decide +kernel
  private theorem pass18_9_248 : good 18 openCases18_9 set18_9_248 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_9_256 : good 18 openCases18_9 set18_9_256 = true := by decide +kernel
  private theorem pass18_9_264 : good 18 openCases18_9 set18_9_264 = true := by decide +kernel
  private theorem pass18_9_272 : good 18 openCases18_9 set18_9_272 = true := by decide +kernel
  private theorem pass18_9_280 : good 18 openCases18_9 set18_9_280 = true := by decide +kernel
  private theorem pass18_9_288 : good 18 openCases18_9 set18_9_288 = true := by decide +kernel
  private theorem pass18_9_296 : good 18 openCases18_9 set18_9_296 = true := by decide +kernel
  private theorem pass18_9_304 : good 18 openCases18_9 set18_9_304 = true := by decide +kernel
  private theorem pass18_9_312 : good 18 openCases18_9 set18_9_312 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_9_320 : good 18 openCases18_9 set18_9_320 = true := by decide +kernel
  private theorem pass18_9_328 : good 18 openCases18_9 set18_9_328 = true := by decide +kernel
  private theorem pass18_9_336 : good 18 openCases18_9 set18_9_336 = true := by decide +kernel
  private theorem pass18_9_344 : good 18 openCases18_9 set18_9_344 = true := by decide +kernel
  private theorem pass18_9_352 : good 18 openCases18_9 set18_9_352 = true := by decide +kernel
  private theorem pass18_9_360 : good 18 openCases18_9 set18_9_360 = true := by decide +kernel
  private theorem pass18_9_368 : good 18 openCases18_9 set18_9_368 = true := by decide +kernel
  private theorem pass18_9_376 : good 18 openCases18_9 set18_9_376 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_9_384 : good 18 openCases18_9 set18_9_384 = true := by decide +kernel
  private theorem pass18_9_392 : good 18 openCases18_9 set18_9_392 = true := by decide +kernel
  private theorem pass18_9_400 : good 18 openCases18_9 set18_9_400 = true := by decide +kernel
  private theorem pass18_9_408 : good 18 openCases18_9 set18_9_408 = true := by decide +kernel
  private theorem pass18_9_416 : good 18 openCases18_9 set18_9_416 = true := by decide +kernel
  private theorem pass18_9_424 : good 18 openCases18_9 set18_9_424 = true := by decide +kernel
  private theorem pass18_9_432 : good 18 openCases18_9 set18_9_432 = true := by decide +kernel
  private theorem pass18_9_440 : good 18 openCases18_9 set18_9_440 = true := by decide +kernel
  private theorem pass18_9_448 : good 18 openCases18_9 set18_9_448 = true := by decide +kernel
end
def table18_9 := set18_9_0 ++ set18_9_8 ++ set18_9_16 ++ set18_9_24 ++ set18_9_32 ++ set18_9_40 ++ set18_9_48 ++ set18_9_56 ++ set18_9_64 ++ set18_9_72 ++ set18_9_80 ++ set18_9_88 ++ set18_9_96 ++ set18_9_104 ++ set18_9_112 ++ set18_9_120 ++ set18_9_128 ++ set18_9_136 ++ set18_9_144 ++ set18_9_152 ++ set18_9_160 ++ set18_9_168 ++ set18_9_176 ++ set18_9_184 ++ set18_9_192 ++ set18_9_200 ++ set18_9_208 ++ set18_9_216 ++ set18_9_224 ++ set18_9_232 ++ set18_9_240 ++ set18_9_248 ++ set18_9_256 ++ set18_9_264 ++ set18_9_272 ++ set18_9_280 ++ set18_9_288 ++ set18_9_296 ++ set18_9_304 ++ set18_9_312 ++ set18_9_320 ++ set18_9_328 ++ set18_9_336 ++ set18_9_344 ++ set18_9_352 ++ set18_9_360 ++ set18_9_368 ++ set18_9_376 ++ set18_9_384 ++ set18_9_392 ++ set18_9_400 ++ set18_9_408 ++ set18_9_416 ++ set18_9_424 ++ set18_9_432 ++ set18_9_440 ++ set18_9_448
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_9 : Eliminate 18 Classify.Pack.Term.reps18_9 openCases18_9 := by
  exact Audit.Short.finish table18_9 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_9_0 pass18_9_8) pass18_9_16) pass18_9_24) pass18_9_32) pass18_9_40) pass18_9_48) pass18_9_56) pass18_9_64) pass18_9_72) pass18_9_80) pass18_9_88) pass18_9_96) pass18_9_104) pass18_9_112) pass18_9_120) pass18_9_128) pass18_9_136) pass18_9_144) pass18_9_152) pass18_9_160) pass18_9_168) pass18_9_176) pass18_9_184) pass18_9_192) pass18_9_200) pass18_9_208) pass18_9_216) pass18_9_224) pass18_9_232) pass18_9_240) pass18_9_248) pass18_9_256) pass18_9_264) pass18_9_272) pass18_9_280) pass18_9_288) pass18_9_296) pass18_9_304) pass18_9_312) pass18_9_320) pass18_9_328) pass18_9_336) pass18_9_344) pass18_9_352) pass18_9_360) pass18_9_368) pass18_9_376) pass18_9_384) pass18_9_392) pass18_9_400) pass18_9_408) pass18_9_416) pass18_9_424) pass18_9_432) pass18_9_440) pass18_9_448) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_9 : List Nat := [0x7ab69a56848b46737936b34525723a18915b14a126078059024013]
theorem final18_9 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_9 retained18_9 :=
  finish18 _ _ _ screened18_9 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_10 : Certificate := ([(0,6),(0,10),(0,11),(1,7),(1,10),(1,11),(2,8),(3,8),(4,9),(5,9),(8,10),(9,11)],[0,1,6,7,8,9,10,11,2,3,4,5],1121020,16)
end Orchard.Orbit
namespace Orchard.Stage
def s18_10_0 : List Triple := Classify.Keys.row 4 0x19027035048
def s18_10_1 : List Triple := Classify.Keys.row 7 0x19025034078126135148
def s18_10_2 : List Triple := Classify.Keys.row 7 0x19025034078124135168
def s18_10_3 : List Triple := Classify.Keys.row 7 0x19025034078123148156
def s18_10_4 : List Triple := Classify.Keys.row 7 0x19025034078123145168
def s18_10_5 : List Triple := Classify.Keys.row 7 0x19023048057126134158
def s18_10_6 : List Triple := Classify.Keys.row 7 0x19023048057125134168
def s18_10_7 : List Triple := Classify.Keys.row 7 0x19023045078126135148
def s18_10_8 : List Triple := Classify.Keys.row 7 0x19023045078125134168
def s18_10_9 : List Triple := Classify.Keys.row 4 0x15029037048
def s18_10_10 : List Triple := Classify.Keys.row 4 0x15029034078
def s18_10_11 : List Triple := Classify.Keys.row 4 0x15027034089
def s18_10_12 : List Triple := Classify.Keys.row 7 0x15023048079129134168
def s18_10_13 : List Triple := Classify.Keys.row 7 0x15023048079126134189
def s18_10_14 : List Triple := Classify.Keys.row 7 0x15023047089129136148
def s18_10_15 : List Triple := Classify.Keys.row 7 0x15023047089129134168
def s18_10_16 : List Triple := Classify.Keys.row 4 0x19025034078
def s18_10_17 : List Triple := Classify.Keys.row 4 0x19023048057
def s18_10_18 : List Triple := Classify.Keys.row 4 0x19023045078
def s18_10_19 : List Triple := Classify.Keys.row 4 0x15023048079
def s18_10_20 : List Triple := Classify.Keys.row 4 0x15023047089
def s18_10_21 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_10_0 : List (List Triple) := [s18_10_1,s18_10_2,s18_10_3,s18_10_4]
private def maps18_10_0 : List Nat := [946151867448502692682068440383491,946151867448502692682068440383490,946151871999683390547705184124930,946151867448502692682068440383489,946151867448502692682068440383488,946151871999683390547705184124928]
def kids18_10_1 : List (List Triple) := [s18_10_5,s18_10_6]
private def maps18_10_1 : List Nat := [946151871981974516236943951659009,946151871981974516236943951659008,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_10_2 : List (List Triple) := [s18_10_7,s18_10_8]
private def maps18_10_2 : List Nat := [946151867466211566992829672849409,946151867448502692682068440383488,946151867448502692682068440383489,946151871981974516236943951659008,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_10_3 : List (List Triple) := [s18_10_12,s18_10_13]
private def maps18_10_3 : List Nat := [946151871981974516236943951659009,946151871981974516236943951659008,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_10_4 : List (List Triple) := [s18_10_14,s18_10_15]
private def maps18_10_4 : List Nat := [946151871981974516236943951659009,946151871981974516236943951659008,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_10_5 : List (List Triple) := [s18_10_0,s18_10_16,s18_10_17,s18_10_18,s18_10_9,s18_10_10,s18_10_11,s18_10_19,s18_10_20]
private def maps18_10_5 : List Nat := [869795715589650814434789288050694,869795715589650814434789288050693,869795720123122637989648756113414,869795720123122637989648756113413,869795720123122637989648756113416,869795720123122637989648756113415,869795715589650814434789288050692,869795720123122637989648756113412,869795715607359688745566563729414,869795715607359688745566563729413,869795720140831512300426031792134,869795720140831512300426031792133,869795720140831512300426031792136,869795720140831512300426031792135,869795715607359688745566563729412,869795720140831512300426031792132,946151867466211566992829672849416,946151867466211566992829672849415,946151867448502692682068440383494,946151867448502692682068440383493,946151867466211566992829672849414,946151867448502692682068440383492,946151867466211566992829672849413,946151867466211566992829672849412,946151871981974516236943951659016,946151871981974516236943951659015,946151871981974516236943951659014,946151871981974516236943951659013,946151871999683390547705184124934,946151871981974516236943951659012,946151871999683390547705184124933,946151871999683390547705184124932,869795720140831512300426031792131,869795720123122637989648756113409,869795715589650814434789288050688,869795720140831512300426031792129,869795720123122637989648756113408,869795720123122637989648756113410,869795715607359688745566563729408,869795720140831512300426031792128,869795720140831512300426031792130,946151867448502692682068440383491,946151867466211566992829672849410,946151871981974516236943951659010,946151867466211566992829672849409,946151867448502692682068440383488,946151867448502692682068440383489,946151871981974516236943951659008,946151867466211566992829672849408,946151871999683390547705184124928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_10_0 : allSteps graph18_10.1 kids18_10_0 (starPaths graph18_10.1 s18_10_16 0xba9876543201 8) maps18_10_0 = true := by decide +kernel
  theorem branch18_10_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_10_0, Remainder graph18_10.1 B m keys) :
      Remainder graph18_10.1 s18_10_16 m keys :=
    reduce 0xba9876543201 8 maps18_10_0 pass18_10_0 h
  private theorem pass18_10_1 : allSteps graph18_10.1 kids18_10_1 (starPaths graph18_10.1 s18_10_17 0xba9876543201 8) maps18_10_1 = true := by decide +kernel
  theorem branch18_10_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_10_1, Remainder graph18_10.1 B m keys) :
      Remainder graph18_10.1 s18_10_17 m keys :=
    reduce 0xba9876543201 8 maps18_10_1 pass18_10_1 h
  private theorem pass18_10_2 : allSteps graph18_10.1 kids18_10_2 (starPaths graph18_10.1 s18_10_18 0xba9876543201 8) maps18_10_2 = true := by decide +kernel
  theorem branch18_10_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_10_2, Remainder graph18_10.1 B m keys) :
      Remainder graph18_10.1 s18_10_18 m keys :=
    reduce 0xba9876543201 8 maps18_10_2 pass18_10_2 h
  private theorem pass18_10_3 : allSteps graph18_10.1 kids18_10_3 (starPaths graph18_10.1 s18_10_19 0xba9876543201 8) maps18_10_3 = true := by decide +kernel
  theorem branch18_10_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_10_3, Remainder graph18_10.1 B m keys) :
      Remainder graph18_10.1 s18_10_19 m keys :=
    reduce 0xba9876543201 8 maps18_10_3 pass18_10_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_10_4 : allSteps graph18_10.1 kids18_10_4 (starPaths graph18_10.1 s18_10_20 0xba9876543201 8) maps18_10_4 = true := by decide +kernel
  theorem branch18_10_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_10_4, Remainder graph18_10.1 B m keys) :
      Remainder graph18_10.1 s18_10_20 m keys :=
    reduce 0xba9876543201 8 maps18_10_4 pass18_10_4 h
  private theorem pass18_10_5LL : allSteps graph18_10.1 kids18_10_5 (List.take 12 (List.take 25 (starPaths graph18_10.1 s18_10_21 0xba9876543210 8))) (List.take 12 (List.take 25 maps18_10_5)) = true := by decide +kernel
  private theorem pass18_10_5LR : allSteps graph18_10.1 kids18_10_5 (List.drop 12 (List.take 25 (starPaths graph18_10.1 s18_10_21 0xba9876543210 8))) (List.drop 12 (List.take 25 maps18_10_5)) = true := by decide +kernel
  private theorem pass18_10_5L : allSteps graph18_10.1 kids18_10_5 (List.take 25 (starPaths graph18_10.1 s18_10_21 0xba9876543210 8)) (List.take 25 maps18_10_5) = true := divide 12 pass18_10_5LL pass18_10_5LR
  private theorem pass18_10_5RL : allSteps graph18_10.1 kids18_10_5 (List.take 12 (List.drop 25 (starPaths graph18_10.1 s18_10_21 0xba9876543210 8))) (List.take 12 (List.drop 25 maps18_10_5)) = true := by decide +kernel
  private theorem pass18_10_5RR : allSteps graph18_10.1 kids18_10_5 (List.drop 12 (List.drop 25 (starPaths graph18_10.1 s18_10_21 0xba9876543210 8))) (List.drop 12 (List.drop 25 maps18_10_5)) = true := by decide +kernel
  private theorem pass18_10_5R : allSteps graph18_10.1 kids18_10_5 (List.drop 25 (starPaths graph18_10.1 s18_10_21 0xba9876543210 8)) (List.drop 25 maps18_10_5) = true := divide 12 pass18_10_5RL pass18_10_5RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_10_5 : allSteps graph18_10.1 kids18_10_5 (starPaths graph18_10.1 s18_10_21 0xba9876543210 8) maps18_10_5 = true := divide 25 pass18_10_5L pass18_10_5R
  theorem branch18_10_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_10_5, Remainder graph18_10.1 B m keys) :
      Remainder graph18_10.1 s18_10_21 m keys :=
    reduce 0xba9876543210 8 maps18_10_5 pass18_10_5 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_10 : List Nat := [0x78b5ab56847a46b37936a29a26724523b169148135089057034012,0x78b5ab56847a46b39a36727926a24523b169148135089057034012,0x78b6ab56847a45b39a36727925a24623b169148135089057034012,0x79a78b56846a45b3ab36726b25a247239169148135089057034012,0x78b67a56846b45a3ab37929a25b247236169148135089057034012,0x79a78b56846b45a3ab36726a25b247239169148135089057034012,0x67858b56a47a46b39a37b2ab279245236169148135089057034012,0x67858b56a47a46b3ab37929a27b245236169148135089057034012,0x79a67858b46b45a37b36a2ab256247239169148135089057034012,0x7ab67858b46b45a37936a29a25624723b169148135089057034012,0x79a67858b4ab45637b36a26b25a247239169148135089057034012,0x6ab67858b47a45639a37b27925a24b236169148135089057034012,0x79a67858b46b45a37b36a2ab269247235156148139089057034012,0x79a67858b47b46a36b35a2ab269245237156148139089057034012,0x69a67858b47b45a37a36b2ab279246235156148139089057034012,0x69a67858b47a46b37b35a2ab279245236156148139089057034012,0x68b67956a4ab47837a35b29a27b245236158146139089057034012,0x79a68b56a4ab47836735b27b26924523a158146139089057034012,0x79a68b56a47845b3ab36727b26924a235158146139089057034012,0x7ab69a68b47845b36735a27925624a23b158146139089057034012,0x7ab68b67947845a36a35b29a25624b237158146139089057034012,0x7ab69a68b47845a36735b27925624b23a158146139089057034012,0x68b67957a4ab47836a35b29a27b256234158146139089045037012,0x79a68b5674ab47836a35b27b26925a234158146139089045037012,0x79a68b5ab56747836a34b27b26924a235158146139089045037012,0x7ab69a68b56747835a34b27925b24a236158146139089045037012,0x7ab68b67956a47835b34a29a25724b236158146139089045037012,0x7ab69a68b56747835b34a27925a24b236158146139089045037012,0x79a67856b48b45a37b36a2ab269247235158146139089057034012,0x79a6ab67848b45a37b35626925b24723a158146139089057034012,0x79a67857b56a48b36b34a2ab269247235158146139089045037012,0x79a6ab67857b48b35634a26925a24723b158146139089045037012,0x69a67856b48b47a37b35a2ab279245236158146139089057034012,0x69a6785ab48b47a37b35627926b24523a158146139089057034012,0x69a67857b48b47a36b35a2ab279256234158146139089045037012,0x69a67857b48b47a3ab35627926b25a234158146139089045037012,0x67958b56a4ab47837a36b29a27b246235168145139089057034012,0x69a67b58b4ab47837a35627925a24623b168145139089057034012,0x79a58b56a47846b3ab36727b26924a235168145139089057034012,0x7ab69a58b47846b36735a27925624a23b168145139089057034012,0x7ab67958b47846a36b35a29a25624b237168145139089057034012,0x79a67b58b47846a3ab35626925a24b237168145139089057034012,0x69a67856b48b47a3ab35727b25a246239189145136079058034012,0x78b69a56b47a4683ab35726725a24b239189145136079058034012,0x69a67856b48b47a37b35a2ab257246239189145136079058034012,0x69a68b5674ab47837b35a27a25b246239189145136079058034012,0x69a68b5674ab47837a35b27b25a246239189145136079058034012,0x78b69a5674ab46837a35b26b25a247239189145136079058034012,0x67857a56b48b46a39a37b2ab269247235189145136079058034012,0x68b5ab56747846a39a37b27a26924b235189145136079058034012,0x78b6ab56747a46839a35b26925a24b237189145136079058034012,0x7ab68b56747846a39a35b26925a24b237189145136079058034012,0x78b67a56b4ab46839a35726925a24723b189145136079058034012,0x7ab67856b48b46a39a35726925a24723b189145136079058034012,0x79a68958b47846b45a37b36a2ab267235156134129057039024018,0x79a6ab68958b47845a36734b27b25623a146135129057039024018,0x79a68958b56a47846b37b34a2ab267235145136129057039024018,0x79a68967b58b47846a35a34b2ab256237145136129057039024018,0x68967a58b4ab47837b35a34629a26b257156139124079045023018,0x7ab68958b47846a36735a34b29a26b257156139124079045023018,0x6ab68957848b47a37b35a34629a26725b156139124079045023018,0x7ab68957848b46a36b35a34729a26725b156139124079045023018,0x68967a57856b48b45a3ab34729a27b236146139125079035024018,0x6ab68958b56747845a37a34b29a27b236146139125079035024018,0x78b6895ab56747a45836a34b29a26b237146139125079035024018,0x7ab68958b56747845a36a34b29a26b237146139125079035024018,0x78b68957a56b4ab45836a34729a26723b146139125079035024018,0x7ab68957856b48b45a36a34729a26723b146139125079035024018,0x68967b57856a48b47a3ab34629a25b237145139126079035024018,0x7ab68957856a48b46736b34a29a25b237145139126079035024018,0x68967b58b56a4ab47837a34629a25723b145139126079035024018,0x7ab68958b56a47846b36734a29a25723b145139126079035024018,0x78b68957a46a45b3ab36729a26b247235156148139079058034012,0x78b6895ab46a45737a36b29a26724b235156148139079058034012,0x78b68967a46b45a3ab35729a25b247236156148139079058034012,0x78b6ab68946745a37a35b29a25724b236156148139079058034012,0x78b68957a4ab46736a35b29a26b245237156148139079058034012,0x78b68967a4ab45736b35a29a25b246237156148139079058034012,0x78b6895ab47a46b36a35729a26724523b156148139079058034012,0x78b6ab68947a45b36735a29a25724623b156148139079058034012,0x78969a68b4ab46745837a35b27b25a236156134129057039024018,0x78969a68b4ab46745837b35a27a25b236156134129057039024018,0x78969a58b47b46845a37a36b2ab267235156134129057039024018,0x78969a68b5ab47a45836734b27b25623a146135129057039024018,0x78969a68b5ab47b45836734a27a25623b146135129057039024018,0x78969a67b56848b45a3ab34727a25b236146135129057039024018,0x78969a67b58b47a46835a34b2ab256237145136129057039024018,0x78969a67b58b4ab46835a34727a25623b145136129057039024018,0x78969a5ab56848b46737b34a27a26b235145136129057039024018,0x7ab78969a56848b46735b34a26b25a237145136129057039024018]
theorem sub18_10 : reps18_10 ⊆ reps18_10 := fun _ h => h
private def u18_10_0x0 := Classify.Keys.row 5 0x019027035048158
private def u18_10_0x0x0 := Classify.Keys.row 6 0x019027035048158689
private def u18_10_0x0x1 := Classify.Keys.row 6 0x019027035048158789
private def u18_10_0x1 := Classify.Keys.row 5 0x019027035048168
private def u18_10_9x0 := Classify.Keys.row 5 0x015029037048168
private def u18_10_9x1 := Classify.Keys.row 5 0x015029037048189
private def u18_10_9x1x0 := Classify.Keys.row 6 0x015029037048189369
private def u18_10_9x1x1 := Classify.Keys.row 6 0x01502903704818939a
private def u18_10_10x0 := Classify.Keys.row 5 0x015029034078189
private def u18_10_10x0x0 := Classify.Keys.row 6 0x015029034078189123
private def u18_10_10x0x1 := Classify.Keys.row 6 0x015029034078189136
private def u18_10_10x1 := Classify.Keys.row 5 0x015029034078689
private def u18_10_11x0 := Classify.Keys.row 5 0x015027034089148
private def u18_10_11x0x0 := Classify.Keys.row 6 0x015027034089148129
private def u18_10_11x0x1 := Classify.Keys.row 6 0x015027034089148139
private def u18_10_11x0x2 := Classify.Keys.row 6 0x015027034089148169
private def u18_10_11x1 := Classify.Keys.row 5 0x015027034089168
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_10_0x0x0 : Remainder graph18_10.1 u18_10_0x0x0 18 reps18_10 :=
    close reps18_10 [x56,x11,x12,x13,x27,x35,x57,x23,x38,x45,x46,x49,x21,x22,x24,x28,x30,x32,x33,x36,x39,x40,x43,x51,x54] [869795715589650814434789288050744, 869795715589650814434789288050745, 869794559571975506962018734194771, 869794559571975506962018734194772, 869794559571975506962018734194773, 869795715589650814434789288050743, 869794559554266632651241458516048, 869794559554266632651241458516049, 869795715589650814434789288050742, 869794559554266632651241458516050] sub18_10 (by decide +kernel)
  private theorem end18_10_0x0x1 : Remainder graph18_10.1 u18_10_0x0x1 18 reps18_10 :=
    close reps18_10 [x62,x11,x12,x13,x27,x35,x63,x46,x23,x38,x49,x50,x33,x40,x58,x59,x21,x22,x28,x29,x30,x36,x43] [869795715589650814434789288050777, 869795715589650814434789288050776, 869795715589650814434789288050774, 869795715589650814434789288050775, 869795715589650814434789288050771, 869795715589650814434789288050772, 869794559571975506962018734194743, 869795715589650814434789288050773, 869795715589650814434789288050768, 869795715589650814434789288050769, 869795715589650814434789288050770, 869794559554266632651241458516022] sub18_10 (by decide +kernel)
  private theorem end18_10_0x0 : Remainder graph18_10.1 u18_10_0x0 18 reps18_10 := by
    apply split_at [x60]
    have h : ends graph18_10.1 u18_10_0x0 [x60] = [u18_10_0x0x0,u18_10_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_10_0x0x0,List.forall_mem_cons.mpr ⟨end18_10_0x0x1,(by simp)⟩⟩
  private theorem end18_10_0x1 : Remainder graph18_10.1 u18_10_0x1 18 reps18_10 :=
    close reps18_10 [x60,x11,x12,x13,x47,x27,x35,x53,x21,x22,x23,x24,x28,x30,x32,x33,x36,x38,x39,x40,x43,x45,x46,x51,x54,x58] [869794555020794809096381990453309, 869794555020794809096381990453308, 869794555020794809096381990453306, 869794555020794809096381990453307, 869794555038503683407159266132034, 869794555038503683407159266132032, 869794555038503683407159266132033, 869794555038503683407159266132031, 869794555038503683407159266132030, 869794555038503683407159266132035] sub18_10 (by decide +kernel)
  theorem end18_10_0 : Remainder graph18_10.1 s18_10_0 18 reps18_10 := by
    apply split_at [x17]
    have h : ends graph18_10.1 s18_10_0 [x17] = [u18_10_0x0,u18_10_0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_10_0x0,List.forall_mem_cons.mpr ⟨end18_10_0x1,(by simp)⟩⟩
  theorem end18_10_1 : Remainder graph18_10.1 s18_10_1 18 reps18_10 :=
    close reps18_10 [x60,x47,x21,x22,x27,x25,x28,x35,x32,x33,x36,x38,x39,x40,x43,x45,x46,x57,x51,x54,x58] [869795715607359688745566563729474, 869795715607359688745566563729472, 869795715607359688745566563729470, 869795715607359688745566563729475, 869795715607359688745566563729471, 869795715607359688745566563729473] sub18_10 (by decide +kernel)
  theorem end18_10_2 : Remainder graph18_10.1 s18_10_2 18 reps18_10 :=
    close reps18_10 [x60] [] sub18_10 (by decide +kernel)
  theorem end18_10_3 : Remainder graph18_10.1 s18_10_3 18 reps18_10 :=
    close reps18_10 [x47,x60,x22,x27,x24,x25,x28,x31,x35,x32,x38,x39,x40,x43,x51,x58] [869795715607359688745566563729478, 869795715607359688745566563729476, 869795715607359688745566563729479, 869795715607359688745566563729477] sub18_10 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_10_4 : Remainder graph18_10.1 s18_10_4 18 reps18_10 :=
    close reps18_10 [x60] [] sub18_10 (by decide +kernel)
  theorem end18_10_5 : Remainder graph18_10.1 s18_10_5 18 reps18_10 :=
    close reps18_10 [x60,x52,x56,x22,x23,x27,x25,x28,x31,x35,x32,x33,x36,x38,x39,x40,x43,x45,x51,x54] [869794559554266632651241458516056, 869794559554266632651241458516055, 869794559554266632651241458516054, 869794559554266632651241458516057, 869794559554266632651241458516024, 869794559554266632651241458516025] sub18_10 (by decide +kernel)
  theorem end18_10_6 : Remainder graph18_10.1 s18_10_6 18 reps18_10 :=
    close reps18_10 [x47,x60,x22,x27,x24,x25,x28,x31,x35,x33,x38,x39,x40,x43,x51,x54] [869794555038503683407159266132038, 869794555038503683407159266132036, 869794555038503683407159266132039, 869794555038503683407159266132037] sub18_10 (by decide +kernel)
  theorem end18_10_7 : Remainder graph18_10.1 s18_10_7 18 reps18_10 :=
    close reps18_10 [x60,x47,x22,x23,x27,x30,x35,x32,x33,x36,x39,x40,x45,x51,x54,x58] [869795715589650814434789288050746, 869795715589650814434789288050747, 869795715589650814434789288050748, 869795715589650814434789288050749] sub18_10 (by decide +kernel)
  theorem end18_10_8 : Remainder graph18_10.1 s18_10_8 18 reps18_10 :=
    close reps18_10 [x60] [] sub18_10 (by decide +kernel)
  private theorem end18_10_9x0 : Remainder graph18_10.1 u18_10_9x0 18 reps18_10 :=
    close reps18_10 [x18,x11,x60,x47,x53,x21,x23,x24,x25,x28,x30,x31,x32,x36,x38,x39,x40,x43,x45,x46,x51,x58] [869794555038503683407159266132044, 869794555038503683407159266132046, 869794555038503683407159266132045, 869794555038503683407159266132041, 869794555038503683407159266132040, 869794555038503683407159266132047, 869794555038503683407159266132042, 869794555038503683407159266132043] sub18_10 (by decide +kernel)
  private theorem end18_10_9x1x0 : Remainder graph18_10.1 u18_10_9x1x0 18 reps18_10 :=
    close reps18_10 [x57,x12,x11,x13,x47,x52,x56,x21,x30,x31,x36,x22,x23,x24,x25,x28,x38,x39,x40,x43,x45,x54] [869794555020794809096381990453273, 869794555020794809096381990453275, 869794555020794809096381990453271, 869794555020794809096381990453272, 869794555020794809096381990453270, 869794555020794809096381990453274, 869794555020794809096381990453267, 869794555020794809096381990453269, 869794555020794809096381990453265, 869794555020794809096381990453266, 869794555020794809096381990453264, 869794555020794809096381990453268] sub18_10 (by decide +kernel)
  private theorem end18_10_9x1x1 : Remainder graph18_10.1 u18_10_9x1x1 18 reps18_10 :=
    close reps18_10 [x57,x12,x11,x13,x47,x56,x62,x21,x30,x31,x37,x28,x43,x49,x58,x65,x22,x23,x25,x29,x38,x40,x44] [869794555020794809096381990453282, 869794555020794809096381990453283, 869794555020794809096381990453279, 869794555020794809096381990453278, 869794555020794809096381990453280, 869794555020794809096381990453281, 869794555020794809096381990453277, 869794555020794809096381990453276, 869794555038503683407159266131983, 869794555038503683407159266131982, 869794555038503683407159266131981, 869794555038503683407159266131980] sub18_10 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_10_9x1 : Remainder graph18_10.1 u18_10_9x1 18 reps18_10 := by
    apply split_at [x35]
    have h : ends graph18_10.1 u18_10_9x1 [x35] = [u18_10_9x1x0,u18_10_9x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_10_9x1x0,List.forall_mem_cons.mpr ⟨end18_10_9x1x1,(by simp)⟩⟩
  theorem end18_10_9 : Remainder graph18_10.1 s18_10_9 18 reps18_10 := by
    apply split_at [x17]
    have h : ends graph18_10.1 s18_10_9 [x17] = [u18_10_9x0,u18_10_9x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_10_9x0,List.forall_mem_cons.mpr ⟨end18_10_9x1,(by simp)⟩⟩
  private theorem end18_10_10x0x0 : Remainder graph18_10.1 u18_10_10x0x0 18 reps18_10 :=
    close reps18_10 [x13,x41,x47,x62,x35,x57,x63,x22,x23,x25,x28,x29,x31,x33,x36,x37,x38,x40,x43,x46,x49,x58,x59,x65] [869795715589650814434789288050731, 869795715589650814434789288050735, 869795715589650814434789288050734, 869795715589650814434789288050733, 869795715589650814434789288050730, 869795715589650814434789288050732, 869795715589650814434789288050740, 869795715589650814434789288050738, 869795715589650814434789288050737, 869795715589650814434789288050739, 869795715589650814434789288050736, 869795715589650814434789288050741] sub18_10 (by decide +kernel)
  private theorem end18_10_10x0x1 : Remainder graph18_10.1 u18_10_10x0x1 18 reps18_10 :=
    close reps18_10 [x11,x41,x47,x52,x35,x53,x21,x31,x33,x36,x23,x24,x25,x28,x38,x39,x40,x43,x45,x46,x49,x51,x54,x58] [869794555038503683407159266131971, 869794555038503683407159266131973, 869794555038503683407159266131978, 869794555038503683407159266131976, 869794555038503683407159266131968, 869794555038503683407159266131972, 869794555038503683407159266131975, 869794555038503683407159266131977, 869794555038503683407159266131969, 869794555038503683407159266131970, 869794555038503683407159266131974, 869794555038503683407159266131979] sub18_10 (by decide +kernel)
  private theorem end18_10_10x0 : Remainder graph18_10.1 u18_10_10x0 18 reps18_10 := by
    apply split_at [x12]
    have h : ends graph18_10.1 u18_10_10x0 [x12] = [u18_10_10x0x0,u18_10_10x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_10_10x0x0,List.forall_mem_cons.mpr ⟨end18_10_10x0x1,(by simp)⟩⟩
  private theorem end18_10_10x1 : Remainder graph18_10.1 u18_10_10x1 18 reps18_10 :=
    close reps18_10 [x17,x47,x18,x57,x11,x21,x22,x23,x25,x28,x31,x32,x33,x36,x38,x39,x40,x43,x45,x51,x54] [869795715589650814434789288050766, 869795715589650814434789288050764, 869795715589650814434789288050761, 869795715589650814434789288050765, 869795715589650814434789288050760, 869795715589650814434789288050767, 869795715589650814434789288050762, 869795715589650814434789288050763] sub18_10 (by decide +kernel)
  theorem end18_10_10 : Remainder graph18_10.1 s18_10_10 18 reps18_10 := by
    apply split_at [x60]
    have h : ends graph18_10.1 s18_10_10 [x60] = [u18_10_10x0,u18_10_10x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_10_10x0,List.forall_mem_cons.mpr ⟨end18_10_10x1,(by simp)⟩⟩
  private theorem end18_10_11x0x0 : Remainder graph18_10.1 u18_10_11x0x0 18 reps18_10 :=
    close reps18_10 [x12,x47,x56,x62,x35,x57,x63,x22,x21,x23,x28,x29,x38,x40,x43,x44,x31,x33,x36,x46,x49,x58,x65] [869795715589650814434789288050706, 869795715589650814434789288050705, 869795715589650814434789288050716, 869795715589650814434789288050717, 869795715589650814434789288050709, 869795715589650814434789288050707, 869795715589650814434789288050721, 869795715589650814434789288050720, 869795715589650814434789288050704, 869795715589650814434789288050708] sub18_10 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_10_11x0x1 : Remainder graph18_10.1 u18_10_11x0x1 18 reps18_10 :=
    close reps18_10 [x11,x47,x56,x62,x27,x57,x21,x31,x33,x36,x37,x22,x38,x40,x43,x44,x49] [869795715589650814434789288050701, 869795715589650814434789288050700, 869795715589650814434789288050703, 869795715589650814434789288050702] sub18_10 (by decide +kernel)
  private theorem end18_10_11x0x2 : Remainder graph18_10.1 u18_10_11x0x2 18 reps18_10 :=
    close reps18_10 [x11,x47,x52,x56,x27,x35,x22,x38,x39,x40,x43,x23,x24,x31,x32,x36,x46,x51,x58] [869795715589650814434789288050726, 869795715589650814434789288050729, 869795715589650814434789288050725, 869795715589650814434789288050727, 869795715589650814434789288050724, 869795715589650814434789288050728] sub18_10 (by decide +kernel)
  private theorem end18_10_11x0 : Remainder graph18_10.1 u18_10_11x0 18 reps18_10 := by
    apply split_at [x18]
    have h : ends graph18_10.1 u18_10_11x0 [x18] = [u18_10_11x0x0,u18_10_11x0x1,u18_10_11x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_10_11x0x0,List.forall_mem_cons.mpr ⟨end18_10_11x0x1,List.forall_mem_cons.mpr ⟨end18_10_11x0x2,(by simp)⟩⟩⟩
  private theorem end18_10_11x1 : Remainder graph18_10.1 u18_10_11x1 18 reps18_10 :=
    close reps18_10 [x13,x18,x41,x47,x56,x27,x53,x57,x21,x23,x24,x28,x31,x32,x33,x36,x38,x39,x40,x43,x45,x46,x49,x51,x54,x58] [869795715589650814434789288050691, 869795715589650814434789288050693, 869795715589650814434789288050698, 869795715589650814434789288050696, 869795715589650814434789288050688, 869795715589650814434789288050692, 869795715589650814434789288050695, 869795715589650814434789288050697, 869795715589650814434789288050689, 869795715589650814434789288050690, 869795715589650814434789288050694, 869795715589650814434789288050699] sub18_10 (by decide +kernel)
  theorem end18_10_11 : Remainder graph18_10.1 s18_10_11 18 reps18_10 := by
    apply split_at [x17]
    have h : ends graph18_10.1 s18_10_11 [x17] = [u18_10_11x0,u18_10_11x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_10_11x0,List.forall_mem_cons.mpr ⟨end18_10_11x1,(by simp)⟩⟩
  theorem end18_10_12 : Remainder graph18_10.1 s18_10_12 18 reps18_10 :=
    close reps18_10 [x60] [] sub18_10 (by decide +kernel)
  theorem end18_10_13 : Remainder graph18_10.1 s18_10_13 18 reps18_10 :=
    close reps18_10 [x27,x47,x52,x56,x35,x22,x23,x25,x31,x33,x36,x38,x39,x40,x43,x45,x51,x54] [869794555020794809096381990453285, 869794555020794809096381990453287, 869794555020794809096381990453286, 869794555020794809096381990453289, 869794555020794809096381990453284, 869794555020794809096381990453288] sub18_10 (by decide +kernel)
  theorem end18_10_14 : Remainder graph18_10.1 s18_10_14 18 reps18_10 :=
    close reps18_10 [x35,x47,x52,x56,x53,x22,x23,x24,x25,x28,x30,x31,x33,x36,x38,x39,x43,x45,x46,x49,x54,x58] [869795715589650814434789288050712, 869795715589650814434789288050711, 869795715589650814434789288050715, 869795715589650814434789288050713, 869795715589650814434789288050710, 869795715589650814434789288050714, 869795715589650814434789288050718, 869795715589650814434789288050719, 869795715589650814434789288050723, 869795715589650814434789288050722] sub18_10 (by decide +kernel)
  theorem end18_10_15 : Remainder graph18_10.1 s18_10_15 18 reps18_10 :=
    close reps18_10 [x41,x47,x56,x35,x53,x57,x22,x23,x24,x25,x28,x31,x32,x33,x36,x38,x39,x43,x45,x46,x49,x51,x54,x58] [869794555020794809096381990453294, 869794555020794809096381990453293, 869794555020794809096381990453291, 869794555020794809096381990453295, 869794555020794809096381990453290, 869794555020794809096381990453292, 869794555020794809096381990453297, 869794555020794809096381990453299, 869794555020794809096381990453300, 869794555020794809096381990453298, 869794555020794809096381990453296, 869794555020794809096381990453301] sub18_10 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_10_0 : Remainder graph18_10.1 s18_10_16 18 reps18_10 := by
    apply branch18_10_0
    unfold kids18_10_0
    exact List.forall_mem_cons.mpr ⟨end18_10_1,List.forall_mem_cons.mpr ⟨end18_10_2,List.forall_mem_cons.mpr ⟨end18_10_3,List.forall_mem_cons.mpr ⟨end18_10_4,(by simp)⟩⟩⟩⟩
  private theorem joined18_10_1 : Remainder graph18_10.1 s18_10_17 18 reps18_10 := by
    apply branch18_10_1
    unfold kids18_10_1
    exact List.forall_mem_cons.mpr ⟨end18_10_5,List.forall_mem_cons.mpr ⟨end18_10_6,(by simp)⟩⟩
  private theorem joined18_10_2 : Remainder graph18_10.1 s18_10_18 18 reps18_10 := by
    apply branch18_10_2
    unfold kids18_10_2
    exact List.forall_mem_cons.mpr ⟨end18_10_7,List.forall_mem_cons.mpr ⟨end18_10_8,(by simp)⟩⟩
  private theorem joined18_10_3 : Remainder graph18_10.1 s18_10_19 18 reps18_10 := by
    apply branch18_10_3
    unfold kids18_10_3
    exact List.forall_mem_cons.mpr ⟨end18_10_12,List.forall_mem_cons.mpr ⟨end18_10_13,(by simp)⟩⟩
  private theorem joined18_10_4 : Remainder graph18_10.1 s18_10_20 18 reps18_10 := by
    apply branch18_10_4
    unfold kids18_10_4
    exact List.forall_mem_cons.mpr ⟨end18_10_14,List.forall_mem_cons.mpr ⟨end18_10_15,(by simp)⟩⟩
  private theorem joined18_10_5 : Remainder graph18_10.1 s18_10_21 18 reps18_10 := by
    apply branch18_10_5
    unfold kids18_10_5
    exact List.forall_mem_cons.mpr ⟨end18_10_0,List.forall_mem_cons.mpr ⟨joined18_10_0,List.forall_mem_cons.mpr ⟨joined18_10_1,List.forall_mem_cons.mpr ⟨joined18_10_2,List.forall_mem_cons.mpr ⟨end18_10_9,List.forall_mem_cons.mpr ⟨end18_10_10,List.forall_mem_cons.mpr ⟨end18_10_11,List.forall_mem_cons.mpr ⟨joined18_10_3,List.forall_mem_cons.mpr ⟨joined18_10_4,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_10 : Pack.Checked graph18_10.1 18 reps18_10 :=
  Orchard.Stage.finish joined18_10_5
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_10LL : passes 18 ((reps18_10.take 45).take 22) = true := by decide +kernel
  private theorem good18_10LR : passes 18 ((reps18_10.take 45).drop 22) = true := by decide +kernel
  private theorem good18_10L : passes 18 (reps18_10.take 45) = true := divide 22 good18_10LL good18_10LR
  private theorem good18_10RL : passes 18 ((reps18_10.drop 45).take 22) = true := by decide +kernel
  private theorem good18_10RR : passes 18 ((reps18_10.drop 45).drop 22) = true := by decide +kernel
  private theorem good18_10R : passes 18 (reps18_10.drop 45) = true := divide 22 good18_10RL good18_10RR
  private theorem good18_10 : passes 18 reps18_10 = true := divide 45 good18_10L good18_10R
end
theorem valid18_10 : ∀ k ∈ reps18_10, Packing (Keys.row 18 k) := sound good18_10
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_10 : List Nat := []
def set18_10_0 : List Pair := (Classify.Pack.Term.reps18_10.drop 0).zip [.a 0x90816814561203503457726a4a36b5f6b4023b453b452 0x60040000 1 [0xc2000129a,0x850244028301c2008100c0000678b],.a 0x90816814561203503457736a4a26b5f6b4023b453b452 0x40040000 2 [0x4101010002279,0x610100000278b],.s 0x400000401000a01000003001100060506002011000102000205de0010049000000605,.s 0x420082002100080088241200430606000600d401180902010201182802011240540502,.s 0x180008000a090a0003020200060506082400000000040001c0000a092200180203,.a 0x8901412035034575b2a4b3a46a2679f67302394739472 0x600e0000 2 [0x870246028501c40004169,0x800001568,0xc20081000278b],.a 0x90816814b512035034577b3a4b2a46fa5602364536452 0x80040000 4 [0x480000139a,0x30602c10002678],.a 0x90816814b512035034577b2a4b3a46fa5602364536452 0x80020124 1 [0x20801020080000329a,0x1c502220150c078401410005678]]
def set18_10_8 : List Pair := (Classify.Pack.Term.reps18_10.drop 8).zip [.s 0x10b000b0008000a02010600000c0050098e000801000c1a009a0010019005840522,.s 0x10b00030002000a0201054203060516092e01060242081a009c001a013004942304,.a 0x8901412035034575a2646b2a3b374afa7902394739472 0x400e0000 2 [0x3180e281c40003169,0xc0000158b,0x810001678],.s 0x1000800020101000202020100000604120120011004080106001a00aa01dc0c0d,.s 0x20001000103000100020003000014010400e0000c01c8000c0008001801ea0002062b,.s 0x20000000202000000000002000006000000d200e2000001000100000a00e200180100,.s 0x230008020a001206000000002410000012000e010c050a0020100801a808080308,.s 0x30000000300000300000003000006000000d200e200c6010401080002000000100100]
def set18_10_16 : List Pair := (Classify.Pack.Term.reps18_10.drop 16).zip [.s 0x210000030600031003000a00120000120601500448010008d4000000000012000e0301,.s 0x1103000003000200080812020600020116000a090401d0010000020080001e022e,.s 0x60000000a00010010001003c1060000100412004e0004040810000002050000dc0027,.s 0x40003000000090202010b021001080226010c10060404004a0018000805ea01c20927,.a 0x908138154712046625a3a45b7b2435f23700345734570 0x20080000 1 [0xc00001679,0xc1000168b],.s 0x400000006040902020113021801000216000c1006050400080010000806fa094a0a0c,.a 0x908138154712046625a3ab457b2735f23400374537450 0xa0060000 7 [0xe4203a040d40000329a,0x8040290c0b020003679,0x201406440180c0582000468b],.s 0x1203000321000203000000010000220930101201ca0096001a0028010001c200000413]
def set18_10_24 : List Pair := (Classify.Pack.Term.reps18_10.drop 24).zip [.s 0x120012030200010906000000120020030005ca0806024a00200100011600060135,.s 0xa0011000000200000080610060802021213120502000001400108000000c403240027,.a 0x908138154712046623a5a34b7b2435f25700374537450 0x20020896 1 [0xc00001679,0xc1000168b],.s 0xa00110000002000000006110608020a12121200060000014201080000000603240120,.a 0x90813815b4120466a3b5b2a37fa450235470345734570 0xa0000128 2 [0x130c078203f040c800004269,0x36080dc1000279a],.s 0x2200210005000900031000001111040400012a0012060000d80008000000800008052e,.s 0x107020300800505092002820a060122008a05c2009601900128011201460994051e,.a 0x90813815b412046635abb2357a2534f24700374537450 0x180060126 599 [0x2fc600104280251100041060064c20005269,0x17c5001ff240385100337c7023683015df1405b40802bfc30008678,0x14c84000501809f008001402012f80000579a]]
def set18_10_32 : List Pair := (Classify.Pack.Term.reps18_10.drop 32).zip [.s 0x304110003050000030022000000060000008a08660880015a01080002091810040101,.a 0x90813815b4120466b235b375aa2347f24500345734570 0x40080000 1 [0x1010001279,0x80000169a],.s 0x30003000400010003030a0000000a000802fa004c010001d80008000000940504032b,.s 0x2100000206000010010008020010020018020001000000084201080000004605e40022,.s 0x50001000300010101000200100000020001020046001001d408080002009200d6000e,.s 0x220084000512030022000a001814060300417a0c82030600d001200402000000100705,.s 0x20001008300000a130a0204020412001001904046000405d40000000800ea05c4002f,.s 0x8030000010000001104090103010c022011420000000400d00058000803e80500090e]
def set18_10_40 : List Pair := (Classify.Pack.Term.reps18_10.drop 40).zip [.s 0xe03030013004303020301050c0120012e080e048401cc08400012010800de220f,.s 0x200090306011200020008001300020206082400660694001a00000008017201cc0025,.s 0x2030220030402020201000b03000022031400ce00501002004a05f4115800b801c0020d,.a 0x8059112036034794b27ab3a5672635f69a02395a395a2 0x20060000 1 [0xc00001145],.s 0x210420030404001203002b03030006034608860000100200480df4000800b81114020e,.a 0x805911203603479462ab6759aa2735f7b302395b395b2 0xc0040123 4 [0x10080440c0421011410004145,0x61000800002478,0x341006c0000268b],.s 0x4102930303120202010001080100280084408801001000011804e8000a08ba00d60101,.s 0x1800210013002100020301050c090601000010040001ca00860908002000ca0629]
def set18_10_48 : List Pair := (Classify.Pack.Term.reps18_10.drop 48).zip [.s 0x20000500090000200400c200a800a000402009828420000010001000a10001221d60129,.s 0x3001201a10021090200010a0300060820001808c40502040801d80c120000004e1022,.s 0xa082000100000000200020800000a080a00200000040000020912000001ca0005,.s 0x200002500230042060001020c2a0044012204020500018a05040c02008a2092102d,.a 0x907188054601234136456b57aa25b4f573023b473b472 0xa0080000 1 [0x6080240000239a,0x620060702e180d05024100383000678b],.s 0x1300050001000200020801012200060008040001020190013c001a082a00d6150d,.s 0x600000000000000080088001206900602004301010003040110010003100140850000,.s 0x3000000090009000101020503000a0181000800c902860000050a000001400600]
def set18_10_56 : List Pair := (Classify.Pack.Term.reps18_10.drop 56).zip [.a 0x903128014702457726b3b2a46f2350a34561364536451 0xc0020182 9 [0x1002000158b,0x804018060080804a080bc0000579a],.a 0x903128014702457723b6b2a34f2560a35461364536451 0x80000182 2 [0x5060442000258b,0x2c401e18030805020300000579a],.a 0x90713801471245602345463aba3567f37b02576b576b2 0xe0080000 1 [0x124202a4100b40000329a,0x94401e4300d42005c1000458b],.s 0x10001000400090204010800080301022102820010008b010102cd04c10606,.s 0x60602060100410028000100100501003102210003084130c80500008902670206,.s 0x10001030400080104010900100321020102480010048e010102cd06c40606,.s 0x1100010310000108050004018000000a02018004ca00000c0d000002cd008f0606,.s 0x10009020900080100000204000003000101080400010904cd00120244008e0c0a]
def set18_10_64 : List Pair := (Classify.Pack.Term.reps18_10.drop 64).zip [.s 0x600000300110001004400050a05002805110a2112310001014804ce0503060d21090a00,.s 0x12000306180098080c1001030204220010002002c00440000810000001124d00cc0811,.s 0x1000890a0c00000004000a00020a020281040001000486000300cd40040000,.s 0x4080008000c01000002041200030002020004000101004000020ac5000e0014,.a 0x90713801b412645024354637aab356f67b02375b375b2 0x240060000 1 [0xdf200180df1802000229a,0x19805000c7a0803581f0c0dc342100ddbc410005578,0x66208002b8c00002689],.s 0x1408120543061409150524010b090b002102050c40094004ca0001054c104c0010,.a 0x90713801471264502435463aba3756f67b023b573b572 0x40020182 1 [0x140000129a,0x81000158b],.a 0x907138014712645024354a36ba56b7f673023b573b572 0x20000182 1 [0xc0000158b]]
def set18_10_72 : List Pair := (Classify.Pack.Term.reps18_10.drop 72).zip [.s 0x600050003030a008a060203930006068200b8004a004801080918010000024192010a,.s 0x506000f0003034a004b0402033204140612011801c200c6089808080042000209d40123,.a 0xb253aa2945907138051472435f5610f62300123412340 0x101010000 7 [0xd00823508208801c500092a00225043148020781080846b,0x882112810468102a60023480093400c0667a,0x681005c043130010641049a0840e0401200224c00c08689,0x6808014001070000a40080478b],.s 0x10a000a0009002000180403020201000412191401c60500189c00580440019009842321,.s 0x20a00030041000203830301010209140524003200aa00ce110c01480902019000cc2509,.s 0x1000003000a0100000a05000000060600400008024c000a0020000800280202000d,.s 0x6000300030040030203010011051400100052101e00c2010800580400030200d4210d,.s 0x60003000000020002000a000600020176080a030201080108000200020096020e]
def set18_10_80 : List Pair := (Classify.Pack.Term.reps18_10.drop 80).zip [.s 0x1000000000800000000000804120202060101000003020100480082004802c10000,.s 0x8000a00000001026100100003001106020002004c010300cc0800060b00110cc80012,.s 0x802000008009106110082061202c0000804000840000005880000484d0006,.s 0x2000004100871202020102011106011802024193009400c80006000800c100000ac10a36,.a 0x903128014513546625733b24ab475afa2700245724570 0xc0040183 46 [0x1a280304000268b,0x42081340000269a,0x1030001789],.s 0x24002100811009000d00811406011100000002410104c8010c000908031000008d060a,.a 0x9031280146136456257bb2a34a3547f37200245724570 0x60060000 2 [0x241000158b,0xc1000169a,0x18103000002789],.s 0x8010109000900000014002500071803000300020300020201ca00500002005800061222]
def set18_10_88 : List Pair := (Classify.Pack.Term.reps18_10.drop 88).zip [.s 0x10103000002800a0000850600000100110c300108100a0243085001030059140f121c,.s 0x103000100010105030000010008000903040089024d08400109004901850606]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_10_0 : good 18 openCases18_10 set18_10_0 = true := by decide +kernel
  private theorem pass18_10_8 : good 18 openCases18_10 set18_10_8 = true := by decide +kernel
  private theorem pass18_10_16 : good 18 openCases18_10 set18_10_16 = true := by decide +kernel
  private theorem pass18_10_24 : good 18 openCases18_10 set18_10_24 = true := by decide +kernel
  private theorem pass18_10_32 : good 18 openCases18_10 set18_10_32 = true := by decide +kernel
  private theorem pass18_10_40 : good 18 openCases18_10 set18_10_40 = true := by decide +kernel
  private theorem pass18_10_48 : good 18 openCases18_10 set18_10_48 = true := by decide +kernel
  private theorem pass18_10_56 : good 18 openCases18_10 set18_10_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_10_64 : good 18 openCases18_10 set18_10_64 = true := by decide +kernel
  private theorem pass18_10_72 : good 18 openCases18_10 set18_10_72 = true := by decide +kernel
  private theorem pass18_10_80 : good 18 openCases18_10 set18_10_80 = true := by decide +kernel
  private theorem pass18_10_88 : good 18 openCases18_10 set18_10_88 = true := by decide +kernel
end
def table18_10 := set18_10_0 ++ set18_10_8 ++ set18_10_16 ++ set18_10_24 ++ set18_10_32 ++ set18_10_40 ++ set18_10_48 ++ set18_10_56 ++ set18_10_64 ++ set18_10_72 ++ set18_10_80 ++ set18_10_88
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_10 : Eliminate 18 Classify.Pack.Term.reps18_10 openCases18_10 := by
  exact Audit.Short.finish table18_10 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_10_0 pass18_10_8) pass18_10_16) pass18_10_24) pass18_10_32) pass18_10_40) pass18_10_48) pass18_10_56) pass18_10_64) pass18_10_72) pass18_10_80) pass18_10_88) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_10 : List Nat := []
theorem final18_10 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_10 retained18_10 :=
  finish18 _ _ _ screened18_10 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_11 : Certificate := ([(0,6),(0,10),(0,11),(1,7),(2,8),(3,8),(4,9),(4,10),(4,11),(5,9),(8,10),(9,11)],[0,4,5,6,8,9,10,11,1,7,2,3],1578940,4)
end Orchard.Orbit
namespace Orchard.Stage
def s18_11_0 : List Triple := Classify.Keys.row 4 0x19027035048
def s18_11_1 : List Triple := Classify.Keys.row 4 0x19027034058
def s18_11_2 : List Triple := Classify.Keys.row 4 0x19025034078
def s18_11_3 : List Triple := Classify.Keys.row 7 0x19023048057146247345
def s18_11_4 : List Triple := Classify.Keys.row 7 0x19023048057145247346
def s18_11_5 : List Triple := Classify.Keys.row 7 0x19023048057134247456
def s18_11_6 : List Triple := Classify.Keys.row 7 0x19023048057134245467
def s18_11_7 : List Triple := Classify.Keys.row 7 0x19023047058148246345
def s18_11_8 : List Triple := Classify.Keys.row 7 0x19023047058134245468
def s18_11_9 : List Triple := Classify.Keys.row 7 0x19023045078148247346
def s18_11_10 : List Triple := Classify.Keys.row 7 0x19023045078134247468
def s18_11_11 : List Triple := Classify.Keys.row 4 0x18029037045
def s18_11_12 : List Triple := Classify.Keys.row 4 0x18029035047
def s18_11_13 : List Triple := Classify.Keys.row 4 0x18029034057
def s18_11_14 : List Triple := Classify.Keys.row 4 0x15029037048
def s18_11_15 : List Triple := Classify.Keys.row 4 0x15027034089
def s18_11_16 : List Triple := Classify.Keys.row 7 0x15023047089148246345
def s18_11_17 : List Triple := Classify.Keys.row 7 0x15023047089134246458
def s18_11_18 : List Triple := Classify.Keys.row 7 0x15023047089134245468
def s18_11_19 : List Triple := Classify.Keys.row 4 0x14029037058
def s18_11_20 : List Triple := Classify.Keys.row 4 0x14027035089
def s18_11_21 : List Triple := Classify.Keys.row 7 0x13027045089148246347
def s18_11_22 : List Triple := Classify.Keys.row 7 0x13027045089148234467
def s18_11_23 : List Triple := Classify.Keys.row 7 0x13027045089124347468
def s18_11_24 : List Triple := Classify.Keys.row 4 0x19023048057
def s18_11_25 : List Triple := Classify.Keys.row 4 0x19023047058
def s18_11_26 : List Triple := Classify.Keys.row 4 0x19023045078
def s18_11_27 : List Triple := Classify.Keys.row 4 0x15023047089
def s18_11_28 : List Triple := Classify.Keys.row 4 0x13027045089
def s18_11_29 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_11_0 : List (List Triple) := [s18_11_3,s18_11_4,s18_11_5,s18_11_6]
private def maps18_11_0 : List Nat := [946151871981974516236943951659011,946151871981974516236943951659010,946151871999683390547705184124931,946151871999683390547705184124930,946151871981974516236943951659009,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids18_11_1 : List (List Triple) := [s18_11_7,s18_11_8]
private def maps18_11_1 : List Nat := [946151871981974516236943951659009,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids18_11_2 : List (List Triple) := [s18_11_9,s18_11_10]
private def maps18_11_2 : List Nat := [946151871981974516236943951659009,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids18_11_3 : List (List Triple) := [s18_11_16,s18_11_17,s18_11_18]
private def maps18_11_3 : List Nat := [946151871981974516236943951659010,946151871981974516236943951659009,946151871999683390547705184124930,946151871999683390547705184124929,946151871981974516236943951659008,946151871999683390547705184124928]
def kids18_11_4 : List (List Triple) := [s18_11_21,s18_11_22,s18_11_23]
private def maps18_11_4 : List Nat := [946144444342181525786675308658688,946144444342181525786675308658690,946144444342181525786675308658689,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_11_5 : List (List Triple) := [s18_11_0,s18_11_1,s18_11_2,s18_11_24,s18_11_25,s18_11_26,s18_11_11,s18_11_12,s18_11_13,s18_11_14,s18_11_15,s18_11_27,s18_11_19,s18_11_20,s18_11_28]
private def maps18_11_5 : List Nat := [946144444359890400097436541124618,946144444359890400097436541124609,946144444359890400097436541124621,946144444359890400097436541124608,946151871981974516236943951659022,946144444342181525786675308658694,946144444342181525786675308658700,946144444342181525786675308658697,946144444342181525786675308658698,946144444342181525786675308658689,946144444342181525786675308658701,946144444342181525786675308658688,946144444342181525786675308658702,946144444359890400097436541124614,946144444359890400097436541124620,946144444359890400097436541124617,946144444359890400097436541124619,946144444359890400097436541124612,946151871981974516236943951659021,946144444342181525786675308658695,946151871999683390547705184124941,946151871981974516236943951659020,946144444359890400097436541124615,946151871999683390547705184124940,946151871981974516236943951659019,946144444359890400097436541124611,946151871981974516236943951659018,946144444342181525786675308658696,946151871999683390547705184124938,946151871981974516236943951659017,946144444359890400097436541124616,946151871999683390547705184124937,946144444359890400097436541124613,946144444342181525786675308658690,946151871981974516236943951659016,946144444359890400097436541124610,946151871981974516236943951659015,946151871981974516236943951659014,946151871999683390547705184124936,946151871999683390547705184124935,946151871999683390547705184124934,946151871981974516236943951659013,946151871981974516236943951659012,946151871981974516236943951659011,946151871981974516236943951659010,946151871981974516236943951659009,946151871999683390547705184124930,946151871981974516236943951659008,946151871999683390547705184124929,946151871999683390547705184124928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_11_0 : allSteps graph18_11.1 kids18_11_0 (starPaths graph18_11.1 s18_11_24 0xba9876532104 8) maps18_11_0 = true := by decide +kernel
  theorem branch18_11_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_11_0, Remainder graph18_11.1 B m keys) :
      Remainder graph18_11.1 s18_11_24 m keys :=
    reduce 0xba9876532104 8 maps18_11_0 pass18_11_0 h
  private theorem pass18_11_1 : allSteps graph18_11.1 kids18_11_1 (starPaths graph18_11.1 s18_11_25 0xba9876532104 8) maps18_11_1 = true := by decide +kernel
  theorem branch18_11_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_11_1, Remainder graph18_11.1 B m keys) :
      Remainder graph18_11.1 s18_11_25 m keys :=
    reduce 0xba9876532104 8 maps18_11_1 pass18_11_1 h
  private theorem pass18_11_2 : allSteps graph18_11.1 kids18_11_2 (starPaths graph18_11.1 s18_11_26 0xba9876532104 8) maps18_11_2 = true := by decide +kernel
  theorem branch18_11_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_11_2, Remainder graph18_11.1 B m keys) :
      Remainder graph18_11.1 s18_11_26 m keys :=
    reduce 0xba9876532104 8 maps18_11_2 pass18_11_2 h
  private theorem pass18_11_3 : allSteps graph18_11.1 kids18_11_3 (starPaths graph18_11.1 s18_11_27 0xba9876532104 8) maps18_11_3 = true := by decide +kernel
  theorem branch18_11_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_11_3, Remainder graph18_11.1 B m keys) :
      Remainder graph18_11.1 s18_11_27 m keys :=
    reduce 0xba9876532104 8 maps18_11_3 pass18_11_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_11_4 : allSteps graph18_11.1 kids18_11_4 (starPaths graph18_11.1 s18_11_28 0xba9876532104 8) maps18_11_4 = true := by decide +kernel
  theorem branch18_11_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_11_4, Remainder graph18_11.1 B m keys) :
      Remainder graph18_11.1 s18_11_28 m keys :=
    reduce 0xba9876532104 8 maps18_11_4 pass18_11_4 h
  private theorem pass18_11_5LL : allSteps graph18_11.1 kids18_11_5 (List.take 12 (List.take 25 (starPaths graph18_11.1 s18_11_29 0xba9876543210 8))) (List.take 12 (List.take 25 maps18_11_5)) = true := by decide +kernel
  private theorem pass18_11_5LR : allSteps graph18_11.1 kids18_11_5 (List.drop 12 (List.take 25 (starPaths graph18_11.1 s18_11_29 0xba9876543210 8))) (List.drop 12 (List.take 25 maps18_11_5)) = true := by decide +kernel
  private theorem pass18_11_5L : allSteps graph18_11.1 kids18_11_5 (List.take 25 (starPaths graph18_11.1 s18_11_29 0xba9876543210 8)) (List.take 25 maps18_11_5) = true := divide 12 pass18_11_5LL pass18_11_5LR
  private theorem pass18_11_5RL : allSteps graph18_11.1 kids18_11_5 (List.take 12 (List.drop 25 (starPaths graph18_11.1 s18_11_29 0xba9876543210 8))) (List.take 12 (List.drop 25 maps18_11_5)) = true := by decide +kernel
  private theorem pass18_11_5RR : allSteps graph18_11.1 kids18_11_5 (List.drop 12 (List.drop 25 (starPaths graph18_11.1 s18_11_29 0xba9876543210 8))) (List.drop 12 (List.drop 25 maps18_11_5)) = true := by decide +kernel
  private theorem pass18_11_5R : allSteps graph18_11.1 kids18_11_5 (List.drop 25 (starPaths graph18_11.1 s18_11_29 0xba9876543210 8)) (List.drop 25 maps18_11_5) = true := divide 12 pass18_11_5RL pass18_11_5RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_11_5 : allSteps graph18_11.1 kids18_11_5 (starPaths graph18_11.1 s18_11_29 0xba9876543210 8) maps18_11_5 = true := divide 25 pass18_11_5L pass18_11_5R
  theorem branch18_11_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_11_5, Remainder graph18_11.1 B m keys) :
      Remainder graph18_11.1 s18_11_29 m keys :=
    reduce 0xba9876543210 8 maps18_11_5 pass18_11_5 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_11 : List Nat := [0x67958b56a47837a36b29a27b2462351ab168145139089057034012,0x69a67b58b47837a35627925a24623b1ab168145139089057034012,0x67b58b56a47837a3692ab27924623519a16814513b089057034012,0x6ab67958b47837a35627b25a24623919a16814513b089057034012,0x6ab67956847837a35b27b25a24623919a18b145136089057034012,0x6ab67956847837b35a27a25b24623919a18b145136089057034012,0x6795ab56847837a36b29a27b24623518b16a145139089057034012,0x7ab67956847836b35a29a25b24623718b16a145139089057034012,0x67a5ab56847837936b29a27b24623518b16914513a089057034012,0x79a6ab56847836735b27b25a24623918b16914513a089057034012,0x68b67956a47837a35b29a27b2452361ab158146139089057034012,0x79a68b56a47836735b27b26924523a1ab158146139089057034012,0x68b6795ab47837a35627b26a24523919a15814613b089057034012,0x68b67a5ab47837935627b26924523a19a15814613b089057034012,0x6795ab56847837a36b27b26a24523919a18b146135089057034012,0x6795ab56847837b36a27a26b24523919a18b146135089057034012,0x67a5ab56847837936b27b26924523a19a18b146135089057034012,0x67b5ab56847837936a27a26924523b19a18b146135089057034012,0x67a5ab56847837b36927926b24523a19a18b146135089057034012,0x67b5ab56847837a36927926a24523b19a18b146135089057034012,0x7ab67856a45837936b26925b24723a19a18b146135089057034012,0x7ab67856b45837936a26925a24723b19a18b146135089057034012,0x69a67b56847837a35b2ab27924523618b15a146139089057034012,0x6ab67956847837a35b29a27b24523618b15a146139089057034012,0x79a67b56847836a35b2ab26924523718b15a146139089057034012,0x7ab67956847836a35b29a26b24523718b15a146139089057034012,0x79a6ab56847836735b27b26924523a18b15a146139089057034012,0x7ab69a56847836735b27926b24523a18b15a146139089057034012,0x79a67856b45837b36a2ab26924723518b15a146139089057034012,0x79a6ab67845837b35626925b24723a18b15a146139089057034012,0x78b5ab56846737936a27a26924523b19a16b148135089057034012,0x78b5ab56846737a36927926a24523b19a16b148135089057034012,0x78b69a56846737a35b2ab27924523616b15a148139089057034012,0x79a78b56846736a35b2ab26924523716b15a148139089057034012,0x78b6ab56846737935a27a26924523b19a15b148136089057034012,0x79a78b56846736b35a2ab26924523716a15b148139089057034012,0x79a67858b45637b36a26b25a2472391ab169148135089057034012,0x7ab67858b45637936a26925a24723b19a16b148135089057034012,0x79a67858b45637b36a2ab26924723516b15a148139089057034012,0x7ab67858b45637936a29a26b24723516915a14813b089057034012,0x79a57856b4683ab36727b26925a23418b16a145139089047035012,0x6795ab57846837a36b29a27b25623418b16a145139089047035012,0x79a67856b45837b36a2ab26925723418b15a146139089047035012,0x69a67857b45837a36b2ab27925623418b15a146139089047035012,0x79a67858b45637b36a2ab26925723416b15a148139089047035012,0x79a68b5784563ab36727b26925a23416a15b148139089047035012,0x69a67858b57a37b34627926b24523a1ab156148139089047035012,0x78b67957a5683ab34629a26b24523716a15b148139089047035012,0x78b57a56b46837936a29a26724523b1ab169158134089047035012,0x78b57a56b46839a36727926a24523b1ab169158134089047035012,0x67a57856b46839a37b2ab27924523618b16915a134089047035012,0x67a57856b4683ab37929a27b24523618b16915a134089047035012,0x79a57856b46837b36a2ab26724523918b16915a134089047035012,0x7ab57856b46837936a29a26724523b18b16915a134089047035012,0x79a57856b4683ab36727b26a24523918b16915a134089047035012,0x7ab57856b46839a36727926a24523b18b16915a134089047035012,0x79a67856b45837b36a2ab25724623918b16915a134089047035012,0x7ab67856b45837936a29a25724623b18b16915a134089047035012,0x67a5ab57846837936b29a27b25623418b16914513a089047035012,0x7ab57856a46837936b29a26725b23418b16914513a089047035012,0x79a68b57856a37b3462ab26724523916915b14813a089047035012,0x78b6ab57a56837934629a26724523b16915b14813a089047035012,0x7ab68b57856a37934629a26724523b16915b14813a089047035012,0x7ab67858b45637936a29a26b25723416915a14813b089047035012,0x7ab68b57845637936a29a26725b23416915a14813b089047035012,0x7ab68b57845639a36727926a25b23416915a14813b089047035012,0x6795ab57846837a36b27b26a24523919a18b156134089047035012,0x6795ab57846837b36a27a26b24523919a18b156134089047035012,0x67a5ab57846837936b27b26924523a19a18b156134089047035012,0x67b5ab57846837936a27a26924523b19a18b156134089047035012,0x67a5ab57846837b36927926b24523a19a18b156134089047035012,0x67b5ab57846837a36927926a24523b19a18b156134089047035012,0x78b5ab56746837936a27a26924523b19a16b158134089047035012,0x78b5ab56746837a36927926a24523b19a16b158134089047035012,0x6ab67857a45837b36927925b24623a19a18b156134089047035012,0x6ab67857b45837a36927925a24623b19a18b156134089047035012,0x78b67956a45837a36b2ab25724623919a16815b134089047035012,0x78b6ab56745837a36927925a24623b19a16815b134089047035012,0x67a57856b4683ab37927b26925a23419a18b145136089047035012,0x67b57856a4683ab37927a26925b23419a18b145136089047035012,0x68b67a5784563ab37927b26925a23419a15b148136089047035012,0x68b6795ab57837a34627b26a24523919a15614813b089047035012,0x68b67a5ab57837934627b26924523a19a15614813b089047035012,0x6ab67858b57a37934627b26924523a19a15614813b089047035012,0x68b67a57b47839a35627925a24623b1ab169158134089045037012,0x79a68b56747836a35b27b25a2462391ab169158134089045037012,0x67a57b56847839a36b2ab27924623518b16915a134089045037012,0x79a67b56847836a35b2ab25724623918b16915a134089045037012,0x7ab67957846836a35b26b25a24723919a18b156134089045037012,0x7ab67957846836b35a26a25b24723919a18b156134089045037012,0x78b67957a46836a35b2ab25624723919a16b158134089045037012,0x78b67957a4683ab35626a25b24723919a16b158134089045037012,0x68b67957a47836a35b29a27b2562341ab158146139089045037012,0x79a68b56747836a35b27b26925a2341ab158146139089045037012,0x67a57b5684783ab36927926b25a23419a18b146135089045037012,0x67b57a5684783ab36927926a25b23419a18b146135089045037012,0x78b57a56846739a36b27926a25b2341ab169148135089045037012,0x78b57a5684673ab36927926a25b23419a16b148135089045037012,0x79a68b57846736a35b27b26925a2341ab156148139089045037012,0x79a68b5784673ab35627b26925a23416a15b148139089045037012,0x79a78b56a46836935b3472ab26724516b15813a129089057023014,0x79a78b56b46836935a3472ab26724516a15813b129089057023014,0x78b67a56b46836935a3472ab27924519a15813b126089057023014,0x78b67a5ab46839a35634727926b24516915813b12a089057023014,0x78b6795ab46839a35634727a26b24516a15813b129089057023014,0x78b67956a46837a36b34529a25b2471ab158139126089057023014,0x68b67956a47837a35b34629a27b2451ab158139126089057023014,0x7ab68b56a47839a36734527925b24616915813b12a089057023014,0x78b67a56b45836935a3472ab27924619a16813b125089057023014,0x78b6ab67945839a35634727a25b24616815a13b129089057023014,0x78b67a56b45837935a3462ab26924719a16813b125089057023014,0x78b67956a45837a35b34629a26b2471ab168139125089057023014,0x67958b56a47837a36b34529a27b2461ab168139125089057023014,0x67b58b56a47837a3693452ab27924619a16813b125089057023014,0x79a6ab67845836935b34727b25a24618b15613a129089057023014,0x7ab67856a45837935b34629a26b24718b16913a125089057023014,0x7ab69a67845837935b34626b25a24718b15613a129089057023014,0x79a67856b45837b35a3462ab26924718b16a139125089057023014,0x69a67b56847837a35b3462ab27924518b15a139126089057023014,0x6ab67956847837a35b34629a27b24518b15a139126089057023014,0x6795ab56847837a36b34529a27b24618b16a139125089057023014,0x67a5ab56847837936b34529a27b24618b16913a125089057023014,0x69a67858b45737a36b27b25a2462391ab189156134079048035012,0x78b67a5684573ab36929a25b24623718916b15a134079048035012,0x78b69a5684573ab36727a25b24623918916b15a134079048035012,0x78b57a56846739a36b2ab26924523718916a15b134079048035012,0x78b57a5684673ab36929a26b24523718916a15b134079048035012,0x7ab68b57845639a36726925a24723b18916a15b134079048035012,0x68b57856a46739a37b27a26925b2341ab189145136079048035012,0x69a67858b57a37b3462ab25624723918916b14513a079048035012,0x78b67a5ab56836934729a25724623b18916b14513a079048035012,0x7ab67858b56a36934729a25724623b18916b14513a079048035012,0x68b5ab57846737a36929a27b25623418916a14513b079048035012,0x78b5ab56846737a36929a26b25723418916a14513b079048035012,0x78b69a57a56836b3472ab26724523918915b14613a079048035012,0x78b6ab57a56836934729a26724523b18915b14613a079048035012,0x7ab68b57856a36934729a26724523b18915b14613a079048035012,0x6ab67858b45737a36929a27b25623418915a14613b079048035012,0x78b6ab56845737a36929a26725b23418915a14613b079048035012,0x78b6ab56845739a36727a26925b23418915a14613b079048035012,0x78b69a56846737a35b2ab27924523618916b15a134057048039012,0x79a78b56846736a35b2ab26924523718916b15a134057048039012,0x79a78b56846736b35a2ab26924523718916a15b134057048039012,0x78b69a56846737a35b27926b25a2341ab189145136057048039012,0x78b6795ab56837a34629a26b24723518916a14513b057048039012,0x79a78b6ab56836734526925a24723b18915b14613a057048039012,0x78b6ab67956837a34529a25b24723618915a14613b057048039012,0x79a78b6ab56836734526925b24723a18915a14613b057048039012,0x79a67858b45637b36a2ab26924723518916b15a134057048039012,0x79a67858b56a37b3462ab26924723518916b14513a057048039012,0x7ab69a67858b35634727925a24623b18916b14513a057048039012,0x79a67858b56a36b34727b26924523a1ab189146135057048039012,0x79a6ab67858b35634727b26924523a18915a14613b057048039012,0x7ab69a67858b35634727926b24523a18915a14613b057048039012,0x68b67a57845639a35b34727b26925a1ab189136124079048023015,0x68b57856a46739a37b34527a26925b1ab189136124079048023015,0x68b67a5ab57839a35634727b26924518914613b12a079048023015,0x6ab67858b57a39a35634727b26924518914613b12a079048023015,0x78b6ab57a56839a36734526925b24718914613b12a079048023015,0x7ab68b57856a39a36734526925b24718914613b12a079048023015,0x68b5ab57846737a36934529a27b25618916a13b124079048023015,0x78b5ab56846737a36934529a26b25718916a13b124079048023015,0x7ab67858b45636935a34729a26b25718916a13b124079048023015,0x7ab68b57845636935a34729a26725b18916a13b124079048023015,0x78b67a56b46839a35726925a24723b1ab189145136079058034012,0x78b69a56746837a35b26b25a2472391ab189145136079058034012,0x78b67a5ab46836935729a25624723b18916b14513a079058034012,0x78b69a57a46836735b2ab25624723918916b14513a079058034012,0x78b57a56b46839a3672ab26924723518916a14513b079058034012,0x78b5ab56746837a36929a26b24723518916a14513b079058034012,0x78b67957a46836a35b29a26b2452371ab189156134058047039012,0x78b69a57a46836735b27926b24523a1ab189156134058047039012,0x78b69a56746837a35b2ab27924523618916b15a134058047039012,0x79a78b56746836a35b2ab26924523718916b15a134058047039012,0x78b67957a4683ab35629a26b24523718916a15b134058047039012,0x79a78b56746836b35a2ab26924523718916a15b134058047039012,0x78b67956a46837a35b29a26b2572341ab189145136058047039012,0x78b69a56746837a35b27926b25a2341ab189145136058047039012,0x78b69a57a46836735b2ab27925623418916b14513a058047039012,0x79a78b56a46836735b2ab26925723418916b14513a058047039012,0x78b6795ab46837a35629a26b25723418916a14513b058047039012,0x79a78b56b46836735a2ab26925723418916a14513b058047039012,0x78b57a56b46839a3673452ab26924718916a13b125079058023014,0x78b6ab57a46839a36734526925b24718915613b12a079058023014,0x78b5ab56746837a36934529a26b24718916a13b125079058023014,0x78b6ab56746837a36934529a25b24718915a13b126079058023014,0x69a68b56747837a35b27b25a2462391ab189145136079058034012,0x69a68b56747837b35a27a25b2462391ab189145136079058034012,0x68b5ab56747837a36929a27b24623518916a14513b079058034012,0x7ab68b56747836935a29a25b24623718916a14513b079058034012,0x68b57b56a47837a36929a26724523b1ab189146135079058034012,0x68b57b56a47839a36727a26924523b1ab189146135079058034012,0x69a68b57a47837b3562ab26724523918915b14613a079058034012,0x7ab68b56a47836935729a26724523b18915b14613a079058034012,0x68b67a57b47839a3562ab26924523718915a14613b079058034012,0x69a68b57b47837a3562ab26724523918915a14613b079058034012,0x68b67a5ab47839a35734627b26924518915613b12a079058023014,0x68b5ab56747837a36934529a27b24618916a13b125079058023014,0x79a68b56a4674583ab35727b26923418915b13612a078039025014,0x79a68b5ab46745836a35727b26923418915613b12a078039025014,0x69a68b57a46745837b3562ab27923418915b13a126078039025014,0x69a68b57b46745837a3562ab27923418915a13b126078039025014,0x7ab69a68b56745835a34727924623b18915b13612a078039025014,0x7ab69a68b56745835b34727924623a18915a13612b078039025014,0x68b67957a45836a35b34729a27b2461ab189156123078039025014,0x68b67957a4583ab35634729a27b24618916a15b123078039025014,0x79a68b56745837b35a3462ab26924718916a15b123078039025014,0x79a68b5ab56745837b34626924723a18916a13512b078039025014,0x68b67957b56a45837a34629a24723b1ab189135126078039025014,0x7ab68b67956a45835734629a24723b18915b13a126078039025014,0x69a68b57a46745837b35627925b23a1ab189134126078039024015,0x69a68b57b46745837a35627925a23b1ab189134126078039024015,0x79a68b57b4674583ab35626925a23718916a13412b078039024015,0x79a68b5ab46745837b35626925723a18916a13412b078039024015,0x68b67957a45836a35b34729a27b2561ab189146123078039024015,0x79a68b56745836a35b34727b26925a1ab189146123078039024015,0x79a68b5ab56745836a34727b26923518914613b12a078039024015,0x7ab69a68b56745835a34727925b23618914613b12a078039024015,0x7ab68b67956a45835b34729a25723618914613a12b078039024015,0x7ab69a68b56745835b34727925a23618914613a12b078039024015,0x67958b57a46837b36a29a26b2472351ab189156134078045039012,0x79a67b58b46836a35726925a24723b1ab189156134078045039012,0x79a58b56746837b36a2ab26924723518916b15a134078045039012,0x7ab67958b46836a35729a25624723b18916b15a134078045039012,0x67958b56a46845737a36b29a27b2341ab189135126078039025014,0x69a67b58b46845737a3562ab27923418915a13b126078039025014,0x6ab67958b46845737a35629a27b23418915a13b126078039025014,0x79a58b56a4684573ab36727b26923418916b13512a078039025014,0x79a6ab58b46845736735a27b26923418915613b12a078039025014,0x7ab69a58b46845736735a27926b23418915613b12a078039025014,0x67958b57a46837b36a34529a26b2471ab189156123078039025014,0x6ab67958b57a46837b34529a24723618915613a12b078039025014,0x79a58b56746837b36a3452ab26924718916b15a123078039025014,0x79a6ab58b56746837b34526924723a18915a13612b078039025014,0x67958b56a46845737a36b29a27b2351ab189134126078039024015,0x69a67b58b46845737a35627925a23b1ab189134126078039024015,0x79a58b56a4684573ab36727b26923518916b13412a078039024015,0x7ab69a58b46845736735a27925623b18916b13412a078039024015,0x7ab67958b46845736b35a29a25623718916a13412b078039024015,0x79a67b58b4684573ab35626925a23718916a13412b078039024015,0x6895ab57846737a36b34529a27b25618b16a139124079048023015,0x7ab68957845636b35a34729a26725b18b16a139124079048023015,0x6895ab57846737a36b29a27b25623418b16a145139079048035012,0x68967b5ab57837a34629a25624723b18b16a145139079048035012,0x68967a57856b3ab34729a27b24523618b15a146139079048035012,0x7ab68957856b36a34729a26724523b18b15a146139079048035012,0x6895ab57846737a36b27b26a24523919a18b156134079048035012,0x6895ab57846737b36a27a26b24523919a18b156134079048035012,0x68967a57856b3ab34727b25a24623919a18b145136079048035012,0x68967b57856a3ab34727a25b24623919a18b145136079048035012,0x68967a56b4783ab35734629a27b24518b15a139126079058023014,0x6ab68956747837a35b34629a27b24518b15a139126079058023014,0x68957a56b4783ab36734529a27b24618b16a139125079058023014,0x6895ab56747837a36b34529a27b24618b16a139125079058023014,0x68967a56b47837b35a2ab25724623919a18b145136079058034012,0x68967b56a47837a35b2ab25724623919a18b145136079058034012,0x68967a56b4783ab35727b25a24623919a18b145136079058034012,0x6ab68956747837a35b27b25a24623919a18b145136079058034012,0x68967b56a4783ab35727a25b24623919a18b145136079058034012,0x6ab68956747837b35a27a25b24623919a18b145136079058034012,0x68957a56b4783ab36729a27b24623518b16a145139079058034012,0x6895ab56747837a36b29a27b24623518b16a145139079058034012,0x68967b57a4783ab35629a25b24623718b16a145139079058034012,0x7ab68956747836b35a29a25b24623718b16a145139079058034012,0x68967b5ab47837a35629a25724623b18b16a145139079058034012,0x7ab68956b47836735a29a25724623b18b16a145139079058034012,0x68957a56b47837b36a2ab26724523919a18b146135079058034012,0x68957b56a47837a36b2ab26724523919a18b146135079058034012,0x68957a56b4783ab36727b26a24523919a18b146135079058034012,0x6895ab56747837a36b27b26a24523919a18b146135079058034012,0x68957b56a4783ab36727a26b24523919a18b146135079058034012,0x6895ab56747837b36a27a26b24523919a18b146135079058034012,0x68967a56b4783ab35729a27b24523618b15a146139079058034012,0x6ab68956747837a35b29a27b24523618b15a146139079058034012,0x68967a57b4783ab35629a26b24523718b15a146139079058034012,0x7ab68956747836a35b29a26b24523718b15a146139079058034012,0x6ab68957b47837a35629a26724523b18b15a146139079058034012,0x7ab68956b47836a35729a26724523b18b15a146139079058034012,0x79a6895ab56745836b34727b24623a18b16a135129078039025014,0x79a6895ab56745837b34626b24723a18b16a135129078039025014,0x79a68956b4674583ab35727b26a23418b15a136129078039025014,0x79a6ab68956745835b34727b24623a18b15a136129078039025014,0x79a6895ab46745836b35727b26a23418b15613a129078039025014,0x79a68967b5ab45835734626a24723b18b15613a129078039025014,0x68967a57b45836b35a3472ab27924619a18b156123078039025014,0x68967b57a45836a35b3472ab27924619a18b156123078039025014,0x68957a56b46745837b36a2ab27923419a18b135126078039025014,0x68957b56a46745837a36b2ab27923419a18b135126078039025014,0x68957a56b46745837b36a2ab27923519a18b134126078039024015,0x68957b56a46745837a36b2ab27923519a18b134126078039024015,0x6ab68957a46745837b35627925b23a19a18b134126078039024015,0x7ab68956a46745836b35727925b23a19a18b134126078039024015,0x6ab68957b46745837a35627925a23b19a18b134126078039024015,0x7ab68956b46745836a35727925a23b19a18b134126078039024015,0x79a68956b46745837b35a2ab25723618b16a134129078039024015,0x79a68956b4674583ab35727b25a23618b16a134129078039024015,0x79a68957b46745836b35a2ab25623718b16a134129078039024015,0x79a6895ab46745836b35727b25623a18b16a134129078039024015,0x79a68957b4674583ab35626b25a23718b16a134129078039024015,0x79a6895ab46745837b35626b25723a18b16a134129078039024015,0x68967a57b45836b35a3472ab27925619a18b146123078039024015,0x68967b57a45836a35b3472ab27925619a18b146123078039024015,0x68967a57b4583ab35634727926b25a19a18b146123078039024015,0x7ab68956745836a35b34727926b25a19a18b146123078039024015,0x68967b57a4583ab35634727926a25b19a18b146123078039024015,0x7ab68956745836b35a34727926a25b19a18b146123078039024015,0x79a68957b56a45836b3472ab26723518b14613a129078039024015,0x79a6895ab56745836b34727b26a23518b14613a129078039024015,0x79a68967b56a45835b3472ab25723618b14613a129078039024015,0x79a6ab68956745835b34727b25a23618b14613a129078039024015,0x79a68967b5ab45835634726a25723b18b14613a129078039024015,0x79a6ab68957b45835634726725a23b18b14613a129078039024015,0x68958b57a47845637b36a2ab26723919a16b134125079035024018,0x68958b57a4784563ab36727b26a23919a16b134125079035024018,0x68967a58b47845639a37b2ab25723616b15a134129079035024018,0x7ab68958b47845639a36726a25723b16b15a134129079035024018,0x68967b58b56a47837a34629a25723b1ab145139126079035024018,0x68967b58b56a47837a3462ab25723919a14513b126079035024018,0x6ab68958b56747837a34627b25a23919a14513b126079035024018,0x68967b58b57a47839a3462ab25623716a14513b129079035024018,0x7ab68958b56747839a34626b25a23716a14513b129079035024018,0x68967b58b57a4783ab34629a25623716a14513912b079035024018,0x68967a58b47837b35a34629a26b2571ab156139124079045023018,0x68967a58b4783ab35734629a27b25616b15a139124079045023018,0x79a68958b56a46737b34526b25723a1ab148136129078039024015,0x79a68967b58b45635a34726a25723b1ab148136129078039024015,0x79a68958b56a45737b3462ab26723516b14813a129078039024015,0x79a68958b56a46737b3452ab25723616b14813a129078039024015,0x79a68967b58b45635a3472ab25723616a14813b129078039024015,0x79a68967b58b45735a3462ab25623716a14813b129078039024015,0x68958b57a46737b36a3452ab27925619a16b148123078039024015,0x68967a58b45737b35a3462ab27925619a16b148123078039024015,0x68967b58b56a45737a3462ab27923519a14813b126078039024015,0x68967b58b57a45636a3472ab27923519a14813b126078039024015,0x68967b58b57a4563ab34727926a23519a14813612b078039024015,0x6ab68958b57a46737b34527925623a19a14813612b078039024015,0x68958b57a46737b36a2ab27925623419a16b148135078045039012,0x7ab68958b56736a34727925a24623b19a16b148135078045039012,0x7ab68958b46736a35727926b25a23419a15614813b078045039012,0x68967b58b57a36a3472ab27924623519a15614813b078045039012,0x78b68957a46745839a36b26a25b2371ab156134129079035024018,0x78b68957a46745839a36b2ab25623716a15b134129079035024018,0x78b68956a46745837a36b2ab25723919a15b134126079035024018,0x78b6895ab46745837a36b26a25723919a15613412b079035024018,0x78b68957a56b45836a34729a26723b1ab146139125079035024018,0x78b68957a56b45836a3472ab26723919a14613b125079035024018,0x78b6895ab56745836a34727a26b23919a14613b125079035024018,0x78b68967a56b45839a3472ab25723615a14613b129079035024018,0x78b6ab68956745839a34727a25b23615a14613b129079035024018,0x78b68967a56b4583ab34729a25723615a14613912b079035024018,0x78b68956a4573ab36727a25b24623919a16b158134079048035012,0x78b68957a4563ab36726a25b24723919a16b158134079048035012,0x78b68956a45737a36b29a26725b2341ab158146139079048035012,0x78b68957a56b36a34729a26724523b1ab158146139079048035012,0x78b68957a56b36a3472ab26724523919a15814613b079048035012,0x78b6895ab56736a34727a26b24523919a15814613b079048035012,0x78b68956a46737a35b2ab27924523619a16b158134057048039012,0x78b6895ab46737a35627926a24523b19a16b158134057048039012,0x78b68967a56b35a3472ab27924523619a15814613b057048039012,0x78b68967a5ab35634727926b24523a19a15814613b057048039012,0x78b68957a46736a35b29a26b2452371ab156148139079058034012,0x78b68967a45736b35a29a25b2462371ab156148139079058034012,0x78b68967a4563ab35729a25b24723616b15a148139079058034012,0x78b68967a4573ab35629a25b24623716b15a148139079058034012,0x78b68957a4563ab36729a26b24723516a15b148139079058034012,0x78b68957a4673ab35629a26b24523716a15b148139079058034012,0x78b68956a4573ab36727a25b24623919a16b148135079058034012,0x78b68957a4563ab36726a25b24723919a16b148135079058034012,0x78b68956a4673ab35727a26b24523919a15b148136079058034012,0x78b68967a4563ab35726b25a24723919a15b148136079058034012,0x78b6895ab46736a35727a26b24523919a15614813b079058034012,0x78b6ab68945736735a27a25b24623919a15614813b079058034012,0x78b68957a4563ab36727926a25b23419a16b148135058047039012,0x78b6895ab56737a34627926a24523b19a16b148135058047039012,0x78b68967a4563ab35727926b25a23419a15b148136058047039012,0x78b6ab68956737a34527925a24623b19a15b148136058047039012,0x78b68967a5ab35734627926b24523a19a15614813b058047039012,0x78b6ab68957a36734527925b24623a19a15614813b058047039012,0x78968b56a46737a35b29a27b2452361ab169158134057048039012,0x78968b67a45637b35a29a25b2472361ab169158134057048039012,0x7896ab56846737a35b29a27b24523618b16915a134057048039012,0x7ab78956846736a35b29a26b24523718b16915a134057048039012,0x78967a5ab56836b34729a27b24623518b16914513a057048039012,0x78967a5ab56837b34629a26b24723518b16914513a057048039012,0x7896ab56846737a35b27b26925a23419a18b145136057048039012,0x7896ab56846737b35a27a26925b23419a18b145136057048039012,0x7896ab58b46737a35627b26925a23419a16814513b057048039012,0x78967b58b56a37a3462ab26924723519a16814513b057048039012,0x78967a5ab56836b34727b26924523a19a18b146135057048039012,0x78967b5ab56836a34727a26924523b19a18b146135057048039012,0x78968b67a5ab35634727b26924523a19a15814613b057048039012,0x7ab78968b56a36734526925b24723a19a15814613b057048039012,0x78968b57a45637b36a29a26725b2341ab169148135058047039012,0x78968b57b56a37a34629a26724523b1ab169148135058047039012,0x7ab78968b56a35734629a26724523b16915b14813a058047039012,0x7ab78968b56a36734529a25724623b16915b14813a058047039012,0x7ab78968b45636a35729a26725b23416915a14813b058047039012,0x7ab78968b56736a34529a25b24623716915a14813b058047039012,0x78968b67a45637b35a2ab26925723419a15b148136058047039012,0x78968b67a4563ab35727b26925a23419a15b148136058047039012,0x78968b67a57b35a3462ab26924523719a15614813b058047039012,0x78968b67a5ab35734627b26924523a19a15614813b058047039012,0x78967a57b46836b35a2ab26924523719a18b156134058047039012,0x78967b57a46836a35b2ab26924523719a18b156134058047039012,0x78967a5ab46836b35727b26924523a19a18b156134058047039012,0x7896ab57a46836735b27b26924523a19a18b156134058047039012,0x78967b5ab46836a35727a26924523b19a18b156134058047039012,0x7896ab57b46836735a27a26924523b19a18b156134058047039012,0x78967a56b4683ab35729a27b24523618b16915a134058047039012,0x7896ab56746837a35b29a27b24523618b16915a134058047039012,0x78967a57b4683ab35629a26b24523718b16915a134058047039012,0x7ab78956746836a35b29a26b24523718b16915a134058047039012,0x7896ab57b46837a35629a26724523b18b16915a134058047039012,0x7ab78956b46836a35729a26724523b18b16915a134058047039012,0x78967a56b46837b35a2ab26925723419a18b145136058047039012,0x78967b56a46837a35b2ab26925723419a18b145136058047039012,0x78967a56b4683ab35727b26925a23419a18b145136058047039012,0x7896ab56746837a35b27b26925a23419a18b145136058047039012,0x78967b56a4683ab35727a26925b23419a18b145136058047039012,0x7896ab56746837b35a27a26925b23419a18b145136058047039012,0x78967a5ab46836b35729a27b25623418b16914513a058047039012,0x7896ab57a46836735b29a27b25623418b16914513a058047039012,0x78967a5ab46837b35629a26b25723418b16914513a058047039012,0x7ab78956a46836735b29a26b25723418b16914513a058047039012,0x7896ab57a46837b35629a26725b23418b16914513a058047039012,0x7ab78956a46836b35729a26725b23418b16914513a058047039012]
theorem sub18_11 : reps18_11 ⊆ reps18_11 := fun _ h => h
private def u18_11_0x0 := Classify.Keys.row 5 0x019027035048689
private def u18_11_0x1 := Classify.Keys.row 5 0x019027035048789
private def u18_11_0x1x0 := Classify.Keys.row 6 0x019027035048789158
private def u18_11_0x1x1 := Classify.Keys.row 6 0x019027035048789168
private def u18_11_0x1x2 := Classify.Keys.row 6 0x01902703504878918b
private def u18_11_1x0 := Classify.Keys.row 5 0x019027034058689
private def u18_11_1x0x0 := Classify.Keys.row 6 0x019027034058689148
private def u18_11_1x0x0x0 := Classify.Keys.row 7 0x01902703405868914878b
private def u18_11_1x0x0x0x0 := Classify.Keys.row 8 0x01902703405868914878b457
private def u18_11_1x0x0x0x1 := Classify.Keys.row 8 0x01902703405868914878b467
private def u18_11_1x0x1 := Classify.Keys.row 6 0x019027034058689478
private def u18_11_1x1 := Classify.Keys.row 5 0x019027034058789
private def u18_11_1x1x0 := Classify.Keys.row 6 0x019027034058789148
private def u18_11_1x1x1 := Classify.Keys.row 6 0x019027034058789468
private def u18_11_2x0 := Classify.Keys.row 5 0x019025034078689
private def u18_11_2x0x0 := Classify.Keys.row 6 0x019025034078689148
private def u18_11_2x0x1 := Classify.Keys.row 6 0x019025034078689458
private def u18_11_12x0 := Classify.Keys.row 5 0x018029035047458
private def u18_11_12x0x0 := Classify.Keys.row 6 0x018029035047458689
private def u18_11_12x0x1 := Classify.Keys.row 6 0x018029035047458789
private def u18_11_12x1 := Classify.Keys.row 5 0x018029035047468
private def u18_11_13x0 := Classify.Keys.row 5 0x018029034057689
private def u18_11_13x0x0 := Classify.Keys.row 6 0x018029034057689458
private def u18_11_13x0x0x0 := Classify.Keys.row 7 0x01802903405768945878b
private def u18_11_13x0x0x0x0 := Classify.Keys.row 8 0x01802903405768945878b247
private def u18_11_13x0x0x0x1 := Classify.Keys.row 8 0x01802903405768945878b467
private def u18_11_13x0x1 := Classify.Keys.row 6 0x018029034057689478
private def u18_11_13x1 := Classify.Keys.row 5 0x018029034057789
private def u18_11_14x0 := Classify.Keys.row 5 0x015029037048124
private def u18_11_14x0x0 := Classify.Keys.row 6 0x015029037048124345
private def u18_11_14x0x1 := Classify.Keys.row 6 0x015029037048124346
private def u18_11_14x1 := Classify.Keys.row 5 0x015029037048134
private def u18_11_14x1x0 := Classify.Keys.row 6 0x015029037048134369
private def u18_11_14x1x1 := Classify.Keys.row 6 0x01502903704813439a
private def u18_11_14x2 := Classify.Keys.row 5 0x015029037048146
private def u18_11_15x0 := Classify.Keys.row 5 0x015027034089124
private def u18_11_15x1 := Classify.Keys.row 5 0x015027034089146
private def u18_11_15x2 := Classify.Keys.row 5 0x015027034089148
private def u18_11_15x2x0 := Classify.Keys.row 6 0x015027034089148245
private def u18_11_15x2x0x0 := Classify.Keys.row 7 0x015027034089148245467
private def u18_11_15x2x0x0x0 := Classify.Keys.row 8 0x015027034089148245467578
private def u18_11_15x2x0x0x1 := Classify.Keys.row 8 0x01502703408914824546778b
private def u18_11_15x2x1 := Classify.Keys.row 6 0x015027034089148246
private def u18_11_19x0 := Classify.Keys.row 5 0x014029037058468
private def u18_11_19x0x0 := Classify.Keys.row 6 0x014029037058468234
private def u18_11_19x0x0x0 := Classify.Keys.row 7 0x014029037058468234457
private def u18_11_19x0x0x0x0 := Classify.Keys.row 8 0x014029037058468234457789
private def u18_11_19x0x0x0x1 := Classify.Keys.row 8 0x01402903705846823445778b
private def u18_11_19x0x1 := Classify.Keys.row 6 0x014029037058468345
private def u18_11_19x0x1x0 := Classify.Keys.row 7 0x014029037058468345247
private def u18_11_19x0x1x0x0 := Classify.Keys.row 8 0x014029037058468345247789
private def u18_11_19x0x1x0x1 := Classify.Keys.row 8 0x01402903705846834524778b
private def u18_11_19x1 := Classify.Keys.row 5 0x014029037058478
private def u18_11_19x1x0 := Classify.Keys.row 6 0x014029037058478189
private def u18_11_19x1x1 := Classify.Keys.row 6 0x014029037058478689
private def u18_11_20x0 := Classify.Keys.row 5 0x014027035089458
private def u18_11_20x1 := Classify.Keys.row 5 0x014027035089468
private def u18_11_20x1x0 := Classify.Keys.row 6 0x014027035089468234
private def u18_11_20x1x1 := Classify.Keys.row 6 0x014027035089468245
private def u18_11_20x2 := Classify.Keys.row 5 0x014027035089478
private def u18_11_20x2x0 := Classify.Keys.row 6 0x014027035089478234
private def u18_11_20x2x1 := Classify.Keys.row 6 0x014027035089478346
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_11_0x0 : Remainder graph18_11.1 u18_11_0x0 18 reps18_11 :=
    close reps18_11 [x17,x47,x56,x27,x35,x57,x13,x22,x30,x38,x39,x11,x12,x14,x15,x19,x21,x23,x24,x28,x32,x33,x36,x45,x46,x49,x51,x58] [946144444359890400097436541124857, 946144444359890400097436541124856, 946144444359890400097436541124855, 946144444359890400097436541124854, 946144444359890400097436541124851, 946144444359890400097436541124853, 946144444359890400097436541124852, 946144444359890400097436541124850, 946144444359890400097436541124959, 946144444359890400097436541124962, 946144444359890400097436541124963, 946144444359890400097436541124958, 946144444359890400097436541124961, 946144444359890400097436541124960] sub18_11 (by decide +kernel)
  private theorem end18_11_0x1x0 : Remainder graph18_11.1 u18_11_0x1x0 18 reps18_11 :=
    close reps18_11 [x62,x27,x35,x63,x13,x11,x12,x19,x20,x38,x40,x22,x30,x46,x23,x49,x50,x33,x58,x59,x21] [946144444359890400097436541124735, 946144444359890400097436541124736, 946144444359890400097436541124744, 946144444359890400097436541124740] sub18_11 (by decide +kernel)
  private theorem end18_11_0x1x1 : Remainder graph18_11.1 u18_11_0x1x1 18 reps18_11 :=
    close reps18_11 [x47,x27,x35,x53,x13,x11,x12,x14,x19,x40,x22,x30,x38,x33,x46,x51,x58,x21,x23,x28,x32,x45,x54] [946144444359890400097436541124737, 946144444359890400097436541124730, 946144444359890400097436541124739, 946144444359890400097436541124745] sub18_11 (by decide +kernel)
  private theorem end18_11_0x1x2 : Remainder graph18_11.1 u18_11_0x1x2 18 reps18_11 :=
    close reps18_11 [x47,x27,x35,x63,x13,x11,x12,x14,x19,x40,x22,x30,x38,x59,x33,x46,x58,x29,x37,x50,x65] [946144444359890400097436541124742, 946144444359890400097436541124732, 946144444359890400097436541124747, 946144444359890400097436541124733, 946144444359890400097436541124738, 946144444359890400097436541124743, 946144444359890400097436541124731, 946144444359890400097436541124746, 946144444359890400097436541124734, 946144444359890400097436541124741] sub18_11 (by decide +kernel)
  private theorem end18_11_0x1 : Remainder graph18_11.1 u18_11_0x1 18 reps18_11 := by
    apply split_at [x17]
    have h : ends graph18_11.1 u18_11_0x1 [x17] = [u18_11_0x1x0,u18_11_0x1x1,u18_11_0x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_0x1x0,List.forall_mem_cons.mpr ⟨end18_11_0x1x1,List.forall_mem_cons.mpr ⟨end18_11_0x1x2,(by simp)⟩⟩⟩
  theorem end18_11_0 : Remainder graph18_11.1 s18_11_0 18 reps18_11 := by
    apply split_at [x60]
    have h : ends graph18_11.1 s18_11_0 [x60] = [u18_11_0x0,u18_11_0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_0x0,List.forall_mem_cons.mpr ⟨end18_11_0x1,(by simp)⟩⟩
  private theorem end18_11_1x0x0x0x0 : Remainder graph18_11.1 u18_11_1x0x0x0x0 18 reps18_11 :=
    close reps18_11 [x22,x57,x33,x51,x27,x14,x20,x11,x12,x15,x50,x23,x31,x45,x29,x37,x55] [946144444359890400097436541124872, 946144444359890400097436541124873, 946144444359890400097436541124869, 946144444359890400097436541124871, 946144444359890400097436541124868, 946144444359890400097436541124870, 946144444359890400097436541124862, 946144444359890400097436541124863, 946144444359890400097436541124864, 946144444359890400097436541124866, 946144444359890400097436541124865, 946144444359890400097436541124867] sub18_11 (by decide +kernel)
  private theorem end18_11_1x0x0x0x1 : Remainder graph18_11.1 u18_11_1x0x0x0x1 18 reps18_11 :=
    close reps18_11 [x22,x57,x33,x46,x27,x15,x20,x11,x12,x14,x55,x24,x32,x45,x29,x37,x50] [946144444359890400097436541124884, 946144444359890400097436541124885, 946144444359890400097436541124881, 946144444359890400097436541124883, 946144444359890400097436541124880, 946144444359890400097436541124882, 946144444359890400097436541124874, 946144444359890400097436541124875, 946144444359890400097436541124876, 946144444359890400097436541124878, 946144444359890400097436541124877, 946144444359890400097436541124879] sub18_11 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_11_1x0x0x0 : Remainder graph18_11.1 u18_11_1x0x0x0 18 reps18_11 := by
    apply split_at [x40]
    have h : ends graph18_11.1 u18_11_1x0x0x0 [x40] = [u18_11_1x0x0x0x0,u18_11_1x0x0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_1x0x0x0x0,List.forall_mem_cons.mpr ⟨end18_11_1x0x0x0x1,(by simp)⟩⟩
  private theorem end18_11_1x0x0 : Remainder graph18_11.1 u18_11_1x0x0 18 reps18_11 := by
    apply split_at [x56]
    have h : ends graph18_11.1 u18_11_1x0x0 [x56] = [u18_11_1x0x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_1x0x0x0,(by simp)⟩
  private theorem end18_11_1x0x1 : Remainder graph18_11.1 u18_11_1x0x1 18 reps18_11 :=
    close reps18_11 [x17,x13,x22,x38,x57,x27,x33,x46,x51,x58,x11,x12,x14,x15,x21,x23,x24,x31,x32,x36,x45,x49,x54] [946144444359890400097436541124970, 946144444359890400097436541124972, 946144444359890400097436541124975, 946144444359890400097436541124977, 946144444359890400097436541124969, 946144444359890400097436541124971, 946144444359890400097436541124974, 946144444359890400097436541124979, 946144444359890400097436541124968, 946144444359890400097436541124973, 946144444359890400097436541124976, 946144444359890400097436541124978] sub18_11 (by decide +kernel)
  private theorem end18_11_1x0 : Remainder graph18_11.1 u18_11_1x0 18 reps18_11 := by
    apply split_at [x41]
    have h : ends graph18_11.1 u18_11_1x0 [x41] = [u18_11_1x0x0,u18_11_1x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_1x0x0,List.forall_mem_cons.mpr ⟨end18_11_1x0x1,(by simp)⟩⟩
  private theorem end18_11_1x1x0 : Remainder graph18_11.1 u18_11_1x1x0 18 reps18_11 :=
    close reps18_11 [x62,x40,x22,x27,x35,x63,x11,x12,x14,x19,x20,x33,x46,x58,x59,x21,x23,x28,x29,x31,x49] [946144444359890400097436541124795, 946144444359890400097436541124794, 946144444359890400097436541124797, 946144444359890400097436541124796, 946144444359890400097436541124803, 946144444359890400097436541124800, 946144444359890400097436541124802, 946144444359890400097436541124799, 946144444359890400097436541124801, 946144444359890400097436541124798] sub18_11 (by decide +kernel)
  private theorem end18_11_1x1x1 : Remainder graph18_11.1 u18_11_1x1x1 18 reps18_11 :=
    close reps18_11 [x17,x40,x13,x27,x35,x53,x33,x51,x58,x12,x14,x15,x21,x23,x24,x28,x31,x45,x49] [946144444359890400097436541124773, 946144444359890400097436541124775, 946144444359890400097436541124772, 946144444359890400097436541124776, 946144444359890400097436541124774, 946144444359890400097436541124777] sub18_11 (by decide +kernel)
  private theorem end18_11_1x1 : Remainder graph18_11.1 u18_11_1x1 18 reps18_11 := by
    apply split_at [x41]
    have h : ends graph18_11.1 u18_11_1x1 [x41] = [u18_11_1x1x0,u18_11_1x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_1x1x0,List.forall_mem_cons.mpr ⟨end18_11_1x1x1,(by simp)⟩⟩
  theorem end18_11_1 : Remainder graph18_11.1 s18_11_1 18 reps18_11 := by
    apply split_at [x60]
    have h : ends graph18_11.1 s18_11_1 [x60] = [u18_11_1x0,u18_11_1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_1x0,List.forall_mem_cons.mpr ⟨end18_11_1x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_11_2x0x0 : Remainder graph18_11.1 u18_11_2x0x0 18 reps18_11 :=
    close reps18_11 [x47,x22,x38,x27,x35,x57,x11,x12,x14,x15,x19,x21,x24,x25,x28,x31,x32,x33,x36,x45,x46,x51,x54,x58] [946144444342181525786675308659005, 946144444342181525786675308659006, 946144444342181525786675308659009, 946144444342181525786675308659004, 946144444342181525786675308659008, 946144444342181525786675308659007, 946144444342181525786675308659001, 946144444342181525786675308659000, 946144444342181525786675308659003, 946144444342181525786675308659002] sub18_11 (by decide +kernel)
  private theorem end18_11_2x0x1 : Remainder graph18_11.1 u18_11_2x0x1 18 reps18_11 :=
    close reps18_11 [x17,x13,x22,x39,x27,x35,x57,x14,x31,x45,x46,x49,x11,x12,x15,x21,x24,x25,x28,x32,x33,x36,x51,x54,x58] [946144444342181525786675308659034, 946144444342181525786675308659033, 946144444342181525786675308659037, 946144444342181525786675308659032, 946144444342181525786675308659035, 946144444342181525786675308659036, 946144444342181525786675308659031, 946144444342181525786675308659030, 946144444342181525786675308659029, 946144444342181525786675308659028] sub18_11 (by decide +kernel)
  private theorem end18_11_2x0 : Remainder graph18_11.1 u18_11_2x0 18 reps18_11 := by
    apply split_at [x41]
    have h : ends graph18_11.1 u18_11_2x0 [x41] = [u18_11_2x0x0,u18_11_2x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_2x0x0,List.forall_mem_cons.mpr ⟨end18_11_2x0x1,(by simp)⟩⟩
  theorem end18_11_2 : Remainder graph18_11.1 s18_11_2 18 reps18_11 := by
    apply split_at [x60]
    have h : ends graph18_11.1 s18_11_2 [x60] = [u18_11_2x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_2x0,(by simp)⟩
  theorem end18_11_3 : Remainder graph18_11.1 s18_11_3 18 reps18_11 :=
    close reps18_11 [x12,x11,x14,x17,x23,x27,x24,x28,x33,x35,x32,x47,x45,x49,x56,x57,x51,x58,x60,x52] [946144444359890400097436541124769, 946144444359890400097436541124848, 946144444359890400097436541124768, 946144444359890400097436541124763] sub18_11 (by decide +kernel)
  theorem end18_11_4 : Remainder graph18_11.1 s18_11_4 18 reps18_11 :=
    close reps18_11 [x12,x11,x17,x23,x27,x31,x33,x47] [] sub18_11 (by decide +kernel)
  theorem end18_11_5 : Remainder graph18_11.1 s18_11_5 18 reps18_11 :=
    close reps18_11 [x27,x11,x14,x17,x15,x19,x23,x24,x28,x31,x33,x35,x32,x47,x56,x57,x51,x58,x60,x52] [946144444359890400097436541124762, 946144444359890400097436541124770, 946144444359890400097436541124849, 946144444359890400097436541124771] sub18_11 (by decide +kernel)
  theorem end18_11_6 : Remainder graph18_11.1 s18_11_6 18 reps18_11 :=
    close reps18_11 [x56,x11,x14,x17,x15,x19,x25,x27,x24,x28,x31,x33,x35,x32,x36,x47,x45,x49,x52,x54] [946144444342181525786675308658847, 946144444342181525786675308658846, 946144444359890400097436541124764, 946144444359890400097436541124765] sub18_11 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_11_7 : Remainder graph18_11.1 s18_11_7 18 reps18_11 :=
    close reps18_11 [x60,x52,x56,x11,x12,x14,x15,x19,x23,x27,x25,x28,x35,x32,x33,x36,x45,x46,x49,x51,x54] [946144444342181525786675308658938, 946144444342181525786675308658939, 946144444359890400097436541124860, 946144444359890400097436541124861, 946144444342181525786675308658884, 946144444359890400097436541124805] sub18_11 (by decide +kernel)
  theorem end18_11_8 : Remainder graph18_11.1 s18_11_8 18 reps18_11 :=
    close reps18_11 [x17,x60,x11,x14,x27,x25,x31,x35,x32,x33,x36,x45,x46,x49,x51,x54] [946144444342181525786675308658870, 946144444342181525786675308658871, 946144444342181525786675308658872, 946144444342181525786675308658873] sub18_11 (by decide +kernel)
  theorem end18_11_9 : Remainder graph18_11.1 s18_11_9 18 reps18_11 :=
    close reps18_11 [x60,x47,x11,x12,x14,x15,x19,x27,x23,x24,x33,x35,x31,x36,x46,x51,x58] [946144444359890400097436541124930, 946144444359890400097436541124931] sub18_11 (by decide +kernel)
  theorem end18_11_10 : Remainder graph18_11.1 s18_11_10 18 reps18_11 :=
    close reps18_11 [x60] [] sub18_11 (by decide +kernel)
  theorem end18_11_11 : Remainder graph18_11.1 s18_11_11 18 reps18_11 :=
    close reps18_11 [x41,x13,x22,x30,x60,x47,x18,x35,x57,x11,x14,x19,x20,x21,x23,x25,x28,x29,x31,x36,x37,x46,x58,x59] [946144444342181525786675308658911, 946144444342181525786675308658908, 946144444342181525786675308658909, 946144444342181525786675308658910, 946144444342181525786675308659025, 946144444342181525786675308659027, 946144444342181525786675308659026, 946144444342181525786675308659024] sub18_11 (by decide +kernel)
  private theorem end18_11_12x0x0 : Remainder graph18_11.1 u18_11_12x0x0 18 reps18_11 :=
    close reps18_11 [x56,x13,x22,x30,x18,x35,x57,x14,x23,x45,x46,x49,x11,x12,x15,x19,x21,x24,x25,x28,x32,x36,x51,x54] [946144444342181525786675308658973, 946144444342181525786675308658972, 946144444342181525786675308658966, 946144444342181525786675308658969, 946144444342181525786675308658971, 946144444342181525786675308658967, 946144444342181525786675308658974, 946144444342181525786675308658975, 946144444342181525786675308658970, 946144444342181525786675308658968] sub18_11 (by decide +kernel)
  private theorem end18_11_12x0x1 : Remainder graph18_11.1 u18_11_12x0x1 18 reps18_11 :=
    close reps18_11 [x62,x13,x22,x30,x18,x35,x63,x46,x14,x23,x49,x50,x25,x33,x58,x59,x11,x12,x19,x20,x21,x28,x36] [946144444342181525786675308658891, 946144444342181525786675308658890, 946144444342181525786675308658892, 946144444342181525786675308658893, 946144444342181525786675308658896, 946144444342181525786675308658897, 946144444342181525786675308658895, 946144444342181525786675308658894, 946144444342181525786675308658889, 946144444342181525786675308658888, 946144444342181525786675308658887, 946144444342181525786675308658886] sub18_11 (by decide +kernel)
  private theorem end18_11_12x0 : Remainder graph18_11.1 u18_11_12x0 18 reps18_11 := by
    apply split_at [x60]
    have h : ends graph18_11.1 u18_11_12x0 [x60] = [u18_11_12x0x0,u18_11_12x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_12x0x0,List.forall_mem_cons.mpr ⟨end18_11_12x0x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_11_12x1 : Remainder graph18_11.1 u18_11_12x1 18 reps18_11 :=
    close reps18_11 [x60,x13,x22,x30,x47,x18,x35,x53,x11,x12,x14,x15,x19,x21,x23,x24,x25,x28,x32,x33,x36,x45,x46,x51,x54,x58] [946144444342181525786675308658919, 946144444342181525786675308658918, 946144444342181525786675308658920, 946144444342181525786675308658921, 946144444342181525786675308658917, 946144444342181525786675308658913, 946144444342181525786675308658914, 946144444342181525786675308658912, 946144444342181525786675308658915, 946144444342181525786675308658916] sub18_11 (by decide +kernel)
  theorem end18_11_12 : Remainder graph18_11.1 s18_11_12 18 reps18_11 := by
    apply split_at [x41]
    have h : ends graph18_11.1 s18_11_12 [x41] = [u18_11_12x0,u18_11_12x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_12x0,List.forall_mem_cons.mpr ⟨end18_11_12x1,(by simp)⟩⟩
  private theorem end18_11_13x0x0x0x0 : Remainder graph18_11.1 u18_11_13x0x0x0x0 18 reps18_11 :=
    close reps18_11 [x13,x57,x33,x51,x18,x23,x29,x11,x21,x24,x50,x14,x31,x45,x20,x37,x55] [946144444342181525786675308658985, 946144444342181525786675308658983, 946144444342181525786675308658987, 946144444342181525786675308658986, 946144444342181525786675308658982, 946144444342181525786675308658984, 946144444342181525786675308658981, 946144444342181525786675308658979, 946144444342181525786675308658976, 946144444342181525786675308658977, 946144444342181525786675308658978, 946144444342181525786675308658980] sub18_11 (by decide +kernel)
  private theorem end18_11_13x0x0x0x1 : Remainder graph18_11.1 u18_11_13x0x0x0x1 18 reps18_11 :=
    close reps18_11 [x13,x57,x25,x18,x45,x50,x14,x23,x31,x55,x15,x24,x32,x20,x29,x37] [946144444342181525786675308658997, 946144444342181525786675308658995, 946144444342181525786675308658999, 946144444342181525786675308658998, 946144444342181525786675308658994, 946144444342181525786675308658996, 946144444342181525786675308658991, 946144444342181525786675308658993, 946144444342181525786675308658990, 946144444342181525786675308658992, 946144444342181525786675308658988, 946144444342181525786675308658989] sub18_11 (by decide +kernel)
  private theorem end18_11_13x0x0x0 : Remainder graph18_11.1 u18_11_13x0x0x0 18 reps18_11 := by
    apply split_at [x40]
    have h : ends graph18_11.1 u18_11_13x0x0x0 [x40] = [u18_11_13x0x0x0x0,u18_11_13x0x0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_13x0x0x0x0,List.forall_mem_cons.mpr ⟨end18_11_13x0x0x0x1,(by simp)⟩⟩
  private theorem end18_11_13x0x0 : Remainder graph18_11.1 u18_11_13x0x0 18 reps18_11 := by
    apply split_at [x56]
    have h : ends graph18_11.1 u18_11_13x0x0 [x56] = [u18_11_13x0x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_13x0x0x0,(by simp)⟩
  private theorem end18_11_13x0x1 : Remainder graph18_11.1 u18_11_13x0x1 18 reps18_11 :=
    close reps18_11 [x47,x13,x22,x38,x57,x18,x25,x33,x51,x58,x11,x12,x14,x15,x21,x23,x24,x28,x31,x32,x36,x45,x54] [946144444342181525786675308659013, 946144444342181525786675308659016, 946144444342181525786675308659022, 946144444342181525786675308659021, 946144444342181525786675308659014, 946144444342181525786675308659017, 946144444342181525786675308659019, 946144444342181525786675308659020, 946144444342181525786675308659012, 946144444342181525786675308659015, 946144444342181525786675308659018, 946144444342181525786675308659023] sub18_11 (by decide +kernel)
  private theorem end18_11_13x0 : Remainder graph18_11.1 u18_11_13x0 18 reps18_11 := by
    apply split_at [x41]
    have h : ends graph18_11.1 u18_11_13x0 [x41] = [u18_11_13x0x0,u18_11_13x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_13x0x0,List.forall_mem_cons.mpr ⟨end18_11_13x0x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_11_13x1 : Remainder graph18_11.1 u18_11_13x1 18 reps18_11 :=
    close reps18_11 [x41,x47,x62,x18,x35,x63,x40,x13,x25,x33,x58,x59,x11,x12,x14,x19,x20,x21,x23,x28,x29,x31,x49] [946144444342181525786675308658899, 946144444342181525786675308658898, 946144444342181525786675308658907, 946144444342181525786675308658905, 946144444342181525786675308658902, 946144444342181525786675308658906, 946144444342181525786675308658900, 946144444342181525786675308658901, 946144444342181525786675308658903, 946144444342181525786675308658904, 946144444342181525786675308658923, 946144444342181525786675308658925, 946144444342181525786675308658922, 946144444342181525786675308658926, 946144444342181525786675308658924, 946144444342181525786675308658927] sub18_11 (by decide +kernel)
  theorem end18_11_13 : Remainder graph18_11.1 s18_11_13 18 reps18_11 := by
    apply split_at [x60]
    have h : ends graph18_11.1 s18_11_13 [x60] = [u18_11_13x0,u18_11_13x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_13x0,List.forall_mem_cons.mpr ⟨end18_11_13x1,(by simp)⟩⟩
  private theorem end18_11_14x0x0 : Remainder graph18_11.1 u18_11_14x0x0 18 reps18_11 :=
    close reps18_11 [x40,x12,x17,x18,x19,x20,x21,x23,x25,x28,x29,x35,x36,x37,x47,x46,x49,x50,x60,x56,x62,x57,x63,x58,x65] [946144444342181525786675308658841, 946144444342181525786675308659046, 946144444342181525786675308659047, 946144444342181525786675308659077, 946144444342181525786675308658840, 946144444342181525786675308658839, 946144444342181525786675308659078, 946144444342181525786675308659076] sub18_11 (by decide +kernel)
  private theorem end18_11_14x0x1 : Remainder graph18_11.1 u18_11_14x0x1 18 reps18_11 :=
    close reps18_11 [x38,x12,x17,x18,x15,x19,x21,x23,x24,x25,x28,x35,x31,x36,x60,x47,x52,x56,x53,x49,x51] [946144444342181525786675308658838, 946144444342181525786675308659070] sub18_11 (by decide +kernel)
  private theorem end18_11_14x0 : Remainder graph18_11.1 u18_11_14x0 18 reps18_11 := by
    apply split_at [x30]
    have h : ends graph18_11.1 u18_11_14x0 [x30] = [u18_11_14x0x0,u18_11_14x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_14x0x0,List.forall_mem_cons.mpr ⟨end18_11_14x0x1,(by simp)⟩⟩
  private theorem end18_11_14x1x0 : Remainder graph18_11.1 u18_11_14x1x0 18 reps18_11 :=
    close reps18_11 [x18,x21,x31,x36,x22,x38,x39,x60,x57,x17,x11,x15,x19,x47,x52,x56,x23,x24,x25,x45,x46,x51,x54] [946144444342181525786675308659075, 946144444342181525786675308659079, 946144444342181525786675308658837, 946144444342181525786675308658836, 946144444342181525786675308658835, 946144444342181525786675308658833] sub18_11 (by decide +kernel)
  private theorem end18_11_14x1x1 : Remainder graph18_11.1 u18_11_14x1x1 18 reps18_11 :=
    close reps18_11 [x18,x21,x31,x37,x22,x38,x40,x60,x57,x17,x19,x11,x20,x47,x56,x62,x28,x49,x58,x65,x25] [946144444342181525786675308658832, 946144444342181525786675308658834, 946144444342181525786675308659071, 946144444342181525786675308659067] sub18_11 (by decide +kernel)
  private theorem end18_11_14x1 : Remainder graph18_11.1 u18_11_14x1 18 reps18_11 := by
    apply split_at [x35]
    have h : ends graph18_11.1 u18_11_14x1 [x35] = [u18_11_14x1x0,u18_11_14x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_14x1x0,List.forall_mem_cons.mpr ⟨end18_11_14x1x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_11_14x2 : Remainder graph18_11.1 u18_11_14x2 18 reps18_11 :=
    close reps18_11 [x30,x22,x38,x17,x18,x11,x12,x19,x60,x47,x52,x56,x35,x53,x57,x21,x23,x24,x25,x28,x31,x32,x36,x45,x46,x49,x51,x54,x58] [946144444342181525786675308659072, 946144444342181525786675308659074, 946144444342181525786675308659073, 946144444342181525786675308658831, 946144444342181525786675308659069, 946144444342181525786675308659068, 946144444342181525786675308659066, 946144444342181525786675308659044, 946144444342181525786675308659045, 946144444342181525786675308658828, 946144444342181525786675308658830, 946144444342181525786675308658829] sub18_11 (by decide +kernel)
  theorem end18_11_14 : Remainder graph18_11.1 s18_11_14 18 reps18_11 := by
    apply split_at [x13]
    have h : ends graph18_11.1 s18_11_14 [x13] = [u18_11_14x0,u18_11_14x1,u18_11_14x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_14x0,List.forall_mem_cons.mpr ⟨end18_11_14x1,List.forall_mem_cons.mpr ⟨end18_11_14x2,(by simp)⟩⟩⟩
  private theorem end18_11_15x0 : Remainder graph18_11.1 u18_11_15x0 18 reps18_11 :=
    close reps18_11 [x17,x41,x38,x40,x18,x12,x19,x27,x21,x23,x28,x29,x47,x56,x35,x57,x31,x33,x36,x37,x46,x49,x50,x58,x59,x65] [946144444359890400097436541124628, 946144444359890400097436541124629, 946144444359890400097436541124636, 946144444359890400097436541124637, 946144444359890400097436541124645, 946144444359890400097436541124647, 946144444359890400097436541124644, 946144444359890400097436541124646] sub18_11 (by decide +kernel)
  private theorem end18_11_15x1 : Remainder graph18_11.1 u18_11_15x1 18 reps18_11 :=
    close reps18_11 [x22,x41,x17,x18,x11,x12,x47,x27,x35,x53,x57,x21,x24,x28,x31,x32,x46,x49,x51,x54] [946144444359890400097436541124639, 946144444359890400097436541124640, 946144444359890400097436541124638, 946144444359890400097436541124642, 946144444359890400097436541124643, 946144444359890400097436541124641] sub18_11 (by decide +kernel)
  private theorem end18_11_15x2x0x0x0 : Remainder graph18_11.1 u18_11_15x2x0x0x0 18 reps18_11 :=
    close reps18_11 [x52,x31,x45,x49,x57,x33,x58,x11,x18,x12,x15,x19,x27,x21,x24] [946144444359890400097436541124621, 946144444359890400097436541124620, 946144444359890400097436541124618, 946144444359890400097436541124619] sub18_11 (by decide +kernel)
  private theorem end18_11_15x2x0x0x1 : Remainder graph18_11.1 u18_11_15x2x0x0x1 18 reps18_11 :=
    close reps18_11 [x47,x46,x57,x11,x18,x20,x12,x15,x27,x29,x21,x24,x50,x35,x53,x37,x55,x32] [946144444359890400097436541124626, 946144444359890400097436541124627, 946144444359890400097436541124625, 946144444359890400097436541124623, 946144444359890400097436541124624, 946144444359890400097436541124622, 946144444359890400097436541124633, 946144444359890400097436541124632, 946144444359890400097436541124630, 946144444359890400097436541124635, 946144444359890400097436541124631, 946144444359890400097436541124634] sub18_11 (by decide +kernel)
  private theorem end18_11_15x2x0x0 : Remainder graph18_11.1 u18_11_15x2x0x0 18 reps18_11 := by
    apply split_at [x56]
    have h : ends graph18_11.1 u18_11_15x2x0x0 [x56] = [u18_11_15x2x0x0x0,u18_11_15x2x0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_15x2x0x0x0,List.forall_mem_cons.mpr ⟨end18_11_15x2x0x0x1,(by simp)⟩⟩
  private theorem end18_11_15x2x0 : Remainder graph18_11.1 u18_11_15x2x0 18 reps18_11 := by
    apply split_at [x40]
    have h : ends graph18_11.1 u18_11_15x2x0 [x40] = [u18_11_15x2x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_15x2x0x0,(by simp)⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_11_15x2x1 : Remainder graph18_11.1 u18_11_15x2x1 18 reps18_11 :=
    close reps18_11 [x38,x47,x52,x56,x11,x18,x12,x15,x19,x27,x21,x23,x28,x35,x53,x57,x31,x32,x33,x45,x49,x51,x54,x58] [946144444359890400097436541124615, 946144444359890400097436541124613, 946144444359890400097436541124616, 946144444359890400097436541124612, 946144444359890400097436541124614, 946144444359890400097436541124617, 946144444359890400097436541124610, 946144444359890400097436541124609, 946144444359890400097436541124611, 946144444359890400097436541124608] sub18_11 (by decide +kernel)
  private theorem end18_11_15x2 : Remainder graph18_11.1 u18_11_15x2 18 reps18_11 := by
    apply split_at [x22]
    have h : ends graph18_11.1 u18_11_15x2 [x22] = [u18_11_15x2x0,u18_11_15x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_15x2x0,List.forall_mem_cons.mpr ⟨end18_11_15x2x1,(by simp)⟩⟩
  theorem end18_11_15 : Remainder graph18_11.1 s18_11_15 18 reps18_11 := by
    apply split_at [x13]
    have h : ends graph18_11.1 s18_11_15 [x13] = [u18_11_15x0,u18_11_15x1,u18_11_15x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_15x0,List.forall_mem_cons.mpr ⟨end18_11_15x1,List.forall_mem_cons.mpr ⟨end18_11_15x2,(by simp)⟩⟩⟩
  theorem end18_11_16 : Remainder graph18_11.1 s18_11_16 18 reps18_11 :=
    close reps18_11 [x47,x52,x56,x11,x12,x18,x15,x19,x23,x27,x25,x28,x35,x32,x33,x36,x45,x46,x49,x53,x57,x51,x54,x58] [946144444342181525786675308658806, 946144444342181525786675308658807, 946144444359890400097436541124729, 946144444359890400097436541124728, 946144444359890400097436541124715, 946144444342181525786675308658794, 946144444359890400097436541124721, 946144444359890400097436541124720] sub18_11 (by decide +kernel)
  theorem end18_11_17 : Remainder graph18_11.1 s18_11_17 18 reps18_11 :=
    close reps18_11 [x17,x52,x56,x11,x18,x15,x19,x23,x27,x25,x28,x31,x35,x32,x33,x36,x45,x46,x49,x53,x57,x51,x54,x58] [946144444342181525786675308658803, 946144444342181525786675308658804, 946144444342181525786675308658805, 946144444359890400097436541124722, 946144444359890400097436541124716, 946144444342181525786675308658798, 946144444359890400097436541124717, 946144444342181525786675308658799] sub18_11 (by decide +kernel)
  theorem end18_11_18 : Remainder graph18_11.1 s18_11_18 18 reps18_11 :=
    close reps18_11 [x17,x47,x11,x18,x15,x27,x24,x25,x28,x31,x35,x32,x33,x36,x45,x49,x53,x57,x51,x58] [946144444359890400097436541124709, 946144444359890400097436541124708, 946144444359890400097436541124710, 946144444359890400097436541124711, 946144444359890400097436541124712, 946144444342181525786675308658793] sub18_11 (by decide +kernel)
  private theorem end18_11_19x0x0x0x0 : Remainder graph18_11.1 u18_11_19x0x0x0x0 18 reps18_11 :=
    close reps18_11 [x17,x25,x51,x58,x35,x18,x53,x23,x11,x24,x28,x31,x12,x32,x36,x14,x45,x49] [946144444342181525786675308658865, 946144444342181525786675308658864, 946144444342181525786675308658866, 946144444342181525786675308658867, 946144444342181525786675308658869, 946144444342181525786675308658868] sub18_11 (by decide +kernel)
  private theorem end18_11_19x0x0x0x1 : Remainder graph18_11.1 u18_11_19x0x0x0x1 18 reps18_11 :=
    close reps18_11 [x60,x25,x57,x23,x29,x11,x31,x35,x37,x12,x50,x14,x45,x20,x55,x15] [946144444342181525786675308659104, 946144444342181525786675308659106, 946144444342181525786675308659102, 946144444342181525786675308659107, 946144444342181525786675308659103, 946144444342181525786675308659105, 946144444342181525786675308659108, 946144444342181525786675308659113, 946144444342181525786675308659110, 946144444342181525786675308659112, 946144444342181525786675308659111, 946144444342181525786675308659109] sub18_11 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_11_19x0x0x0 : Remainder graph18_11.1 u18_11_19x0x0x0 18 reps18_11 := by
    apply split_at [x56]
    have h : ends graph18_11.1 u18_11_19x0x0x0 [x56] = [u18_11_19x0x0x0x0,u18_11_19x0x0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_19x0x0x0x0,List.forall_mem_cons.mpr ⟨end18_11_19x0x0x0x1,(by simp)⟩⟩
  private theorem end18_11_19x0x0 : Remainder graph18_11.1 u18_11_19x0x0 18 reps18_11 := by
    apply split_at [x38]
    have h : ends graph18_11.1 u18_11_19x0x0 [x38] = [u18_11_19x0x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_19x0x0x0,(by simp)⟩
  private theorem end18_11_19x0x1x0x0 : Remainder graph18_11.1 u18_11_19x0x1x0x0 18 reps18_11 :=
    close reps18_11 [x17,x46,x51,x58,x35,x18,x53,x21,x23,x11,x24,x28,x12,x32,x36,x14] [946144444342181525786675308658859, 946144444342181525786675308658858, 946144444342181525786675308658860, 946144444342181525786675308658861, 946144444342181525786675308658863, 946144444342181525786675308658862] sub18_11 (by decide +kernel)
  private theorem end18_11_19x0x1x0x1 : Remainder graph18_11.1 u18_11_19x0x1x0x1 18 reps18_11 :=
    close reps18_11 [x60,x46,x57,x21,x23,x29,x11,x24,x35,x37,x12,x50,x14,x20,x55,x15] [946144444342181525786675308659090, 946144444342181525786675308659091, 946144444342181525786675308659092, 946144444342181525786675308659093, 946144444342181525786675308659094, 946144444342181525786675308659095, 946144444342181525786675308659098, 946144444342181525786675308659099, 946144444342181525786675308659096, 946144444342181525786675308659097, 946144444342181525786675308659101, 946144444342181525786675308659100] sub18_11 (by decide +kernel)
  private theorem end18_11_19x0x1x0 : Remainder graph18_11.1 u18_11_19x0x1x0 18 reps18_11 := by
    apply split_at [x56]
    have h : ends graph18_11.1 u18_11_19x0x1x0 [x56] = [u18_11_19x0x1x0x0,u18_11_19x0x1x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_19x0x1x0x0,List.forall_mem_cons.mpr ⟨end18_11_19x0x1x0x1,(by simp)⟩⟩
  private theorem end18_11_19x0x1 : Remainder graph18_11.1 u18_11_19x0x1 18 reps18_11 := by
    apply split_at [x22]
    have h : ends graph18_11.1 u18_11_19x0x1 [x22] = [u18_11_19x0x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_19x0x1x0,(by simp)⟩
  private theorem end18_11_19x0 : Remainder graph18_11.1 u18_11_19x0 18 reps18_11 := by
    apply split_at [x30]
    have h : ends graph18_11.1 u18_11_19x0 [x30] = [u18_11_19x0x0,u18_11_19x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_19x0x0,List.forall_mem_cons.mpr ⟨end18_11_19x0x1,(by simp)⟩⟩
  private theorem end18_11_19x1x0 : Remainder graph18_11.1 u18_11_19x1x0 18 reps18_11 :=
    close reps18_11 [x62,x22,x30,x38,x57,x35,x11,x12,x14,x19,x20,x25,x46,x58,x59,x21,x23,x28,x29,x31,x36,x49] [946144444342181525786675308659084, 946144444342181525786675308659080, 946144444342181525786675308659087, 946144444342181525786675308659086, 946144444342181525786675308659085, 946144444342181525786675308659083, 946144444342181525786675308659082, 946144444342181525786675308659081, 946144444342181525786675308659088, 946144444342181525786675308659089] sub18_11 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_11_19x1x1 : Remainder graph18_11.1 u18_11_19x1x1 18 reps18_11 :=
    close reps18_11 [x17,x22,x30,x38,x57,x18,x25,x46,x51,x11,x14,x15,x21,x28,x31,x32,x49,x54] [946144444342181525786675308659060, 946144444342181525786675308659062, 946144444342181525786675308659063, 946144444342181525786675308659065, 946144444342181525786675308659061, 946144444342181525786675308659064] sub18_11 (by decide +kernel)
  private theorem end18_11_19x1 : Remainder graph18_11.1 u18_11_19x1 18 reps18_11 := by
    apply split_at [x60]
    have h : ends graph18_11.1 u18_11_19x1 [x60] = [u18_11_19x1x0,u18_11_19x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_19x1x0,List.forall_mem_cons.mpr ⟨end18_11_19x1x1,(by simp)⟩⟩
  theorem end18_11_19 : Remainder graph18_11.1 s18_11_19 18 reps18_11 := by
    apply split_at [x41]
    have h : ends graph18_11.1 s18_11_19 [x41] = [u18_11_19x0,u18_11_19x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_19x0,List.forall_mem_cons.mpr ⟨end18_11_19x1,(by simp)⟩⟩
  private theorem end18_11_20x0 : Remainder graph18_11.1 u18_11_20x0 18 reps18_11 :=
    close reps18_11 [x22,x30,x40,x17,x56,x14,x23,x46,x49,x50,x18,x27,x35,x57,x63,x12,x19,x21,x28,x36,x37,x65] [946144444359890400097436541124650, 946144444359890400097436541124651, 946144444359890400097436541124665, 946144444359890400097436541124664, 946144444359890400097436541124682, 946144444359890400097436541124683, 946144444359890400097436541124684, 946144444359890400097436541124685] sub18_11 (by decide +kernel)
  private theorem end18_11_20x1x0 : Remainder graph18_11.1 u18_11_20x1x0 18 reps18_11 :=
    close reps18_11 [x38,x17,x47,x56,x27,x11,x23,x24,x28,x35,x12,x32,x33,x36,x18,x53,x57,x15,x19,x45,x49,x51] [946144444359890400097436541124687, 946144444359890400097436541124686, 946144444359890400097436541124648, 946144444359890400097436541124667, 946144444359890400097436541124666, 946144444359890400097436541124649] sub18_11 (by decide +kernel)
  private theorem end18_11_20x1x1 : Remainder graph18_11.1 u18_11_20x1x1 18 reps18_11 :=
    close reps18_11 [x30,x47,x17,x56,x27,x11,x21,x24,x28,x14,x45,x46,x49,x18,x35,x53,x57,x12,x15,x19,x32,x36,x51,x58] [946144444359890400097436541124658, 946144444359890400097436541124678, 946144444359890400097436541124679, 946144444359890400097436541124663, 946144444359890400097436541124660, 946144444359890400097436541124675, 946144444359890400097436541124674, 946144444359890400097436541124662, 946144444359890400097436541124677, 946144444359890400097436541124676, 946144444359890400097436541124661, 946144444359890400097436541124659, 946144444359890400097436541124681, 946144444359890400097436541124657, 946144444359890400097436541124680, 946144444359890400097436541124656] sub18_11 (by decide +kernel)
  private theorem end18_11_20x1 : Remainder graph18_11.1 u18_11_20x1 18 reps18_11 := by
    apply split_at [x22]
    have h : ends graph18_11.1 u18_11_20x1 [x22] = [u18_11_20x1x0,u18_11_20x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_20x1x0,List.forall_mem_cons.mpr ⟨end18_11_20x1x1,(by simp)⟩⟩
  private theorem end18_11_20x2x0 : Remainder graph18_11.1 u18_11_20x2x0 18 reps18_11 :=
    close reps18_11 [x38,x17,x47,x62,x27,x11,x23,x28,x29,x33,x35,x12,x36,x37,x57,x46,x58,x59,x18,x19] [946144444359890400097436541124673, 946144444359890400097436541124688, 946144444359890400097436541124653, 946144444359890400097436541124672, 946144444359890400097436541124652, 946144444359890400097436541124671] sub18_11 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_11_20x2x1 : Remainder graph18_11.1 u18_11_20x2x1 18 reps18_11 :=
    close reps18_11 [x22,x17,x47,x52,x33,x35,x12,x21,x36,x57,x46,x51,x58,x18,x27,x53,x11,x14,x15,x19,x24,x28,x45,x49,x54] [946144444359890400097436541124670, 946144444359890400097436541124668, 946144444359890400097436541124690, 946144444359890400097436541124689, 946144444359890400097436541124654, 946144444359890400097436541124691, 946144444359890400097436541124655, 946144444359890400097436541124669] sub18_11 (by decide +kernel)
  private theorem end18_11_20x2 : Remainder graph18_11.1 u18_11_20x2 18 reps18_11 := by
    apply split_at [x30]
    have h : ends graph18_11.1 u18_11_20x2 [x30] = [u18_11_20x2x0,u18_11_20x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_20x2x0,List.forall_mem_cons.mpr ⟨end18_11_20x2x1,(by simp)⟩⟩
  theorem end18_11_20 : Remainder graph18_11.1 s18_11_20 18 reps18_11 := by
    apply split_at [x41]
    have h : ends graph18_11.1 s18_11_20 [x41] = [u18_11_20x0,u18_11_20x1,u18_11_20x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_11_20x0,List.forall_mem_cons.mpr ⟨end18_11_20x1,List.forall_mem_cons.mpr ⟨end18_11_20x2,(by simp)⟩⟩⟩
  theorem end18_11_21 : Remainder graph18_11.1 s18_11_21 18 reps18_11 :=
    close reps18_11 [x57,x56,x47,x52,x11,x18,x14,x15,x19,x21,x27,x23,x28,x35,x31,x32,x36,x46,x58] [946144444359890400097436541124692, 946144444359890400097436541124693, 946144444359890400097436541124695, 946144444359890400097436541124694] sub18_11 (by decide +kernel)
  theorem end18_11_22 : Remainder graph18_11.1 s18_11_22 18 reps18_11 :=
    close reps18_11 [x56,x47,x52,x11,x18,x14,x15,x19,x27,x23,x24,x28,x33,x35,x31,x32,x36,x57,x46,x58] [946151871981974516236943951659106, 946151871981974516236943951659107, 946144444359890400097436541124700, 946144444359890400097436541124701, 946151871981974516236943951659104, 946151871981974516236943951659105, 946144444359890400097436541124703, 946144444359890400097436541124702] sub18_11 (by decide +kernel)
  theorem end18_11_23 : Remainder graph18_11.1 s18_11_23 18 reps18_11 :=
    close reps18_11 [x17,x56,x18,x14,x15,x19,x21,x27,x23,x24,x28,x35,x31,x32,x36,x57,x46,x51,x58] [946144444359890400097436541124696, 946144444359890400097436541124697, 946151871981974516236943951659099, 946151871981974516236943951659098, 946144444359890400097436541124698, 946144444359890400097436541124699, 946151871981974516236943951659097, 946151871981974516236943951659096] sub18_11 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_11_0 : Remainder graph18_11.1 s18_11_24 18 reps18_11 := by
    apply branch18_11_0
    unfold kids18_11_0
    exact List.forall_mem_cons.mpr ⟨end18_11_3,List.forall_mem_cons.mpr ⟨end18_11_4,List.forall_mem_cons.mpr ⟨end18_11_5,List.forall_mem_cons.mpr ⟨end18_11_6,(by simp)⟩⟩⟩⟩
  private theorem joined18_11_1 : Remainder graph18_11.1 s18_11_25 18 reps18_11 := by
    apply branch18_11_1
    unfold kids18_11_1
    exact List.forall_mem_cons.mpr ⟨end18_11_7,List.forall_mem_cons.mpr ⟨end18_11_8,(by simp)⟩⟩
  private theorem joined18_11_2 : Remainder graph18_11.1 s18_11_26 18 reps18_11 := by
    apply branch18_11_2
    unfold kids18_11_2
    exact List.forall_mem_cons.mpr ⟨end18_11_9,List.forall_mem_cons.mpr ⟨end18_11_10,(by simp)⟩⟩
  private theorem joined18_11_3 : Remainder graph18_11.1 s18_11_27 18 reps18_11 := by
    apply branch18_11_3
    unfold kids18_11_3
    exact List.forall_mem_cons.mpr ⟨end18_11_16,List.forall_mem_cons.mpr ⟨end18_11_17,List.forall_mem_cons.mpr ⟨end18_11_18,(by simp)⟩⟩⟩
  private theorem joined18_11_4 : Remainder graph18_11.1 s18_11_28 18 reps18_11 := by
    apply branch18_11_4
    unfold kids18_11_4
    exact List.forall_mem_cons.mpr ⟨end18_11_21,List.forall_mem_cons.mpr ⟨end18_11_22,List.forall_mem_cons.mpr ⟨end18_11_23,(by simp)⟩⟩⟩
  private theorem joined18_11_5 : Remainder graph18_11.1 s18_11_29 18 reps18_11 := by
    apply branch18_11_5
    unfold kids18_11_5
    exact List.forall_mem_cons.mpr ⟨end18_11_0,List.forall_mem_cons.mpr ⟨end18_11_1,List.forall_mem_cons.mpr ⟨end18_11_2,List.forall_mem_cons.mpr ⟨joined18_11_0,List.forall_mem_cons.mpr ⟨joined18_11_1,List.forall_mem_cons.mpr ⟨joined18_11_2,List.forall_mem_cons.mpr ⟨end18_11_11,List.forall_mem_cons.mpr ⟨end18_11_12,List.forall_mem_cons.mpr ⟨end18_11_13,List.forall_mem_cons.mpr ⟨end18_11_14,List.forall_mem_cons.mpr ⟨end18_11_15,List.forall_mem_cons.mpr ⟨joined18_11_3,List.forall_mem_cons.mpr ⟨end18_11_19,List.forall_mem_cons.mpr ⟨end18_11_20,List.forall_mem_cons.mpr ⟨joined18_11_4,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_11 : Pack.Checked graph18_11.1 18 reps18_11 :=
  Orchard.Stage.finish joined18_11_5
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_11LLLL : passes 18 ((((reps18_11.take 213).take 106).take 53).take 26) = true := by decide +kernel
  private theorem good18_11LLLR : passes 18 ((((reps18_11.take 213).take 106).take 53).drop 26) = true := by decide +kernel
  private theorem good18_11LLL : passes 18 (((reps18_11.take 213).take 106).take 53) = true := divide 26 good18_11LLLL good18_11LLLR
  private theorem good18_11LLRL : passes 18 ((((reps18_11.take 213).take 106).drop 53).take 26) = true := by decide +kernel
  private theorem good18_11LLRR : passes 18 ((((reps18_11.take 213).take 106).drop 53).drop 26) = true := by decide +kernel
  private theorem good18_11LLR : passes 18 (((reps18_11.take 213).take 106).drop 53) = true := divide 26 good18_11LLRL good18_11LLRR
  private theorem good18_11LL : passes 18 ((reps18_11.take 213).take 106) = true := divide 53 good18_11LLL good18_11LLR
  private theorem good18_11LRLL : passes 18 ((((reps18_11.take 213).drop 106).take 53).take 26) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_11LRLR : passes 18 ((((reps18_11.take 213).drop 106).take 53).drop 26) = true := by decide +kernel
  private theorem good18_11LRL : passes 18 (((reps18_11.take 213).drop 106).take 53) = true := divide 26 good18_11LRLL good18_11LRLR
  private theorem good18_11LRRL : passes 18 ((((reps18_11.take 213).drop 106).drop 53).take 27) = true := by decide +kernel
  private theorem good18_11LRRR : passes 18 ((((reps18_11.take 213).drop 106).drop 53).drop 27) = true := by decide +kernel
  private theorem good18_11LRR : passes 18 (((reps18_11.take 213).drop 106).drop 53) = true := divide 27 good18_11LRRL good18_11LRRR
  private theorem good18_11LR : passes 18 ((reps18_11.take 213).drop 106) = true := divide 53 good18_11LRL good18_11LRR
  private theorem good18_11L : passes 18 (reps18_11.take 213) = true := divide 106 good18_11LL good18_11LR
  private theorem good18_11RLLL : passes 18 ((((reps18_11.drop 213).take 106).take 53).take 26) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_11RLLR : passes 18 ((((reps18_11.drop 213).take 106).take 53).drop 26) = true := by decide +kernel
  private theorem good18_11RLL : passes 18 (((reps18_11.drop 213).take 106).take 53) = true := divide 26 good18_11RLLL good18_11RLLR
  private theorem good18_11RLRL : passes 18 ((((reps18_11.drop 213).take 106).drop 53).take 26) = true := by decide +kernel
  private theorem good18_11RLRR : passes 18 ((((reps18_11.drop 213).take 106).drop 53).drop 26) = true := by decide +kernel
  private theorem good18_11RLR : passes 18 (((reps18_11.drop 213).take 106).drop 53) = true := divide 26 good18_11RLRL good18_11RLRR
  private theorem good18_11RL : passes 18 ((reps18_11.drop 213).take 106) = true := divide 53 good18_11RLL good18_11RLR
  private theorem good18_11RRLL : passes 18 ((((reps18_11.drop 213).drop 106).take 53).take 26) = true := by decide +kernel
  private theorem good18_11RRLR : passes 18 ((((reps18_11.drop 213).drop 106).take 53).drop 26) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_11RRL : passes 18 (((reps18_11.drop 213).drop 106).take 53) = true := divide 26 good18_11RRLL good18_11RRLR
  private theorem good18_11RRRL : passes 18 ((((reps18_11.drop 213).drop 106).drop 53).take 27) = true := by decide +kernel
  private theorem good18_11RRRR : passes 18 ((((reps18_11.drop 213).drop 106).drop 53).drop 27) = true := by decide +kernel
  private theorem good18_11RRR : passes 18 (((reps18_11.drop 213).drop 106).drop 53) = true := divide 27 good18_11RRRL good18_11RRRR
  private theorem good18_11RR : passes 18 ((reps18_11.drop 213).drop 106) = true := divide 53 good18_11RRL good18_11RRR
  private theorem good18_11R : passes 18 (reps18_11.drop 213) = true := divide 106 good18_11RL good18_11RR
  private theorem good18_11 : passes 18 reps18_11 = true := divide 213 good18_11L good18_11R
end
theorem valid18_11 : ∀ k ∈ reps18_11, Packing (Keys.row 18 k) := sound good18_11
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_11 : List Nat := []
def set18_11_0 : List Pair := (Classify.Pack.Term.reps18_11.drop 0).zip [.s 0x10312008303010111039000020326008000c40a2008900010010800120048001808ef,.a 0x8901640351012575a26367b9a792a3f23b0139ab39ab1 0x20000123 1 [],.s 0x1400110043002001110a62000205060120044e0a260a040172090406020940010e08c6,.s 0x300050303030100000008002c000401c20800001000160102002c00020302011e00cc,.s 0x3004203050083100901210404020600de014811000604009a0cf0000202c001182082,.s 0x30000100220000200000000000c00800054010000420080010000400812090a001a0185,.s 0x112001003a00082010003030004040600fa000e0c12091001100030080809ea00020568,.s 0x1050301000303000003000200040094090600100002001a091800080128010000e5]
def set18_11_8 : List Pair := (Classify.Pack.Term.reps18_11.drop 8).zip [.s 0x30302a1018202000903002005800012048e0c3408200188008008180130000a09ea,.s 0x1202050082020008210404090401d80008060201000114000400100088000606e3,.s 0x210123030000020003001100001200001a00640006010600d60138101a032201180205,.s 0x300030303000000030100011000300102001c002c000600d2003001000080010209d2,.s 0x2000031003000001000004000400d0000000080124090400041010001a000803cf,.s 0x210087110610220608412a000603100090090c000c0124087e058804020012081c0624,.s 0x300030002000000000004000400d6010000020002000201d400020002011800cf,.s 0x300030002000000000004000400d6010000020002000201d400020002011800cf]
def set18_11_16 : List Pair := (Classify.Pack.Term.reps18_11.drop 16).zip [.s 0x3000000000003000300060002008a000400020000000200c80000010001000065,.s 0x30000002200230403004200120a42001a000803000004008801080c08012209082081,.s 0x12001100a101a105030a03041200020008000800020c20000204c40c080932080000cd,.s 0x50003002200230012090304020306005609040006000400ea04c00c080022010804a0,.a 0x890b14036101257793abb2536692a5f23a01359a359a1 0xa0060000 33 [0xc02034040e800003247,0x100801010002678],.a 0x890b14036101257793abb2356692a3f25a01359a359a1 0x140000123 46 [0x2990c0aa6100c5c10003247,0x48b08002608051800003458,0xa70c03801005d010003678],.s 0x3001100010021000009030002040000080462000e000401ce0128040a0920011401cd,.a 0x890b140361012575a1b3f13909a267a37b62367b367b2 0xa0060000 42 [0x370405020002245,0x2400001478,0x2c20001568]]
def set18_11_24 : List Pair := (Classify.Pack.Term.reps18_11.drop 24).zip [.s 0x2001200010000030a0900001000020002006c000802040046000000080960010000e5,.s 0x70103000303030300001200040196080a00080006005809080010000a00020185,.s 0x2000600220002000a000900100912001a091c0002010200020128080a0362011806c9,.s 0x6000200220200000304100002001609080002000201020820040a0028011401e7,.s 0x2001100020801020000000006000601e000cc0000010005180100000a09e00018020a,.s 0x4000500020101000301830120030200081804000e010401c41028011a0068001405fb,.s 0x800020001028300100053021600400042000c0302050010020014000200d801182464,.s 0x3002200120510060003020014000000100000010200140002000004100544]
def set18_11_32 : List Pair := (Classify.Pack.Term.reps18_11.drop 32).zip [.s 0x300000002000a008203020002000a0162000800880000000800000302000c40ee,.s 0xa0001002203610503010000000c00001000680018000a0112012008020092041c010b,.s 0x40000002001020120001103000900000e1104002201020000002a0a0a03ba01080e81,.s 0xa0001002200630009000a00000c000010006606000212011201200802019001100101,.s 0x5000900000040031205110306050008861000003000100808004800020102051e060a,.s 0x8000901c2000005030100050208000008001005020c0201d40010000a040c02c7,.s 0x8000901c20000058103000100080001420600058a0c0400080010000a050c4605,.a 0x890144037201257793ab916a26b2a3f235013b5a3b5a1 0x400c0000 1 [0x2100a181820003456,0xc0000158b]]
def set18_11_40 : List Pair := (Classify.Pack.Term.reps18_11.drop 40).zip [.s 0x3001000120900031203810a02001200980000001003920400011000020002001a04ca,.s 0x1010002008001800013051000020a08014204020c100302011401180016002000de07eb,.a 0x890b147061012351395a36a7bb2a56fa7902576957692 0x100060123 11 [0x230008160100a015448140200e30e07f8603842812a100430600782000b234,0xc4000e180090800382000c00005458,0x388005438038180150a003840005678],.a 0x890b147061012351395a36b7ab2a57fa6902567956792 0x120020123 1 [0x34b004328031c9018f20091c7028318086c501571002843003508002c1000b234,0x18400120c00602001204001800005458,0x860006140020400060c000820005678],.s 0x50202000b00c30010051100080120011005060608051a0406103801120010019804f8,.s 0x90008008200020000000200020102000e000804080c0801000002050200da02ec,.a 0x8901447052012355617a792b36b29af23a0139ab39ab1 0x60040123 1 [0x850244038303c201810005346,0x8200c1000258b,0x8100c00002678],.s 0x1503110120000501c000020300000008440a1a000a000a09280810000a01000460]
def set18_11_48 : List Pair := (Classify.Pack.Term.reps18_11.drop 48).zip [.s 0x170301001302000022000200120856000a101400280108103001000210000a00dc0404,.a 0x89015470130123556b7a792363b29af26a0169ab69ab1 0xe0060000 11 [0xc430200202841018800004245,0xc4301a0200f41000378b],.a 0x890b147013012355a16bf1690b2a37a39672367936792 0x20060000 2 [0xc00001245,0xc20001578],.s 0x300011082003220a4303200a82040800020000040a00c2010c0c12010008122067,.s 0x301000000000103030003001201c20002001000220010001201140000001a0108042b,.s 0x110101031300210013000200020a060006010c003a0622101001180402011200d40061,.s 0x5000303020023030101420004038600d81108001a0532019800100400000800c402ec,.s 0x30100000000000003002202120012000200100020030200120100000400320108048b]
def set18_11_56 : List Pair := (Classify.Pack.Term.reps18_11.drop 56).zip [.a 0x890b1470130123515a696a3b5b2a37fa7902395739572 0xe0040123 25 [0x94a00789021880074702fc60030500484001c30128200241000a246,0x904010c30084201081001400005458,0xd8200dc00002678],.s 0x30301010303020002000a0020001c0108001a0010010000180002010200d6028e,.s 0x3000100a0008109130510000a0a00016a04020c1403320194010c0802000008d60703,.s 0x30112004208a101000500091809420030040805300d32040c005004140130000a3000,.s 0x30003020200010003010100120150001001100012000a010801140002001800540527,.a 0x8901447052012355b17ab236a72693f29a013a693a691 0xa0040000 7 [0x81805050150c08420210401840006346,0x4400001568,0x243005080081000378b],.s 0x12023200010903010b00020b160016000c00160900012001040800031a0844076a,.s 0x22000203020040001014000000112200c0050002000500000601280012000a00920600]
def set18_11_64 : List Pair := (Classify.Pack.Term.reps18_11.drop 64).zip [.s 0x30208000300020003000200180008000e000000020408000800020512011200e2,.s 0x50408014100020010000205020002000c000004080408090800020510095404ef,.a 0x890b14701301235561abf19a0b27367a3962396a396a2 0x60020000 22 [0x1c202010002245,0x1c2014100c00003578],.s 0x20001000201030001030100100000001c01080002000a015000180012010800dc026a,.s 0x3000000a301a20a1005110a0007100012000800080c0a00f805140c12000009100460,.s 0x30000002300220803004200120642001a000803000008008801080c04012209082082,.a 0x890b14701301235561abf19a0927367b3a623a6b3a6b2 0x40040000 2 [0x820001245,0x1400001578],.s 0x30002002100210001054008100344004c010c030a000a01ea041c0c06012201d42622]
def set18_11_72 : List Pair := (Classify.Pack.Term.reps18_11.drop 72).zip [.s 0x11001101a000200913091103000f0200040000003a001810300000040200080c140c27,.s 0x220003001209100a0003020014000000100000010200140002000004100644,.s 0x3000006000000020000033202060002003e00880048008001620100020600200106028f,.s 0x500811208018100000343000e0040002208100308140808e8010000020502009c20eb,.s 0x100043010300010002000a080401120140090a010a0100011c0012010800de2728,.s 0x30002010100110272020e0044006600080312022a0008011802140122001c20a1,.s 0x11002100100101032308430a0a010a08c0000a03420082011801780816012209d62507,.s 0x110010004108010003014003020800090200000a26000404e0008c00160022011a0ace]
def set18_11_80 : List Pair := (Classify.Pack.Term.reps18_11.drop 80).zip [.s 0x30008020300000201000000100008010c000200000400014a00060522001c0067,.s 0x10300030002030301010004001601dc0108002a0126010000040006002a001e02ee,.a 0x890144705201235561ab6927a7b293f23a013b9a3b9a1 0xa00a0000 1 [0x10100e0303c0805810004346,0x800000168b],.s 0x84110000020203001a11000012000a0104000210000202003000040320004c0841,.a 0x890154501301237169ab927a37b5a6f635023b5a3b5a2 0x80020000 3 [0x8380d18090a00c401e181408038201400008246,0x20400c00002478,0x1218080802820140000468b],.s 0x30300040200030900030026030401c20100001a00020080010600020104051603cf,.a 0x890b1450130123715a696b37ab2a57fa3902357935792 0xc0060000 1 [0x51802e280d44023860370802e0800c00007246,0xa1001c10002478,0x1450058800f0c0121000c10005568],.s 0x2000003000300030002000601140008000201000002001c00100004010005e1]
def set18_11_88 : List Pair := (Classify.Pack.Term.reps18_11.drop 88).zip [.s 0x10000202000103000b110100001202001a01080002000a021201100012000605dc006b,.a 0x890b14501301237796abb25363925af26a01569a569a1 0xc0040000 2 [0x3c00001247,0x8010001468,0x4228084400c06040080900805800006578],.a 0x8901545013012377a596562b33926af2ab016b9a6b9a1 0x80020123 8 [0x5400001247,0x3000001468,0x3220190c0e840101000478b],.s 0x22010803051023000900810004000400d60100002a12020022011404100002052000cf,.a 0x890154506101237139ab9a267a3657f35b02567b567b2 0x300060000 192 [0x1b13bc8005ccda63808d2ea11807c6fec8a044d4dec4017dcaba1804d6af708007c07d820003e60c00009234,0x15a9608000d971020007be1000003478,0x1f83100005883860003de0c2000368b],.s 0x10001101200001030809810008090211880000030e080000d8010800000012006e46ac,.s 0x503110131090003000b42001a091800c20002034600a600f80490081009020902246a,.s 0x30053003008010300090308120942008800000944008400ea046a0802081201322408]
def set18_11_96 : List Pair := (Classify.Pack.Term.reps18_11.drop 96).zip [.s 0x901110021098000100582010009080082040003300a14103201520800041000664c4c,.s 0x10111000009010013000001000a02000a000200200312001000400002050200f60c4c,.s 0x1000a01010283000100030512002000000102002200020816003001020110017a0834,.s 0x3000a00010182000a0102051a003003120106001803100806003001000116010c0899,.a 0x8901540152023575b36ab162a7269af69301293a293a1 0x2a0020000 78753 [0x46cba4501b79a31008cd48830272a090804dc7a010005347,0x11b2e82003163b040078cc000003468,0xbff6e83024699b0805ef1681000378b],.s 0x1000500000106010001010018000103050019001b0118101100180018016004c40404,.s 0x2010000070122040d024000200025036000d0032101010405061d051100d80ae80415,.s 0x4010000040024000901240011010000000200061a002014000011040800f901020512]
def set18_11_104 : List Pair := (Classify.Pack.Term.reps18_11.drop 104).zip [.s 0x302010c000203200009016008080114003500c90312001b00210031040801f8000a040c,.s 0x100040007010401150080005d0001018000000328021108010415001002d800e40511,.s 0x300010000010200010000100001000003200009002800800010101d00080379088c0109,.s 0x5000500000420001100540000040500000220030b00281818001104080030010c0004,.s 0x101000001000202000100020100000105003000210110001102c5001800f8050e011a,.s 0x1000600010102000001450205000c010402d00118030008140008001003980086031d,.s 0x3000000000800410001001100400001030300000009040d00000200002e0101,.s 0x20010405050000000d0101024900011101000900121000081100c8001802b101ee0104]
def set18_11_112 : List Pair := (Classify.Pack.Term.reps18_11.drop 112).zip [.s 0x16000003c000020010098000050904000102790a1101000840244d0010080801ec011c,.s 0x50005000400040000005400010000020000000001040000d50000000101ca001d,.s 0x50105010000200108000801010001020100210291080900200201009901fc0207,.s 0x30101004400000201000402840904030400e00030080004502005001800300de20005,.a 0x890b14017202357793abb26356159af5a201293a293a1 0x20060143 1 [0x3080c10002346,0x3080800002678],.s 0x20014050408040204018106990304000500e1000000820001004c000808e149820110,.s 0x1100950020002010010904008511010500000900000882001140ed0c00094000c60109,.s 0x5004100050080100c012500cd110004010008060a0203004120ed000003c1008e1119]
def set18_11_120 : List Pair := (Classify.Pack.Term.reps18_11.drop 120).zip [.a 0x890b14016202357512abb2736f29a07a3961396a396a1 0x20000142 1 [0x3040800002478,0x3080810002568],.a 0x890b14016202357512abb2736f29a0793a613a693a691 0x60020142 3 [0x10601c5018101400004345,0x20202410002478,0x18201c10002568],.a 0xb1a27a25379071880467f745061524f41300123512350 0x120830000 14 [0x2230c4e88213df044bbc30f180836fc308fa0823181081b0c123c204a210451040d7a102888104d81015103011b0802b81008d0021fc10d690030380041c0006f001018239,0x600210ce08228c310130830d8304d90c2364300ff0813e8108ae0410ac10c1d08037c1100d36b,0x1800446a810c440422fc104a308451420d7b082364205450403e8008310010ac00c2b00037c0100e69a],.s 0x21000010000800000000020000000404820020002011100000010001020008000e0483,.a 0xb1625a1527907188045673645f6240f41300123512350 0x21010128 1 [0x800401239,0x8000013ab],.s 0x100000082000020081030004000402002000000a080082010005120000014a4006,.s 0x4201000020001205400a0603020062000400100000000805000c020008000c048f,.s 0x60400004200100030002404000020080c01000600010000040306003009c81203]
def set18_11_128 : List Pair := (Classify.Pack.Term.reps18_11.drop 128).zip [.a 0xb1a25a27399071880457f7460f6130451230123512350 0x61030129 1 [0xc4120310c40d830c8309c2108314c216420d4208810c810881040d269,0xc30482088204c1000437b,0xc204c208810d01088104c000c0040756a,0xc208c2058108810d0104c004c0000768b],.s 0x23000200810901010209080116010a001010000010010e00841104002a099642ed,.s 0x50106000100010205003b01040004006a100000200014019608540250020200d6214a,.s 0x16001100410824012a09000926011e000802020904009a00440314012805002782,.s 0x60022000200600c1105730300090201d00c02020205420104091006060022091e2f8d,.s 0x20000022000020402000a000a002a040600000000010001000512000000c20102,.s 0x12031100210000010300000946010e000808000000000c0014000400200102052e,.s 0x30003004302230907012809160336007800180824001401ae014c0b06012a04502569]
def set18_11_136 : List Pair := (Classify.Pack.Term.reps18_11.drop 136).zip [.a 0xa1329907188045772634f6140f4520b15230123512350 0x81030000 11 [0x4000401369,0xd0025800880000356a,0x604478211c10cc00950021820880040768b,0x18008017ab],.s 0x30002000a0282000101000000050001da0004000401060164001800100408014c0905,.s 0x600000200001200120012002a000a0102000000000002090003000000000a0005,.s 0x8014100020100050201020000010c00040410052a000000120402005c0d68,.s 0x100120021030000000181030001020100006a082000120a8001060086001200304921,.s 0x121020000030003000209000006000808100002000201000008000a002004c8,.s 0x121020000030003000209000006000808100002000201000008000a002004c8,.s 0x8000a000102e3040a01820410050a018a09040306000000d8008602cc101400104661]
def set18_11_144 : List Pair := (Classify.Pack.Term.reps18_11.drop 144).zip [.s 0x2001201000002020101100902000a01c40010094000020008000a0008004820c6,.s 0x2000500000002010101000002001009140004010600a00908008601100008064e,.s 0x200110000000500040159010008040094050400080a440040000803860310004020ae,.s 0x1000300030021000300020900000c0096000c08240114006400180142010200300603,.a 0x90318804b501257724b3b162af23506a3451345a345a1 0x120060126 105 [0x201002183004608019c10004269,0x60200548700461809e4500ef1004e830006678,0x610c01b82012e04033c0000479a],.s 0x22001200101182020003020904102400e20106010000020106008800820006002851c4,.s 0x202050103000101000000010e015000380010003000040094080c00ce011409580aa6,.s 0x210103000111810903000101001122000000800924012600f20498088e001601205c48]
def set18_11_152 : List Pair := (Classify.Pack.Term.reps18_11.drop 152).zip [.s 0x100060102000000050106001200200002090c01200112020809000242001a00301227,.s 0x4010500230302010001031000002600821904100a0146014c112000ce000e087803cc,.s 0xa0009002800c1000004010c01001000310400000209010248020409010c00008d13c8,.s 0x4004600000805008400f80200090102810301000104200010004002000a2401dd,.s 0x500050002000400080075030c0004030000800004003a080804080001000005e401d9,.s 0x70006004209010030010800040230009801010218040004410915012804e80108,.s 0x44000409050024007c03010000000000040020000000410a0102000408001d,.s 0x6000504000000001000510209030000050281000400331809100000010010046d010a]
def set18_11_160 : List Pair := (Classify.Pack.Term.reps18_11.drop 160).zip [.s 0x20004026104100450001d020100090249000105010001041906510200224d01dc,.s 0x600000225000404000040000800080029000000000400040c0511000000cd0101,.s 0x21000203020204010d02480025030911280220000212510038020103100008202110dd,.a 0xa1629907188045772634f6450f4120b13250152315230 0x8081048a 4 [0x2083386114209c102c0c13860141040735a,0x1882083158206608458418830b2205608210618c215210250c1a0809c3108180710068211010c1268b,0x18610820881822080186014100067ab],.a 0x90718805460123445172735a65a26bf23b0136ab36ab1 0x1a0020128 11 [0x5124005f480036b1c012fc6003d514003ec40019c0c0092820015e04001b00000a39a,0xa0f0014a3801570d00e963007140b0288a280a900901d4a2001e38700ac91804614500df51001c34300237080015c1000f78b],.s 0x110020010000000082000a0a800002001003000002000001720900000801044063,.s 0x30005000501230508012a000001040110051004300016018e0c0c020a002a041a028c,.s 0x3000501000008000a000a01c20100000800100300000c050c00000008000c0725]
def set18_11_168 : List Pair := (Classify.Pack.Term.reps18_11.drop 168).zip [.s 0x1100420011000109030803000001000000244a00200042011600140810100201160506,.s 0x120022002100120c1000000902000004ca04000a00010400080a0a002005020584,.s 0x210103030510020003008200101182011604460328002801a20002010c090800104769,.s 0x1100000306000201021109010003000014051400220020038a00001104000c00100e0a,.s 0x1100030302010200091181030001020118006a00300012008a010e110c010200104922,.s 0x3001101070002000a11820302000201140064002000100090000211040008000041ef,.s 0x30000303001102000a00c0001012060092004600100310110000041104090400000668,.s 0x11001103260102000a1103000209000114000c0030001a12100006110c0000000005c3]
def set18_11_176 : List Pair := (Classify.Pack.Term.reps18_11.drop 176).zip [.s 0x21010000061100030a000300021102024a010a002000220100059a0000090e011005ed,.s 0x2000011002203000000010308200022090001060006010201c000720086001200301320,.s 0x5020003000400011b0012000201480220040800200010000801100008010a005808cc,.s 0x60006050102180012000a0100009805020010000001120500010400080008050d,.s 0x300060000030100420110000a004a01000000035200020500000000020040244a,.s 0x5000500060500031a031100080102000a0500003000160042141000000000110804e0,.s 0x1400440014050409050831007900000200020000100042140000000a1012000500051d,.s 0x300060044002209150005026d0601000d009004200300081108410808002005e21102]
def set18_11_184 : List Pair := (Classify.Pack.Term.reps18_11.drop 184).zip [.s 0x50040012408040540005802010001000004110a00040000d50048022820e41405,.s 0x140123000401150810025501010901020500080a530805000d0a51020000ea011f,.s 0x300060002000a0082000e008200960100030200020102059000020002011a4188,.s 0x3030600020009008100080084009a0100030000020102059c00020002011a4148,.s 0x3001200c000020803000001000906009008c800100042000000180040000200182822,.a 0x907188054701234451622375b756abf5a3013b6a3b6a1 0xa00e0000 4 [0x1c2005040200000329a,0xc14098400d0807030004369,0xf0600c200c8700c140144000568b],.s 0x1120002008102000012014303000212000a008c09400046003200140012089801086084,.s 0x11400020081040201110050020203000018098409420044003201040042099a08104442]
def set18_11_192 : List Pair := (Classify.Pack.Term.reps18_11.drop 192).zip [.s 0x42008200050201030300081102039400000008100000100118058400080032001445ec,.s 0x3004702010803020009060110006e000800000004019e0544001000120114258b,.s 0x8111030003030909211104034200d00506000c0344006e009400000100010046c1,.a 0x9071880547012344615267235f2ab07a3b513b5a3b5a1 0x40000124 1 [0x6180820002239,0x31c0c301440204020c0a280c1000768b,0x618082000269a],.s 0x600060002000c002400690004031002910008002204000c00030101000588011a,.s 0x1100e4002008010900000101010900000004000042001108c10c48002000421111,.s 0xa0000038a0008000004830610002102010101020000090000000200200088041f,.s 0xa0000038a0008000005010511002102010101000900110000000200200101041f]
def set18_11_200 : List Pair := (Classify.Pack.Term.reps18_11.drop 200).zip [.a 0x903188074501425423677b3a5b152af56301263a263a1 0x320020000 7825 [0x8539411000e6e900300420830080075110410004279,0x429ca0460279ed89140618ada0400367f3c0c068d2d54202849b1a0403a97c8c0000768b,0x9a0a3204030f3b410c04daba34202a1a2380403a97c8c0000569a],.s 0x4100880901058000180009040a11010021060111000200009540780500000000cd0404,.s 0x210000420082410800060800061300270431000911030000051c089003000100004d0105,.a 0x90318807450142546273756aba1523f5b3012b362b361 0x20020147 1 [0x204080000268b],.s 0x2100040501010400050000025d000111000009002800000090016c1201080900580318,.s 0x5002000000404000001910011000000010001100000000209000e1203002800940110,.s 0x50017030408060005009506d5031101200219013103180a8840e801031029061c010b,.s 0x3000500100380000609060092010402390019003009110a0001180100000906cc0109]
def set18_11_208 : List Pair := (Classify.Pack.Term.reps18_11.drop 208).zip [.s 0x210001110100110002090000010000001100010022000108c000bd1100000802890113,.s 0x300140224000408060105041f00070073091010010812051108151103093102dd0106,.s 0x41008800060588001806030009002100110584110311000c01003a0500000000080100,.s 0x500090906008800080309004000020011050500220001000000f00001090100100803,.s 0x30003000403080010000a0401012302000468013100100205090804030029041500ce,.s 0x600030006000900010009060101290620141401130000021d0c090003102902110203,.s 0x2605060005000c000500d80009030002280021100000100aa01202082800000b04,.s 0x120406012e0401000000ac05850218093112900300010504280a480093002100150414]
def set18_11_216 : List Pair := (Classify.Pack.Term.reps18_11.drop 216).zip [.s 0x120000038a0800000005010911002102010101000900110000000200200101041f,.s 0x3011200110028080408010413082208110424010500330019185103030078011801d0,.s 0x30000002000020005000300170000024201051000001300101111120200280100034c,.s 0x3020000000000000000030003000a0053012100000003011111110000004801000100,.s 0x2010100038200000b0000830104030401e808420a68004800aa010a00840112005825c4,.a 0x90318807460124541372735b63b26af25a0156ab56ab1 0x260020123 5033 [0x421707011448460227b90502dc19c402263b830112cac2001c53010007269,0xe29ca0031c309004cbc48000bf18700cad88601cd5f450244428401cf774300df7c820035f84100086d40000b58b,0x33ed8700f0aec601e6fc0502a00fc402010903010abbc2001dba81000779a],.s 0x6000001000121031100930304050600e200020410001a0082000200120104112044c3,.a 0x90318807460124541372735ab3b26af256015a6b5a6b1 0x40040000 1 [0xa10181000229a,0x80000158b,0x4101410002679]]
def set18_11_224 : List Pair := (Classify.Pack.Term.reps18_11.drop 224).zip [.s 0x90111008009200008001000930101020300000a41044100c00139008300600054141e,.s 0x184010101000042140300031102000308080003040009b441180090010003c00605,.s 0x500050105050000000009005b000001000401000300030c3500f80081080001110401,.s 0x500110001090800120012004000030100000900320a0300900114040010080244041c,.s 0x30000000801000090020300030501011000090028003300111111041100090190040c,.s 0x3000100000008060000030010000104010008042100050909000100010194020b,.s 0x20101200384000201000085004c0105030102790a69004802a8050e09800059088d001d,.s 0x2010124030000060805009a00050072020a00090028001100210981001809180000]
def set18_11_232 : List Pair := (Classify.Pack.Term.reps18_11.drop 232).zip [.s 0x501110111010001110011000100000001000000200a39001100e208911001001d0505,.s 0x500030004010501260005009b04000012110904220011075808090113102801951411,.s 0x10008809010240051200930003030300090a2300030811011100010100021d4098,.s 0x810004050102011209001b00030212058111020003041901d800010100021d03d8,.s 0x11000800900020809030500010300004009000000320405008000800000020910cd,.s 0x901000008010800c001000401000104000000001000100205005100110049021100d4,.a 0x90318807460152441357723ab562a3f36b012b6a2b6a1 0xe00a0000 11 [0x1902027c1000229a,0xc87026c60338502dc400403025020264101680000858b],.s 0x3000500000008001100090481000202030960002000130208000904010001001d0245]
def set18_11_240 : List Pair := (Classify.Pack.Term.reps18_11.drop 240).zip [.s 0x200020006010501010000001c010800090230000100100041001800500208024000c5,.a 0x90713804b1015231246aa35b747356f36b025b675b672 0x40060152 1 [0x30808080c0000329a,0x20c0a100810003578],.s 0x1040001008001400513033200020a0a018008000a14061600d409200014002200dc0264,.a 0x90713804b1012351456aa37b5f56206347b23b473b472 0xa0020123 14 [0x71800c500e100203000429a,0x111401c70201004060130c07c20006578,0x60c04420040402800004689],.s 0x11010100130002010200020906018a010400280804004a01000002001200d60966,.s 0x203000300000100100024001c00080004000400c6001001000102001800ea,.s 0x8000200030120020203020016001400dc005001000008018800040550090800c42282,.s 0x1000000420010051306020300000601000002000001c205000002000001c40648]
def set18_11_248 : List Pair := (Classify.Pack.Term.reps18_11.drop 248).zip [.s 0x300000001030000000300000400000096010800000002011a00b400020102001a01a9,.s 0x2000111001000000030101000209020104011000020004019a008a1112001a011202e6,.s 0x2000110007118200080a05080100010504029904280a00001104491011018803c41906,.s 0x1101040402008400080811001900010600000804030a00082104d4001800a0086e1101,.s 0x100500010018003100280000009210f80000804300a8100492804091000984cc81810,.s 0x400050181008401050a2500d401000c04008106030011084108d80050020804ae1000,.s 0x202000001008206000003000800c2001a0148010204040080000400520088090020cf,.s 0x303210000110302000022000a00c60818014801001222011001a00042020000062101]
def set18_11_256 : List Pair := (Classify.Pack.Term.reps18_11.drop 256).zip [.a 0x805b140351012791369a6b57ab273af73502395a395a2 0x60000123 4 [0x2400001689],.s 0x110002010300830209081106000a120010004801000400000805c80050008a00182005,.s 0x11100000047000103000140020200800006000008460080017a05240048082a011a01c2,.a 0x805b140351012791369a675aba2735f7b302395b395b2 0xa0080000 14 [0x140809c10002246,0xcc00001478],.s 0x3000300010000000000020002000200ce0004000401cc010000020002001a01ef,.s 0x3000300010000000000020002000200ce0004000401cc010000020002001a01ef,.s 0x600000005000300000052000400000172040200000304005808000002020000040569,.a 0x90713805b1012341456aa35b7b2536f56702374637462 0x60080000 10 [0x1c30202000229a,0x1c202c101800003478]]
def set18_11_264 : List Pair := (Classify.Pack.Term.reps18_11.drop 264).zip [.s 0x30005000500030103004a0106030601700c000014031401c801480042000000062624,.s 0x101000600000208000300020204000e05040002000200020128001a0020010000ed,.s 0x202110301028006030a00000208d00008014801020404008204c80052009a081020cb,.s 0x10200110000020102110a8103100b56000401480142008000180488005a0032001064c7,.s 0x102110001018000030b0305020910000c004001040420017804cc0050009a00142dec,.s 0x1100311026000000803090000100084004401500142008600900c90095a082000002080,.s 0x100011004100000012084102020a020006000008020002010205fc00500808010401c4,.a 0x805b140361012791359a567aba2736f7b302396b396b2 0xa0060000 16 [0x1f0407400002245,0xc800001689]]
def set18_11_272 : List Pair := (Classify.Pack.Term.reps18_11.drop 272).zip [.s 0x10041000101800300020011220580000a002004200084005e00481110009a01102884,.s 0x30000000500800103021201000604008204c20404001401c4004000400082001c21ac,.s 0x2004403010103000a01c011020320011208a6012c00020084004011100198000a35ef,.a 0x90713805b1012341465aa36b7b2635f67502374537452 0x60060000 18 [0xc0000129a,0x143018202410003478],.s 0x300060303030100000010001000160102001c002c000401c2080000020202011e00ee,.s 0x5000003050103000901400000000600161408002c0012008200000000011001080081,.s 0x3000100000102030002000004009300010012000300d108080001000102d00219,.s 0x300010010010101000003000109020000001900120911001d10180011000904d80303]
def set18_11_280 : List Pair := (Classify.Pack.Term.reps18_11.drop 280).zip [.s 0x301010005000200100300058002300093020c01000093040410380582002901010017,.s 0x300030000010201000200000400930009000a000300d108080001000102910219,.s 0x30100000401800110060a050104320013060801000219051110300593002101d50610,.a 0x90312807b10142547263735b6b235af26a013a563a561 0x40020143 3 [0x800001689,0x418141000279a],.s 0x1040003000d01800321018106040304000000c90041068100d845f00003082800d91211,.s 0x200000054100040004000002550000190002090828000000010008121000580800011f,.s 0x8005000000001209810a020003040100030000040101490000010040850401,.a 0x903a1807b101425423677a3b5b2a36fa5601263526351 0x1a0020000 53 [0xafd10017e0302ad208065d010004279,0x1b76080c67410002458,0x1564040624c00002689]]
def set18_11_288 : List Pair := (Classify.Pack.Term.reps18_11.drop 288).zip [.s 0x8205000000001209810a00000304c1000300000401054b0000010000010001,.s 0x4021000100100000009010921002101400c08012302020001018a00900859000400c4,.s 0x50000000005000000000a008b00030003084101000000040100ca0000004000010100,.s 0x30000000400010010000a0601010302120450012000200209010204010050001500c7,.a 0x903a1807b101524413677a3b5a25b6f56302613b613b2 0x80040000 42 [0x208030205c00003279,0x18202c00002458],.s 0x3000100000101001000010401010a005000110122002102080039041101580011000a,.s 0x101000e0008009000280200000902000404060100010010002806020028000400cd,.s 0x9010800000368000803000602000900810148001105930201003000030028041d0103]
def set18_11_296 : List Pair := (Classify.Pack.Term.reps18_11.drop 296).zip [.s 0x104020200010000002b008b03090043018002130382000c002100820828000c0180,.s 0x50003000603000210030006800221009b140501110011020408190581100106190111,.s 0x3020200000001000900c0032b0009008001130303001008080081000100100282,.s 0x300000006030800110228060000000288051402000012021510100680000104050308,.s 0x104000002020000032800800001032100410281014102850091463d0082086800010085,.s 0x222004600050009000000140028084002810901100000100244128000110000224c,.s 0x2000410006000400090201011500090009024111040000006800cc1211000800180146,.s 0x30001020400040301000900140109031100590124002400f000c0021100580010010a]
def set18_11_304 : List Pair := (Classify.Pack.Term.reps18_11.drop 304).zip [.s 0x5000000040401000000510005000103000000000400000071042d0001080100100359,.s 0x300000006000400090201001401110059021101200020000000c402010050001001c2,.s 0x30012008200050003001a09000a10028900000212008108080300000100050201,.s 0x300000012000000000a0000030012091204c400000003001810100000000101000001,.s 0x100220006008506000010000a0002048d14000000050000081211000800110302,.s 0x300120000000000000a000003000a081205c500000003001010100000000101000040,.s 0x300050227000404050216011f000a02400c18100400890510101912800801010803de,.s 0x300060001000600010204000f0202001b0c0c00000013091110180011000901100206]
def set18_11_312 : List Pair := (Classify.Pack.Term.reps18_11.drop 312).zip [.s 0x2042802400e0801810922000200120151001908000510080108240951184c0803009f,.a 0x907a1801470243541356367aba2657f7b201256b256b1 0xa0000182 4 [0x4020200006010003239,0x11040640000258b],.s 0x3020100010023008103090011000100030182000f01110203004108060612,.s 0x10002020100090000040100000410010500030000040e0008001001890a010a1e,.s 0x1100110010004200010000000009090901010000030008004100a80000008100080a06,.s 0x110005001005c300010006004a09000103014009060069088105e90003058901090a06,.s 0x110001021301130a0000020000002b0803000100000809010400e8001101c808020c88,.s 0x3002001c0080008030003090a008100090011080b0188011108412081010a0014]
def set18_11_320 : List Pair := (Classify.Pack.Term.reps18_11.drop 320).zip [.a 0x8014740251035795a267723aba1639f6b201293b293b1 0x20060182 1 [0x800001346],.s 0x21100201011000000208030103110202000017004601400508004301c1000d0090,.a 0x9071380147023454126335a7b725a6f26b0156ab56ab1 0x40060000 1 [0x3100418081000329a,0x84010603080e080c0000558b],.s 0x600050401030d001100c80021008900c803030381001100080100000140c50612,.s 0x300010006000001010306009800030292001100210212011810180111000900190009,.s 0x1010009000a00840003081700030212000500030601018800280302002801090308,.s 0x300030008000200850506018b001203520244031004180010181801010000001d00d7,.s 0x10006000601850505009b000a0210078405120218050000080111000800190009]
def set18_11_328 : List Pair := (Classify.Pack.Term.reps18_11.drop 328).zip [.s 0x1000028110810c0040308140000020003410502020b0020002012130020011911df,.s 0x300020100010200040006004300090053034003110002003118100090000800091082,.s 0x4000400000005000500dd00000001020000010001020002cc00010001001001dc,.s 0x60000000202040005000000940000000902b100000301020002ad000108000219009c,.s 0x2100211110058a0040050504410900110106010020000300a10df900000001010d14d6,.s 0x50000000000040003000a00030003020000030000090001880000010000040003,.s 0x12b102800c01084090308020811004142090900000000010999188000100008201e,.s 0x200260006010509060090000b0031044401000210020905100811004900140098]
def set18_11_336 : List Pair := (Classify.Pack.Term.reps18_11.drop 336).zip [.s 0x8002100c301a3050000830a000c020100080608000612081201fe0814010e0148022b,.s 0x300010011011103010011010a00540140001801320912020a009e0a14010c01582d4f,.s 0x80005012300010312040a0002004000040102000e0814050402140000015820cf,.s 0x5000005000006004a0002010000020800002000080000090800000002001008cd,.s 0x10040020000010901000300000003000900030003000300580810214104060a0a,.s 0xa00020020020800020002000a041300050000010000000910040200cc00040006,.s 0x180041002008080000000300030002005009090003000001050500010100040006,.s 0x100400000060100010509004201010003014208010005000301c4040d0000]
def set18_11_344 : List Pair := (Classify.Pack.Term.reps18_11.drop 344).zip [.s 0x600020001008100040a010018001202111190090302020100008c001206490007000a,.s 0x3000202100080000100010003091208d300490100000201904c02005100c40102120a,.s 0x10001001600800000701420a03090301110003060801090c06091200cd010b000c,.s 0x80000000012000a008400031002000908000049090304050001010100010209010d0090,.s 0x20140041004010091804100100110109100020000117004610080101005102c40003009a,.s 0x10053000100010001010111030802016c0805004800580005101000cd000a0a0a,.s 0x5000500020103031003d302000180000e094001120098001801080040000000ce22ad,.a 0x907a180415012351346b367aba2657f64502475b475b2 0x60040123 14 [0x2030381024203c00004239,0x10200c100c00003689,0x10600c500c4000378b]]
def set18_11_352 : List Pair := (Classify.Pack.Term.reps18_11.drop 352).zip [.s 0x1010001000100020002000201020102010000080002000e01280016002001c606e8,.s 0x1005200830002000309040806006a0184090a0004011600580810000800c46164,.s 0x100120002090300020006080600da010000060100017001000012010a05940306,.s 0x10001001600002030208000902000c005001000800010a01080950000a00dc2584,.s 0x2021200470002000a02030026006200d8052609080002090201100380011a002022ef,.s 0x4000000430509005301000600000a0000002200000200090c0306000c0818080a,.s 0x101011100030b0000040004010002d20404002c0124006400040a48010600380acc,.s 0x20307010500070114000a0132001602900c04002c03240164050400ce011809180be4]
def set18_11_360 : List Pair := (Classify.Pack.Term.reps18_11.drop 360).zip [.s 0x2030003010003030009018b011003a00012008a0322008c011c0048004001920010654a,.s 0x210021010500031103000a0102000200060022002a03c60018004811400000000022ca,.s 0x100014b01c20009010110020602080201e80502061a000a003010480028010c04ca,.s 0x21002101050301000a004301020306018008241118001a0018004811400000000e274c,.s 0x1014b01c20012010308000600040000e8061805000008011808520008000c0221,.s 0x9000400050280000a01930002060200100408000800101110090000100308000801ed,.s 0x10004100020012024002020006008a0000080203000002017400500808010a0445,.s 0x50005024800c20003039205060502054c081008120610001801a009420000000607a3]
def set18_11_368 : List Pair := (Classify.Pack.Term.reps18_11.drop 368).zip [.s 0x900060022000300400204000200440050010200020802053205400002001820cc,.s 0x3000000000002000303000006000201940100000200120110010000020002001e004a,.s 0x30040050900420604000400c60100000203400000000400020000050c02cc,.s 0x300000040000a05110604000400c60100000203420000000800020000030a02ca,.a 0x903a18051401247736a5a26b342356f25b01356b356b1 0x1c0020000 193 [0x7ae90c09bca100bd0c10003279,0x33d080065208005bc00003689,0xcf2281d124403a528600b6208098cc080b1480000678b],.s 0x4000000430905005301000a00000a0000002200000200090c000c030608180809,.s 0x20300020042010300000300101a00380048010e1100011000100126008c0112011822a4,.s 0x1200000200010300010212002a004001140014010211000300000a120a000e0160226b]
def set18_11_376 : List Pair := (Classify.Pack.Term.reps18_11.drop 376).zip [.a 0x903a18051401247735a6a23b545263f26b013b563b561 0x1c0040000 1841 [0x24b488065ad0c040461001f9c10004279,0x125b0802cba080012000003689,0x41410c0ab3e10006cc1000378b],.s 0x5000600070042001200130806000400b6080c08000126031c1810020801020958038e,.s 0x203120047000300010890082402a2006a00a6030809020888000c03840014015044a2,.s 0x30009028b01c2100904800106040009720860121201500018030a02ca090000482523,.s 0x10003010001030003001200000300010a00c200300010000a000a030e001800100907,.s 0x410040010400010000002b21000302010001242232000a0050000e0100001c01102587,.s 0x10114001301010900000900000102020204c8003400100092091409ce001c00100884,.a 0x90316804b10125713a45ab567b2637f63402354735472 0x80020123 1 [0xe180a0804020340000429a,0x1820090c098403810004568]]
def set18_11_384 : List Pair := (Classify.Pack.Term.reps18_11.drop 384).zip [.s 0x8000300010220000200030012040a004a000001020000001001c4000c101401582046,.s 0x9010002c0040a0010061000420202090c01020002000200d4008a0008014020c8,.s 0x600050203000a025000100000000a00080000020400180c040208000800000089,.s 0x1170010004100030208001208420208000c0906080000600918098c000c0108200e,.s 0x300000003000300060002008a000400020000000200c80100000001000065,.s 0x10105000100020003000a010200000016090000200024038201c000ce011400100942,.s 0x30303010500020104000901340112029a0844012401160066003801c8010400482e86,.s 0x110006000600050002090002020444010008040016000c000400040040222c]
def set18_11_392 : List Pair := (Classify.Pack.Term.reps18_11.drop 392).zip [.s 0x2000300030001001100830102023800880100031201420008004a0004001a01586448,.s 0x20003001100c300030100090408320070008809120940010a00980100001a00106569,.s 0x410042201100470107010728061016007600000802081801080514098c030e01080108,.s 0x300050006004101170000080a01400212091808100012011001140004020e11480329,.s 0x300010109018300020303011201400410010c011a0050081200380088011a015820a9,.s 0x11001030026000100140100010403940406080c00420332002c128a0100007822a4,.s 0x60409000002820022000300020008003201040002040208041192018c0002100000ed,.s 0x7020a030a02c2000a0013003a0012061a0106002007000814000a0288081211100242]
def set18_11_400 : List Pair := (Classify.Pack.Term.reps18_11.drop 400).zip [.s 0x10000050001000500450000010200100800000a026e010e0024018c000601080521,.a 0x903a180514012474526323a7bab567f735013b563b561 0xc00c0000 6 [0xc430001269,0x72280d04000268b,0x14800001789],.s 0x21030003021082050303030004110201d400c2002a042a01aa051201880904010007ee,.a 0x903a1805b101247134566a37bb2a35fa5702374537452 0x40060000 26 [0x810001269,0x6081000002468],.a 0x903a1805b101247134566b37ab275af735023a453a452 0xa0060000 42 [0x90408c00002269,0x30402400002468],.s 0x40000000304030112022200060102019e000400080200012a0516038c001811180760,.s 0x1000305030000030002000b0014014001560990014800aa03a2011e0106011200682722,.s 0x1010300000300020108031003060040015c008401600088034a00020106000800702b27]
def set18_11_408 : List Pair := (Classify.Pack.Term.reps18_11.drop 408).zip [.s 0x100030005000300030082000003020110046a002a0112000a01160104001201180d88,.s 0x11020601030009082200000002001a000a021000000a0a00180388010800000088,.s 0x1000503050003000903410000000201160c84002a0010000a01160104001200100184,.a 0x90316805b1012471345aa36b7b2635f67502374537452 0x40060000 2 [0x180000129a,0xc101010002468],.s 0x5000301030308024a01100242001e0904001a0108005801180108010a004824c7,.s 0x10300030302000100010100013400160004000801380042010c0102011a006820a8,.s 0x4000000010101002200030002000000020000000202040080001400880010101000ca,.s 0x20000000061101000a0222000a10000208010a0000020001120410028009160018010d]
def set18_11_416 : List Pair := (Classify.Pack.Term.reps18_11.drop 416).zip [.s 0x103000306000000030081031a000200120102002200200102058c00040012011009ad,.s 0x110106010000090a00000800000a00000000000002000200de0008000800000088,.s 0x1800060080000a0a00000a00000a22000a00000500011000000104090000001103,.s 0x400000101000100210003000200000020000a00020302011a000a0100011c101011c9,.s 0x1000300060000000000820002030800480102002000120102050800040012011009e9,.s 0x400000006040002180000000a0000022805020000010001020500000c001811180503,.a 0x90316805b10124713a45ab567b2637f63502345734572 0x80060000 26 [0x3020440000229a,0x4c10001468],.s 0x6000605010210000a000a0302003805020010000001120500010400081100058d]
def set18_11_424 : List Pair := (Classify.Pack.Term.reps18_11.drop 424).zip [.s 0x1000503050100030a018000100140001201020030011001060c1c000c001a00180169,.s 0x6004703010300001a0808023200080006001009020110040402040008104005ca]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_11_0 : good 18 openCases18_11 set18_11_0 = true := by decide +kernel
  private theorem pass18_11_8 : good 18 openCases18_11 set18_11_8 = true := by decide +kernel
  private theorem pass18_11_16 : good 18 openCases18_11 set18_11_16 = true := by decide +kernel
  private theorem pass18_11_24 : good 18 openCases18_11 set18_11_24 = true := by decide +kernel
  private theorem pass18_11_32 : good 18 openCases18_11 set18_11_32 = true := by decide +kernel
  private theorem pass18_11_40 : good 18 openCases18_11 set18_11_40 = true := by decide +kernel
  private theorem pass18_11_48 : good 18 openCases18_11 set18_11_48 = true := by decide +kernel
  private theorem pass18_11_56 : good 18 openCases18_11 set18_11_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_11_64 : good 18 openCases18_11 set18_11_64 = true := by decide +kernel
  private theorem pass18_11_72 : good 18 openCases18_11 set18_11_72 = true := by decide +kernel
  private theorem pass18_11_80 : good 18 openCases18_11 set18_11_80 = true := by decide +kernel
  private theorem pass18_11_88 : good 18 openCases18_11 set18_11_88 = true := by decide +kernel
  private theorem pass18_11_96 : good 18 openCases18_11 set18_11_96 = true := by decide +kernel
  private theorem pass18_11_104 : good 18 openCases18_11 set18_11_104 = true := by decide +kernel
  private theorem pass18_11_112 : good 18 openCases18_11 set18_11_112 = true := by decide +kernel
  private theorem pass18_11_120 : good 18 openCases18_11 set18_11_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_11_128 : good 18 openCases18_11 set18_11_128 = true := by decide +kernel
  private theorem pass18_11_136 : good 18 openCases18_11 set18_11_136 = true := by decide +kernel
  private theorem pass18_11_144 : good 18 openCases18_11 set18_11_144 = true := by decide +kernel
  private theorem pass18_11_152 : good 18 openCases18_11 set18_11_152 = true := by decide +kernel
  private theorem pass18_11_160 : good 18 openCases18_11 set18_11_160 = true := by decide +kernel
  private theorem pass18_11_168 : good 18 openCases18_11 set18_11_168 = true := by decide +kernel
  private theorem pass18_11_176 : good 18 openCases18_11 set18_11_176 = true := by decide +kernel
  private theorem pass18_11_184 : good 18 openCases18_11 set18_11_184 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_11_192 : good 18 openCases18_11 set18_11_192 = true := by decide +kernel
  private theorem pass18_11_200 : good 18 openCases18_11 set18_11_200 = true := by decide +kernel
  private theorem pass18_11_208 : good 18 openCases18_11 set18_11_208 = true := by decide +kernel
  private theorem pass18_11_216 : good 18 openCases18_11 set18_11_216 = true := by decide +kernel
  private theorem pass18_11_224 : good 18 openCases18_11 set18_11_224 = true := by decide +kernel
  private theorem pass18_11_232 : good 18 openCases18_11 set18_11_232 = true := by decide +kernel
  private theorem pass18_11_240 : good 18 openCases18_11 set18_11_240 = true := by decide +kernel
  private theorem pass18_11_248 : good 18 openCases18_11 set18_11_248 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_11_256 : good 18 openCases18_11 set18_11_256 = true := by decide +kernel
  private theorem pass18_11_264 : good 18 openCases18_11 set18_11_264 = true := by decide +kernel
  private theorem pass18_11_272 : good 18 openCases18_11 set18_11_272 = true := by decide +kernel
  private theorem pass18_11_280 : good 18 openCases18_11 set18_11_280 = true := by decide +kernel
  private theorem pass18_11_288 : good 18 openCases18_11 set18_11_288 = true := by decide +kernel
  private theorem pass18_11_296 : good 18 openCases18_11 set18_11_296 = true := by decide +kernel
  private theorem pass18_11_304 : good 18 openCases18_11 set18_11_304 = true := by decide +kernel
  private theorem pass18_11_312 : good 18 openCases18_11 set18_11_312 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_11_320 : good 18 openCases18_11 set18_11_320 = true := by decide +kernel
  private theorem pass18_11_328 : good 18 openCases18_11 set18_11_328 = true := by decide +kernel
  private theorem pass18_11_336 : good 18 openCases18_11 set18_11_336 = true := by decide +kernel
  private theorem pass18_11_344 : good 18 openCases18_11 set18_11_344 = true := by decide +kernel
  private theorem pass18_11_352 : good 18 openCases18_11 set18_11_352 = true := by decide +kernel
  private theorem pass18_11_360 : good 18 openCases18_11 set18_11_360 = true := by decide +kernel
  private theorem pass18_11_368 : good 18 openCases18_11 set18_11_368 = true := by decide +kernel
  private theorem pass18_11_376 : good 18 openCases18_11 set18_11_376 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_11_384 : good 18 openCases18_11 set18_11_384 = true := by decide +kernel
  private theorem pass18_11_392 : good 18 openCases18_11 set18_11_392 = true := by decide +kernel
  private theorem pass18_11_400 : good 18 openCases18_11 set18_11_400 = true := by decide +kernel
  private theorem pass18_11_408 : good 18 openCases18_11 set18_11_408 = true := by decide +kernel
  private theorem pass18_11_416 : good 18 openCases18_11 set18_11_416 = true := by decide +kernel
  private theorem pass18_11_424 : good 18 openCases18_11 set18_11_424 = true := by decide +kernel
end
def table18_11 := set18_11_0 ++ set18_11_8 ++ set18_11_16 ++ set18_11_24 ++ set18_11_32 ++ set18_11_40 ++ set18_11_48 ++ set18_11_56 ++ set18_11_64 ++ set18_11_72 ++ set18_11_80 ++ set18_11_88 ++ set18_11_96 ++ set18_11_104 ++ set18_11_112 ++ set18_11_120 ++ set18_11_128 ++ set18_11_136 ++ set18_11_144 ++ set18_11_152 ++ set18_11_160 ++ set18_11_168 ++ set18_11_176 ++ set18_11_184 ++ set18_11_192 ++ set18_11_200 ++ set18_11_208 ++ set18_11_216 ++ set18_11_224 ++ set18_11_232 ++ set18_11_240 ++ set18_11_248 ++ set18_11_256 ++ set18_11_264 ++ set18_11_272 ++ set18_11_280 ++ set18_11_288 ++ set18_11_296 ++ set18_11_304 ++ set18_11_312 ++ set18_11_320 ++ set18_11_328 ++ set18_11_336 ++ set18_11_344 ++ set18_11_352 ++ set18_11_360 ++ set18_11_368 ++ set18_11_376 ++ set18_11_384 ++ set18_11_392 ++ set18_11_400 ++ set18_11_408 ++ set18_11_416 ++ set18_11_424
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_11 : Eliminate 18 Classify.Pack.Term.reps18_11 openCases18_11 := by
  exact Audit.Short.finish table18_11 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_11_0 pass18_11_8) pass18_11_16) pass18_11_24) pass18_11_32) pass18_11_40) pass18_11_48) pass18_11_56) pass18_11_64) pass18_11_72) pass18_11_80) pass18_11_88) pass18_11_96) pass18_11_104) pass18_11_112) pass18_11_120) pass18_11_128) pass18_11_136) pass18_11_144) pass18_11_152) pass18_11_160) pass18_11_168) pass18_11_176) pass18_11_184) pass18_11_192) pass18_11_200) pass18_11_208) pass18_11_216) pass18_11_224) pass18_11_232) pass18_11_240) pass18_11_248) pass18_11_256) pass18_11_264) pass18_11_272) pass18_11_280) pass18_11_288) pass18_11_296) pass18_11_304) pass18_11_312) pass18_11_320) pass18_11_328) pass18_11_336) pass18_11_344) pass18_11_352) pass18_11_360) pass18_11_368) pass18_11_376) pass18_11_384) pass18_11_392) pass18_11_400) pass18_11_408) pass18_11_416) pass18_11_424) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_11 : List Nat := []
theorem final18_11 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_11 retained18_11 :=
  finish18 _ _ _ screened18_11 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_12 : Certificate := ([(0,6),(0,10),(0,11),(1,7),(2,8),(3,8),(4,9),(5,9),(6,10),(6,11),(8,10),(9,11)],[0,6,1,7,8,9,10,11,2,3,4,5],1918156,32)
end Orchard.Orbit
namespace Orchard.Stage
def s18_12_0 : List Triple := Classify.Keys.row 4 0x19027035048
def s18_12_1 : List Triple := Classify.Keys.row 8 0x19025034078168269367456
def s18_12_2 : List Triple := Classify.Keys.row 8 0x19025034078168269356467
def s18_12_3 : List Triple := Classify.Keys.row 8 0x19025034078168246356679
def s18_12_4 : List Triple := Classify.Keys.row 8 0x19025034078168236456679
def s18_12_5 : List Triple := Classify.Keys.row 8 0x19025034078156269367468
def s18_12_6 : List Triple := Classify.Keys.row 8 0x19025034078156267369468
def s18_12_7 : List Triple := Classify.Keys.row 8 0x19025034078156246367689
def s18_12_8 : List Triple := Classify.Keys.row 8 0x19025034078156236467689
def s18_12_9 : List Triple := Classify.Keys.row 8 0x19025034078136269468567
def s18_12_10 : List Triple := Classify.Keys.row 8 0x19025034078136269467568
def s18_12_11 : List Triple := Classify.Keys.row 8 0x19025034078136246567689
def s18_12_12 : List Triple := Classify.Keys.row 7 0x1902304805718b568789
def s18_12_13 : List Triple := Classify.Keys.row 7 0x1902304805716858b789
def s18_12_14 : List Triple := Classify.Keys.row 7 0x1902304805715868978b
def s18_12_15 : List Triple := Classify.Keys.row 8 0x19023045078168269356467
def s18_12_16 : List Triple := Classify.Keys.row 8 0x19023045078168256346679
def s18_12_17 : List Triple := Classify.Keys.row 8 0x19023045078156269367468
def s18_12_18 : List Triple := Classify.Keys.row 8 0x19023045078156267346689
def s18_12_19 : List Triple := Classify.Keys.row 8 0x19023045078136269468567
def s18_12_20 : List Triple := Classify.Keys.row 8 0x19023045078136256467689
def s18_12_21 : List Triple := Classify.Keys.row 8 0x15029037048169267346568
def s18_12_22 : List Triple := Classify.Keys.row 8 0x15029037048169256346678
def s18_12_23 : List Triple := Classify.Keys.row 8 0x15029037048169246356678
def s18_12_24 : List Triple := Classify.Keys.row 8 0x15029037048169236467568
def s18_12_25 : List Triple := Classify.Keys.row 8 0x15029037048169236456678
def s18_12_26 : List Triple := Classify.Keys.row 8 0x15029037048168267369456
def s18_12_27 : List Triple := Classify.Keys.row 8 0x15029037048168256369467
def s18_12_28 : List Triple := Classify.Keys.row 8 0x15029037048168256346679
def s18_12_29 : List Triple := Classify.Keys.row 8 0x15029037048168246369567
def s18_12_30 : List Triple := Classify.Keys.row 8 0x15029037048168246356679
def s18_12_31 : List Triple := Classify.Keys.row 8 0x15029037048168236456679
def s18_12_32 : List Triple := Classify.Keys.row 8 0x15029037048146267369568
def s18_12_33 : List Triple := Classify.Keys.row 8 0x15029037048146267356689
def s18_12_34 : List Triple := Classify.Keys.row 8 0x15029037048146236567689
def s18_12_35 : List Triple := Classify.Keys.row 8 0x15029037048136256467689
def s18_12_36 : List Triple := Classify.Keys.row 8 0x15029037048136246567689
def s18_12_37 : List Triple := Classify.Keys.row 8 0x15029037048126369467568
def s18_12_38 : List Triple := Classify.Keys.row 8 0x15029037048126356467689
def s18_12_39 : List Triple := Classify.Keys.row 8 0x15027034089169256367468
def s18_12_40 : List Triple := Classify.Keys.row 8 0x15027034089169246367568
def s18_12_41 : List Triple := Classify.Keys.row 8 0x15027034089169246356678
def s18_12_42 : List Triple := Classify.Keys.row 8 0x15027034089169236468567
def s18_12_43 : List Triple := Classify.Keys.row 8 0x15027034089169236467568
def s18_12_44 : List Triple := Classify.Keys.row 8 0x15027034089169236456678
def s18_12_45 : List Triple := Classify.Keys.row 8 0x15027034089168269367456
def s18_12_46 : List Triple := Classify.Keys.row 8 0x15027034089168269356467
def s18_12_47 : List Triple := Classify.Keys.row 8 0x15027034089168256369467
def s18_12_48 : List Triple := Classify.Keys.row 8 0x15027034089168246369567
def s18_12_49 : List Triple := Classify.Keys.row 8 0x15027034089168246356679
def s18_12_50 : List Triple := Classify.Keys.row 8 0x15027034089168236456679
def s18_12_51 : List Triple := Classify.Keys.row 8 0x15027034089146269367568
def s18_12_52 : List Triple := Classify.Keys.row 8 0x15027034089136269468567
def s18_12_53 : List Triple := Classify.Keys.row 8 0x15027034089136269467568
def s18_12_54 : List Triple := Classify.Keys.row 8 0x15027034089126369468567
def s18_12_55 : List Triple := Classify.Keys.row 7 0x1502304708918b468578
def s18_12_56 : List Triple := Classify.Keys.row 7 0x1502304708918b458678
def s18_12_57 : List Triple := Classify.Keys.row 7 0x1502304708916848b578
def s18_12_58 : List Triple := Classify.Keys.row 4 0x19025034078
def s18_12_59 : List Triple := Classify.Keys.row 4 0x19023048057
def s18_12_60 : List Triple := Classify.Keys.row 4 0x19023045078
def s18_12_61 : List Triple := Classify.Keys.row 4 0x15029037048
def s18_12_62 : List Triple := Classify.Keys.row 4 0x15027034089
def s18_12_63 : List Triple := Classify.Keys.row 4 0x15023047089
def s18_12_64 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_12_0 : List (List Triple) := [s18_12_1,s18_12_2,s18_12_3,s18_12_4,s18_12_5,s18_12_6,s18_12_7,s18_12_8,s18_12_9,s18_12_10,s18_12_11]
private def maps18_12_0 : List Nat := [946151867448502692682068440383498,869788292501038521850157388791809,869788292501038521850157388791815,946151867448502692682068440383496,946151867448502692682068440383497,869788292501038521850157388791818,869788287949857823984520645050369,869788287949857823984520645050375,869788287949857823984520645050377,869788292501038521850157388791816,946151867448502692682068440383495,869788287949857823984520645050368,946151867448502692682068440383494,946151867448502692682068440383492,946151867448502692682068440383493,946151871999683390547705184124935,869788292501038521850157388791808,869788292501038521850157388791814,869788287949857823984520645050373,869788292501038521850157388791812,869788287949857823984520645050371,869788287949857823984520645050370,946151867448502692682068440383489,946151867448502692682068440383488,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_12_1 : List (List Triple) := [s18_12_12,s18_12_13,s18_12_14]
private def maps18_12_1 : List Nat := [946151871981974516236943951659010,946151871981974516236943951659009,946151871981974516236943951659008]
def kids18_12_2 : List (List Triple) := [s18_12_15,s18_12_16,s18_12_17,s18_12_18,s18_12_19,s18_12_20]
private def maps18_12_2 : List Nat := [946151867448502692682068440383493,869788287967566698295297920729088,946151871981974516236943951659013,869788292501038521850157388791808,946151867448502692682068440383492,946151871981974516236943951659012,946151867466211566992829672849413,869788287949857823984520645050368,869788287949857823984520645050373,869788292483329647539380113113088,946151867466211566992829672849412,869788292501038521850157388791812,946151867448502692682068440383491,946151867466211566992829672849411,946151867448502692682068440383490,946151867466211566992829672849410,946151871981974516236943951659011,869788287949857823984520645050371,946151871981974516236943951659010,869788292501038521850157388791810,946151867466211566992829672849409,946151867448502692682068440383488,869788287949857823984520645050369,946151871981974516236943951659008,946151867466211566992829672849408,946151871999683390547705184124928]
def kids18_12_3 : List (List Triple) := [s18_12_21,s18_12_22,s18_12_23,s18_12_24,s18_12_25,s18_12_26,s18_12_27,s18_12_28,s18_12_29,s18_12_30,s18_12_31,s18_12_32,s18_12_33,s18_12_34,s18_12_35,s18_12_36,s18_12_37,s18_12_38]
private def maps18_12_3 : List Nat := [869788292501038521850157388791822,869788292501038521850157388791814,869788292501038521850157388791825,869788292501038521850157388791811,869788292501038521850157388791824,869788292501038521850157388791823,869788292501038521850157388791816,946151871999683390547705184124942,869788292501038521850157388791821,946151871999683390547705184124941,869788292501038521850157388791813,869788292501038521850157388791808,869788292501038521850157388791820,869788292501038521850157388791819,869788292501038521850157388791818,869788292501038521850157388791817,946151871999683390547705184124936,869788292501038521850157388791815,946151871999683390547705184124934,946151871999683390547705184124933,869788292501038521850157388791812,946151871999683390547705184124931,869788292501038521850157388791810,869788292501038521850157388791809,946151871999683390547705184124928]
def kids18_12_4 : List (List Triple) := [s18_12_39,s18_12_40,s18_12_41,s18_12_42,s18_12_43,s18_12_44,s18_12_45,s18_12_46,s18_12_47,s18_12_48,s18_12_49,s18_12_50,s18_12_51,s18_12_52,s18_12_53,s18_12_54]
private def maps18_12_4 : List Nat := [869788287949857823984520645050377,869788287949857823984520645050371,869788287949857823984520645050381,869788287949857823984520645050383,869788287949857823984520645050375,869788287949857823984520645050376,869788287949857823984520645050372,869788287949857823984520645050382,946151871999683390547705184124941,869788287949857823984520645050374,869788287949857823984520645050368,869788287949857823984520645050369,869788287949857823984520645050380,869788287949857823984520645050379,869788287949857823984520645050378,946151871999683390547705184124937,946151871999683390547705184124936,946151871999683390547705184124935,946151871999683390547705184124934,869788287949857823984520645050373,946151871999683390547705184124932,946151871999683390547705184124931,869788287949857823984520645050370,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_12_5 : List (List Triple) := [s18_12_55,s18_12_56,s18_12_57]
private def maps18_12_5 : List Nat := [946144439826418576542561029849088,946144439826418576542561029849090,946144439826418576542561029849089,946151871981974516236943951659010,946151871981974516236943951659009,946151871981974516236943951659008]
def kids18_12_6 : List (List Triple) := [s18_12_0,s18_12_58,s18_12_59,s18_12_60,s18_12_61,s18_12_62,s18_12_63]
private def maps18_12_6 : List Nat := [946144444359890400097436541124613,946144439826418576542561029849088,946144439826418576542561029849093,946144444359890400097436541124608,869795720123122637989648756113414,869788292483329647539380113113090,946144439808709702231799797383172,946144444342181525786675308658692,946144444342181525786675308658693,946144439808709702231799797383168,946144439808709702231799797383173,946144444342181525786675308658688,869795720140831512300426031792134,869788292501038521850157388791810,946144439826418576542561029849092,946144444359890400097436541124612,946151867466211566992829672849414,946144439826418576542561029849090,946151867448502692682068440383493,869788292483329647539380113113088,946151867466211566992829672849413,946151867448502692682068440383492,869788292501038521850157388791808,946151867466211566992829672849412,946144439808709702231799797383174,946144444359890400097436541124610,946151871981974516236943951659013,869788287949857823984520645050368,869788287949857823984520645050373,946151871981974516236943951659012,869788287967566698295297920729088,869788292501038521850157388791812,946144444359890400097436541124611,946144439826418576542561029849089,869795715589650814434789288050688,946144444359890400097436541124609,869795720123122637989648756113408,869795720123122637989648756113410,869795715607359688745566563729408,869795720140831512300426031792128,869795720140831512300426031792130,869788287949857823984520645050371,946151867466211566992829672849410,946151871981974516236943951659010,946151867466211566992829672849409,946151867448502692682068440383488,869788287949857823984520645050369,946151871981974516236943951659008,946151867466211566992829672849408,946151871999683390547705184124928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_12_0L : allSteps graph18_12.1 kids18_12_0 (List.take 13 (starPaths graph18_12.1 s18_12_58 0xba9875432106 8)) (List.take 13 maps18_12_0) = true := by decide +kernel
  private theorem pass18_12_0R : allSteps graph18_12.1 kids18_12_0 (List.drop 13 (starPaths graph18_12.1 s18_12_58 0xba9875432106 8)) (List.drop 13 maps18_12_0) = true := by decide +kernel
  private theorem pass18_12_0 : allSteps graph18_12.1 kids18_12_0 (starPaths graph18_12.1 s18_12_58 0xba9875432106 8) maps18_12_0 = true := divide 13 pass18_12_0L pass18_12_0R
  theorem branch18_12_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_12_0, Remainder graph18_12.1 B m keys) :
      Remainder graph18_12.1 s18_12_58 m keys :=
    reduce 0xba9875432106 8 maps18_12_0 pass18_12_0 h
  private theorem pass18_12_1 : allSteps graph18_12.1 kids18_12_1 (starPaths graph18_12.1 s18_12_59 0xba9765432108 8) maps18_12_1 = true := by decide +kernel
  theorem branch18_12_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_12_1, Remainder graph18_12.1 B m keys) :
      Remainder graph18_12.1 s18_12_59 m keys :=
    reduce 0xba9765432108 8 maps18_12_1 pass18_12_1 h
  private theorem pass18_12_2L : allSteps graph18_12.1 kids18_12_2 (List.take 13 (starPaths graph18_12.1 s18_12_60 0xba9875432106 8)) (List.take 13 maps18_12_2) = true := by decide +kernel
  private theorem pass18_12_2R : allSteps graph18_12.1 kids18_12_2 (List.drop 13 (starPaths graph18_12.1 s18_12_60 0xba9875432106 8)) (List.drop 13 maps18_12_2) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_12_2 : allSteps graph18_12.1 kids18_12_2 (starPaths graph18_12.1 s18_12_60 0xba9875432106 8) maps18_12_2 = true := divide 13 pass18_12_2L pass18_12_2R
  theorem branch18_12_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_12_2, Remainder graph18_12.1 B m keys) :
      Remainder graph18_12.1 s18_12_60 m keys :=
    reduce 0xba9875432106 8 maps18_12_2 pass18_12_2 h
  private theorem pass18_12_3L : allSteps graph18_12.1 kids18_12_3 (List.take 12 (starPaths graph18_12.1 s18_12_61 0xba9875432106 8)) (List.take 12 maps18_12_3) = true := by decide +kernel
  private theorem pass18_12_3R : allSteps graph18_12.1 kids18_12_3 (List.drop 12 (starPaths graph18_12.1 s18_12_61 0xba9875432106 8)) (List.drop 12 maps18_12_3) = true := by decide +kernel
  private theorem pass18_12_3 : allSteps graph18_12.1 kids18_12_3 (starPaths graph18_12.1 s18_12_61 0xba9875432106 8) maps18_12_3 = true := divide 12 pass18_12_3L pass18_12_3R
  theorem branch18_12_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_12_3, Remainder graph18_12.1 B m keys) :
      Remainder graph18_12.1 s18_12_61 m keys :=
    reduce 0xba9875432106 8 maps18_12_3 pass18_12_3 h
  private theorem pass18_12_4L : allSteps graph18_12.1 kids18_12_4 (List.take 12 (starPaths graph18_12.1 s18_12_62 0xba9875432106 8)) (List.take 12 maps18_12_4) = true := by decide +kernel
  private theorem pass18_12_4R : allSteps graph18_12.1 kids18_12_4 (List.drop 12 (starPaths graph18_12.1 s18_12_62 0xba9875432106 8)) (List.drop 12 maps18_12_4) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_12_4 : allSteps graph18_12.1 kids18_12_4 (starPaths graph18_12.1 s18_12_62 0xba9875432106 8) maps18_12_4 = true := divide 12 pass18_12_4L pass18_12_4R
  theorem branch18_12_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_12_4, Remainder graph18_12.1 B m keys) :
      Remainder graph18_12.1 s18_12_62 m keys :=
    reduce 0xba9875432106 8 maps18_12_4 pass18_12_4 h
  private theorem pass18_12_5 : allSteps graph18_12.1 kids18_12_5 (starPaths graph18_12.1 s18_12_63 0xba9765432108 8) maps18_12_5 = true := by decide +kernel
  theorem branch18_12_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_12_5, Remainder graph18_12.1 B m keys) :
      Remainder graph18_12.1 s18_12_63 m keys :=
    reduce 0xba9765432108 8 maps18_12_5 pass18_12_5 h
  private theorem pass18_12_6LL : allSteps graph18_12.1 kids18_12_6 (List.take 12 (List.take 25 (starPaths graph18_12.1 s18_12_64 0xba9876543210 8))) (List.take 12 (List.take 25 maps18_12_6)) = true := by decide +kernel
  private theorem pass18_12_6LR : allSteps graph18_12.1 kids18_12_6 (List.drop 12 (List.take 25 (starPaths graph18_12.1 s18_12_64 0xba9876543210 8))) (List.drop 12 (List.take 25 maps18_12_6)) = true := by decide +kernel
  private theorem pass18_12_6L : allSteps graph18_12.1 kids18_12_6 (List.take 25 (starPaths graph18_12.1 s18_12_64 0xba9876543210 8)) (List.take 25 maps18_12_6) = true := divide 12 pass18_12_6LL pass18_12_6LR
  private theorem pass18_12_6RL : allSteps graph18_12.1 kids18_12_6 (List.take 12 (List.drop 25 (starPaths graph18_12.1 s18_12_64 0xba9876543210 8))) (List.take 12 (List.drop 25 maps18_12_6)) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_12_6RR : allSteps graph18_12.1 kids18_12_6 (List.drop 12 (List.drop 25 (starPaths graph18_12.1 s18_12_64 0xba9876543210 8))) (List.drop 12 (List.drop 25 maps18_12_6)) = true := by decide +kernel
  private theorem pass18_12_6R : allSteps graph18_12.1 kids18_12_6 (List.drop 25 (starPaths graph18_12.1 s18_12_64 0xba9876543210 8)) (List.drop 25 maps18_12_6) = true := divide 12 pass18_12_6RL pass18_12_6RR
  private theorem pass18_12_6 : allSteps graph18_12.1 kids18_12_6 (starPaths graph18_12.1 s18_12_64 0xba9876543210 8) maps18_12_6 = true := divide 25 pass18_12_6L pass18_12_6R
  theorem branch18_12_6 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_12_6, Remainder graph18_12.1 B m keys) :
      Remainder graph18_12.1 s18_12_64 m keys :=
    reduce 0xba9876543210 8 maps18_12_6 pass18_12_6 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_12 : List Nat := [0x79a67847b4583ab35626925b24a23718b15a146139089057034012,0x79a56847845b3ab36727b26924a23518b15a146139089057034012,0x6795684ab47837a35b29a27b24523618b15a146139089057034012,0x78b67947a4583ab35629a25b24623716815a14b139089057034012,0x67858b47a45639a37b27925a24b2361ab169148135089057034012,0x78b56847a45b39a36727925a24623b1ab169148135089057034012,0x79a56847845b3ab36727b25a24623918b16914a135089057034012,0x7ab56847845b39a36727925a24623b18b16914a135089057034012,0x78b5ab47a46837935629a26724523b16915814b13a089057034012,0x6785ab47a45837b36927925624b23a19a18b146135089057034012,0x6785ab47b45837a36927925624a23b19a18b146135089057034012,0x78b5ab46745837a36927925624a23b19a16814b135089057034012,0x6795684ab47837a35b27b25a24623919a18b145136089057034012,0x6795684ab47837b35a27a25b24623919a18b145136089057034012,0x78b56846745a3ab37927a26924b23519a15b148136089057034012,0x6785ab48b47a37935627b26924523a19a15814613b089057034012,0x78b56747a46839a35b27925a24b2361ab169158134089045037012,0x67857b48b47a39a35627925a24623b1ab169158134089045037012,0x67957848b47a3ab35627b25a24623919a16815b134089045037012,0x78b56747a46839a35b26925a24b2371ab189145136079058034012,0x78b56747a46839a35b2ab26924523718915a14b136079058034012,0x78b5ab47a46836935729a26724523b18915614b13a079058034012,0x78b57a46845b39a3672ab26924723518915614a13b079058034012,0x78b5ab46845737a36929a26724b23518915614a13b079058034012,0x78b5ab46845739a36727a26924b23518915614a13b079058034012,0x79a78b56746835a34b26925b24a2371ab189145136058047039012,0x79a78b56746835b34a26925a24b2371ab189145136058047039012,0x79a78b46845a36735b26925724b23a1ab189156134058047039012,0x67857a48b45639a37b2ab26924723518915b14a136079058034012,0x7ab67848b45639a35726925a24723b18915b14a136079058034012,0x67857b48b47a39a3562ab26924523718915a14613b079058034012,0x7ab67848b45739a35626925b24a23718915a14613b079058034012,0x67857b48b45a37a36929a25624723b1ab189146135079058034012,0x7ab67848b45a36935729a25624723b18915b14613a079058034012,0x79a58b47b46836735a26925724a23b1ab189156134078045039012,0x67958b47a46837b35a29a25724b2361ab189156134078045039012,0x79a56848b46737b35a2ab26925723418915b14a136078045039012,0x79a56848b4673ab35727b26925a23418915b14a136078045039012,0x79a57b56848b36734a2ab26924723518915a14613b078045039012,0x7ab67956848b35734a29a25b24723618915a14613b078045039012,0x78b68947a4563ab35726725a24b23919a15b148136079058034012,0x78b68946745a37a35b29a25724b2361ab156148139079058034012,0x6895674ab47837a35b29a27b24523618b15a146139079058034012,0x78957a46845b3ab36727b26924a23519a18b156134058047039012,0x78957b46845a3ab36727a26924b23519a18b156134058047039012,0x7895674ab46837a35b27b26925a23419a18b145136058047039012,0x7895674ab46837b35a27a26925b23419a18b145136058047039012]
theorem sub18_12 : reps18_12 ⊆ reps18_12 := fun _ h => h
private def u18_12_0x0 := Classify.Keys.row 5 0x019027035048689
private def u18_12_0x1 := Classify.Keys.row 5 0x019027035048789
private def u18_12_0x1x0 := Classify.Keys.row 6 0x019027035048789168
private def u18_12_0x1x1 := Classify.Keys.row 6 0x019027035048789568
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_12_0x0 : Remainder graph18_12.1 u18_12_0x0 18 reps18_12 :=
    close reps18_12 [x17,x47,x56,x27,x35,x57,x15,x24,x32,x39,x45,x11,x12,x13,x14,x19,x21,x22,x23,x28,x30,x33,x36,x38,x40,x46,x49,x58] [869787823740079636392156130541578, 869787823740079636392156130541577, 946143975581222640328658007195660, 946143975581222640328658007195661, 946151407772196328644563393937416, 946151403221015630778926650195973, 869787828273551459947015598604303, 946144439826418576542561029849130, 946144439826418576542561029849128, 946151403221015630778926650195974, 869787828273551459947015598604288, 869795251379872626842424773541899, 946151403221015630778926650195975, 946144439826418576542561029849129] sub18_12 (by decide +kernel)
  private theorem end18_12_0x1x0 : Remainder graph18_12.1 u18_12_0x1x0 18 reps18_12 :=
    close reps18_12 [x47,x53,x27,x35,x11,x12,x13,x14,x19,x51,x24,x32,x39,x33,x40,x46,x58,x21,x22,x23,x28,x30,x38,x43] [946144439826418576542561029849119, 946144439826418576542561029849118, 946144439826418576542561029849117, 946144439826418576542561029849116, 869787828273551459947015598604319, 946144439826418576542561029849121, 946144439826418576542561029849120, 869787828273551459947015598604318] sub18_12 (by decide +kernel)
  private theorem end18_12_0x1x1 : Remainder graph18_12.1 u18_12_0x1x1 18 reps18_12 :=
    close reps18_12 [x17,x53,x27,x35,x46,x14,x23,x38,x49,x51,x15,x33,x40,x58,x11,x12,x13,x21,x22,x28,x30,x43] [946144439826418576542561029849107, 946144439826418576542561029849110, 946144439826418576542561029849112, 946144439826418576542561029849108, 946144439826418576542561029849111, 946144439826418576542561029849109] sub18_12 (by decide +kernel)
  private theorem end18_12_0x1 : Remainder graph18_12.1 u18_12_0x1 18 reps18_12 := by
    apply split_at [x52]
    have h : ends graph18_12.1 u18_12_0x1 [x52] = [u18_12_0x1x0,u18_12_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_12_0x1x0,List.forall_mem_cons.mpr ⟨end18_12_0x1x1,(by simp)⟩⟩
  theorem end18_12_0 : Remainder graph18_12.1 s18_12_0 18 reps18_12 := by
    apply split_at [x60]
    have h : ends graph18_12.1 s18_12_0 [x60] = [u18_12_0x0,u18_12_0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_12_0x0,List.forall_mem_cons.mpr ⟨end18_12_0x1,(by simp)⟩⟩
  theorem end18_12_1 : Remainder graph18_12.1 s18_12_1 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
  theorem end18_12_2 : Remainder graph18_12.1 s18_12_2 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
  theorem end18_12_3 : Remainder graph18_12.1 s18_12_3 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_12_4 : Remainder graph18_12.1 s18_12_4 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
  theorem end18_12_5 : Remainder graph18_12.1 s18_12_5 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
  theorem end18_12_6 : Remainder graph18_12.1 s18_12_6 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
  theorem end18_12_7 : Remainder graph18_12.1 s18_12_7 18 reps18_12 :=
    close reps18_12 [x17,x41,x47,x27,x35,x57,x11,x12,x13,x19,x21,x25,x28,x31,x38,x40,x43,x46] [869795251379872626842424773541891, 946143980114694463883533518471171] sub18_12 (by decide +kernel)
  theorem end18_12_8 : Remainder graph18_12.1 s18_12_8 18 reps18_12 :=
    close reps18_12 [x17,x41,x47,x27,x35,x11,x12,x22,x25,x31,x38,x43,x46,x58] [869787828255842585636238322925585, 869795251379872626842424773541906] sub18_12 (by decide +kernel)
  theorem end18_12_9 : Remainder graph18_12.1 s18_12_9 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
  theorem end18_12_10 : Remainder graph18_12.1 s18_12_10 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
  theorem end18_12_11 : Remainder graph18_12.1 s18_12_11 18 reps18_12 :=
    close reps18_12 [x11,x17,x41,x47,x27,x35,x57,x13,x14,x21,x25] [] sub18_12 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_12_12 : Remainder graph18_12.1 s18_12_12 18 reps18_12 :=
    close reps18_12 [x53,x27,x35,x14,x15,x11,x12,x13,x50,x23,x31,x38,x51,x59,x25,x33,x40,x29,x37,x44] [869788287949857823984520645050404, 869788287967566698295297920729122, 869788287949857823984520645050406, 869788287949857823984520645050405, 869788287949857823984520645050402, 869788287967566698295297920729126, 869788287967566698295297920729124, 869788287967566698295297920729125] sub18_12 (by decide +kernel)
  theorem end18_12_13 : Remainder graph18_12.1 s18_12_13 18 reps18_12 :=
    close reps18_12 [x53,x27,x35,x14,x20,x11,x12,x13,x45,x23,x31,x38,x51,x59,x25,x33,x40,x29,x37,x44] [869787828255842585636238322925597, 946143980114694463883533518471203, 946143975581222640328658007195687, 869787828255842585636238322925596, 946143980132403338194294750937123, 946143975598931514639419239661607, 869787828273551459947015598604317, 869787828273551459947015598604316] sub18_12 (by decide +kernel)
  theorem end18_12_14 : Remainder graph18_12.1 s18_12_14 18 reps18_12 :=
    close reps18_12 [x27,x57,x35,x15,x20,x11,x12,x13,x45,x50,x23,x31,x38,x51,x25,x33,x40,x29,x37] [946151407772196328644563393937424, 946143975581222640328658007195650, 946151407754487454333802161471504, 946143975598931514639419239661570] sub18_12 (by decide +kernel)
  theorem end18_12_15 : Remainder graph18_12.1 s18_12_15 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
  theorem end18_12_16 : Remainder graph18_12.1 s18_12_16 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
  theorem end18_12_17 : Remainder graph18_12.1 s18_12_17 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
  theorem end18_12_18 : Remainder graph18_12.1 s18_12_18 18 reps18_12 :=
    close reps18_12 [x47,x17,x27,x35,x11,x12,x22] [] sub18_12 (by decide +kernel)
  theorem end18_12_19 : Remainder graph18_12.1 s18_12_19 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_12_20 : Remainder graph18_12.1 s18_12_20 18 reps18_12 :=
    close reps18_12 [x41,x17,x47,x27,x35,x11,x13,x14,x19,x22,x25,x28,x30,x31,x46,x58] [869787828273551459947015598604292, 946151403221015630778926650195972] sub18_12 (by decide +kernel)
  theorem end18_12_21 : Remainder graph18_12.1 s18_12_21 18 reps18_12 :=
    close reps18_12 [x60,x17,x35,x11,x12,x13,x22,x23,x28,x31,x38,x40,x46,x58] [946143980132403338194294750937108, 946143980132403338194294750937107] sub18_12 (by decide +kernel)
  theorem end18_12_22 : Remainder graph18_12.1 s18_12_22 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
  theorem end18_12_23 : Remainder graph18_12.1 s18_12_23 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
  theorem end18_12_24 : Remainder graph18_12.1 s18_12_24 18 reps18_12 :=
    close reps18_12 [x60,x17,x35,x11,x12,x22,x23,x25,x31,x38,x43,x46,x58] [869787828255842585636238322925606, 869787828273551459947015598604322] sub18_12 (by decide +kernel)
  theorem end18_12_25 : Remainder graph18_12.1 s18_12_25 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
  theorem end18_12_26 : Remainder graph18_12.1 s18_12_26 18 reps18_12 :=
    close reps18_12 [x60,x47,x18,x11,x12,x13,x21,x22,x23,x28,x30,x36,x40,x46] [946143975598931514639419239661604, 946143975598931514639419239661605] sub18_12 (by decide +kernel)
  theorem end18_12_27 : Remainder graph18_12.1 s18_12_27 18 reps18_12 :=
    close reps18_12 [x60,x47,x18,x11,x12,x13,x21,x22,x25,x30,x36,x43,x46] [869787828273551459947015598604312, 869787828273551459947015598604310] sub18_12 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_12_28 : Remainder graph18_12.1 s18_12_28 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
  theorem end18_12_29 : Remainder graph18_12.1 s18_12_29 18 reps18_12 :=
    close reps18_12 [x60,x47,x18,x11,x12,x13,x21,x23,x25,x30,x31,x36,x38,x40] [869787823740079636392156130541591, 869787823740079636392156130541589] sub18_12 (by decide +kernel)
  theorem end18_12_30 : Remainder graph18_12.1 s18_12_30 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
  theorem end18_12_31 : Remainder graph18_12.1 s18_12_31 18 reps18_12 :=
    close reps18_12 [x60] [] sub18_12 (by decide +kernel)
  theorem end18_12_32 : Remainder graph18_12.1 s18_12_32 18 reps18_12 :=
    close reps18_12 [x60,x17,x56,x18,x57,x11,x12,x19,x21,x22,x23,x28,x30,x31,x36,x38,x40,x43,x46,x49,x58] [869795715589650814434789288050714, 869795715589650814434789288050713, 946143980132403338194294750937134, 946144439808709702231799797383213, 946143980132403338194294750937133, 946144439808709702231799797383214, 869795255913344450397284241604654, 869795255913344450397284241604653, 869795715589650814434789288050733, 946144439808709702231799797383193, 869795715589650814434789288050734, 946144439808709702231799797383194] sub18_12 (by decide +kernel)
  theorem end18_12_33 : Remainder graph18_12.1 s18_12_33 18 reps18_12 :=
    close reps18_12 [x17,x47,x18,x35,x57,x11,x21,x22,x23,x30,x36,x38,x40,x49] [946143975598931514639419239661582, 869795255895635576086506965925902] sub18_12 (by decide +kernel)
  theorem end18_12_34 : Remainder graph18_12.1 s18_12_34 18 reps18_12 :=
    close reps18_12 [x17,x47] [] sub18_12 (by decide +kernel)
  theorem end18_12_35 : Remainder graph18_12.1 s18_12_35 18 reps18_12 :=
    close reps18_12 [x17,x47,x18,x35] [] sub18_12 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_12_36 : Remainder graph18_12.1 s18_12_36 18 reps18_12 :=
    close reps18_12 [x17,x47] [] sub18_12 (by decide +kernel)
  theorem end18_12_37 : Remainder graph18_12.1 s18_12_37 18 reps18_12 :=
    close reps18_12 [x60,x17,x56,x18,x57,x12,x13,x19,x21,x22,x23,x25,x28,x30,x31,x36,x38,x43,x46,x49,x58] [946151407772196328644563393937435, 869795715589650814434789288050715, 946144439808709702231799797383212, 869787828273551459947015598604332, 946144439808709702231799797383211, 869787828273551459947015598604331, 946151407772196328644563393937451, 946151407772196328644563393937452, 869795715589650814434789288050731, 946144439808709702231799797383195, 869795715589650814434789288050732, 869787828273551459947015598604315] sub18_12 (by decide +kernel)
  theorem end18_12_38 : Remainder graph18_12.1 s18_12_38 18 reps18_12 :=
    close reps18_12 [x17,x47,x18,x35,x57,x13,x21,x22,x23,x25,x30,x36,x38,x49] [946151403238724505089687882661889, 869787828255842585636238322925569] sub18_12 (by decide +kernel)
  theorem end18_12_39 : Remainder graph18_12.1 s18_12_39 18 reps18_12 :=
    close reps18_12 [x17,x47,x27,x35,x57,x11,x12,x28,x31,x38,x40] [869795715589650814434789288050699] sub18_12 (by decide +kernel)
  theorem end18_12_40 : Remainder graph18_12.1 s18_12_40 18 reps18_12 :=
    close reps18_12 [x57,x17,x41,x56,x27,x11,x12,x23,x31,x38,x43] [946144444359890400097436541124621, 946144444359890400097436541124620] sub18_12 (by decide +kernel)
  theorem end18_12_41 : Remainder graph18_12.1 s18_12_41 18 reps18_12 :=
    close reps18_12 [x17,x41,x47,x27,x35,x57,x11,x12,x13,x19,x21,x23,x33,x36,x38,x40,x43,x46] [869795715589650814434789288050691, 946144444359890400097436541124611] sub18_12 (by decide +kernel)
  theorem end18_12_42 : Remainder graph18_12.1 s18_12_42 18 reps18_12 :=
    close reps18_12 [x17,x47] [] sub18_12 (by decide +kernel)
  theorem end18_12_43 : Remainder graph18_12.1 s18_12_43 18 reps18_12 :=
    close reps18_12 [x56,x17,x27,x35,x11,x12,x22,x31,x43,x46] [946144444359890400097436541124610] sub18_12 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_12_44 : Remainder graph18_12.1 s18_12_44 18 reps18_12 :=
    close reps18_12 [x47,x17,x27,x35,x11,x12,x22] [] sub18_12 (by decide +kernel)
  theorem end18_12_45 : Remainder graph18_12.1 s18_12_45 18 reps18_12 :=
    close reps18_12 [x57,x41,x47,x18,x11,x13,x19,x21,x22,x23,x28,x31] [] sub18_12 (by decide +kernel)
  theorem end18_12_46 : Remainder graph18_12.1 s18_12_46 18 reps18_12 :=
    close reps18_12 [x41,x47,x56,x18,x35,x57,x11,x12,x13,x19,x21,x22,x23,x33,x36,x38,x43,x46,x49,x58] [946144444359890400097436541124608, 869795715589650814434789288050694, 869795715589650814434789288050693, 946144444359890400097436541124623, 869795715589650814434789288050695] sub18_12 (by decide +kernel)
  theorem end18_12_47 : Remainder graph18_12.1 s18_12_47 18 reps18_12 :=
    close reps18_12 [x57,x41,x47,x56,x18,x12,x13,x21,x22,x31,x49] [946144444359890400097436541124618, 946144444359890400097436541124617] sub18_12 (by decide +kernel)
  theorem end18_12_48 : Remainder graph18_12.1 s18_12_48 18 reps18_12 :=
    close reps18_12 [x57,x41,x47,x56,x18,x12,x13,x21,x23,x28,x31,x33,x38] [869795715589650814434789288050696] sub18_12 (by decide +kernel)
  theorem end18_12_49 : Remainder graph18_12.1 s18_12_49 18 reps18_12 :=
    close reps18_12 [x13,x41,x47,x56,x18,x27,x35,x11,x12,x21] [] sub18_12 (by decide +kernel)
  theorem end18_12_50 : Remainder graph18_12.1 s18_12_50 18 reps18_12 :=
    close reps18_12 [x41,x47,x18,x27,x35,x11,x12,x13,x19,x22,x23,x31,x33,x40,x58] [946144444359890400097436541124612, 869795715589650814434789288050692] sub18_12 (by decide +kernel)
  theorem end18_12_51 : Remainder graph18_12.1 s18_12_51 18 reps18_12 :=
    close reps18_12 [x17,x41,x18,x35,x57,x11,x21,x22,x31,x36,x38,x43,x46] [946144444359890400097436541124622, 869795715589650814434789288050702] sub18_12 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_12_52 : Remainder graph18_12.1 s18_12_52 18 reps18_12 :=
    close reps18_12 [x17,x47] [] sub18_12 (by decide +kernel)
  theorem end18_12_53 : Remainder graph18_12.1 s18_12_53 18 reps18_12 :=
    close reps18_12 [x56,x17,x18,x35,x11,x21,x22,x31,x36,x38,x43,x46] [946144444359890400097436541124609, 869795715589650814434789288050689] sub18_12 (by decide +kernel)
  theorem end18_12_54 : Remainder graph18_12.1 s18_12_54 18 reps18_12 :=
    close reps18_12 [x17,x47] [] sub18_12 (by decide +kernel)
  theorem end18_12_55 : Remainder graph18_12.1 s18_12_55 18 reps18_12 :=
    close reps18_12 [x45,x13,x15,x18,x11,x12,x38,x44,x22,x30,x50,x23,x31,x51,x57,x59,x25,x33,x27,x35] [946143975581222640328658007195689, 946151403221015630778926650196010, 946143975598931514639419239661609, 946151403238724505089687882661930] sub18_12 (by decide +kernel)
  theorem end18_12_56 : Remainder graph18_12.1 s18_12_56 18 reps18_12 :=
    close reps18_12 [x45,x13,x15,x18,x11,x12,x39,x44,x22,x30,x46,x50,x23,x31,x53,x57,x59,x27,x35] [869795715607359688745566563729426, 869795255913344450397284241604648, 869795715589650814434789288050706, 869795255895635576086506965925928] sub18_12 (by decide +kernel)
  theorem end18_12_57 : Remainder graph18_12.1 s18_12_57 18 reps18_12 :=
    close reps18_12 [x13,x18,x20,x38,x39,x22,x30,x45,x50,x23,x31,x51,x53,x24,x57,x59,x25,x33,x27,x35] [869795715607359688745566563729424, 869795715607359688745566563729425, 869795715589650814434789288050704, 869795715589650814434789288050705] sub18_12 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_12_0 : Remainder graph18_12.1 s18_12_58 18 reps18_12 := by
    apply branch18_12_0
    unfold kids18_12_0
    exact List.forall_mem_cons.mpr ⟨end18_12_1,List.forall_mem_cons.mpr ⟨end18_12_2,List.forall_mem_cons.mpr ⟨end18_12_3,List.forall_mem_cons.mpr ⟨end18_12_4,List.forall_mem_cons.mpr ⟨end18_12_5,List.forall_mem_cons.mpr ⟨end18_12_6,List.forall_mem_cons.mpr ⟨end18_12_7,List.forall_mem_cons.mpr ⟨end18_12_8,List.forall_mem_cons.mpr ⟨end18_12_9,List.forall_mem_cons.mpr ⟨end18_12_10,List.forall_mem_cons.mpr ⟨end18_12_11,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_12_1 : Remainder graph18_12.1 s18_12_59 18 reps18_12 := by
    apply branch18_12_1
    unfold kids18_12_1
    exact List.forall_mem_cons.mpr ⟨end18_12_12,List.forall_mem_cons.mpr ⟨end18_12_13,List.forall_mem_cons.mpr ⟨end18_12_14,(by simp)⟩⟩⟩
  private theorem joined18_12_2 : Remainder graph18_12.1 s18_12_60 18 reps18_12 := by
    apply branch18_12_2
    unfold kids18_12_2
    exact List.forall_mem_cons.mpr ⟨end18_12_15,List.forall_mem_cons.mpr ⟨end18_12_16,List.forall_mem_cons.mpr ⟨end18_12_17,List.forall_mem_cons.mpr ⟨end18_12_18,List.forall_mem_cons.mpr ⟨end18_12_19,List.forall_mem_cons.mpr ⟨end18_12_20,(by simp)⟩⟩⟩⟩⟩⟩
  private theorem joined18_12_3 : Remainder graph18_12.1 s18_12_61 18 reps18_12 := by
    apply branch18_12_3
    unfold kids18_12_3
    exact List.forall_mem_cons.mpr ⟨end18_12_21,List.forall_mem_cons.mpr ⟨end18_12_22,List.forall_mem_cons.mpr ⟨end18_12_23,List.forall_mem_cons.mpr ⟨end18_12_24,List.forall_mem_cons.mpr ⟨end18_12_25,List.forall_mem_cons.mpr ⟨end18_12_26,List.forall_mem_cons.mpr ⟨end18_12_27,List.forall_mem_cons.mpr ⟨end18_12_28,List.forall_mem_cons.mpr ⟨end18_12_29,List.forall_mem_cons.mpr ⟨end18_12_30,List.forall_mem_cons.mpr ⟨end18_12_31,List.forall_mem_cons.mpr ⟨end18_12_32,List.forall_mem_cons.mpr ⟨end18_12_33,List.forall_mem_cons.mpr ⟨end18_12_34,List.forall_mem_cons.mpr ⟨end18_12_35,List.forall_mem_cons.mpr ⟨end18_12_36,List.forall_mem_cons.mpr ⟨end18_12_37,List.forall_mem_cons.mpr ⟨end18_12_38,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_12_4 : Remainder graph18_12.1 s18_12_62 18 reps18_12 := by
    apply branch18_12_4
    unfold kids18_12_4
    exact List.forall_mem_cons.mpr ⟨end18_12_39,List.forall_mem_cons.mpr ⟨end18_12_40,List.forall_mem_cons.mpr ⟨end18_12_41,List.forall_mem_cons.mpr ⟨end18_12_42,List.forall_mem_cons.mpr ⟨end18_12_43,List.forall_mem_cons.mpr ⟨end18_12_44,List.forall_mem_cons.mpr ⟨end18_12_45,List.forall_mem_cons.mpr ⟨end18_12_46,List.forall_mem_cons.mpr ⟨end18_12_47,List.forall_mem_cons.mpr ⟨end18_12_48,List.forall_mem_cons.mpr ⟨end18_12_49,List.forall_mem_cons.mpr ⟨end18_12_50,List.forall_mem_cons.mpr ⟨end18_12_51,List.forall_mem_cons.mpr ⟨end18_12_52,List.forall_mem_cons.mpr ⟨end18_12_53,List.forall_mem_cons.mpr ⟨end18_12_54,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_12_5 : Remainder graph18_12.1 s18_12_63 18 reps18_12 := by
    apply branch18_12_5
    unfold kids18_12_5
    exact List.forall_mem_cons.mpr ⟨end18_12_55,List.forall_mem_cons.mpr ⟨end18_12_56,List.forall_mem_cons.mpr ⟨end18_12_57,(by simp)⟩⟩⟩
  private theorem joined18_12_6 : Remainder graph18_12.1 s18_12_64 18 reps18_12 := by
    apply branch18_12_6
    unfold kids18_12_6
    exact List.forall_mem_cons.mpr ⟨end18_12_0,List.forall_mem_cons.mpr ⟨joined18_12_0,List.forall_mem_cons.mpr ⟨joined18_12_1,List.forall_mem_cons.mpr ⟨joined18_12_2,List.forall_mem_cons.mpr ⟨joined18_12_3,List.forall_mem_cons.mpr ⟨joined18_12_4,List.forall_mem_cons.mpr ⟨joined18_12_5,(by simp)⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_12 : Pack.Checked graph18_12.1 18 reps18_12 :=
  Orchard.Stage.finish joined18_12_6
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Keys.Kernel Classify.Twelve
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem good18_12L : passes 18 (reps18_12.take 23) = true := by decide +kernel
  private theorem good18_12R : passes 18 (reps18_12.drop 23) = true := by decide +kernel
  private theorem good18_12 : passes 18 reps18_12 = true := divide 23 good18_12L good18_12R
end
theorem valid18_12 : ∀ k ∈ reps18_12, Packing (Keys.row 18 k) := sound good18_12
end Classify.Pack.Term
namespace Audit.Short
open Audit.Screen
def openCases18_12 : List Nat := []
def set18_12_0 : List Pair := (Classify.Pack.Term.reps18_12.drop 0).zip [.s 0x2000300010100000b00000022030201000068000e0206001800200108006200ca039b,.s 0x1280108001300010100050408020100010600260006041e01200812001801d609a9,.s 0x11002000210001040a0011000206000108000000060204000a012808020942081a0160,.s 0x10003020b010000020303000401060024004c0018040401140008000005d000c00368,.s 0x10008000201010002020201000006041201200000011004080106001a00aa01dc0c0d,.s 0x20001000a010000000121032405040120001000020314002200de0100049800040fd6,.s 0x300000001000203020300000e0094000a011000040012019200000002000201da01ea,.s 0x200090008010000010002000001140402001000020002010000d6000205c0015c0384]
def set18_12_8 : List Pair := (Classify.Pack.Term.reps18_12.drop 8).zip [.s 0x2000201410223050001030504011201500014041a012400000052041000d8080a2765,.s 0x86030101010203100301230102011a00200184006611800032008e021a01ea00421aa7,.s 0x603020200020001130361010c003e014000940364008001200040020a00e2004e28ce,.s 0xa000a0100001300500204050404460006030200020500011c0008042200402366,.s 0x2010000030000000a011102040306000a00080000000201c2001400100088010203a0,.s 0x1002230301008204020002000e01a20010000000400580009200040810098a08c012cf,.s 0x101220002000204030006050201020102000000040004012e0008002808c605a6,.s 0x40004000201430508013901040202011204420524030000060410001200c808d22ba1]
def set18_12_16 : List Pair := (Classify.Pack.Term.reps18_12.drop 16).zip [.s 0x2000430020060000820c0a02400082000003000c0a0020214c0400004601064040,.s 0x2010300030141060b002304080342001a010600280200000220d00010000000ee0225,.s 0x450104000110020008001101000206090208401100021202120196001201d20cd8292e,.s 0x908000141011004000000010000001100000200240022040000300450000a2112050c,.s 0x908020040003305010001000004000416000404280042101200020418012021c2000c,.a 0x907188054661572735a4a13b5f5240b14230123412340 0x80000586 19 [0xc2000129a,0x820080804820500000478b],.s 0x120003002b110200000102000204000490004c0400050e0004010400181420008802c7,.s 0x300000a0202000a0002001100000616042001c000220402040001200200000a00d0008c]
def set18_12_24 : List Pair := (Classify.Pack.Term.reps18_12.drop 24).zip [.s 0x8000a00020402000601020000000200080020010000000012040205560522,.s 0x300010005000000050103000200020302046200260020020a050400040192000001ee,.s 0x130001002200000005010308021100020000600022002002420100000400d200180221,.s 0x1000504010002001b00120002000600020002002000220202041c000c0142011000e4,.s 0x3004100010000090203020006002400a820000106001401440018090a002200d01101,.s 0x3020000020001000b012001060302017a011200000012011601220312001200de0646,.s 0x300010141040a00220006030001c0002400040314002001060540000220920709,.s 0x200080202030b0120022405020146000e0108034601040104001a042a00de10ce]
def set18_12_32 : List Pair := (Classify.Pack.Term.reps18_12.drop 32).zip [.s 0x1030100020302000a00240002010000060004012200400002000201d60109,.s 0x20008030102020002000a0134000a010400000502000401060012050a01d00086,.s 0x203000103010130040a01020406020001520010002a0422021005d4041600dc017801c6,.s 0x1000000030100000900810000030400800104030200080138004e001001040008408e,.s 0x50101011101910409009303000000000209000022002200920018049000101000400a,.s 0x1050111019000000013040000020000010a000200240000051a069401060100002d,.s 0x2001000020906020000060000031004c800000100020a0000090000d600000303,.s 0x101030303000600020102002403020106000e0040013a00220010030401482048]
def set18_12_40 : List Pair := (Classify.Pack.Term.reps18_12.drop 40).zip [.s 0x100020102000200030106000601020100000000040002013c0012000801cc0584,.s 0x1010a000100020002000205060102010200040408000801080012000800c603e4,.s 0x3000023000104080010010006040042000c00040306000c00400040000209d822a8,.s 0x3000300030006000200020002000200000002008a0000010001000066,.s 0x100010900090300030300020006010004820144004800aa052201140406059600280604,.s 0x10012000000001000100000000080a00400000010200000012010e1000001801582046,.s 0x10004000201010109000301000002022200c20022012201100510018800d40110192d]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_12_0 : good 18 openCases18_12 set18_12_0 = true := by decide +kernel
  private theorem pass18_12_8 : good 18 openCases18_12 set18_12_8 = true := by decide +kernel
  private theorem pass18_12_16 : good 18 openCases18_12 set18_12_16 = true := by decide +kernel
  private theorem pass18_12_24 : good 18 openCases18_12 set18_12_24 = true := by decide +kernel
  private theorem pass18_12_32 : good 18 openCases18_12 set18_12_32 = true := by decide +kernel
  private theorem pass18_12_40 : good 18 openCases18_12 set18_12_40 = true := by decide +kernel
end
def table18_12 := set18_12_0 ++ set18_12_8 ++ set18_12_16 ++ set18_12_24 ++ set18_12_32 ++ set18_12_40
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_12 : Eliminate 18 Classify.Pack.Term.reps18_12 openCases18_12 := by
  exact Audit.Short.finish table18_12 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_12_0 pass18_12_8) pass18_12_16) pass18_12_24) pass18_12_32) pass18_12_40) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_12 : List Nat := []
theorem final18_12 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_12 retained18_12 :=
  finish18 _ _ _ screened18_12 (by decide +kernel) K
end Audit.Short
namespace Classify.Site
open Classify.Twelve Classify.Pack.Term
theorem index18_6 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x120a82300c0408000422888c030102000101a06300c040800040a90850301020000a0c600c4104080002131406014102000081c4418050408000 0) : Pack.Match xs 18 reps18_6 :=
  by_index hp hu he Orchard.Stage.checked18_6 (by decide +kernel)
theorem index18_7 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x120a82300c0408000422888c030102000101a06300c040800040a90850301020000a0c600c4104080002131406014102000081c4418050408000 1) : Pack.Match xs 18 reps18_7 :=
  by_index hp hu he Orchard.Stage.checked18_7 (by decide +kernel)
theorem index18_8 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x120a82300c0408000422888c030102000101a06300c040800040a90850301020000a0c600c4104080002131406014102000081c4418050408000 2) : Pack.Match xs 18 reps18_8 :=
  by_index hp hu he Orchard.Stage.checked18_8 (by decide +kernel)
theorem index18_9 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x120a82300c0408000422888c030102000101a06300c040800040a90850301020000a0c600c4104080002131406014102000081c4418050408000 3) : Pack.Match xs 18 reps18_9 :=
  by_index hp hu he Orchard.Stage.checked18_9 (by decide +kernel)
theorem index18_10 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x120a82300c0408000422888c030102000101a06300c040800040a90850301020000a0c600c4104080002131406014102000081c4418050408000 4) : Pack.Match xs 18 reps18_10 :=
  by_index hp hu he Orchard.Stage.checked18_10 (by decide +kernel)
theorem index18_11 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x120a82300c0408000422888c030102000101a06300c040800040a90850301020000a0c600c4104080002131406014102000081c4418050408000 5) : Pack.Match xs 18 reps18_11 :=
  by_index hp hu he Orchard.Stage.checked18_11 (by decide +kernel)
theorem index18_12 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x120a82300c0408000422888c030102000101a06300c040800040a90850301020000a0c600c4104080002131406014102000081c4418050408000 6) : Pack.Match xs 18 reps18_12 :=
  by_index hp hu he Orchard.Stage.checked18_12 (by decide +kernel)
end Classify.Site
namespace Classify.Site
open Lean.Grind Classify.Twelve Classify.Pack.Term
set_option maxHeartbeats 5000000 in
theorem group18_B1 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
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
    (∃ u : V → V, Function.Injective u ∧ ∃ b : Nat, b < 7 ∧
      ∀ i j : V, i < j → ((0x120a82300c0408000422888c030102000101a06300c040800040a90850301020000a0c600c4104080002131406014102000081c4418050408000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
        (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) →
    ∃ r ∈ ([0x7ab69a56848b46737936b34525723a18915b14a126078059024013] : List Nat), ∃ f : V → V, Function.Injective f ∧
    ∀ a : Nat, a < 18 →
      let d := fun b : Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
      E (d 8) (d 4) (d 0) := by
  intro V₀ p np D E T size shape U disj code
  have hp := to_packing p shape disj
  obtain ⟨u,hu,b,hb,he⟩ := code
  have h : Survives p 18 [0x7ab69a56848b46737936b34525723a18915b14a126078059024013] := by
    have range : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
    rcases range with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact result np shape size (index18_6 hp hu he) valid18_6 (Audit.Short.final18_6 K) (by decide +kernel)
    · exact result np shape size (index18_7 hp hu he) valid18_7 (Audit.Short.final18_7 K) (by decide +kernel)
    · exact result np shape size (index18_8 hp hu he) valid18_8 (Audit.Short.final18_8 K) (by decide +kernel)
    · exact result np shape size (index18_9 hp hu he) valid18_9 (Audit.Short.final18_9 K) (by decide +kernel)
    · exact result np shape size (index18_10 hp hu he) valid18_10 (Audit.Short.final18_10 K) (by decide +kernel)
    · exact result np shape size (index18_11 hp hu he) valid18_11 (Audit.Short.final18_11 K) (by decide +kernel)
    · exact result np shape size (index18_12 hp hu he) valid18_12 (Audit.Short.final18_12 K) (by decide +kernel)
  exact h
end Classify.Site

theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H2_R1.H1 :=
  Classify.Site.group18_B1 ℝ
