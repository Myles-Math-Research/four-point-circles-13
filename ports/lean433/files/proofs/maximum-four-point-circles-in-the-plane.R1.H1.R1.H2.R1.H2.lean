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
  -- packing 18, line 2632
  ((0x78a68967b59a49b4573ab35634827924616a15812308b037025014,0xb083aa165992768815347034562435f31200142514250,0x600208b2,1,[0x200000178a]),
    [(2,(Poly.num (1))), (1,((X.mulConst (-1)).combine ((X.pow 2).mulConst (2)))), (7,X), (1,((Poly.num (-1)).combine (X.mulConst (2))))]),
  -- packing 18, line 2634
  ((0x89a7ab69b56747845936835a34b27924616a15812308b037025014,0xb0834a1635927458153670356f6240f31200142514250,0x60030000,1,[0x201064102400003478,0x200000169b]),
    [(3,((Poly.num (-1)).combine (Y.mulConst (2))))]),
  -- packing 18, line 9222
  ((0x89b78a69a56746845935a34b2ab258237147138126079036024015,0xb2a34a356990745813253607271456f61200152415240,0x60040000,1,[0x300000189b]),
    [(2,(((Poly.num (1)).combine (X.mulConst (-3))).combine ((X.pow 2).mulConst (3)))), (3,((Poly.num (-1)).combine (X.mulConst (2))))]),
  -- packing 18, line 9356
  ((0x8ab78969a56745936835a34b24823715814712609b07a046025013,0xb0934a073594578815244607172356f61200132513250,0x60040000,1,[0x24000018ab]),
    [(1,((((Poly.num (-1)).combine (X.mulConst (2))).combine ((X.pow 2).mulConst (-4))).combine ((X.pow 3).mulConst (2)))), (8,((X.mulConst (-1)).combine (X.pow 2))), (2,((Poly.num (-1)).combine (X.mulConst (2))))])]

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
  ∀ k ∈ allKeys, ∀ p : I → V K, exactOn p (Classify.Keys.row n k) → k ∈ retained
theorem finish18 (keys retained R : List Nat) (h : Eliminate 18 keys R)
    (cov : R.all (fun k => (retained ++ Positive.keys).contains k) = true)
    (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 keys retained := by
  intro k hk p hp
  have hyp := hp
  have h₀ := h k hk K orderedSign p hyp
  have hh := List.contains_iff_mem.mp (List.all_eq_true.mp cov k h₀)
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
def graph18_13 : Certificate := ([(0,6),(1,7),(2,8),(2,10),(2,11),(3,8),(4,9),(4,10),(4,11),(5,9),(8,10),(9,11)],[3,5,8,9,2,4,10,11,0,6,1,7],2054540,32)
end Orchard.Orbit
namespace Orchard.Stage
def s18_13_0 : List Triple := Classify.Keys.row 4 0x8b189478568
def s18_13_1 : List Triple := Classify.Keys.row 7 0x8b18946857809a279369
def s18_13_2 : List Triple := Classify.Keys.row 7 0x8b18946857809a269379
def s18_13_3 : List Triple := Classify.Keys.row 7 0x8b18946857809a239679
def s18_13_4 : List Triple := Classify.Keys.row 7 0x8b18946857807923969a
def s18_13_5 : List Triple := Classify.Keys.row 7 0x8b18946857803927969a
def s18_13_6 : List Triple := Classify.Keys.row 7 0x8b18946857802937969a
def s18_13_7 : List Triple := Classify.Keys.row 4 0x8b189458678
def s18_13_8 : List Triple := Classify.Keys.row 4 0x8b189468578
def s18_13_9 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_13_0 : List (List Triple) := [s18_13_1,s18_13_2,s18_13_3,s18_13_4,s18_13_5,s18_13_6]
private def maps18_13_0 : List Nat := [337679121787708971489672613429252,337679121787708971489672613429253,337679121787708971489672613429251,337679121787708971489672613429248,946151871999683390547705184124932,946151871999683390547705184124931,337679121787708971489672613429250,946151871999683390547705184124930,337679121787708971489672613429249,946151871999683390547705184124928]
def kids18_13_1 : List (List Triple) := [s18_13_0,s18_13_8,s18_13_7]
private def maps18_13_1 : List Nat := [946142819563547332855887453339650,946143980132403338194294750937090,337671694147915981039403970428930,337670533579059975700996672831490,946142819563547332855887453339648,946143980132403338194294750937089,337672158375403042942545760616450,337679586015196033392814403616768,946151407772196328644563393937409,337679586015196033392814403616770,337672158375403042942545760616448,946150247203340323281417086189568,946142819563547332855887453339649,946143980132403338194294750937088,337679121787708971489672613429248,946151407772196328644563393937408,337671694147915981039403970428928,946150247203340323281417086189569,337677961218852966126526305681410,946151407772196328644563393937410,337679121787708971489672613429250,946150247203340323281417086189570,946143283791034394783768253677569,337678425446340028054407106019328,337678425446340028054407106019330,946143283791034394783768253677568,337670997806547037628877473169408,946143283791034394783768253677570,337670997806547037628877473169410,946150711430827385209297886527490,946150711430827385209297886527488,946150711430827385209297886527489,946144444359890400097436541124608,337677961218852966126526305681408,946144444359890400097436541124609,337670533579059975700996672831488,946144444359890400097436541124610,946151871999683390547705184124930,337679121787708971489672613429249,946151871999683390547705184124928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_13_0 : allSteps graph18_13.1 kids18_13_0 (starPaths graph18_13.1 s18_13_8 0xba8765432109 8) maps18_13_0 = true := by decide +kernel
  theorem branch18_13_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_13_0, Remainder graph18_13.1 B m keys) :
      Remainder graph18_13.1 s18_13_8 m keys :=
    reduce 0xba8765432109 8 maps18_13_0 pass18_13_0 h
  private theorem pass18_13_1LL : allSteps graph18_13.1 kids18_13_1 (List.take 10 (List.take 20 (starPaths graph18_13.1 s18_13_9 0xba9765432108 8))) (List.take 10 (List.take 20 maps18_13_1)) = true := by decide +kernel
  private theorem pass18_13_1LR : allSteps graph18_13.1 kids18_13_1 (List.drop 10 (List.take 20 (starPaths graph18_13.1 s18_13_9 0xba9765432108 8))) (List.drop 10 (List.take 20 maps18_13_1)) = true := by decide +kernel
  private theorem pass18_13_1L : allSteps graph18_13.1 kids18_13_1 (List.take 20 (starPaths graph18_13.1 s18_13_9 0xba9765432108 8)) (List.take 20 maps18_13_1) = true := divide 10 pass18_13_1LL pass18_13_1LR
  private theorem pass18_13_1RL : allSteps graph18_13.1 kids18_13_1 (List.take 10 (List.drop 20 (starPaths graph18_13.1 s18_13_9 0xba9765432108 8))) (List.take 10 (List.drop 20 maps18_13_1)) = true := by decide +kernel
  private theorem pass18_13_1RR : allSteps graph18_13.1 kids18_13_1 (List.drop 10 (List.drop 20 (starPaths graph18_13.1 s18_13_9 0xba9765432108 8))) (List.drop 10 (List.drop 20 maps18_13_1)) = true := by decide +kernel
  private theorem pass18_13_1R : allSteps graph18_13.1 kids18_13_1 (List.drop 20 (starPaths graph18_13.1 s18_13_9 0xba9765432108 8)) (List.drop 20 maps18_13_1) = true := divide 10 pass18_13_1RL pass18_13_1RR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_13_1 : allSteps graph18_13.1 kids18_13_1 (starPaths graph18_13.1 s18_13_9 0xba9765432108 8) maps18_13_1 = true := divide 20 pass18_13_1L pass18_13_1R
  theorem branch18_13_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_13_1, Remainder graph18_13.1 B m keys) :
      Remainder graph18_13.1 s18_13_9 m keys :=
    reduce 0xba9765432108 8 maps18_13_1 pass18_13_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_13 : List Nat := [0x78b6ab56845739a36727924623516915a14813b08907a05b034012,0x78b69a56846737a35b27924523616b15a1481390ab089057034012,0x79a78b56846736a35b26924523716b15a1481390ab089057034012,0x79a78b56846736b35a26924523716a15b1481390ab089057034012,0x78b6ab56846739a35727924523616915a14813b08907a05b034012,0x79a68b57846736a35b2692452371ab15614813908907b05a034012,0x79a68b5784673ab35626924523716a15b14813908907b05a034012,0x68b67a5784563ab37926924723519a15b14813608907b05a034012,0x69a67858b45737a36b2792462351ab15614813908907b05a034012,0x79a6ab67858b35634725724623916915a14813b08907b04503a012,0x79a67858b45637b36a26924723516b15a1481390ab089057034012,0x6ab67958b47837a35625724623919a16814513b08907b05a034012,0x67b58b56a47837a36927924623519a16814513b0ab089057034012,0x79a67856b45837b36a26924723518b15a1461390ab089057034012,0x67a57856b4683ab37926924723519a18b14513608907b05a034012,0x79a57856b4683ab36726924723518b16a14513908907b05a034012,0x6ab67957846837a35b25624723919a18b14513608907b05a034012,0x69a67b56847837a35b27924523618b15a1461390ab089057034012,0x79a67b56847836a35b26924523718b15a1461390ab089057034012,0x69a67b5684783ab35727924523618b15a14613908907a05b034012,0x79a67b56847836a35b26925723418b15a1461390ab089045037012,0x6ab67956847837a35b25724623919a18b14513608907b05a034012,0x79a6ab56847836735b25724623918b16914513a08907b05a034012,0x69a67858b57a37b34625624723918916b14513a0ab079048035012,0x78b69a57a46836735b25624723918916b14513a0ab079058034012,0x78b57a56b46839a36726924723518916a14513b0ab079058034012,0x78b69a57a46836735b27925623418916b14513a0ab058047039012,0x69a68b57a47837b35626724523918915b14613a0ab079058034012,0x68b67a57b47839a35626924523718915a14613b0ab079058034012,0x69a68b57b47837a35626724523918915a14613b0ab079058034012,0x68b67956a47837a35b2572462391ab18914513609a07b058034012,0x68b5ab56747837a36927924623518916a14513b09a07b058034012,0x68b6795ab47837a35625724623918916a14513b09a07b058034012,0x68b67957a45837b36a2562472391ab18914613509a07805b034012,0x7ab68b56745837936a26924723518915a14613b09a07805b034012,0x7ab68b67945836a35725624723918915a14613b09a07805b034012,0x7ab67856a45837936b26924723518915b14613a09a08b057034012,0x7ab67856b45837936a26924723518915a14613b09a08b057034012,0x69a67857b45837a36b2562472391ab18914613508b07905a034012,0x7ab69a67845836b35725624723918915b14613a08b07905a034012,0x7ab69a57846836735b27925623418916b14513a08b05a047039012,0x7ab57856b46839a36726924723518916a14513b08b07905a034012,0x69a67b57846837a35b2562472391ab18914513608b07905a034012,0x7ab69a57846836735b25624723918916b14513a08b07905a034012,0x69a57b56847837a36b2672452391ab18914613508b07905a034012,0x7ab69a56847836b35726724523918915b14613a08b07905a034012,0x67b5ab56847837a36927924623518916a14513b09a08b057034012,0x69a67b56847837a35b2572462391ab18914513608b07905a034012,0x7ab69a56847836735b25724623918916b14513a08b07905a034012,0x6ab68957b47837a35626724523919a15814613b08b07905a034012,0x7ab68956b47836a35726724523919a15814613b08b07905a034012,0x68967a56b47837b35a2792452361ab15814613909a08b057034012,0x68967b56a47837a35b2792452361ab15814613909a08b057034012,0x68967a57856b3ab34727924523618b15a14613909a07b048035012,0x68967a56b4783ab35727924523618b15a14613909a07b058034012,0x6ab68956747837a35b27924523618b15a14613909a07b058034012,0x68957a56b47837b36a26724523919a18b1461350ab079058034012,0x68957b56a47837a36b26724523919a18b1461350ab079058034012,0x68967a56b47837b35a25724623919a18b1451360ab079058034012,0x78968b57a46736a35b2692452371ab15614813909a07b058034012,0x78968b57a4673ab35626924523716a15b14813909a07b058034012,0x78967a5ab46836b35725624723918b16914513a09a07b058034012,0x7ab78956846736a35b26924523716b15a14813909a08b057034012,0x7ab78956846736b35a26924523716a15b14813909a08b057034012]
theorem sub18_13 : reps18_13 ⊆ reps18_13 := fun _ h => h
private def u18_13_0x0 := Classify.Keys.row 5 0x08b189478568146
private def u18_13_0x0x0 := Classify.Keys.row 6 0x08b189478568146024
private def u18_13_0x0x1 := Classify.Keys.row 6 0x08b189478568146034
private def u18_13_0x0x2 := Classify.Keys.row 6 0x08b189478568146045
private def u18_13_0x1 := Classify.Keys.row 5 0x08b189478568246
private def u18_13_0x1x0 := Classify.Keys.row 6 0x08b189478568246014
private def u18_13_0x1x1 := Classify.Keys.row 6 0x08b189478568246034
private def u18_13_0x1x2 := Classify.Keys.row 6 0x08b189478568246045
private def u18_13_0x2 := Classify.Keys.row 5 0x08b189478568346
private def u18_13_0x2x0 := Classify.Keys.row 6 0x08b189478568346014
private def u18_13_0x2x1 := Classify.Keys.row 6 0x08b189478568346024
private def u18_13_0x2x2 := Classify.Keys.row 6 0x08b189478568346045
private def u18_13_7x0 := Classify.Keys.row 5 0x08b189458678146
private def u18_13_7x0x0 := Classify.Keys.row 6 0x08b189458678146024
private def u18_13_7x0x1 := Classify.Keys.row 6 0x08b189458678146034
private def u18_13_7x0x2 := Classify.Keys.row 6 0x08b189458678146047
private def u18_13_7x1 := Classify.Keys.row 5 0x08b189458678246
private def u18_13_7x2 := Classify.Keys.row 5 0x08b189458678346
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_13_0x0x0 : Remainder graph18_13.1 u18_13_0x0x0 18 reps18_13 :=
    close reps18_13 [x38,x0,x8,x4,x6,x9,x11,x20,x24,x27,x23,x25,x53,x55,x51,x54,x57,x63,x50,x58] [869794095344488445034137933856781, 869794095344488445034137933856778, 869794095344488445034137933856783, 337678425446340028054407106019333] sub18_13 (by decide +kernel)
  private theorem end18_13_0x0x1 : Remainder graph18_13.1 u18_13_0x0x1 18 reps18_13 :=
    close reps18_13 [x22,x0,x8,x1,x4,x6,x20,x11,x12,x14,x53,x55,x24,x32,x51,x27,x35,x57,x37,x50,x59,x21,x31,x33,x46] [946151871999683390547705184124973, 337671694147915981039403970428989, 946151871999683390547705184124972, 869794095344488445034137933856788, 946144444359890400097436541124671, 946144444359890400097436541124670, 869795255913344450397284241604634, 869795255913344450397284241604648] sub18_13 (by decide +kernel)
  private theorem end18_13_0x0x2 : Remainder graph18_13.1 u18_13_0x0x2 18 reps18_13 :=
    close reps18_13 [x22,x0,x8,x1,x6,x9,x14,x20,x11,x19,x50,x23,x46,x49,x53,x55,x24,x51,x54,x57] [869794095344488445034137933856786, 869794095344488445034137933856771, 869794095344488445034137933856770, 337678425446340028054407106019335, 869794095344488445034137933856773, 337678425446340028054407106019334] sub18_13 (by decide +kernel)
  private theorem end18_13_0x0 : Remainder graph18_13.1 u18_13_0x0 18 reps18_13 := by
    apply split_at [x3]
    have h : ends graph18_13.1 u18_13_0x0 [x3] = [u18_13_0x0x0,u18_13_0x0x1,u18_13_0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_13_0x0x0,List.forall_mem_cons.mpr ⟨end18_13_0x0x1,List.forall_mem_cons.mpr ⟨end18_13_0x0x2,(by simp)⟩⟩⟩
  private theorem end18_13_0x1x0 : Remainder graph18_13.1 u18_13_0x1x0 18 reps18_13 :=
    close reps18_13 [x38,x1,x8,x4,x6,x9,x11,x15,x20,x14,x19,x27,x23,x25,x53,x55,x51,x57,x63,x50,x59,x65,x46,x58] [869794559571975506962018734194702, 337670533579059975700996672831540, 869795720140831512300426031792159, 185255346007564926430878637867059, 869795720140831512300426031792174, 869794559571975506962018734194695, 337679121787708971489672613429274, 337679121787708971489672613429272] sub18_13 (by decide +kernel)
  private theorem end18_13_0x1x1 : Remainder graph18_13.1 u18_13_0x1x1 18 reps18_13 :=
    close reps18_13 [x13,x1,x8,x0,x4,x27,x11,x21,x23,x53,x55,x15,x32,x51,x20,x37,x50,x59,x12,x33] [946151871999683390547705184124976, 946151871999683390547705184124975, 337670533579059975700996672831539, 946151871999683390547705184124974] sub18_13 (by decide +kernel)
  private theorem end18_13_0x1x2 : Remainder graph18_13.1 u18_13_0x1x2 18 reps18_13 :=
    close reps18_13 [x13,x1,x8,x0,x6,x9,x23,x27,x11,x25,x50,x14,x46,x49,x53,x55,x15,x51,x54,x59,x65] [946150711430827385209297886527503, 185262773647357916856408270716936, 185255346007564926430878637867060, 946150711430827385209297886527502, 337679121787708971489672613429273, 946150711430827385209297886527504] sub18_13 (by decide +kernel)
  private theorem end18_13_0x1 : Remainder graph18_13.1 u18_13_0x1 18 reps18_13 := by
    apply split_at [x3]
    have h : ends graph18_13.1 u18_13_0x1 [x3] = [u18_13_0x1x0,u18_13_0x1x1,u18_13_0x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_13_0x1x0,List.forall_mem_cons.mpr ⟨end18_13_0x1x1,List.forall_mem_cons.mpr ⟨end18_13_0x1x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_13_0x2x0 : Remainder graph18_13.1 u18_13_0x2x0 18 reps18_13 :=
    close reps18_13 [x22,x8,x1,x2,x4,x6,x15,x20,x11,x12,x14,x53,x55,x24,x51,x27,x35,x57,x37,x50,x59,x21,x31,x33,x46] [946151407772196328644563393937436, 946143980132403338194294750937148, 946143980132403338194294750937147, 946143283791034394783768253677621, 946151407772196328644563393937437, 946151407772196328644563393937435, 185255346007564926430878637867062, 185262773647357916856408270716947] sub18_13 (by decide +kernel)
  private theorem end18_13_0x2x1 : Remainder graph18_13.1 u18_13_0x2x1 18 reps18_13 :=
    close reps18_13 [x13,x8,x0,x2,x4,x24,x27,x11,x21,x23,x53,x55,x15,x51,x35,x20,x37,x50,x33] [946151407772196328644563393937439, 946151407772196328644563393937438, 946151407772196328644563393937440, 337670533579059975700996672831538] sub18_13 (by decide +kernel)
  private theorem end18_13_0x2x2 : Remainder graph18_13.1 u18_13_0x2x2 18 reps18_13 :=
    close reps18_13 [x13,x8,x0,x1,x2,x6,x50,x14,x23,x31,x46,x53,x55,x15,x24,x51,x35,x37] [185262773647357916856408270716929, 337670533579059975700996672831537, 185255346007564926430878637867063, 185262773647357916856408270716945] sub18_13 (by decide +kernel)
  private theorem end18_13_0x2 : Remainder graph18_13.1 u18_13_0x2 18 reps18_13 := by
    apply split_at [x3]
    have h : ends graph18_13.1 u18_13_0x2 [x3] = [u18_13_0x2x0,u18_13_0x2x1,u18_13_0x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_13_0x2x0,List.forall_mem_cons.mpr ⟨end18_13_0x2x1,List.forall_mem_cons.mpr ⟨end18_13_0x2x2,(by simp)⟩⟩⟩
  theorem end18_13_0 : Remainder graph18_13.1 s18_13_0 18 reps18_13 := by
    apply split_at [x39]
    have h : ends graph18_13.1 s18_13_0 [x39] = [u18_13_0x0,u18_13_0x1,u18_13_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_13_0x0,List.forall_mem_cons.mpr ⟨end18_13_0x1,List.forall_mem_cons.mpr ⟨end18_13_0x2,(by simp)⟩⟩⟩
  theorem end18_13_1 : Remainder graph18_13.1 s18_13_1 18 reps18_13 :=
    close reps18_13 [x6,x1,x3,x0,x2,x22,x24,x11,x21,x40,x13,x30,x51,x54,x55,x58,x59,x65,x19,x36,x20,x37] [337670533579059975700996672831542, 337677961218852966126526305681427, 337670533579059975700996672831543, 337677961218852966126526305681425, 946150247203340323281417086189571, 946150247203340323281417086189570, 869788292501038521850157388791870, 869788292501038521850157388791871] sub18_13 (by decide +kernel)
  theorem end18_13_2 : Remainder graph18_13.1 s18_13_2 18 reps18_13 :=
    close reps18_13 [x6,x1,x3,x0,x2,x22,x25,x11,x21,x40] [] sub18_13 (by decide +kernel)
  theorem end18_13_3 : Remainder graph18_13.1 s18_13_3 18 reps18_13 :=
    close reps18_13 [x24,x1,x3,x6,x0,x2,x22,x25,x40,x13,x30,x54,x55,x15,x32,x58,x19,x36,x20,x37] [869795720140831512300426031792165, 869795720140831512300426031792164, 946143283791034394783768253677625, 946143283791034394783768253677624, 337679121787708971489672613429289, 946150711430827385209297886527509, 946143283791034394783768253677626, 185262773647357916856408270716940] sub18_13 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_13_4 : Remainder graph18_13.1 s18_13_4 18 reps18_13 :=
    close reps18_13 [x25,x1,x3,x9,x0,x2,x22,x24,x11,x40,x13,x30,x51,x55,x15,x32,x58,x65,x19,x36,x20,x37] [946151871999683390547705184124971, 946151871999683390547705184124970, 946150711430827385209297886527510, 869795720140831512300426031792162, 337678425446340028054407106019328, 337678425446340028054407106019332] sub18_13 (by decide +kernel)
  theorem end18_13_5 : Remainder graph18_13.1 s18_13_5 18 reps18_13 :=
    close reps18_13 [x6,x1,x3,x9,x0,x22,x24,x11,x21,x40,x13,x30,x51,x55,x15,x32,x58,x65,x19,x36,x20,x37] [946151871999683390547705184124968, 946150711430827385209297886527508, 946150711430827385209297886527506, 337678425446340028054407106019329, 869788292501038521850157388791867, 869788292501038521850157388791868] sub18_13 (by decide +kernel)
  theorem end18_13_6 : Remainder graph18_13.1 s18_13_6 18 reps18_13 :=
    close reps18_13 [x6,x3,x9,x0,x2,x22,x24,x25,x11,x21,x40,x13,x30] [] sub18_13 (by decide +kernel)
  private theorem end18_13_7x0x0 : Remainder graph18_13.1 u18_13_7x0x0 18 reps18_13 :=
    close reps18_13 [x40,x0,x8,x4,x6,x9,x11,x20,x24,x27,x23,x25,x53,x55,x45,x54,x57,x63,x50,x59,x49] [869795255913344450397284241604655, 869795255913344450397284241604656, 337678425446340028054407106019336, 337679586015196033392814403616791] sub18_13 (by decide +kernel)
  private theorem end18_13_7x0x1 : Remainder graph18_13.1 u18_13_7x0x1 18 reps18_13 :=
    close reps18_13 [x22,x0,x8,x1,x4,x6,x20,x11,x12,x14,x53,x55,x24,x32,x45,x27,x35,x57,x37,x50,x59,x21,x31,x33,x46] [946151871999683390547705184124967, 946151871999683390547705184124966, 946151871999683390547705184124965, 946151871999683390547705184124964, 869795255913344450397284241604650, 869794095344488445034137933856790, 869795255913344450397284241604632, 869795255913344450397284241604651, 337678425446340028054407106019337, 869795255913344450397284241604631] sub18_13 (by decide +kernel)
  private theorem end18_13_7x0x2 : Remainder graph18_13.1 u18_13_7x0x2 18 reps18_13 :=
    close reps18_13 [x22,x0,x8,x1,x4,x9,x20,x11,x14,x19,x53,x55,x24,x45,x54,x57,x59,x25,x46,x58] [869787131932182516536489101344818, 869795255913344450397284241604653, 869787131932182516536489101344817, 869795255913344450397284241604652, 869787131932182516536489101344825, 869795255913344450397284241604637, 869787131932182516536489101344824, 869795255913344450397284241604635] sub18_13 (by decide +kernel)
  private theorem end18_13_7x0 : Remainder graph18_13.1 u18_13_7x0 18 reps18_13 := by
    apply split_at [x3]
    have h : ends graph18_13.1 u18_13_7x0 [x3] = [u18_13_7x0x0,u18_13_7x0x1,u18_13_7x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_13_7x0x0,List.forall_mem_cons.mpr ⟨end18_13_7x0x1,List.forall_mem_cons.mpr ⟨end18_13_7x0x2,(by simp)⟩⟩⟩
  private theorem end18_13_7x1 : Remainder graph18_13.1 u18_13_7x1 18 reps18_13 :=
    close reps18_13 [x13,x3,x40,x27,x1,x11,x23,x25,x53,x55,x15,x45,x8,x57,x20,x50,x59,x65,x0,x4,x6,x14,x19,x49,x58] [185263934216213922219554578464793, 869794559571975506962018734194704, 869795720140831512300426031792160, 869795720140831512300426031792158, 185263934216213922219554578464796, 946150711430827385209297886527501] sub18_13 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_13_7x2 : Remainder graph18_13.1 u18_13_7x2 18 reps18_13 :=
    close reps18_13 [x13,x3,x22,x53,x55,x15,x24,x45,x8,x27,x35,x57,x20,x37,x50,x59,x0,x1,x2,x4,x6,x11,x12,x14,x21,x23,x31,x46] [185263934216213922219554578464809, 337677961218852966126526305681419, 869794559571975506962018734194709, 185262773647357916856408270716928, 185262773647357916856408270716932, 946151407772196328644563393937442, 946151407772196328644563393937443, 946151407772196328644563393937441, 869788292501038521850157388791869, 869787131932182516536489101344826, 337677961218852966126526305681420, 337678425446340028054407106019338] sub18_13 (by decide +kernel)
  theorem end18_13_7 : Remainder graph18_13.1 s18_13_7 18 reps18_13 := by
    apply split_at [x39]
    have h : ends graph18_13.1 s18_13_7 [x39] = [u18_13_7x0,u18_13_7x1,u18_13_7x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_13_7x0,List.forall_mem_cons.mpr ⟨end18_13_7x1,List.forall_mem_cons.mpr ⟨end18_13_7x2,(by simp)⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_13_0 : Remainder graph18_13.1 s18_13_8 18 reps18_13 := by
    apply branch18_13_0
    unfold kids18_13_0
    exact List.forall_mem_cons.mpr ⟨end18_13_1,List.forall_mem_cons.mpr ⟨end18_13_2,List.forall_mem_cons.mpr ⟨end18_13_3,List.forall_mem_cons.mpr ⟨end18_13_4,List.forall_mem_cons.mpr ⟨end18_13_5,List.forall_mem_cons.mpr ⟨end18_13_6,(by simp)⟩⟩⟩⟩⟩⟩
  private theorem joined18_13_1 : Remainder graph18_13.1 s18_13_9 18 reps18_13 := by
    apply branch18_13_1
    unfold kids18_13_1
    exact List.forall_mem_cons.mpr ⟨end18_13_0,List.forall_mem_cons.mpr ⟨joined18_13_0,List.forall_mem_cons.mpr ⟨end18_13_7,(by simp)⟩⟩⟩
end
theorem checked18_13 : Pack.Checked graph18_13.1 18 reps18_13 :=
  Orchard.Stage.finish joined18_13_1
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases18_13 : List Nat := []
def set18_13_0 : List Pair := (Classify.Pack.Term.reps18_13.drop 0).zip [.s 0x100200200000301220302010200ca0a16010a0020010c08000018010a00060b2e,.s 0x80000000102810000008300020102018a050a028010040100020a000200980016052e,.s 0x200000021000200020081090201040062000a028000060028020008080062010e052e,.s 0xa0001002200630009000a0c0000100066060002120112012000000802019001100101,.s 0x100200102000902200302000a00220916020a0020000808000018000800080c28,.s 0x1a00010120016104030001040201040060000a018e001a0020083000121018040a0322,.s 0x3000500050302000b00910002010205ea001a001a000c0010000001020202000e0126,.s 0x200009110109420022004101000d0001c0020201000014006c001812180540000a0707]
def set18_13_8 : List Pair := (Classify.Pack.Term.reps18_13.drop 8).zip [.s 0x1000704020142041301a20102001810d6020801cc0108011800320032059a09100b20,.s 0x3000400010000000500040342030200180110011200080800001000120002080c0505,.s 0x2400080000010100011090100008080000020a008008001000021200120008001c000c,.s 0x100010100010300020102000601120040011001120116002800180030004a010e2421,.s 0x100110010200200012025306060122004e021008260110002000580450090a000e0003,.s 0x1010101020000010201020100000000cc0024011400d400180012001801f000000606,.s 0x20002109000101080000000002080000400886049200140820002a008001020009,.s 0x2110022010201020a000102011a04ce08100086014801080012002a0180001a0428]
def set18_13_16 : List Pair := (Classify.Pack.Term.reps18_13.drop 16).zip [.s 0x20103000603000109022001d2000c000800220200010200360020003a031800020320,.a 0xb0a18a15379081384756f7051f5240614230123412340 0x260010000 16615 [0x1bc7202012011c102a32741045545c204b749c1087447c2082ff4c001e78940044836400809279,0x62310305cd3f4204623142020b430103988501062728420a396d01083e04430857d2020c4d6a010c1741830d17fc4005889ec0028e708008120d800c0f35b,0x432f0201de6d4100615ac1040f810204294f41081741c2098050400070dbc004120dc0080967b,0xa5604202706d0102f50981042e830204506800022fa280040669a],.s 0x2001400020002000208080000001608660000000001000100000a000a0960001c0101,.s 0x22001300030023000308421402011204e6000e0202018c0020040012080808000e002d,.s 0x101150021010101000889090009000000002e029400c400380214080200d008f00600,.a 0xb0718a05199082384756f7250f5140613240123412340 0x20830000 1 [0xc106001c0000335b,0xc10001679],.s 0x1000000030200030101000010010e00000004001001960010002000080010010e000e,.s 0x50020000000010000010201000102081010100000000e080c000011060028004c0322]
def set18_13_24 : List Pair := (Classify.Pack.Term.reps18_13.drop 24).zip [.s 0x1010100010000030001090306010a011000200216018e004c003801420010010a0229,.s 0x10000000300210101000305040022008404200042000601140022014800300100042c,.s 0x10020302020101000810010040024001020010000201120008000e100800d60048012d,.s 0x45008700050203030900900192011008001004001400a80c8c1000001a0330000a0508,.s 0x10082100000200200080300400000042804000002001000881030054a002a0010002c,.a 0xb0a13a15379071880547f726061435f52400123412340 0x620010000 971075788733 [0x867f16baeb3108354334003fe7082046ee3711e461b08204ef4fe9d8c9030dcaeaa14be8370c2a6c52e241ffa8305572dc0095f240426449a819b61e41050eb6dbece755043529cfb62e8088100675f13c214d608005ec3a06b49dc30009466d3c12f41033ebd8142cb6a44089985dea0f43010101ffdee76c354400e1b739581e080022c29b6beb6d90001166152cd8cf30011f703cb1aafd400c14239,0xa76d26b5030082367c7d8c1739c2047f47cce4705c041243d7a498ed841084e74b5231a350400034bdb48a28020009466d3c12f40c21bf567a1845743040665fc7e27100c0386dce56078200046d627309e9850001f703cb1aafd40080c57b,0x772f35285211082029db49ad40c430cb421548c81b20c241b6faecc8198204f1327473aa5e0412f7d62eec12b010890f5e9263b6008306a98e1015b4810047a89a4518b20c1005e9eb4dc0a420009466d3c12f51033ebd8142cb6a04080e65781bd7e510100ccbf8fc4e243001ff2cc04154000100710c504fde8000fb81e58d57e80021f703cb1aafd010c1268b,0x1343c72bb54d08107418f24afab01043971a1c7e62a04003f100911cf082008b2066851c4c0c101ffdee76c3543002515cd2e1c1b0001f703cb1aafd00040869a],.a 0xb071aa09379182380547f7250f5140613240123412340 0x160830000 414 [0x2a782040cc3083203043243000cc10146c108410104c8020f50420869800939c00469810c0802000200000e35b,0x17d8204194300258305904208c6c1086481040240080402000856a,0x4b0304258201d5440a94840d82c3080c850c25c50819050758830d13820531c31084c20c570208c844105e8210c5c1053a81093bc10c69811002400406410004440416679,0x1ccc2040cc3041903013181096bc104c8020868c0046980080442000968b],.s 0x1000010008300210011025106040020000c04120842000800300218080000a80000002d]
def set18_13_32 : List Pair := (Classify.Pack.Term.reps18_13.drop 32).zip [.s 0x6000500000008000800040108080800000004014004040002000200000006002e,.s 0x2301030002010102000040011c00080022100401380040003011220012001e0026,.s 0x10000000090001020201020106042000c20004110405660100003200021112011a070c,.s 0x1000001010001020002000201020140000e0044007a0020011200100020010a010e,.s 0x10400420080011301200a020102004000200404008a01400802061a0032010a012e,.s 0x1100109088001030003000201000048002201020008002c00080410093000080327,.s 0x2301030300010102000092010e01100022100201080192003011220012010c0026,.s 0x102250083012900080104011a00101004060600ae0008061211300008010a0324]
def set18_13_40 : List Pair := (Classify.Pack.Term.reps18_13.drop 40).zip [.s 0x1000001040080010b012901000002000a0020061601880010060e000401d80010090f,.s 0x40000000300210111006305040022008404000042000611040020032a00500100042c,.s 0x10001022101020001000101040116001000000802000800fe00120930000a01180324,.s 0x10000020280020201000010000e010000100424018200400418001a00400102010f,.s 0x11101020022011108810a06001200100220040001120584003805200090010c0128,.s 0x40100000604030009009101040014010000040002002a10400020001a005208080408,.s 0x10010202800123000200010500011200ce04220006014001a00042089a091a00160801,.s 0x101020100220109008102060014001002200400001000840038052000900008002a]
def set18_13_48 : List Pair := (Classify.Pack.Term.reps18_13.drop 48).zip [.s 0x4000402000023020b00190100001e081004000202010a18000032053200180112032a,.a 0xb0813a05199072381547f726061435f52400123412340 0xa0030000 2 [0x270818820150c12830160404c1040637a,0x150812820040404c1040457b,0xa080f0205b040d810404689,0x16041b0101508128200500090004066ab],.s 0x10100040102010803000100001a0000000c0130006a0400000a0030020a01100607,.s 0x1004202010080040300021102000000c400020084001601581002041000820808082c,.a 0xb081aa09379132781547f7051f5240614230123412340 0x480830000 10100132356 [0x1a278c4b2841cc9b4ba6b410c6f8a946a00892da4afb14042547c0e57d82082769827102090b2699ec6184a35f678fc08101d6b5ff608196c58977d030c1d6b5ff6218804adbee50084007feeb6d88106ff0dff603051612eed68004a46c9faa100318a3514ab000891876d5400101235b,0xdf1528d508308f6b53c48410a4bf0476830892227c35210203ad6bfec1030095b7dca861803ff75b6c40819fc7d226182a592f0eb90421392cc6a502082461db55410c0b56a,0xabce6b31020985c53461808437c54a351043242a4cb8602097eb73f1a810001493de8a102169c91ac20c101d6b5ff68810f6ab17a543081d6b5ff6018604adbee51083007feeb6d080837f86ffb0200ea18227d80025ba8e900000209d84dc95000091876d54400c1167b,0x1f6c1d87008200cf9b022430df7bee3582189a07654930083e2edb0e7e8420f1cc24680314b84e4b14010a908381181082099df739c840a32b9f2f083099191b85ee2061ef747175143187347ab808105672d0fa4304075ad7fd8308415831e80144075ad7fd88a28281fc458441401ffbadb630601ffbadb4142007feeb6d880bb92ca561c109f1c69c2b8086c8ce7aff104416b769f69020891876d5401141a689],.a 0xb0718a09159132780457f734061423f45200123512350 0x60830000 2 [0xc0054000023ab,0x1800a80040256b,0x18208c1094104c10282040567a,0x1c108c00940048002c10405689],.s 0x4302040081000200831102010204c60400000601480150101206120080000e082a,.s 0x1031301230203010100010820011200240006001600ca0128003200120918010a0123]
def set18_13_56 : List Pair := (Classify.Pack.Term.reps18_13.drop 56).zip [.s 0x10000000181018105010801000000020100004204a400900580081a000a00b809080003,.s 0x101001001100002081308810206001201400146008201620d140218005a0122011c2126,.s 0x20000000021081060000000184080600100000040000080100000011100098090c022b,.s 0x100009004000820009018300000016008202020382090800400828058a111000080309,.s 0x400000200000902d3004000140008030000020100004001000010030a0014050e,.s 0x30001000500820400018200060110005804240112018a054c011002180080040a0408,.s 0x10000000503020008012000020102000e001c0210008401000002020201c2000e012c,.s 0x30302010002010900080060010401220302020a00060170010200180000010e0522]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_13_0 : good 18 openCases18_13 set18_13_0 = true := by decide +kernel
  private theorem pass18_13_8 : good 18 openCases18_13 set18_13_8 = true := by decide +kernel
  private theorem pass18_13_16 : good 18 openCases18_13 set18_13_16 = true := by decide +kernel
  private theorem pass18_13_24 : good 18 openCases18_13 set18_13_24 = true := by decide +kernel
  private theorem pass18_13_32 : good 18 openCases18_13 set18_13_32 = true := by decide +kernel
  private theorem pass18_13_40 : good 18 openCases18_13 set18_13_40 = true := by decide +kernel
  private theorem pass18_13_48 : good 18 openCases18_13 set18_13_48 = true := by decide +kernel
  private theorem pass18_13_56 : good 18 openCases18_13 set18_13_56 = true := by decide +kernel
end
def table18_13 := set18_13_0 ++ set18_13_8 ++ set18_13_16 ++ set18_13_24 ++ set18_13_32 ++ set18_13_40 ++ set18_13_48 ++ set18_13_56
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_13 : Eliminate 18 Classify.Pack.Term.reps18_13 openCases18_13 := by
  exact Audit.Short.finish table18_13 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_13_0 pass18_13_8) pass18_13_16) pass18_13_24) pass18_13_32) pass18_13_40) pass18_13_48) pass18_13_56) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_13 : List Nat := []
theorem final18_13 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_13 retained18_13 :=
  finish18 _ _ _ screened18_13 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_14 : Certificate := ([(0,6),(1,7),(2,8),(3,8),(4,9),(4,10),(4,11),(5,9),(5,10),(5,11),(8,10),(9,11)],[8,10,2,3,4,5,9,11,0,6,1,7],2210724,64)
end Orchard.Orbit
namespace Orchard.Stage
def s18_14_0 : List Triple := Classify.Keys.row 8 0x8b18947856809a1ab27a36a
def s18_14_1 : List Triple := Classify.Keys.row 8 0x8b18947856809a1ab23a67a
def s18_14_2 : List Triple := Classify.Keys.row 8 0x8b18947856809a16a2ab37a
def s18_14_3 : List Triple := Classify.Keys.row 8 0x8b18947856809a16a23a7ab
def s18_14_4 : List Triple := Classify.Keys.row 8 0x8b18947856809a13a2ab67a
def s18_14_5 : List Triple := Classify.Keys.row 8 0x8b18947856809a13a27a6ab
def s18_14_6 : List Triple := Classify.Keys.row 8 0x8b18947856809a13a26a7ab
def s18_14_7 : List Triple := Classify.Keys.row 8 0x8b18947856807a16a2ab39a
def s18_14_8 : List Triple := Classify.Keys.row 8 0x8b18947856807a13a2ab69a
def s18_14_9 : List Triple := Classify.Keys.row 8 0x8b18947856807a13a29a6ab
def s18_14_10 : List Triple := Classify.Keys.row 8 0x8b18947856803a12a6ab79a
def s18_14_11 : List Triple := Classify.Keys.row 8 0x8b18947856803a12a69a7ab
def s18_14_12 : List Triple := Classify.Keys.row 8 0x8b18947856801a2ab39a67a
def s18_14_13 : List Triple := Classify.Keys.row 8 0x8b18947856801a2ab37a69a
def s18_14_14 : List Triple := Classify.Keys.row 8 0x8b18947856801a2ab36a79a
def s18_14_15 : List Triple := Classify.Keys.row 8 0x8b18947856801a23a6ab79a
def s18_14_16 : List Triple := Classify.Keys.row 8 0x8b18947856801a23a69a7ab
def s18_14_17 : List Triple := Classify.Keys.row 8 0x8b18945867809a1ab27a36a
def s18_14_18 : List Triple := Classify.Keys.row 8 0x8b18945867809a16a2ab37a
def s18_14_19 : List Triple := Classify.Keys.row 8 0x8b18945867809a16a23a7ab
def s18_14_20 : List Triple := Classify.Keys.row 8 0x8b18945867809a13a27a6ab
def s18_14_21 : List Triple := Classify.Keys.row 8 0x8b18945867809a13a26a7ab
def s18_14_22 : List Triple := Classify.Keys.row 8 0x8b18945867807a16a2ab39a
def s18_14_23 : List Triple := Classify.Keys.row 8 0x8b18945867807a13a2ab69a
def s18_14_24 : List Triple := Classify.Keys.row 8 0x8b18945867807a13a29a6ab
def s18_14_25 : List Triple := Classify.Keys.row 8 0x8b18945867803a12a6ab79a
def s18_14_26 : List Triple := Classify.Keys.row 8 0x8b18945867803a12a69a7ab
def s18_14_27 : List Triple := Classify.Keys.row 8 0x8b18945867801a2ab37a69a
def s18_14_28 : List Triple := Classify.Keys.row 8 0x8b18945867801a2ab36a79a
def s18_14_29 : List Triple := Classify.Keys.row 8 0x8b18945867801a23a6ab79a
def s18_14_30 : List Triple := Classify.Keys.row 8 0x8b18945867801a23a69a7ab
def s18_14_31 : List Triple := Classify.Keys.row 8 0x8b15847868909a1ab27a36a
def s18_14_32 : List Triple := Classify.Keys.row 8 0x8b15847868909a1ab23a67a
def s18_14_33 : List Triple := Classify.Keys.row 8 0x8b15847868909a16a2ab37a
def s18_14_34 : List Triple := Classify.Keys.row 8 0x8b15847868909a13a27a6ab
def s18_14_35 : List Triple := Classify.Keys.row 8 0x8b15847868907a1ab29a36a
def s18_14_36 : List Triple := Classify.Keys.row 8 0x8b15847868907a19a2ab36a
def s18_14_37 : List Triple := Classify.Keys.row 8 0x8b15847868907a16a2ab39a
def s18_14_38 : List Triple := Classify.Keys.row 8 0x8b15847868903a1ab26a79a
def s18_14_39 : List Triple := Classify.Keys.row 4 0x8b189478568
def s18_14_40 : List Triple := Classify.Keys.row 4 0x8b189458678
def s18_14_41 : List Triple := Classify.Keys.row 4 0x8b158478689
def s18_14_42 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_14_0 : List (List Triple) := [s18_14_0,s18_14_1,s18_14_2,s18_14_3,s18_14_4,s18_14_5,s18_14_6,s18_14_7,s18_14_8,s18_14_9,s18_14_10,s18_14_11,s18_14_12,s18_14_13,s18_14_14,s18_14_15,s18_14_16]
private def maps18_14_0 : List Nat := [784525255350546864443878994362384,784525255350546864443878994362383,784525255350546864443878994362381,946151871981974516236943951659022,784525255350546864443878994362382,946151871981974516236943951659021,784525255368255738754640226828301,784525255368255738754640226828302,784525255368255738754640226828300,946151871999683390547705184124942,946151871999683390547705184124941,784525255350546864443878994362380,784525255368255738754640226828299,784525255368255738754640226828298,784525255350546864443878994362376,784525255350546864443878994362377,784525255350546864443878994362373,784525255350546864443878994362374,784525255350546864443878994362372,784525255350546864443878994362379,784525255350546864443878994362378,784525255368255738754640226828296,784525255368255738754640226828297,784525255368255738754640226828293,784525255368255738754640226828294,784525255368255738754640226828292,946151871981974516236943951659017,946151871981974516236943951659016,946151871999683390547705184124937,946151871999683390547705184124936,784525255368255738754640226828295,784525255350546864443878994362375,784525255368255738754640226828291,784525255350546864443878994362370,784525255368255738754640226828290,946151871981974516236943951659014,946151871981974516236943951659013,946151871981974516236943951659012,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871981974516236943951659011,946151871981974516236943951659010,946151871999683390547705184124930,784525255350546864443878994362369,784525255368255738754640226828288,784525255350546864443878994362368]
def kids18_14_1 : List (List Triple) := [s18_14_17,s18_14_18,s18_14_19,s18_14_20,s18_14_21,s18_14_22,s18_14_23,s18_14_24,s18_14_25,s18_14_26,s18_14_27,s18_14_28,s18_14_29,s18_14_30]
private def maps18_14_1 : List Nat := [784525255350546864443878994362381,784525255350546864443878994362380,784525259884018687998754505637898,946151871981974516236943951659019,784525259884018687998754505637899,946151871981974516236943951659018,784525259901727562309515738103818,784525259901727562309515738103819,946151867466211566992829672849419,946151867466211566992829672849418,784525259901727562309515738103817,784525259901727562309515738103816,784525259884018687998754505637894,784525259884018687998754505637895,784525259884018687998754505637891,784525259884018687998754505637892,784525255350546864443878994362377,784525255350546864443878994362376,784525259901727562309515738103814,784525259901727562309515738103815,784525259901727562309515738103811,784525259901727562309515738103812,946151871981974516236943951659015,946151871981974516236943951659014,946151867466211566992829672849415,946151867466211566992829672849414,784525259901727562309515738103813,784525255350546864443878994362373,784525259901727562309515738103810,784525259884018687998754505637889,784525259901727562309515738103809,946151871981974516236943951659012,946151871981974516236943951659011,946151867466211566992829672849412,946151867466211566992829672849411,946151867448502692682068440383490,946151871981974516236943951659009,946151867466211566992829672849409,784525259901727562309515738103808,784525255350546864443878994362368]
def kids18_14_2 : List (List Triple) := [s18_14_31,s18_14_32,s18_14_33,s18_14_34,s18_14_35,s18_14_36,s18_14_37,s18_14_38]
private def maps18_14_2 : List Nat := [784518524069831691739637091237889,946144439808709702231799797383172,946144439808709702231799797383173,784525956225387631434020013047810,946144439826418576542561029849092,784525956243096505744781245513730,784525956243096505744781245513734,946144439826418576542561029849093,946144439826418576542561029849094,784518524052122817428875858771968,784518524052122817428875858771973,784518524052122817428875858771972,784525956243096505744781245513735,784525956225387631434020013047808,784525956225387631434020013047812,784518524069831691739637091237895,784525956225387631434020013047813,784518524069831691739637091237888,784518524069831691739637091237893,784518524069831691739637091237892,946144439826418576542561029849095,784525956243096505744781245513728,784525956243096505744781245513732,784518524052122817428875858771975,784525956243096505744781245513733,784518524052122817428875858771970,784518524069831691739637091237890,784518524069831691739637091237894,784518524052122817428875858771974,784525956243096505744781245513729,946151871981974516236943951659013,946151871999683390547705184124933,946151871981974516236943951659012,946151871999683390547705184124932,946144439826418576542561029849088,946144439826418576542561029849091,946144439808709702231799797383170,946144439808709702231799797383168,784518524052122817428875858771971,946144439826418576542561029849090,946144439826418576542561029849089,946151871981974516236943951659010,946151871999683390547705184124930,946151871981974516236943951659009,946151871981974516236943951659008,946151871999683390547705184124928]
def kids18_14_3 : List (List Triple) := [s18_14_39,s18_14_40,s18_14_41]
private def maps18_14_3 : List Nat := [784518528603303515294512602513409,946143980132403338194294750937089,784518524069831691739637091237888,946143975598931514639419239661568,784525255368255738754640226828290,784524795674240500381634937765888,946150706897355561654422375251970,946150247203340323281417086189568,784518528603303515294512602513408,946143980132403338194294750937088,784525259901727562309515738103810,784524791140768676826759426490368,946150711430827385209297886527490,946150242669868499726541574914048,784524795674240500381634937765889,946150247203340323281417086189569,784518992830790577197654392700928,784526415937111744093047524425730,784518988297318753642778881425408,784526420470583567647923035701250,784518992830790577197654392700929,784526420470583567647923035701249,784526415937111744093047524425728,784526420470583567647923035701248,946144444359890400097436541124608,946151867466211566992829672849410,946144439826418576542561029849088,784518524052122817428875858771970,946144444359890400097436541124609,784525255350546864443878994362369,946151867466211566992829672849408,784525255350546864443878994362368]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_14_0LL : allSteps graph18_14.1 kids18_14_0 (List.take 11 (List.take 23 (starPaths graph18_14.1 s18_14_39 0xb9876543210a 8))) (List.take 11 (List.take 23 maps18_14_0)) = true := by decide +kernel
  private theorem pass18_14_0LR : allSteps graph18_14.1 kids18_14_0 (List.drop 11 (List.take 23 (starPaths graph18_14.1 s18_14_39 0xb9876543210a 8))) (List.drop 11 (List.take 23 maps18_14_0)) = true := by decide +kernel
  private theorem pass18_14_0L : allSteps graph18_14.1 kids18_14_0 (List.take 23 (starPaths graph18_14.1 s18_14_39 0xb9876543210a 8)) (List.take 23 maps18_14_0) = true := divide 11 pass18_14_0LL pass18_14_0LR
  private theorem pass18_14_0RL : allSteps graph18_14.1 kids18_14_0 (List.take 12 (List.drop 23 (starPaths graph18_14.1 s18_14_39 0xb9876543210a 8))) (List.take 12 (List.drop 23 maps18_14_0)) = true := by decide +kernel
  private theorem pass18_14_0RR : allSteps graph18_14.1 kids18_14_0 (List.drop 12 (List.drop 23 (starPaths graph18_14.1 s18_14_39 0xb9876543210a 8))) (List.drop 12 (List.drop 23 maps18_14_0)) = true := by decide +kernel
  private theorem pass18_14_0R : allSteps graph18_14.1 kids18_14_0 (List.drop 23 (starPaths graph18_14.1 s18_14_39 0xb9876543210a 8)) (List.drop 23 maps18_14_0) = true := divide 12 pass18_14_0RL pass18_14_0RR
  private theorem pass18_14_0 : allSteps graph18_14.1 kids18_14_0 (starPaths graph18_14.1 s18_14_39 0xb9876543210a 8) maps18_14_0 = true := divide 23 pass18_14_0L pass18_14_0R
  theorem branch18_14_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_14_0, Remainder graph18_14.1 B m keys) :
      Remainder graph18_14.1 s18_14_39 m keys :=
    reduce 0xb9876543210a 8 maps18_14_0 pass18_14_0 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_14_1LL : allSteps graph18_14.1 kids18_14_1 (List.take 10 (List.take 20 (starPaths graph18_14.1 s18_14_40 0xb9876543210a 8))) (List.take 10 (List.take 20 maps18_14_1)) = true := by decide +kernel
  private theorem pass18_14_1LR : allSteps graph18_14.1 kids18_14_1 (List.drop 10 (List.take 20 (starPaths graph18_14.1 s18_14_40 0xb9876543210a 8))) (List.drop 10 (List.take 20 maps18_14_1)) = true := by decide +kernel
  private theorem pass18_14_1L : allSteps graph18_14.1 kids18_14_1 (List.take 20 (starPaths graph18_14.1 s18_14_40 0xb9876543210a 8)) (List.take 20 maps18_14_1) = true := divide 10 pass18_14_1LL pass18_14_1LR
  private theorem pass18_14_1RL : allSteps graph18_14.1 kids18_14_1 (List.take 10 (List.drop 20 (starPaths graph18_14.1 s18_14_40 0xb9876543210a 8))) (List.take 10 (List.drop 20 maps18_14_1)) = true := by decide +kernel
  private theorem pass18_14_1RR : allSteps graph18_14.1 kids18_14_1 (List.drop 10 (List.drop 20 (starPaths graph18_14.1 s18_14_40 0xb9876543210a 8))) (List.drop 10 (List.drop 20 maps18_14_1)) = true := by decide +kernel
  private theorem pass18_14_1R : allSteps graph18_14.1 kids18_14_1 (List.drop 20 (starPaths graph18_14.1 s18_14_40 0xb9876543210a 8)) (List.drop 20 maps18_14_1) = true := divide 10 pass18_14_1RL pass18_14_1RR
  private theorem pass18_14_1 : allSteps graph18_14.1 kids18_14_1 (starPaths graph18_14.1 s18_14_40 0xb9876543210a 8) maps18_14_1 = true := divide 20 pass18_14_1L pass18_14_1R
  theorem branch18_14_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_14_1, Remainder graph18_14.1 B m keys) :
      Remainder graph18_14.1 s18_14_40 m keys :=
    reduce 0xb9876543210a 8 maps18_14_1 pass18_14_1 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_14_2LL : allSteps graph18_14.1 kids18_14_2 (List.take 11 (List.take 23 (starPaths graph18_14.1 s18_14_41 0xb9876543210a 8))) (List.take 11 (List.take 23 maps18_14_2)) = true := by decide +kernel
  private theorem pass18_14_2LR : allSteps graph18_14.1 kids18_14_2 (List.drop 11 (List.take 23 (starPaths graph18_14.1 s18_14_41 0xb9876543210a 8))) (List.drop 11 (List.take 23 maps18_14_2)) = true := by decide +kernel
  private theorem pass18_14_2L : allSteps graph18_14.1 kids18_14_2 (List.take 23 (starPaths graph18_14.1 s18_14_41 0xb9876543210a 8)) (List.take 23 maps18_14_2) = true := divide 11 pass18_14_2LL pass18_14_2LR
  private theorem pass18_14_2RL : allSteps graph18_14.1 kids18_14_2 (List.take 11 (List.drop 23 (starPaths graph18_14.1 s18_14_41 0xb9876543210a 8))) (List.take 11 (List.drop 23 maps18_14_2)) = true := by decide +kernel
  private theorem pass18_14_2RR : allSteps graph18_14.1 kids18_14_2 (List.drop 11 (List.drop 23 (starPaths graph18_14.1 s18_14_41 0xb9876543210a 8))) (List.drop 11 (List.drop 23 maps18_14_2)) = true := by decide +kernel
  private theorem pass18_14_2R : allSteps graph18_14.1 kids18_14_2 (List.drop 23 (starPaths graph18_14.1 s18_14_41 0xb9876543210a 8)) (List.drop 23 maps18_14_2) = true := divide 11 pass18_14_2RL pass18_14_2RR
  private theorem pass18_14_2 : allSteps graph18_14.1 kids18_14_2 (starPaths graph18_14.1 s18_14_41 0xb9876543210a 8) maps18_14_2 = true := divide 23 pass18_14_2L pass18_14_2R
  theorem branch18_14_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_14_2, Remainder graph18_14.1 B m keys) :
      Remainder graph18_14.1 s18_14_41 m keys :=
    reduce 0xb9876543210a 8 maps18_14_2 pass18_14_2 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_14_3LL : allSteps graph18_14.1 kids18_14_3 (List.take 8 (List.take 16 (starPaths graph18_14.1 s18_14_42 0xba9765432108 8))) (List.take 8 (List.take 16 maps18_14_3)) = true := by decide +kernel
  private theorem pass18_14_3LR : allSteps graph18_14.1 kids18_14_3 (List.drop 8 (List.take 16 (starPaths graph18_14.1 s18_14_42 0xba9765432108 8))) (List.drop 8 (List.take 16 maps18_14_3)) = true := by decide +kernel
  private theorem pass18_14_3L : allSteps graph18_14.1 kids18_14_3 (List.take 16 (starPaths graph18_14.1 s18_14_42 0xba9765432108 8)) (List.take 16 maps18_14_3) = true := divide 8 pass18_14_3LL pass18_14_3LR
  private theorem pass18_14_3RL : allSteps graph18_14.1 kids18_14_3 (List.take 8 (List.drop 16 (starPaths graph18_14.1 s18_14_42 0xba9765432108 8))) (List.take 8 (List.drop 16 maps18_14_3)) = true := by decide +kernel
  private theorem pass18_14_3RR : allSteps graph18_14.1 kids18_14_3 (List.drop 8 (List.drop 16 (starPaths graph18_14.1 s18_14_42 0xba9765432108 8))) (List.drop 8 (List.drop 16 maps18_14_3)) = true := by decide +kernel
  private theorem pass18_14_3R : allSteps graph18_14.1 kids18_14_3 (List.drop 16 (starPaths graph18_14.1 s18_14_42 0xba9765432108 8)) (List.drop 16 maps18_14_3) = true := divide 8 pass18_14_3RL pass18_14_3RR
  private theorem pass18_14_3 : allSteps graph18_14.1 kids18_14_3 (starPaths graph18_14.1 s18_14_42 0xba9765432108 8) maps18_14_3 = true := divide 16 pass18_14_3L pass18_14_3R
  theorem branch18_14_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_14_3, Remainder graph18_14.1 B m keys) :
      Remainder graph18_14.1 s18_14_42 m keys :=
    reduce 0xba9765432108 8 maps18_14_3 pass18_14_3 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_14 : List Nat := [0x67956847837a36b27b26a24523919a18b1461350ab089057034012,0x67956847837b36a27a26b24523919a18b1461350ab089057034012,0x67a56847837936b27b26924523a19a18b1461350ab089057034012,0x67a56847837b36927926b24523a19a18b1461350ab089057034012,0x67956847837a36b34529a27b24618b16a1391250ab089057023014,0x67a56847837936b34529a27b24618b16913a1250ab089057023014,0x67956847837a36b29a27b24623518b16a1451390ab089057034012,0x67a56847837936b29a27b24623518b16914513a0ab089057034012,0x68b67947837a35627b26a24523919a15814613b0ab089057034012,0x68b67a47837935627b26924523a19a15814613b0ab089057034012,0x78b56846737936a27a26924523b19a16b1481350ab089057034012,0x78b56846737a36927926a24523b19a16b1481350ab089057034012,0x68b56747837a36934529a27b24618916a13b1250ab079058023014,0x68b67a47839a35734627b26924518915613b12a0ab079058023014,0x68b56747837a36929a27b24623518916a14513b0ab079058034012,0x79a68b56745837b34626924723a18916a13512b0ab078039025014,0x79a68b46745836a35727b26923418915613b12a0ab078039025014,0x78b56746837a36934529a26b24718916a13b1250ab079058023014,0x78b56746837a36929a26b24723518916a14513b0ab079058034012,0x78b67a46836935729a25624723b18916b14513a0ab079058034012,0x68967b47839a3573462ab27925616a15813b12408b07a045023019,0x68967b47836a3572ab27925623419a15814613b08b07a045039012,0x68956747837a36b34529a27b24618b16a1391250ab079058023014,0x68956747837a36b29a27b24623518b16a1451390ab079058034012,0x68967b47837a35629a25724623b18b16a1451390ab079058034012,0x79a68956745836b34727b24623a18b16a1351290ab078039025014,0x79a68956745837b34626b24723a18b16a1351290ab078039025014,0x79a68946745836b35727b26a23418b15613a1290ab078039025014,0x79a68967b45835734626a24723b18b15613a1290ab078039025014,0x78b68946736a35727a26b24523919a15614813b0ab079058034012,0x78b68967a35734627926b24523a19a15614813b0ab058047039012,0x78967b46839a3563472ab26925716a15813b12408b07a045023019,0x78967a46836b35729a27b25623418b16914513a0ab058047039012,0x78967a46837b35629a26b25723418b16914513a0ab058047039012,0x78968b67a35734627b26924523a19a15614813b0ab058047039012]
theorem sub18_14 : reps18_14 ⊆ reps18_14 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_14_0 : Remainder graph18_14.1 s18_14_0 18 reps18_14 :=
    close reps18_14 [x53,x57,x27,x55,x59,x29,x0,x3,x4,x6,x1,x13,x14,x15,x38] [784526420470583567647923035701249, 784526420452874693337161803235328, 946150706897355561654422375251968, 946150706879646687343661142786049] sub18_14 (by decide +kernel)
  theorem end18_14_1 : Remainder graph18_14.1 s18_14_1 18 reps18_14 :=
    close reps18_14 [x53,x57,x55,x59,x0,x3,x4,x6,x1,x13,x14,x15,x38] [784526420470583567647923035701251, 784526420452874693337161803235330, 784526420470583567647923035701250, 784526420452874693337161803235331] sub18_14 (by decide +kernel)
  theorem end18_14_2 : Remainder graph18_14.1 s18_14_2 18 reps18_14 :=
    close reps18_14 [x20,x53,x57,x27,x55,x0,x3,x4,x6,x1,x13,x14,x38,x39,x23] [784526420470583567647923035701254, 784526420470583567647923035701252] sub18_14 (by decide +kernel)
  theorem end18_14_3 : Remainder graph18_14.1 s18_14_3 18 reps18_14 :=
    close reps18_14 [x27,x53,x57,x20,x55,x0,x3,x4,x6,x1,x13,x14,x39] [] sub18_14 (by decide +kernel)
  theorem end18_14_4 : Remainder graph18_14.1 s18_14_4 18 reps18_14 :=
    close reps18_14 [x20,x53,x57,x59,x0,x3,x4,x6,x1,x13,x14,x38,x39,x23] [784526420470583567647923035701255, 784526420470583567647923035701253] sub18_14 (by decide +kernel)
  theorem end18_14_5 : Remainder graph18_14.1 s18_14_5 18 reps18_14 :=
    close reps18_14 [x20,x53,x57,x27,x59,x0,x3,x4,x6,x1] [] sub18_14 (by decide +kernel)
  theorem end18_14_6 : Remainder graph18_14.1 s18_14_6 18 reps18_14 :=
    close reps18_14 [x53,x57,x27,x20,x55,x29,x0,x3,x4,x6,x1,x13,x14,x38,x39,x46] [784518992813081702886893160235018, 784518992830790577197654392700939] sub18_14 (by decide +kernel)
  theorem end18_14_7 : Remainder graph18_14.1 s18_14_7 18 reps18_14 :=
    close reps18_14 [x8,x53,x20,x55] [] sub18_14 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_14_8 : Remainder graph18_14.1 s18_14_8 18 reps18_14 :=
    close reps18_14 [x20,x8,x57,x59,x0,x3,x4,x13,x14] [] sub18_14 (by decide +kernel)
  theorem end18_14_9 : Remainder graph18_14.1 s18_14_9 18 reps18_14 :=
    close reps18_14 [x8,x53,x20,x59,x0,x3,x4,x13,x14,x38,x46,x24] [946151407754487454333802161471501] sub18_14 (by decide +kernel)
  theorem end18_14_10 : Remainder graph18_14.1 s18_14_10 18 reps18_14 :=
    close reps18_14 [x8,x53,x20,x59,x0,x3,x4,x14] [] sub18_14 (by decide +kernel)
  theorem end18_14_11 : Remainder graph18_14.1 s18_14_11 18 reps18_14 :=
    close reps18_14 [x8,x57,x27,x20,x55,x29,x0,x3,x4,x13,x14,x38,x39,x46,x51] [784518528603303515294512602513437, 946142815012366634990250709598237] sub18_14 (by decide +kernel)
  theorem end18_14_12 : Remainder graph18_14.1 s18_14_12 18 reps18_14 :=
    close reps18_14 [x53,x8,x20,x55,x59,x3,x4,x1,x13,x14,x11,x38,x39,x46] [784524795656531626070873705299999, 946144439826418576542561029849119] sub18_14 (by decide +kernel)
  theorem end18_14_13 : Remainder graph18_14.1 s18_14_13 18 reps18_14 :=
    close reps18_14 [x59,x8,x57,x27,x20,x3,x4,x6,x1,x13,x14,x15,x38,x39,x46,x23,x24] [784525956243096505744781245513751, 784525956243096505744781245513750, 784525956243096505744781245513752] sub18_14 (by decide +kernel)
  theorem end18_14_14 : Remainder graph18_14.1 s18_14_14 18 reps18_14 :=
    close reps18_14 [x53,x8,x20,x55,x59,x3,x4,x6,x13,x14,x15,x11,x38,x39,x22,x46,x25] [784517827728462748329110593978380, 784517827728462748329110593978382] sub18_14 (by decide +kernel)
  theorem end18_14_15 : Remainder graph18_14.1 s18_14_15 18 reps18_14 :=
    close reps18_14 [x8,x53,x20,x59,x3,x4,x6,x13,x14,x15,x38,x39,x22,x51] [946143980132403338194294750937122, 946143980114694463883533518471202] sub18_14 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_14_16 : Remainder graph18_14.1 s18_14_16 18 reps18_14 :=
    close reps18_14 [x27,x8,x57,x20,x55,x29,x3,x4,x6,x13,x14,x15,x38,x51] [784518528603303515294512602513438, 784518528585594640983751370047518] sub18_14 (by decide +kernel)
  theorem end18_14_17 : Remainder graph18_14.1 s18_14_17 18 reps18_14 :=
    close reps18_14 [x53,x57,x55] [] sub18_14 (by decide +kernel)
  theorem end18_14_18 : Remainder graph18_14.1 s18_14_18 18 reps18_14 :=
    close reps18_14 [x59] [] sub18_14 (by decide +kernel)
  theorem end18_14_19 : Remainder graph18_14.1 s18_14_19 18 reps18_14 :=
    close reps18_14 [x53,x57,x20,x55,x0,x3,x4,x6,x1,x13,x14] [] sub18_14 (by decide +kernel)
  theorem end18_14_20 : Remainder graph18_14.1 s18_14_20 18 reps18_14 :=
    close reps18_14 [x57,x53,x20,x59] [] sub18_14 (by decide +kernel)
  theorem end18_14_21 : Remainder graph18_14.1 s18_14_21 18 reps18_14 :=
    close reps18_14 [x53,x57,x20,x55,x29,x0,x3,x4,x6,x1,x13,x14] [] sub18_14 (by decide +kernel)
  theorem end18_14_22 : Remainder graph18_14.1 s18_14_22 18 reps18_14 :=
    close reps18_14 [x8,x53] [] sub18_14 (by decide +kernel)
  theorem end18_14_23 : Remainder graph18_14.1 s18_14_23 18 reps18_14 :=
    close reps18_14 [x20,x8,x57,x59,x0,x3,x4,x13,x14] [] sub18_14 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_14_24 : Remainder graph18_14.1 s18_14_24 18 reps18_14 :=
    close reps18_14 [x8,x53] [] sub18_14 (by decide +kernel)
  theorem end18_14_25 : Remainder graph18_14.1 s18_14_25 18 reps18_14 :=
    close reps18_14 [x8,x53,x20,x59,x0,x3,x4,x13,x14,x39,x40,x22,x45,x46,x23] [946151403238724505089687882661904, 946151407772196328644563393937424] sub18_14 (by decide +kernel)
  theorem end18_14_26 : Remainder graph18_14.1 s18_14_26 18 reps18_14 :=
    close reps18_14 [x8,x57,x27,x20,x55,x29,x0,x3,x4,x13,x14,x39,x40,x22,x45,x46,x23] [946143279257562571228892742402075, 946143283791034394783768253677595, 946143279257562571228892742402076, 946143283791034394783768253677596, 784525951691915807879144501772316, 784525956225387631434020013047836] sub18_14 (by decide +kernel)
  theorem end18_14_27 : Remainder graph18_14.1 s18_14_27 18 reps18_14 :=
    close reps18_14 [x59] [] sub18_14 (by decide +kernel)
  theorem end18_14_28 : Remainder graph18_14.1 s18_14_28 18 reps18_14 :=
    close reps18_14 [x53,x8,x20,x55,x59,x3,x4,x13,x14,x39] [] sub18_14 (by decide +kernel)
  theorem end18_14_29 : Remainder graph18_14.1 s18_14_29 18 reps18_14 :=
    close reps18_14 [x8,x53,x20,x59,x3,x4,x13,x14,x39,x40,x22,x45,x46] [946151407772196328644563393937423, 946151403238724505089687882661903, 946151407754487454333802161471503, 946151403221015630778926650195983] sub18_14 (by decide +kernel)
  theorem end18_14_30 : Remainder graph18_14.1 s18_14_30 18 reps18_14 :=
    close reps18_14 [x27,x8,x57,x20,x55,x29,x3,x4,x13,x14,x39,x40,x22,x45,x46] [784525956243096505744781245513754, 784525951709624682189905734238234, 946143279257562571228892742402073, 946143283791034394783768253677593, 784525956243096505744781245513753, 784525951709624682189905734238233, 784525956225387631434020013047834, 784525951691915807879144501772314] sub18_14 (by decide +kernel)
  theorem end18_14_31 : Remainder graph18_14.1 s18_14_31 18 reps18_14 :=
    close reps18_14 [x57,x18,x55,x59,x29,x0,x3,x4,x6,x1,x13,x38,x45] [784526420452874693337161803235336] sub18_14 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_14_32 : Remainder graph18_14.1 s18_14_32 18 reps18_14 :=
    close reps18_14 [x18,x57,x55,x59,x0,x3,x4,x6,x1,x13,x38,x45] [784526420452874693337161803235337, 784526420470583567647923035701257] sub18_14 (by decide +kernel)
  theorem end18_14_33 : Remainder graph18_14.1 s18_14_33 18 reps18_14 :=
    close reps18_14 [x57,x18,x20] [] sub18_14 (by decide +kernel)
  theorem end18_14_34 : Remainder graph18_14.1 s18_14_34 18 reps18_14 :=
    close reps18_14 [x18,x57,x20] [] sub18_14 (by decide +kernel)
  theorem end18_14_35 : Remainder graph18_14.1 s18_14_35 18 reps18_14 :=
    close reps18_14 [x57,x8,x55,x59,x29,x3,x4,x1,x13,x15,x11,x38,x46] [946150247203340323281417086189587] sub18_14 (by decide +kernel)
  theorem end18_14_36 : Remainder graph18_14.1 s18_14_36 18 reps18_14 :=
    close reps18_14 [x8,x57,x20,x55,x59,x0,x3,x4,x13,x15,x11,x38,x39,x22,x45,x46,x23] [784524795674240500381634937765920, 946151871999683390547705184124949, 784524795674240500381634937765921, 784525259901727562309515738103826, 784525259901727562309515738103825] sub18_14 (by decide +kernel)
  theorem end18_14_37 : Remainder graph18_14.1 s18_14_37 18 reps18_14 :=
    close reps18_14 [x57,x8,x20,x55,x3,x4,x1,x13,x38,x39,x45,x46,x24] [784518524052122817428875858771988, 946151871999683390547705184124948] sub18_14 (by decide +kernel)
  theorem end18_14_38 : Remainder graph18_14.1 s18_14_38 18 reps18_14 :=
    close reps18_14 [x8,x18,x27,x55,x59,x29,x0,x3,x4,x6,x13,x15,x11] [] sub18_14 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_14_0 : Remainder graph18_14.1 s18_14_39 18 reps18_14 := by
    apply branch18_14_0
    unfold kids18_14_0
    exact List.forall_mem_cons.mpr ⟨end18_14_0,List.forall_mem_cons.mpr ⟨end18_14_1,List.forall_mem_cons.mpr ⟨end18_14_2,List.forall_mem_cons.mpr ⟨end18_14_3,List.forall_mem_cons.mpr ⟨end18_14_4,List.forall_mem_cons.mpr ⟨end18_14_5,List.forall_mem_cons.mpr ⟨end18_14_6,List.forall_mem_cons.mpr ⟨end18_14_7,List.forall_mem_cons.mpr ⟨end18_14_8,List.forall_mem_cons.mpr ⟨end18_14_9,List.forall_mem_cons.mpr ⟨end18_14_10,List.forall_mem_cons.mpr ⟨end18_14_11,List.forall_mem_cons.mpr ⟨end18_14_12,List.forall_mem_cons.mpr ⟨end18_14_13,List.forall_mem_cons.mpr ⟨end18_14_14,List.forall_mem_cons.mpr ⟨end18_14_15,List.forall_mem_cons.mpr ⟨end18_14_16,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_14_1 : Remainder graph18_14.1 s18_14_40 18 reps18_14 := by
    apply branch18_14_1
    unfold kids18_14_1
    exact List.forall_mem_cons.mpr ⟨end18_14_17,List.forall_mem_cons.mpr ⟨end18_14_18,List.forall_mem_cons.mpr ⟨end18_14_19,List.forall_mem_cons.mpr ⟨end18_14_20,List.forall_mem_cons.mpr ⟨end18_14_21,List.forall_mem_cons.mpr ⟨end18_14_22,List.forall_mem_cons.mpr ⟨end18_14_23,List.forall_mem_cons.mpr ⟨end18_14_24,List.forall_mem_cons.mpr ⟨end18_14_25,List.forall_mem_cons.mpr ⟨end18_14_26,List.forall_mem_cons.mpr ⟨end18_14_27,List.forall_mem_cons.mpr ⟨end18_14_28,List.forall_mem_cons.mpr ⟨end18_14_29,List.forall_mem_cons.mpr ⟨end18_14_30,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_14_2 : Remainder graph18_14.1 s18_14_41 18 reps18_14 := by
    apply branch18_14_2
    unfold kids18_14_2
    exact List.forall_mem_cons.mpr ⟨end18_14_31,List.forall_mem_cons.mpr ⟨end18_14_32,List.forall_mem_cons.mpr ⟨end18_14_33,List.forall_mem_cons.mpr ⟨end18_14_34,List.forall_mem_cons.mpr ⟨end18_14_35,List.forall_mem_cons.mpr ⟨end18_14_36,List.forall_mem_cons.mpr ⟨end18_14_37,List.forall_mem_cons.mpr ⟨end18_14_38,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_14_3 : Remainder graph18_14.1 s18_14_42 18 reps18_14 := by
    apply branch18_14_3
    unfold kids18_14_3
    exact List.forall_mem_cons.mpr ⟨joined18_14_0,List.forall_mem_cons.mpr ⟨joined18_14_1,List.forall_mem_cons.mpr ⟨joined18_14_2,(by simp)⟩⟩⟩
end
theorem checked18_14 : Pack.Checked graph18_14.1 18 reps18_14 :=
  Orchard.Stage.finish joined18_14_3
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases18_14 : List Nat := []
def set18_14_0 : List Pair := (Classify.Pack.Term.reps18_14.drop 0).zip [.s 0x300020001000100000000001c0100000200020100001c000200020100001c0101,.s 0x300020001000100000000001c0100000200020100001c000200020100001c0101,.s 0x300020001000100000000001c0100000200020100001c000200020100001c0101,.s 0x2000300020002000201000002000000020100000200000002010000af,.s 0x2018100800010089000050005060002680c10018100010001021000100008090c111c,.s 0x100040024070101010014002000800200001000320088000001100408002809a00014,.s 0x8100100210010006040082000a0400020201080040005200400102000221aa,.s 0x21008002100311012006840082000204100a22011000c00140084a0022001a2102]
def set18_14_8 : List Pair := (Classify.Pack.Term.reps18_14.drop 8).zip [.s 0x4010400010108005901000200010008000020020400080810001a001a00e2001a090d,.s 0x40081000102010011110201100100000000060204006809901010001a0022001a0da9,.s 0x1000303230413005202100542001c0180031000920112001c010a000a01f0081c2581,.s 0x30022001205100600020000140088001001800102001401100002000004100544,.s 0x5000400000000001c000100010200000100010001001c0001000102000100001d,.s 0x101000100010101000100010000000300110041002100410000004e0101,.a 0x8059151423403626a1933b17ab0a27fa2900127912790 0x200c0124 1 [0x2100c30002567,0x20c0c0000268b],.s 0x20005000900040106069101040621001000100000000d011800210000001902000113]
def set18_14_16 : List Pair := (Classify.Pack.Term.reps18_14.drop 16).zip [.s 0xa038a00080000050105110021020101010009001100000000000200200101041f,.s 0x24002400100c100019000100800200040103030080001101010a08022001641109,.a 0x805915142340372790a39a236f3b106a1b2012ab12ab0 0xc0020345 5 [0x48400686023080180804000005468,0x4a300905026080390c0521005010006567,0x6040048603308010080680000578b],.s 0x300030023060a0122000a03600118009004200012000e0088010002080022041c0341,.s 0x50000000800640008000102000001001100000809000200000200020008c60011,.s 0x100040000010a004800020040000200020104000400700900001003120100004820e6,.s 0x5000400000000001c000100010200000100010001001c0001000102000100001d,.s 0x10201020002010002030124008601f2000e0012019201040070011001580022001e24e6]
def set18_14_24 : List Pair := (Classify.Pack.Term.reps18_14.drop 24).zip [.s 0x10100010001030102000001020102008000300092000e0008012000100018010c03cc,.s 0x1000603000006022700900227029b0009030301110204081100300300081106010104,.s 0x10005030901040203041000040489008100120091001800190121000108100610021c,.s 0x20104000201000022000000130090000d02030010008010210121008308390010020e,.a 0xb0a18a1326903128074572435f3460f61500142514250 0x140830000 77 [0x1d10426300826c41000323b,0x3a10029a800226c0000367b,0x74000d8c8010740831d00884282090a0219170813600028b410809689,0x450020ea0843a400c8582087000122c08045c0000779a],.s 0x100010101010b01410202010200100100000a026e011c011800320012011a001805c1,.s 0x4000000000017000000020200004001000202020001000002000c0000094820c5,.s 0x2010b01810008016408050011020802380301010b0039001104300001001d06450019]
def set18_14_32 : List Pair := (Classify.Pack.Term.reps18_14.drop 32).zip [.s 0x50003010103080092000a030802ea000200300110011001080002020c000011080d8d,.s 0x2000300020002000201000000000200020100000200000002010000ee,.s 0x100870107000e1102010200120808000a026e010c01981012010c000601080dea]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_14_0 : good 18 openCases18_14 set18_14_0 = true := by decide +kernel
  private theorem pass18_14_8 : good 18 openCases18_14 set18_14_8 = true := by decide +kernel
  private theorem pass18_14_16 : good 18 openCases18_14 set18_14_16 = true := by decide +kernel
  private theorem pass18_14_24 : good 18 openCases18_14 set18_14_24 = true := by decide +kernel
  private theorem pass18_14_32 : good 18 openCases18_14 set18_14_32 = true := by decide +kernel
end
def table18_14 := set18_14_0 ++ set18_14_8 ++ set18_14_16 ++ set18_14_24 ++ set18_14_32
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_14 : Eliminate 18 Classify.Pack.Term.reps18_14 openCases18_14 := by
  exact Audit.Short.finish table18_14 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_14_0 pass18_14_8) pass18_14_16) pass18_14_24) pass18_14_32) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_14 : List Nat := []
theorem final18_14 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_14 retained18_14 :=
  finish18 _ _ _ screened18_14 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_15 : Certificate := ([(0,6),(0,9),(0,10),(1,7),(1,9),(1,11),(2,8),(2,10),(2,11),(3,9),(4,10),(5,11)],[0,6,9,1,2,3,7,8,10,4,5,11],1031820,12)
end Orchard.Orbit
namespace Orchard.Stage
def s18_15_0 : List Triple := Classify.Keys.row 4 0x1802703b045
def s18_15_1 : List Triple := Classify.Keys.row 4 0x1802503b047
def s18_15_2 : List Triple := Classify.Keys.row 4 0x1802503704b
def s18_15_3 : List Triple := Classify.Keys.row 4 0x1802503407b
def s18_15_4 : List Triple := Classify.Keys.row 4 0x1802403b057
def s18_15_5 : List Triple := Classify.Keys.row 4 0x1802403507b
def s18_15_6 : List Triple := Classify.Keys.row 4 0x1802304b057
def s18_15_7 : List Triple := Classify.Keys.row 4 0x1802304507b
def s18_15_8 : List Triple := Classify.Keys.row 4 0x1502403b078
def s18_15_9 : List Triple := Classify.Keys.row 4 0x1502403807b
def s18_15_10 : List Triple := Classify.Keys.row 4 0x1502403708b
def s18_15_11 : List Triple := Classify.Keys.row 4 0x1502304b078
def s18_15_12 : List Triple := Classify.Keys.row 4 0x1502304807b
def s18_15_13 : List Triple := Classify.Keys.row 4 0x1502304708b
def s18_15_14 : List Triple := Classify.Keys.row 4 0x1402305807b
def s18_15_15 : List Triple := Classify.Keys.row 4 0x1302405807b
def s18_15_16 : List Triple := Classify.Keys.row 4 0x1203b048057
def s18_15_17 : List Triple := Classify.Keys.row 4 0x1203b047058
def s18_15_18 : List Triple := Classify.Keys.row 4 0x1203b045078
def s18_15_19 : List Triple := Classify.Keys.row 4 0x1203804507b
def s18_15_20 : List Triple := Classify.Keys.row 4 0x1203704508b
def s18_15_21 : List Triple := Classify.Keys.row 4 0x1203405807b
def s18_15_22 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_15_0 : List (List Triple) := [s18_15_0,s18_15_1,s18_15_2,s18_15_3,s18_15_4,s18_15_5,s18_15_6,s18_15_7,s18_15_8,s18_15_9,s18_15_10,s18_15_11,s18_15_12,s18_15_13,s18_15_14,s18_15_15,s18_15_16,s18_15_17,s18_15_18,s18_15_19,s18_15_20,s18_15_21]
private def maps18_15_0 : List Nat := [941379612863789439016897463451669,946151871999683390547705184124949,941379612863789439016897463451667,941379612863789439016897463451668,941379612863789439016897463451666,946151871999683390547705184124948,941379612863789439016897463451664,946151871999683390547705184124947,941379612863789439016897463451665,946151871999683390547705184124946,946151871999683390547705184124945,946151871999683390547705184124944,941379612863789439016897463451663,946151871999683390547705184124943,941379612863789439016897463451657,941379612863789439016897463451658,941379612863789439016897463451656,941379612863789439016897463451653,941379612863789439016897463451652,941379612863789439016897463451662,946151871999683390547705184124942,941379612863789439016897463451660,941379612863789439016897463451661,941379612863789439016897463451659,941379612863789439016897463451655,941379612863789439016897463451654,946151871999683390547705184124941,946151871999683390547705184124940,946151871999683390547705184124939,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,941379612863789439016897463451651,941379612863789439016897463451649,941379612863789439016897463451650,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,941379612863789439016897463451648,946151871999683390547705184124928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_15_0LL : allSteps graph18_15.1 kids18_15_0 (List.take 11 (List.take 22 (starPaths graph18_15.1 s18_15_22 0xba9876543210 8))) (List.take 11 (List.take 22 maps18_15_0)) = true := by decide +kernel
  private theorem pass18_15_0LR : allSteps graph18_15.1 kids18_15_0 (List.drop 11 (List.take 22 (starPaths graph18_15.1 s18_15_22 0xba9876543210 8))) (List.drop 11 (List.take 22 maps18_15_0)) = true := by decide +kernel
  private theorem pass18_15_0L : allSteps graph18_15.1 kids18_15_0 (List.take 22 (starPaths graph18_15.1 s18_15_22 0xba9876543210 8)) (List.take 22 maps18_15_0) = true := divide 11 pass18_15_0LL pass18_15_0LR
  private theorem pass18_15_0RL : allSteps graph18_15.1 kids18_15_0 (List.take 11 (List.drop 22 (starPaths graph18_15.1 s18_15_22 0xba9876543210 8))) (List.take 11 (List.drop 22 maps18_15_0)) = true := by decide +kernel
  private theorem pass18_15_0RR : allSteps graph18_15.1 kids18_15_0 (List.drop 11 (List.drop 22 (starPaths graph18_15.1 s18_15_22 0xba9876543210 8))) (List.drop 11 (List.drop 22 maps18_15_0)) = true := by decide +kernel
  private theorem pass18_15_0R : allSteps graph18_15.1 kids18_15_0 (List.drop 22 (starPaths graph18_15.1 s18_15_22 0xba9876543210 8)) (List.drop 22 maps18_15_0) = true := divide 11 pass18_15_0RL pass18_15_0RR
  private theorem pass18_15_0 : allSteps graph18_15.1 kids18_15_0 (starPaths graph18_15.1 s18_15_22 0xba9876543210 8) maps18_15_0 = true := divide 22 pass18_15_0L pass18_15_0R
  theorem branch18_15_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_15_0, Remainder graph18_15.1 B m keys) :
      Remainder graph18_15.1 s18_15_22 m keys :=
    reduce 0xba9876543210 8 maps18_15_0 pass18_15_0 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_15 : List Nat := [0x89a79b6ab56846945738b37a26725923415a14813607804b035012,0x89b79a6ab56846945738a37b26725923415a14813607804b035012,0x8ab79a69b56848945737b36a26725923415a14613807804b035012,0x8ab79b69a56848945737a36b26725923415a14613807804b035012,0x89a79b6ab56746945838b37a25924723616815a13407804b035012,0x89a79b6ab56946745838b37a25724923616815a13407804b035012,0x89b79a6ab56746945838a37b25924723616815a13407804b035012,0x89b79a6ab56946745838a37b25724923616815a13407804b035012,0x89a79b68b67a5694583ab34725724923615a14613807804b035012,0x89b79a68a67b5694583ab34725724923615a14613807804b035012,0x89b79a6ab58a56746937b34825924723616814513a07804b035012,0x89b7ab69a58a56747936b34825924623716814513a07804b035012,0x89b7ab68a67959a45736b34825624923715814613a07804b035012,0x8ab79b68967a59a45736b34825624923715814613a07804b035012,0x89a79b6ab67857a46938b34525924723615614813a05804b037012,0x79a78b69b68a5674893ab34525924723615a14613805804b037012,0x79b78a69a68b5674893ab34525924723615a14613805804b037012,0x89a79b68b67a5694783ab34525724923615a14613805804b037012,0x89b79a68a67b5694783ab34525724923615a14613805804b037012,0x89b79a6ab67858a46937b34525924723615614813a05704b038012,0x7ab69b59a56848946738b36a35727923418a14512607804b025013,0x89a7ab69b56846745938b36a35727923415a14812607804b025013,0x89a7ab69b57956846738b36a34524923715a14812607804b025013,0x89b79a68a67b5694573ab35834624923715a14812607804b025013,0x89b79a68a67b4694573ab37835625923415a14812605804b027013,0x89b79a6ab67846945738a37b35625923415a14812605804b027013,0x89a78b69b67a4794563ab36835725923415a14812605804b027013,0x89a7ab69b67847945638b36a35725923415a14812605804b027013,0x89a68b67957a49b4563ab37825924723616a15813407b048035012,0x89a6ab67957849b45638b37a25924723616815a13407b048035012,0x79a68b58956a49b4673ab37826925723418a14513607b048035012,0x89b69a57a56847946b3ab37826725923418a14513607b048035012,0x9ab67858956a47946b38b37a26925723418a14513607b048035012,0x89b79a6ab58a56746937834b25924723616814513a07b048035012,0x89b79a6ab58a56946737834b25724923616814513a07b048035012,0x8ab79a69b58956a46737834b25724923616814513a07b048035012,0x8ab79a69b67858945736a34b25624923715a14613807b048035012,0x8ab78969a56849b45737a36b26725923415a14613807b048035012,0x89b78a6ab67959a45736834b25624923715814613a07b048035012,0x8ab78969b67a59a45736834b25624923715814613a07b048035012,0x8ab79a68956a49b45737836b26725923415814613a07b048035012,0x89a68b57a56949b4673ab37834527923616a15812407b048025013,0x89a6ab57856949b46738b37a34527923616815a12407b048025013,0x89b78a69a56746b4593ab35834727923616815a12407b048025013,0x89b79a6ab57846745938a35634b26923716815a12407b048025013,0x69a68b58957a49b4673ab37835627923418a14512607b048025013,0x6ab68959a57849b46738b37a35627923418a14512607b048025013,0x89b79a6ab57856946736835a34b24923718a14512607b048025013,0x78968b67a59a49b4583ab35734626924718a15612307b038025014,0x89b79a6ab57846845936735a34b26924718a15612307b038025014,0x78969b67a59a56848b4573ab34624923718a13512607b038025014,0x89b78a6ab67959a46845735634b24923715813a12607b038025014,0x79a67b58956a49b4683ab37826924723518a14513608b057034012,0x79a69b58956a47b4683ab37826724923518a14513608b057034012,0x69b67a59a56848947b3ab37827924623518a14513608b057034012,0x79b67a59a56848946b3ab37826924723518a14513608b057034012,0x79a68967b56a49b4783ab35825924623718a14513608b057034012,0x79a69b67856a48947b3ab35825924623718a14513608b057034012,0x78969b67a59a47b4683ab35825624923718a14513608b057034012,0x79b68967a59a47846b3ab35825624923718a14513608b057034012,0x78a69b59a56848947b3ab36727924623516a14513808b057034012,0x79b78a59a56848946b3ab36726924723516a14513808b057034012,0x9ab67858a56948947b37a36b27924623516a14513808b057034012,0x9ab78958a56947b46837a36b26724923516a14513808b057034012,0x9ab78a67956848946b37b35a25924723616a14513808b057034012,0x79a68967b58a49b4783ab35625924623716a14513808b057034012,0x79a69b67858a48947b3ab35625924623716a14513808b057034012,0x89a7ab67956849b47836b35a25924623716a14513808b057034012,0x9ab78a67956848947b36b35a25924623716a14513808b057034012,0x9ab78a67958947b46836b35a25624923716a14513808b057034012,0x89a7ab67956a49b47836b35825924623716814513a08b057034012,0x9ab67a58a56948947b37836b27924623516814513a08b057034012,0x69b67a59a56848947b3ab37827924523618a14613508b057034012,0x79a68a67b58949b4783ab35626924523715a14613808b057034012,0x79a68967b56a49b4583ab37825924723618a14613508b057034012,0x79a68967b58a49b4563ab37825924723616a14813508b057034012,0x79a68a67b58949b4563ab37826924723515a14813608b057034012,0x79a69b68a58947b4563ab37826724923515a14813608b057034012,0x89a69b67a56847b4593ab37827924623515a14813608b057034012,0x89a79b67a56846b4593ab37826924723515a14813608b057034012,0x79a6ab67858949b45638a37b26924723515a14813608b057034012,0x9ab78967a56846b45938a37b26924723515a14813608b057034012,0x9ab68967a58a47b45937836b27924623515614813a08b057034012,0x9ab78967a58a46b45937b36826924723515614813a08b057034012,0x79b67a59a56848946b3ab37826925723418a14513608b047035012,0x79b69a57a56848946b3ab37826725923418a14513608b047035012,0x89a79b67a56846b4593ab37826925723415a14813608b047035012,0x9ab78967a56846b45938a37b26925723415a14813608b047035012,0x9ab78967a58a46b45937b36826925723415614813a08b047035012,0x69a67b58957a49b4683ab37827925623418a14513608b047035012,0x79a67b58956a49b4683ab37826925723418a14513608b047035012,0x79a68a67b58949b4563ab37826925723415a14813608b047035012,0x79a6ab67858949b45638a37b26925723415a14813608b047035012,0x79a6ab68957849b45638a37b26725923415a14813608b047035012,0x89a79b6ab67856945837a34b25724923615a14613808b047035012,0x79b68967a59a46b4583ab37825724923618a15613408b047035012,0x89a79b67a56946b4583ab37825724923616815a13408b047035012,0x9ab78967a56946b45838a37b25724923616815a13408b047035012,0x78969a67b57a56849b3ab34825924623718a14513608b047035012,0x79a68967b57856a49b3ab34825924623718a14513608b047035012,0x7ab78969a58a56749b36b34825924623716814513a08b047035012,0x89a7ab67957856a49b36b34825924623716814513a08b047035012,0x7ab78969a56749b45838a36b25924623716815a13408b047035012,0x79b68967a59a57846b3ab34825624923718a14513608b047035012,0x79b69a67858957a46b3ab34825624923718a14513608b047035012,0x89a7ab69b67857945836a34b25624923715a14613808b047035012,0x9ab78a68967b57945836a34b25624923715a14613808b047035012,0x69b67a59a56848947b3ab37834527923618a14612508b057024013,0x78a68967b59a49b4563ab35834727923616a14812508b057024013,0x89a7ab69b56846745937835a34b27923616a14812508b057024013,0x69b67a59a56848947b3ab37834627923518a14512608b057024013,0x7ab69b59a56848946737836a34b27923518a14512608b057024013,0x79a68967b56a49b4783ab35834625923718a14512608b057024013,0x79a69b67856a48947b3ab35834625923718a14512608b057024013,0x7ab78969a56849b46736b35a34825923718a14512608b057024013,0x78a69a67b58949b4563ab36834727923515a14812608b057024013,0x7ab69a67858949b45638a36b34727923515a14812608b057024013,0x89a69b67a56847b4593ab37834627923515a14812608b057024013,0x89a7ab69b56846745937836a34b27923515a14812608b057024013,0x7ab78969a56849b46738a36b34525923715a14812608b057024013,0x89a7ab69b67847945636a35834b25923715a14812608b057024013,0x69a67b58957a49b4683ab37834527923618a15612408b047025013,0x89a67b57a56949b4683ab37834527923616a15812408b047025013,0x78a68967b59a49b4563ab35734827923616a15812408b047025013,0x7ab69b67859a48945638a35734b27923616a15812408b047025013,0x89a7ab69b56746845937835a34b27923616a15812408b047025013,0x78a69a67b58949b4563ab35734827923616815a12408b047025013,0x79b78a59a56748946b3ab36834526923716a15812408b047025013,0x7ab78959a56749b46838a36b34526923716a15812408b047025013,0x89a79b67857a46b4593ab35634826923716a15812408b047025013,0x89a7ab67857949b45636b35a34826923716a15812408b047025013,0x89a79b67a57846b4593ab35634826923716815a12408b047025013,0x69a67b58957a49b4683ab37835627923418a14512608b047025013,0x7ab69a58956749b46837836b35a27923418a14512608b047025013,0x79b68967a59a57846b3ab35634824923718a14512608b047025013,0x7ab78969b59a56746836a35834b24923718a14512608b047025013,0x78a69a67b58949b4563ab36835727923415a14812608b047025013,0x7ab69a67858949b45638a36b35727923415a14812608b047025013,0x89a7ab69b67857945636a35834b24923715a14812608b047025013,0x79a6ab68957849b46738a37b35625923415a14812608b045027013,0x79a69b68a58956747b3ab37834624923515a14812608b045027013,0x89a69b67a57956847b3ab37834624923515a14812608b045027013,0x89a7ab69b57956846737836a34b24923515a14812608b045027013,0x69b67a59a56848947b3ab37834627924518a13512608b057023014,0x7ab69b59a56848946737836a34b27924518a13512608b057023014,0x78a6ab68959a49b46737b35634827924515813a12608b057023014,0x7ab69b68a59a48946737835634b27924515813a12608b057023014,0x79a68967b56a49b4583ab37834625924718a13512608b057023014,0x89a7ab67956a49b46837836b34525924715813a12608b057023014,0x69b67a59a57848947b3ab36834527924618a15612308b037025014,0x7ab69b67859a48945736a35834b27924618a15612308b037025014,0x7ab78969b59a46845736a35834b26724918a15612308b037025014,0x89a67b57a56949b4783ab36834527924616a15812308b037025014,0x78a68967b59a49b4573ab35634827924616a15812308b037025014,0x89a69b67857a47b4593ab35634827924616a15812308b037025014,0x89a7ab69b56747845936835a34b27924616a15812308b037025014,0x7ab78969b59a46845738a35634b26724916a15812308b037025014,0x89a7ab69b57947845636835a34b26724916a15812308b037025014,0x69b67a59a57848947b4563ab36827923418a13512608b037025014,0x89a69b67a57847b4684593ab35627923415a13812608b037025014]
theorem sub18_15 : reps18_15 ⊆ reps18_15 := fun _ h => h
private def u18_15_0x0 := Classify.Keys.row 5 0x01802703b045124
private def u18_15_0x0x0 := Classify.Keys.row 6 0x01802703b045124235
private def u18_15_0x0x1 := Classify.Keys.row 6 0x01802703b045124236
private def u18_15_0x1 := Classify.Keys.row 5 0x01802703b045134
private def u18_15_0x2 := Classify.Keys.row 5 0x01802703b045146
private def u18_15_1x0 := Classify.Keys.row 5 0x01802503b047123
private def u18_15_1x1 := Classify.Keys.row 5 0x01802503b047124
private def u18_15_1x2 := Classify.Keys.row 5 0x01802503b047126
private def u18_15_1x2x0 := Classify.Keys.row 6 0x01802503b047126134
private def u18_15_1x2x1 := Classify.Keys.row 6 0x01802503b047126145
private def u18_15_2x0 := Classify.Keys.row 5 0x01802503704b123
private def u18_15_2x1 := Classify.Keys.row 5 0x01802503704b124
private def u18_15_2x2 := Classify.Keys.row 5 0x01802503704b126
private def u18_15_3x0 := Classify.Keys.row 5 0x01802503407b123
private def u18_15_3x0x0 := Classify.Keys.row 6 0x01802503407b123145
private def u18_15_3x0x1 := Classify.Keys.row 6 0x01802503407b123146
private def u18_15_3x1 := Classify.Keys.row 5 0x01802503407b124
private def u18_15_3x1x0 := Classify.Keys.row 6 0x01802503407b124236
private def u18_15_3x1x1 := Classify.Keys.row 6 0x01802503407b124237
private def u18_15_3x2 := Classify.Keys.row 5 0x01802503407b126
private def u18_15_4x0 := Classify.Keys.row 5 0x01802403b057123
private def u18_15_4x0x0 := Classify.Keys.row 6 0x01802403b057123145
private def u18_15_4x0x1 := Classify.Keys.row 6 0x01802403b057123146
private def u18_15_4x1 := Classify.Keys.row 5 0x01802403b057125
private def u18_15_4x1x0 := Classify.Keys.row 6 0x01802403b057125134
private def u18_15_4x1x1 := Classify.Keys.row 6 0x01802403b057125146
private def u18_15_4x2 := Classify.Keys.row 5 0x01802403b057126
private def u18_15_4x2x0 := Classify.Keys.row 6 0x01802403b057126134
private def u18_15_4x2x1 := Classify.Keys.row 6 0x01802403b057126145
private def u18_15_5x0 := Classify.Keys.row 5 0x01802403507b123
private def u18_15_5x0x0 := Classify.Keys.row 6 0x01802403507b123145
private def u18_15_5x0x1 := Classify.Keys.row 6 0x01802403507b123146
private def u18_15_5x1 := Classify.Keys.row 5 0x01802403507b125
private def u18_15_5x1x0 := Classify.Keys.row 6 0x01802403507b125134
private def u18_15_5x1x1 := Classify.Keys.row 6 0x01802403507b125146
private def u18_15_5x2 := Classify.Keys.row 5 0x01802403507b126
private def u18_15_6x0 := Classify.Keys.row 5 0x01802304b057124
private def u18_15_6x0x0 := Classify.Keys.row 6 0x01802304b057124256
private def u18_15_6x0x1 := Classify.Keys.row 6 0x01802304b057124259
private def u18_15_6x1 := Classify.Keys.row 5 0x01802304b057125
private def u18_15_6x1x0 := Classify.Keys.row 6 0x01802304b057125134
private def u18_15_6x1x1 := Classify.Keys.row 6 0x01802304b057125146
private def u18_15_6x2 := Classify.Keys.row 5 0x01802304b057126
private def u18_15_6x2x0 := Classify.Keys.row 6 0x01802304b057126134
private def u18_15_6x2x1 := Classify.Keys.row 6 0x01802304b057126145
private def u18_15_7x0 := Classify.Keys.row 5 0x01802304507b124
private def u18_15_7x0x0 := Classify.Keys.row 6 0x01802304507b124135
private def u18_15_7x0x1 := Classify.Keys.row 6 0x01802304507b124136
private def u18_15_7x0x2 := Classify.Keys.row 6 0x01802304507b12413a
private def u18_15_7x1 := Classify.Keys.row 5 0x01802304507b125
private def u18_15_7x1x0 := Classify.Keys.row 6 0x01802304507b125134
private def u18_15_7x1x1 := Classify.Keys.row 6 0x01802304507b125146
private def u18_15_7x2 := Classify.Keys.row 5 0x01802304507b126
private def u18_15_8x0 := Classify.Keys.row 5 0x01502403b078123
private def u18_15_8x0x0 := Classify.Keys.row 6 0x01502403b078123146
private def u18_15_8x0x1 := Classify.Keys.row 6 0x01502403b078123148
private def u18_15_8x1 := Classify.Keys.row 5 0x01502403b078126
private def u18_15_9x0 := Classify.Keys.row 5 0x01502403807b123
private def u18_15_9x0x0 := Classify.Keys.row 6 0x01502403807b123146
private def u18_15_9x0x1 := Classify.Keys.row 6 0x01502403807b123148
private def u18_15_9x1 := Classify.Keys.row 5 0x01502403807b126
private def u18_15_10x0 := Classify.Keys.row 5 0x01502403708b123
private def u18_15_10x0x0 := Classify.Keys.row 6 0x01502403708b123146
private def u18_15_10x0x1 := Classify.Keys.row 6 0x01502403708b123148
private def u18_15_10x1 := Classify.Keys.row 5 0x01502403708b126
private def u18_15_11x0 := Classify.Keys.row 5 0x01502304b078124
private def u18_15_11x0x0 := Classify.Keys.row 6 0x01502304b078124136
private def u18_15_11x0x1 := Classify.Keys.row 6 0x01502304b078124138
private def u18_15_11x0x2 := Classify.Keys.row 6 0x01502304b07812413a
private def u18_15_11x1 := Classify.Keys.row 5 0x01502304b078126
private def u18_15_11x1x0 := Classify.Keys.row 6 0x01502304b078126134
private def u18_15_11x1x1 := Classify.Keys.row 6 0x01502304b078126148
private def u18_15_12x0 := Classify.Keys.row 5 0x01502304807b124
private def u18_15_12x0x0 := Classify.Keys.row 6 0x01502304807b124136
private def u18_15_12x0x0x0 := Classify.Keys.row 7 0x01502304807b12413618a
private def u18_15_12x0x0x0x0 := Classify.Keys.row 8 0x01502304807b12413618a256
private def u18_15_12x0x0x0x1 := Classify.Keys.row 8 0x01502304807b12413618a257
private def u18_15_12x0x0x0x2 := Classify.Keys.row 8 0x01502304807b12413618a259
private def u18_15_12x0x1 := Classify.Keys.row 6 0x01502304807b124138
private def u18_15_12x0x2 := Classify.Keys.row 6 0x01502304807b12413a
private def u18_15_12x1 := Classify.Keys.row 5 0x01502304807b126
private def u18_15_13x0 := Classify.Keys.row 5 0x01502304708b124
private def u18_15_13x0x0 := Classify.Keys.row 6 0x01502304708b124136
private def u18_15_13x0x1 := Classify.Keys.row 6 0x01502304708b124138
private def u18_15_13x0x2 := Classify.Keys.row 6 0x01502304708b12413a
private def u18_15_13x1 := Classify.Keys.row 5 0x01502304708b126
private def u18_15_14x0 := Classify.Keys.row 5 0x01402305807b125
private def u18_15_14x0x0 := Classify.Keys.row 6 0x01402305807b125136
private def u18_15_14x0x1 := Classify.Keys.row 6 0x01402305807b125138
private def u18_15_14x0x2 := Classify.Keys.row 6 0x01402305807b12513a
private def u18_15_14x1 := Classify.Keys.row 5 0x01402305807b126
private def u18_15_14x1x0 := Classify.Keys.row 6 0x01402305807b126135
private def u18_15_14x1x1 := Classify.Keys.row 6 0x01402305807b12615a
private def u18_15_15x0 := Classify.Keys.row 5 0x01302405807b125
private def u18_15_15x0x0 := Classify.Keys.row 6 0x01302405807b125146
private def u18_15_15x0x1 := Classify.Keys.row 6 0x01302405807b125148
private def u18_15_15x1 := Classify.Keys.row 5 0x01302405807b126
private def u18_15_15x1x0 := Classify.Keys.row 6 0x01302405807b126145
private def u18_15_15x1x1 := Classify.Keys.row 6 0x01302405807b126148
private def u18_15_16x0 := Classify.Keys.row 5 0x01203b048057134
private def u18_15_16x0x0 := Classify.Keys.row 6 0x01203b048057134156
private def u18_15_16x0x1 := Classify.Keys.row 6 0x01203b048057134158
private def u18_15_16x0x2 := Classify.Keys.row 6 0x01203b04805713415a
private def u18_15_16x1 := Classify.Keys.row 5 0x01203b048057145
private def u18_15_16x1x0 := Classify.Keys.row 6 0x01203b048057145136
private def u18_15_16x1x1 := Classify.Keys.row 6 0x01203b048057145138
private def u18_15_16x1x2 := Classify.Keys.row 6 0x01203b04805714513a
private def u18_15_16x2 := Classify.Keys.row 5 0x01203b048057146
private def u18_15_17x0 := Classify.Keys.row 5 0x01203b04705846b
private def u18_15_17x0x0 := Classify.Keys.row 6 0x01203b04705846b78b
private def u18_15_17x0x1 := Classify.Keys.row 6 0x01203b04705846b79b
private def u18_15_17x0x2 := Classify.Keys.row 6 0x01203b04705846b7ab
private def u18_15_17x1 := Classify.Keys.row 5 0x01203b04705848b
private def u18_15_17x1x0 := Classify.Keys.row 6 0x01203b04705848b67b
private def u18_15_17x1x1 := Classify.Keys.row 6 0x01203b04705848b79b
private def u18_15_17x1x2 := Classify.Keys.row 6 0x01203b04705848b7ab
private def u18_15_17x2 := Classify.Keys.row 5 0x01203b04705849b
private def u18_15_17x2x0 := Classify.Keys.row 6 0x01203b04705849b67b
private def u18_15_17x2x1 := Classify.Keys.row 6 0x01203b04705849b78b
private def u18_15_17x2x2 := Classify.Keys.row 6 0x01203b04705849b7ab
private def u18_15_18x0 := Classify.Keys.row 5 0x01203b045078134
private def u18_15_18x0x0 := Classify.Keys.row 6 0x01203b045078134156
private def u18_15_18x0x1 := Classify.Keys.row 6 0x01203b045078134158
private def u18_15_18x0x2 := Classify.Keys.row 6 0x01203b04507813415a
private def u18_15_18x1 := Classify.Keys.row 5 0x01203b045078146
private def u18_15_18x1x0 := Classify.Keys.row 6 0x01203b045078146135
private def u18_15_18x1x1 := Classify.Keys.row 6 0x01203b045078146138
private def u18_15_18x1x2 := Classify.Keys.row 6 0x01203b04507814613a
private def u18_15_18x2 := Classify.Keys.row 5 0x01203b045078148
private def u18_15_18x2x0 := Classify.Keys.row 6 0x01203b045078148135
private def u18_15_18x2x1 := Classify.Keys.row 6 0x01203b045078148136
private def u18_15_18x2x2 := Classify.Keys.row 6 0x01203b04507814813a
private def u18_15_19x0 := Classify.Keys.row 5 0x01203804507b134
private def u18_15_19x1 := Classify.Keys.row 5 0x01203804507b146
private def u18_15_19x1x0 := Classify.Keys.row 6 0x01203804507b146135
private def u18_15_19x1x1 := Classify.Keys.row 6 0x01203804507b14613a
private def u18_15_19x2 := Classify.Keys.row 5 0x01203804507b148
private def u18_15_19x2x0 := Classify.Keys.row 6 0x01203804507b148135
private def u18_15_19x2x1 := Classify.Keys.row 6 0x01203804507b148136
private def u18_15_19x2x2 := Classify.Keys.row 6 0x01203804507b14813a
private def u18_15_20x0 := Classify.Keys.row 5 0x01203704508b134
private def u18_15_20x0x0 := Classify.Keys.row 6 0x01203704508b134235
private def u18_15_20x0x1 := Classify.Keys.row 6 0x01203704508b134236
private def u18_15_20x1 := Classify.Keys.row 5 0x01203704508b146
private def u18_15_20x1x0 := Classify.Keys.row 6 0x01203704508b146135
private def u18_15_20x1x1 := Classify.Keys.row 6 0x01203704508b146138
private def u18_15_20x1x2 := Classify.Keys.row 6 0x01203704508b14613a
private def u18_15_20x2 := Classify.Keys.row 5 0x01203704508b148
private def u18_15_20x2x0 := Classify.Keys.row 6 0x01203704508b148135
private def u18_15_20x2x1 := Classify.Keys.row 6 0x01203704508b148136
private def u18_15_20x2x2 := Classify.Keys.row 6 0x01203704508b14813a
private def u18_15_21x0 := Classify.Keys.row 5 0x01203405807b145
private def u18_15_21x0x0 := Classify.Keys.row 6 0x01203405807b145136
private def u18_15_21x0x1 := Classify.Keys.row 6 0x01203405807b145138
private def u18_15_21x0x2 := Classify.Keys.row 6 0x01203405807b14513a
private def u18_15_21x1 := Classify.Keys.row 5 0x01203405807b146
private def u18_15_21x2 := Classify.Keys.row 5 0x01203405807b148
private def u18_15_21x2x0 := Classify.Keys.row 6 0x01203405807b14846b
private def u18_15_21x2x1 := Classify.Keys.row 6 0x01203405807b14849b
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_0x0x0 : Remainder graph18_15.1 u18_15_0x0x0 18 reps18_15 :=
    close reps18_15 [x27,x12,x14,x30,x33,x34,x44,x40,x41,x42,x46,x47,x48,x59,x62,x64,x65,x57,x58,x60,x61] [5769218731701674682885809553473, 81829419847723537881948452978738, 5769218731701674682885809553483, 162661880099639099346172210741393, 5769218731701674682885809553507, 81829419847723537881948452978746, 5769218731701674682885809553520, 5769218731701674682885809553464, 5769218731701674682885809553555, 5769218731701674682885809553482] sub18_15 (by decide +kernel)
  private theorem end18_15_0x0x1 : Remainder graph18_15.1 u18_15_0x0x1 18 reps18_15 :=
    close reps18_15 [x23,x12,x14,x15,x30,x31,x33,x34,x44,x39,x40,x41,x55,x59,x62,x64,x45,x46,x47,x51,x52,x53,x56,x57,x60] [5769218731701674682885809553481, 10541477867595626213693530226716, 5769218731701674682885809553484, 5769218731701674682885809553499, 81829419847723537881948452978760, 81829419847723537881948452978795, 81829419847723537881948452978742, 10541477867595626213693530226729, 81829419847723537881948452978798, 81829419847723537881948452978831, 5769218731701674682885809553460, 167434139235533304142626537750656, 5769218731701674682885809553498, 81829419847723537881948452978837, 162661880099639099346172210741294, 81829419847723537881948452978846] sub18_15 (by decide +kernel)
  private theorem end18_15_0x0 : Remainder graph18_15.1 u18_15_0x0 18 reps18_15 := by
    apply split_at [x21]
    have h : ends graph18_15.1 u18_15_0x0 [x21] = [u18_15_0x0x0,u18_15_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_0x0x0,List.forall_mem_cons.mpr ⟨end18_15_0x0x1,(by simp)⟩⟩
  private theorem end18_15_0x1 : Remainder graph18_15.1 u18_15_0x1 18 reps18_15 :=
    close reps18_15 [x11,x14,x19,x21,x22,x31,x33,x34,x36,x44,x40,x41,x59,x62,x64,x65,x46,x47,x48,x49,x56,x57,x60,x63] [789259210631745965884418782937228, 789259210631745965884418782937229, 5769218731701674682885809553523, 5769218731701674682885809553544, 5769218731701674682885809553534, 789259210631745965884418782937230, 162661880099639099346172210741371, 167434139235533304142626537750576, 5769218731701674682885809553531, 91373938119511694209210500661401, 91373938119511694209210500661356, 91373938119511694209210500661371] sub18_15 (by decide +kernel)
  private theorem end18_15_0x2 : Remainder graph18_15.1 u18_15_0x2 18 reps18_15 :=
    close reps18_15 [x11,x12,x14,x22,x21,x23,x24,x44,x30,x40,x41,x55,x59,x62,x64,x31,x32,x33,x45,x46,x47,x48,x51,x52,x56,x57,x60] [91373938119511694209210500661308, 5769218731701674682885809553530, 10541477867595626213693530226718, 5769218731701674682885809553560, 5769218731701674682885809553506, 81829419847723537881948452978783, 81829419847723537881948452978747, 81829419847723537881948452978791, 81829419847723537881948452978822, 784486951495851761087964455927947, 5769218731701674682885809553497, 91373938119511694209210500661309, 5769218731701674682885809553540, 5769218731701674682885809553529, 784486951495851761087964455927834, 784486951495851761087964455927835, 81829419847723537881948452978743, 81829419847723537881948452978772, 784486951495851761087964455927832, 784486951495851761087964455927833, 10541477867595626213693530226733, 91373938119511694209210500661375] sub18_15 (by decide +kernel)
  theorem end18_15_0 : Remainder graph18_15.1 s18_15_0 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 s18_15_0 [x13] = [u18_15_0x0,u18_15_0x1,u18_15_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_0x0,List.forall_mem_cons.mpr ⟨end18_15_0x1,List.forall_mem_cons.mpr ⟨end18_15_0x2,(by simp)⟩⟩⟩
  private theorem end18_15_1x0 : Remainder graph18_15.1 u18_15_1x0 18 reps18_15 :=
    close reps18_15 [x13,x14,x19,x22,x25,x30,x31,x33,x34,x36,x44,x59,x62,x64,x65,x46,x47,x48,x49,x56,x60] [5769218731701674682885809553549, 860547152611873371021380493017247, 5769218731701674682885809553567, 91373938119511694209210500661404, 5769218731701674682885809553486, 5769218731701674682885809553525, 5769218731701674682885809553562, 91373938119511694209210500661372] sub18_15 (by decide +kernel)
  private theorem end18_15_1x1 : Remainder graph18_15.1 u18_15_1x1 18 reps18_15 :=
    close reps18_15 [x21,x12,x14,x19,x25,x27,x44,x30,x38,x41,x42,x59,x62,x64,x65,x31,x33,x34,x36,x46,x47,x48,x49,x56,x57,x58,x60,x61,x63] [5769218731701674682885809553485, 5769218731701674682885809553548, 5769218731701674682885809553461, 162661880099639099346172210741290, 81829419847723537881948452978745, 81829419847723537881948452978801, 10541477867595626213693530226717, 784486951495851761087964455927955, 5769218731701674682885809553474, 784486951495851761087964455927956, 5769218731701674682885809553465, 5769218731701674682885809553521, 81829419847723537881948452978741, 10541477867595626213693530226730] sub18_15 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_1x2x0 : Remainder graph18_15.1 u18_15_1x2x0 18 reps18_15 :=
    close reps18_15 [x14,x21,x22,x31,x32,x34,x44,x38,x55,x59,x62,x64,x46,x51,x52,x53,x56,x60] [5769218731701674682885809553468, 162661880099639099346172210741370, 81829419847723537881948452978718, 162661880099639099346172210741400] sub18_15 (by decide +kernel)
  private theorem end18_15_1x2x1 : Remainder graph18_15.1 u18_15_1x2x1 18 reps18_15 :=
    close reps18_15 [x12,x22,x21,x25,x44,x30,x39,x41,x31,x45,x46,x47,x48,x55,x59,x62,x64,x32,x33,x51,x52,x53,x56,x60] [5769218731701674682885809553466, 81829419847723537881948452978762, 81829419847723537881948452978744, 81829419847723537881948452978787, 81829419847723537881948452978800, 81829419847723537881948452978835, 5769218731701674682885809553518, 5769218731701674682885809553551, 5769218731701674682885809553462, 162661880099639099346172210741289, 5769218731701674682885809553480, 5769218731701674682885809553515, 5769218731701674682885809553566, 10541477867595626213693530226734, 81829419847723537881948452978740, 91373938119511694209210500661376, 81829419847723537881948452978778, 5769218731701674682885809553557] sub18_15 (by decide +kernel)
  private theorem end18_15_1x2 : Remainder graph18_15.1 u18_15_1x2 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 u18_15_1x2 [x13] = [u18_15_1x2x0,u18_15_1x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_1x2x0,List.forall_mem_cons.mpr ⟨end18_15_1x2x1,(by simp)⟩⟩
  theorem end18_15_1 : Remainder graph18_15.1 s18_15_1 18 reps18_15 := by
    apply split_at [x11]
    have h : ends graph18_15.1 s18_15_1 [x11] = [u18_15_1x0,u18_15_1x1,u18_15_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_1x0,List.forall_mem_cons.mpr ⟨end18_15_1x1,List.forall_mem_cons.mpr ⟨end18_15_1x2,(by simp)⟩⟩⟩
  private theorem end18_15_2x0 : Remainder graph18_15.1 u18_15_2x0 18 reps18_15 :=
    close reps18_15 [x13,x14,x19,x22,x25,x27,x37,x30,x31,x34,x36,x59,x62,x64,x65,x38,x40,x41,x42,x46,x47,x48,x56,x57,x58,x60,x61,x63] [10541477867595626213693530226781, 10541477867595626213693530226827, 91373938119511694209210500661399, 91373938119511694209210500661383, 10541477867595626213693530226768, 10541477867595626213693530226780, 860547152611873371021380493017139, 91373938119511694209210500661268, 162661880099639099346172210741378, 91373938119511694209210500661398, 91373938119511694209210500661392, 91373938119511694209210500661359] sub18_15 (by decide +kernel)
  private theorem end18_15_2x1 : Remainder graph18_15.1 u18_15_2x1 18 reps18_15 :=
    close reps18_15 [x21,x12,x14,x19,x25,x30,x38,x40,x41,x42,x37,x59,x62,x64,x46,x47,x48,x56,x60,x61] [860547152611873371021380493017233, 860547152611873371021380493017234, 860547152611873371021380493017236, 81829419847723537881948452978754] sub18_15 (by decide +kernel)
  private theorem end18_15_2x2 : Remainder graph18_15.1 u18_15_2x2 18 reps18_15 :=
    close reps18_15 [x21,x12,x13,x25,x37,x55,x59,x62,x64,x31,x39,x40,x41,x45,x46,x47,x48,x52] [81829419847723537881948452978763, 10541477867595626213693530226833, 81829419847723537881948452978753, 5769218731701674682885809553458] sub18_15 (by decide +kernel)
  theorem end18_15_2 : Remainder graph18_15.1 s18_15_2 18 reps18_15 := by
    apply split_at [x11]
    have h : ends graph18_15.1 s18_15_2 [x11] = [u18_15_2x0,u18_15_2x1,u18_15_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_2x0,List.forall_mem_cons.mpr ⟨end18_15_2x1,List.forall_mem_cons.mpr ⟨end18_15_2x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_3x0x0 : Remainder graph18_15.1 u18_15_3x0x0 18 reps18_15 :=
    close reps18_15 [x19,x22,x25,x27,x31,x37,x33,x34,x36,x44,x40,x41,x42,x46,x47,x48,x49,x62,x64,x65,x56,x57,x60] [81829419847723537881948452978712, 860547152611873371021380493017246, 81829419847723537881948452978706, 5769218731701674682885809553434, 81829419847723537881948452978711, 81829419847723537881948452978697, 167434139235533304142626537750566, 167434139235533304142626537750579] sub18_15 (by decide +kernel)
  private theorem end18_15_3x0x1 : Remainder graph18_15.1 u18_15_3x0x1 18 reps18_15 :=
    close reps18_15 [x14,x22,x24,x37,x31,x32,x33,x34,x44,x38,x55,x62,x64,x45,x46,x47,x51,x52,x56,x57,x60] [162661880099639099346172210741349, 162661880099639099346172210741318, 162661880099639099346172210741396, 860547152611873371021380493017138, 162661880099639099346172210741315, 91373938119511694209210500661394] sub18_15 (by decide +kernel)
  private theorem end18_15_3x0 : Remainder graph18_15.1 u18_15_3x0 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 u18_15_3x0 [x13] = [u18_15_3x0x0,u18_15_3x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_3x0x0,List.forall_mem_cons.mpr ⟨end18_15_3x0x1,(by simp)⟩⟩
  private theorem end18_15_3x1x0 : Remainder graph18_15.1 u18_15_3x1x0 18 reps18_15 :=
    close reps18_15 [x25,x12,x14,x15,x37,x31,x33,x44,x38,x39,x40,x41,x55,x62,x64,x45,x46,x47,x48,x51,x52,x56,x60] [81829419847723537881948452978703, 167434139235533304142626537750540, 860547152611873371021380493017232, 860547152611873371021380493017231, 162661880099639099346172210741277, 860547152611873371021380493017235] sub18_15 (by decide +kernel)
  private theorem end18_15_3x1x1 : Remainder graph18_15.1 u18_15_3x1x1 18 reps18_15 :=
    close reps18_15 [x27,x12,x14,x19,x37,x31,x34,x36,x40,x44,x38,x41,x42,x46,x56,x57,x58,x62,x64,x47,x48,x60,x61] [91373938119511694209210500661260, 5769218731701674682885809553423, 784486951495851761087964455927952, 784486951495851761087964455927951, 784486951495851761087964455927954, 784486951495851761087964455927953, 81829419847723537881948452978828, 81829419847723537881948452978765] sub18_15 (by decide +kernel)
  private theorem end18_15_3x1 : Remainder graph18_15.1 u18_15_3x1 18 reps18_15 := by
    apply split_at [x21]
    have h : ends graph18_15.1 u18_15_3x1 [x21] = [u18_15_3x1x0,u18_15_3x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_3x1x0,List.forall_mem_cons.mpr ⟨end18_15_3x1x1,(by simp)⟩⟩
  private theorem end18_15_3x2 : Remainder graph18_15.1 u18_15_3x2 18 reps18_15 :=
    close reps18_15 [x13,x12,x21,x22,x37,x44,x64,x31,x39,x40,x45,x46,x47,x51,x52,x56] [81829419847723537881948452978764, 81829419847723537881948452978779, 162661880099639099346172210741276, 81829419847723537881948452978761] sub18_15 (by decide +kernel)
  theorem end18_15_3 : Remainder graph18_15.1 s18_15_3 18 reps18_15 := by
    apply split_at [x11]
    have h : ends graph18_15.1 s18_15_3 [x11] = [u18_15_3x0,u18_15_3x1,u18_15_3x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_3x0,List.forall_mem_cons.mpr ⟨end18_15_3x1,List.forall_mem_cons.mpr ⟨end18_15_3x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_4x0x0 : Remainder graph18_15.1 u18_15_4x0x0 18 reps18_15 :=
    close reps18_15 [x19,x23,x25,x30,x31,x33,x34,x36,x44,x40,x41,x42,x47,x48,x49,x59,x62,x64,x65,x56,x57,x60] [860547152611873371021380493017225, 860547152611873371021380493017224, 10541477867595626213693530226728, 5769218731701674682885809553504, 5769218731701674682885809553539, 860547152611873371021380493017109, 5769218731701674682885809553487, 5769218731701674682885809553494] sub18_15 (by decide +kernel)
  private theorem end18_15_4x0x1 : Remainder graph18_15.1 u18_15_4x0x1 18 reps18_15 :=
    close reps18_15 [x14,x23,x24,x25,x30,x31,x32,x33,x34,x44,x38,x40,x41,x55,x59,x62,x64,x45,x47,x51,x52,x53,x56,x57,x60] [162661880099639099346172210741385, 162661880099639099346172210741364, 81829419847723537881948452978719, 860547152611873371021380493017226, 5769218731701674682885809553537, 860547152611873371021380493017110, 162661880099639099346172210741381, 860547152611873371021380493017111] sub18_15 (by decide +kernel)
  private theorem end18_15_4x0 : Remainder graph18_15.1 u18_15_4x0 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 u18_15_4x0 [x13] = [u18_15_4x0x0,u18_15_4x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_4x0x0,List.forall_mem_cons.mpr ⟨end18_15_4x0x1,(by simp)⟩⟩
  private theorem end18_15_4x1x0 : Remainder graph18_15.1 u18_15_4x1x0 18 reps18_15 :=
    close reps18_15 [x19,x21,x25,x27,x31,x33,x34,x36,x38,x44,x40,x41,x42,x47,x48,x49,x59,x62,x64,x65,x56,x57,x60] [860547152611873371021380493017204, 860547152611873371021380493017203, 860547152611873371021380493017205, 860547152611873371021380493017206, 784486951495851761087964455927921, 784486951495851761087964455927920, 10541477867595626213693530226725, 784486951495851761087964455927922] sub18_15 (by decide +kernel)
  private theorem end18_15_4x1x1 : Remainder graph18_15.1 u18_15_4x1x1 18 reps18_15 :=
    close reps18_15 [x12,x21,x24,x25,x38,x44,x30,x40,x41,x31,x45,x47,x48,x55,x59,x62,x64,x32,x33,x51,x52,x56,x57,x60] [860547152611873371021380493017207, 5769218731701674682885809553512, 81829419847723537881948452978773, 860547152611873371021380493017208, 81829419847723537881948452978792, 784486951495851761087964455927927, 5769218731701674682885809553493, 784486951495851761087964455927928] sub18_15 (by decide +kernel)
  private theorem end18_15_4x1 : Remainder graph18_15.1 u18_15_4x1 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 u18_15_4x1 [x13] = [u18_15_4x1x0,u18_15_4x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_4x1x0,List.forall_mem_cons.mpr ⟨end18_15_4x1x1,(by simp)⟩⟩
  private theorem end18_15_4x2x0 : Remainder graph18_15.1 u18_15_4x2x0 18 reps18_15 :=
    close reps18_15 [x14,x21,x23,x25,x31,x32,x33,x34,x44,x38,x39,x40,x41,x55,x59,x62,x64,x45,x47,x51,x52,x53,x56,x57,x60] [162661880099639099346172210741374, 162661880099639099346172210741384, 162661880099639099346172210741363, 860547152611873371021380493017228, 860547152611873371021380493017230, 860547152611873371021380493017229, 5769218731701674682885809553469, 162661880099639099346172210741369, 162661880099639099346172210741337, 941379612863789439016897463451675, 162661880099639099346172210741380, 941379612863789439016897463451674, 167434139235533304142626537750583, 5769218731701674682885809553535, 167434139235533304142626537750612, 941379612863789439016897463451673, 81829419847723537881948452978733, 941379612863789439016897463451672] sub18_15 (by decide +kernel)
  private theorem end18_15_4x2x1 : Remainder graph18_15.1 u18_15_4x2x1 18 reps18_15 :=
    close reps18_15 [x12,x23,x21,x25,x44,x30,x39,x40,x41,x31,x45,x47,x48,x55,x59,x62,x64,x32,x33,x51,x52,x53,x56,x57,x60] [5769218731701674682885809553467, 5769218731701674682885809553542, 5769218731701674682885809553511, 860547152611873371021380493017227, 5769218731701674682885809553503, 81829419847723537881948452978786, 5769218731701674682885809553463, 167434139235533304142626537750655, 167434139235533304142626537750589, 81829419847723537881948452978809, 5769218731701674682885809553492, 860547152611873371021380493017113, 81829419847723537881948452978777, 860547152611873371021380493017115, 81829419847723537881948452978820, 860547152611873371021380493017114, 162661880099639099346172210741293, 860547152611873371021380493017112] sub18_15 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_4x2 : Remainder graph18_15.1 u18_15_4x2 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 u18_15_4x2 [x13] = [u18_15_4x2x0,u18_15_4x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_4x2x0,List.forall_mem_cons.mpr ⟨end18_15_4x2x1,(by simp)⟩⟩
  theorem end18_15_4 : Remainder graph18_15.1 s18_15_4 18 reps18_15 := by
    apply split_at [x11]
    have h : ends graph18_15.1 s18_15_4 [x11] = [u18_15_4x0,u18_15_4x1,u18_15_4x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_4x0,List.forall_mem_cons.mpr ⟨end18_15_4x1,List.forall_mem_cons.mpr ⟨end18_15_4x2,(by simp)⟩⟩⟩
  private theorem end18_15_5x0x0 : Remainder graph18_15.1 u18_15_5x0x0 18 reps18_15 :=
    close reps18_15 [x19,x23,x25,x27,x30,x37,x33,x34,x36,x44,x40,x41,x42,x46,x47,x48,x49,x62,x64,x65,x56,x60] [5769218731701674682885809553425, 860547152611873371021380493017220, 5769218731701674682885809553416, 860547152611873371021380493017221, 860547152611873371021380493017133, 860547152611873371021380493017134, 860547152611873371021380493017108, 91373938119511694209210500661287] sub18_15 (by decide +kernel)
  private theorem end18_15_5x0x1 : Remainder graph18_15.1 u18_15_5x0x1 18 reps18_15 :=
    close reps18_15 [x14,x23,x24,x25,x30,x37,x32,x33,x34,x44,x38,x40,x41,x55,x62,x64,x45,x46,x47,x51,x52,x53,x56,x57,x60] [162661880099639099346172210741350, 860547152611873371021380493017223, 162661880099639099346172210741367, 860547152611873371021380493017222, 162661880099639099346172210741348, 860547152611873371021380493017135, 162661880099639099346172210741362, 81829419847723537881948452978731] sub18_15 (by decide +kernel)
  private theorem end18_15_5x0 : Remainder graph18_15.1 u18_15_5x0 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 u18_15_5x0 [x13] = [u18_15_5x0x0,u18_15_5x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_5x0x0,List.forall_mem_cons.mpr ⟨end18_15_5x0x1,(by simp)⟩⟩
  private theorem end18_15_5x1x0 : Remainder graph18_15.1 u18_15_5x1x0 18 reps18_15 :=
    close reps18_15 [x19,x21,x25,x27,x37,x33,x34,x36,x38,x44,x40,x41,x42,x46,x47,x48,x49,x62,x64,x65,x56,x57,x60] [81829419847723537881948452978704, 167434139235533304142626537750541, 860547152611873371021380493017198, 860547152611873371021380493017199, 5769218731701674682885809553424, 91373938119511694209210500661261, 784486951495851761087964455927918, 784486951495851761087964455927919] sub18_15 (by decide +kernel)
  private theorem end18_15_5x1x1 : Remainder graph18_15.1 u18_15_5x1x1 18 reps18_15 :=
    close reps18_15 [x12,x21,x24,x25,x38,x44,x30,x40,x41,x45,x46,x47,x48,x37,x55,x62,x64,x32,x33,x51,x52,x56,x57,x60] [860547152611873371021380493017202, 162661880099639099346172210741285, 860547152611873371021380493017200, 860547152611873371021380493017201, 784486951495851761087964455927923, 784486951495851761087964455927924, 784486951495851761087964455927925, 784486951495851761087964455927926] sub18_15 (by decide +kernel)
  private theorem end18_15_5x1 : Remainder graph18_15.1 u18_15_5x1 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 u18_15_5x1 [x13] = [u18_15_5x1x0,u18_15_5x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_5x1x0,List.forall_mem_cons.mpr ⟨end18_15_5x1x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_5x2 : Remainder graph18_15.1 u18_15_5x2 18 reps18_15 :=
    close reps18_15 [x21,x12,x13,x14,x23,x37,x44,x55,x62,x64,x30,x32,x34,x38,x39,x40,x41,x45,x46,x47,x51,x52,x53,x56,x57,x60] [167434139235533304142626537750623, 162661880099639099346172210741346, 167434139235533304142626537750587, 167434139235533304142626537750631, 167434139235533304142626537750662, 941379612863789439016897463451787, 81829419847723537881948452978814, 941379612863789439016897463451790, 81829419847723537881948452978803, 81829419847723537881948452978824, 941379612863789439016897463451789, 941379612863789439016897463451788] sub18_15 (by decide +kernel)
  theorem end18_15_5 : Remainder graph18_15.1 s18_15_5 18 reps18_15 := by
    apply split_at [x11]
    have h : ends graph18_15.1 s18_15_5 [x11] = [u18_15_5x0,u18_15_5x1,u18_15_5x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_5x0,List.forall_mem_cons.mpr ⟨end18_15_5x1,List.forall_mem_cons.mpr ⟨end18_15_5x2,(by simp)⟩⟩⟩
  private theorem end18_15_6x0x0 : Remainder graph18_15.1 u18_15_6x0x0 18 reps18_15 :=
    close reps18_15 [x25,x14,x12,x15,x38,x30,x39,x40,x41,x31,x47,x48,x37,x55,x59,x62,x64,x32,x33,x34,x51,x52,x53,x56,x60] [10541477867595626213693530226836, 784486951495851761087964455927858, 10541477867595626213693530226789, 10541477867595626213693530226758, 162661880099639099346172210741340, 162661880099639099346172210741328, 167434139235533304142626537750548, 784486951495851761087964455927859] sub18_15 (by decide +kernel)
  private theorem end18_15_6x0x1 : Remainder graph18_15.1 u18_15_6x0x1 18 reps18_15 :=
    close reps18_15 [x25,x14,x12,x19,x38,x42,x30,x40,x41,x31,x47,x49,x64,x57,x60,x63,x37,x59,x62,x65,x33,x34,x56,x61] [10541477867595626213693530226755, 167434139235533304142626537750674, 81829419847723537881948452978842, 167434139235533304142626537750652, 10541477867595626213693530226818, 167434139235533304142626537750678, 167434139235533304142626537750672, 167434139235533304142626537750639] sub18_15 (by decide +kernel)
  private theorem end18_15_6x0 : Remainder graph18_15.1 u18_15_6x0 18 reps18_15 := by
    apply split_at [x23]
    have h : ends graph18_15.1 u18_15_6x0 [x23] = [u18_15_6x0x0,u18_15_6x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_6x0x0,List.forall_mem_cons.mpr ⟨end18_15_6x0x1,(by simp)⟩⟩
  private theorem end18_15_6x1x0 : Remainder graph18_15.1 u18_15_6x1x0 18 reps18_15 :=
    close reps18_15 [x19,x22,x25,x27,x31,x37,x33,x34,x36,x38,x40,x41,x42,x47,x48,x49,x59,x62,x64,x65,x56,x57,x60] [10541477867595626213693530226788, 784486951495851761087964455927855, 10541477867595626213693530226790, 784486951495851761087964455927943, 10541477867595626213693530226807, 784486951495851761087964455927942, 10541477867595626213693530226802, 5769218731701674682885809553451] sub18_15 (by decide +kernel)
  private theorem end18_15_6x1x1 : Remainder graph18_15.1 u18_15_6x1x1 18 reps18_15 :=
    close reps18_15 [x12,x22,x24,x38,x30,x40,x41,x31,x45,x47,x48,x37,x55,x59,x62,x64,x32,x33,x51,x52,x56,x57] [10541477867595626213693530226804, 10541477867595626213693530226825, 5769218731701674682885809553439, 784486951495851761087964455927946, 784486951495851761087964455927830, 81829419847723537881948452978817, 784486951495851761087964455927831, 10541477867595626213693530226821] sub18_15 (by decide +kernel)
  private theorem end18_15_6x1 : Remainder graph18_15.1 u18_15_6x1 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 u18_15_6x1 [x13] = [u18_15_6x1x0,u18_15_6x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_6x1x0,List.forall_mem_cons.mpr ⟨end18_15_6x1x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_6x2x0 : Remainder graph18_15.1 u18_15_6x2x0 18 reps18_15 :=
    close reps18_15 [x14,x22,x23,x25,x37,x31,x32,x33,x34,x38,x39,x40,x41,x55,x59,x62,x64,x45,x47,x51,x52,x53,x56,x57,x60] [162661880099639099346172210741321, 162661880099639099346172210741339, 81829419847723537881948452978716, 162661880099639099346172210741324, 167434139235533304142626537750600, 167434139235533304142626537750635, 162661880099639099346172210741338, 167434139235533304142626537750677, 167434139235533304142626537750582, 81829419847723537881948452978729, 162661880099639099346172210741300, 10541477867595626213693530226816, 167434139235533304142626537750686, 91373938119511694209210500661294, 167434139235533304142626537750638, 167434139235533304142626537750671] sub18_15 (by decide +kernel)
  private theorem end18_15_6x2x1 : Remainder graph18_15.1 u18_15_6x2x1 18 reps18_15 :=
    close reps18_15 [x12,x22,x23,x30,x39,x41,x31,x45,x47,x37,x55,x62,x64,x51,x56,x57] [167434139235533304142626537750588, 81829419847723537881948452978810, 162661880099639099346172210741278, 81829419847723537881948452978840] sub18_15 (by decide +kernel)
  private theorem end18_15_6x2 : Remainder graph18_15.1 u18_15_6x2 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 u18_15_6x2 [x13] = [u18_15_6x2x0,u18_15_6x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_6x2x0,List.forall_mem_cons.mpr ⟨end18_15_6x2x1,(by simp)⟩⟩
  theorem end18_15_6 : Remainder graph18_15.1 s18_15_6 18 reps18_15 := by
    apply split_at [x11]
    have h : ends graph18_15.1 s18_15_6 [x11] = [u18_15_6x0,u18_15_6x1,u18_15_6x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_6x0,List.forall_mem_cons.mpr ⟨end18_15_6x1,List.forall_mem_cons.mpr ⟨end18_15_6x2,(by simp)⟩⟩⟩
  private theorem end18_15_7x0x0 : Remainder graph18_15.1 u18_15_7x0x0 18 reps18_15 :=
    close reps18_15 [x19,x23,x25,x27,x30,x37,x33,x34,x36,x44,x40,x41,x42,x46,x47,x48,x49,x62,x64,x65,x56,x60] [5769218731701674682885809553426, 81829419847723537881948452978714, 5769218731701674682885809553417, 5769218731701674682885809553431, 5769218731701674682885809553432, 784486951495851761087964455927966, 91373938119511694209210500661299, 91373938119511694209210500661286] sub18_15 (by decide +kernel)
  private theorem end18_15_7x0x1 : Remainder graph18_15.1 u18_15_7x0x1 18 reps18_15 :=
    close reps18_15 [x14,x23,x24,x25,x30,x37,x31,x33,x34,x44,x39,x40,x41,x55,x62,x64,x45,x46,x47,x51,x53,x56,x57] [162661880099639099346172210741387, 162661880099639099346172210741341, 167434139235533304142626537750663, 167434139235533304142626537750679] sub18_15 (by decide +kernel)
  private theorem end18_15_7x0x2 : Remainder graph18_15.1 u18_15_7x0x2 18 reps18_15 :=
    close reps18_15 [x14,x23,x25,x27,x30,x37,x31,x33,x34,x44,x40,x41,x42,x65,x49,x58,x61,x63,x62,x56,x60] [81829419847723537881948452978829, 784486951495851761087964455927967, 81829419847723537881948452978847, 81829419847723537881948452978766, 81829419847723537881948452978805, 167434139235533304142626537750684] sub18_15 (by decide +kernel)
  private theorem end18_15_7x0 : Remainder graph18_15.1 u18_15_7x0 18 reps18_15 := by
    apply split_at [x12]
    have h : ends graph18_15.1 u18_15_7x0 [x12] = [u18_15_7x0x0,u18_15_7x0x1,u18_15_7x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_7x0x0,List.forall_mem_cons.mpr ⟨end18_15_7x0x1,List.forall_mem_cons.mpr ⟨end18_15_7x0x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_7x1x0 : Remainder graph18_15.1 u18_15_7x1x0 18 reps18_15 :=
    close reps18_15 [x19,x22,x25,x27,x31,x37,x33,x34,x36,x44,x40,x41,x42,x46,x47,x48,x49,x62,x64,x65,x56,x57,x60] [784486951495851761087964455927853, 784486951495851761087964455927854, 81829419847723537881948452978705, 784486951495851761087964455927940, 784486951495851761087964455927941, 81829419847723537881948452978696, 167434139235533304142626537750567, 784486951495851761087964455927828] sub18_15 (by decide +kernel)
  private theorem end18_15_7x1x1 : Remainder graph18_15.1 u18_15_7x1x1 18 reps18_15 :=
    close reps18_15 [x12,x22,x24,x44,x30,x40,x41,x31,x45,x46,x47,x48,x37,x55,x62,x64,x32,x33,x51,x52,x56,x57] [162661880099639099346172210741288, 81829419847723537881948452978784, 784486951495851761087964455927944, 784486951495851761087964455927945, 784486951495851761087964455927829, 81829419847723537881948452978819, 81829419847723537881948452978767, 81829419847723537881948452978774] sub18_15 (by decide +kernel)
  private theorem end18_15_7x1 : Remainder graph18_15.1 u18_15_7x1 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 u18_15_7x1 [x13] = [u18_15_7x1x0,u18_15_7x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_7x1x0,List.forall_mem_cons.mpr ⟨end18_15_7x1x1,(by simp)⟩⟩
  private theorem end18_15_7x2 : Remainder graph18_15.1 u18_15_7x2 18 reps18_15 :=
    close reps18_15 [x13,x14,x22,x23,x37,x44,x55,x62,x64,x31,x32,x33,x34,x39,x40,x41,x45,x46,x47,x51,x52,x53,x56,x57,x60] [162661880099639099346172210741347, 162661880099639099346172210741304, 162661880099639099346172210741360, 162661880099639099346172210741322, 167434139235533304142626537750586, 162661880099639099346172210741395, 162661880099639099346172210741313, 162661880099639099346172210741323, 167434139235533304142626537750578, 91373938119511694209210500661393] sub18_15 (by decide +kernel)
  theorem end18_15_7 : Remainder graph18_15.1 s18_15_7 18 reps18_15 := by
    apply split_at [x11]
    have h : ends graph18_15.1 s18_15_7 [x11] = [u18_15_7x0,u18_15_7x1,u18_15_7x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_7x0,List.forall_mem_cons.mpr ⟨end18_15_7x1,List.forall_mem_cons.mpr ⟨end18_15_7x2,(by simp)⟩⟩⟩
  private theorem end18_15_8x0x0 : Remainder graph18_15.1 u18_15_8x0x0 18 reps18_15 :=
    close reps18_15 [x17,x23,x24,x25,x30,x31,x32,x33,x34,x44,x38,x40,x41,x55,x59,x62,x64,x45,x46,x47,x52,x53,x57] [10541477867595626213693530226723, 860547152611873371021380493017219, 10541477867595626213693530226724, 860547152611873371021380493017132] sub18_15 (by decide +kernel)
  private theorem end18_15_8x0x1 : Remainder graph18_15.1 u18_15_8x0x1 18 reps18_15 :=
    close reps18_15 [x19,x23,x25,x27,x30,x34,x31,x33,x36,x44,x38,x40,x42,x62,x47,x60,x61,x59,x64,x65,x46,x48,x57] [5769218731701674682885809553502, 860547152611873371021380493017214, 860547152611873371021380493017130, 860547152611873371021380493017131] sub18_15 (by decide +kernel)
  private theorem end18_15_8x0 : Remainder graph18_15.1 u18_15_8x0 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 u18_15_8x0 [x13] = [u18_15_8x0x0,u18_15_8x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_8x0x0,List.forall_mem_cons.mpr ⟨end18_15_8x0x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_8x1 : Remainder graph18_15.1 u18_15_8x1 18 reps18_15 :=
    close reps18_15 [x13,x12,x17,x21,x23,x25,x44,x55,x59,x62,x64,x30,x31,x32,x33,x34,x38,x39,x40,x41,x45,x46,x47,x48,x51,x52,x53,x57,x60] [941379612863789439016897463451668, 10541477867595626213693530226727, 167434139235533304142626537750659, 167434139235533304142626537750607, 941379612863789439016897463451669, 167434139235533304142626537750614, 162661880099639099346172210741291, 81829419847723537881948452978802, 167434139235533304142626537750657, 941379612863789439016897463451670, 81829419847723537881948452978821, 941379612863789439016897463451671] sub18_15 (by decide +kernel)
  theorem end18_15_8 : Remainder graph18_15.1 s18_15_8 18 reps18_15 := by
    apply split_at [x11]
    have h : ends graph18_15.1 s18_15_8 [x11] = [u18_15_8x0,u18_15_8x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_8x0,List.forall_mem_cons.mpr ⟨end18_15_8x1,(by simp)⟩⟩
  private theorem end18_15_9x0x0 : Remainder graph18_15.1 u18_15_9x0x0 18 reps18_15 :=
    close reps18_15 [x17,x23,x24,x25,x30,x37,x31,x32,x33,x44,x38,x40,x41,x55,x62,x64,x45,x46,x47,x48,x51,x52,x53,x56,x57] [941379612863789439016897463451769, 167434139235533304142626537750533, 5769218731701674682885809553422, 941379612863789439016897463451770, 162661880099639099346172210741259, 941379612863789439016897463451771, 941379612863789439016897463451772, 941379612863789439016897463451773, 167434139235533304142626537750622, 941379612863789439016897463451774] sub18_15 (by decide +kernel)
  private theorem end18_15_9x0x1 : Remainder graph18_15.1 u18_15_9x0x1 18 reps18_15 :=
    close reps18_15 [x19,x23,x25,x27,x30,x37,x31,x33,x36,x44,x38,x40,x42,x62,x47,x56,x60,x64,x48,x57] [860547152611873371021380493017209, 5769218731701674682885809553413, 941379612863789439016897463451775, 941379612863789439016897463451776, 941379612863789439016897463451777, 941379612863789439016897463451778, 5769218731701674682885809553408, 5769218731701674682885809553412, 941379612863789439016897463451779, 91373938119511694209210500661283] sub18_15 (by decide +kernel)
  private theorem end18_15_9x0 : Remainder graph18_15.1 u18_15_9x0 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 u18_15_9x0 [x13] = [u18_15_9x0x0,u18_15_9x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_9x0x0,List.forall_mem_cons.mpr ⟨end18_15_9x0x1,(by simp)⟩⟩
  private theorem end18_15_9x1 : Remainder graph18_15.1 u18_15_9x1 18 reps18_15 :=
    close reps18_15 [x12,x13,x17,x21,x23,x25,x37,x44,x55,x62,x64,x30,x31,x32,x33,x38,x39,x40,x41,x45,x46,x47,x48,x51,x52,x53,x56,x57] [167434139235533304142626537750545, 167434139235533304142626537750536, 941379612863789439016897463451781, 941379612863789439016897463451780, 167434139235533304142626537750624, 91373938119511694209210500661288, 941379612863789439016897463451785, 941379612863789439016897463451784, 81829419847723537881948452978790, 941379612863789439016897463451783, 941379612863789439016897463451782, 81829419847723537881948452978807, 162661880099639099346172210741279, 941379612863789439016897463451786, 81829419847723537881948452978804, 81829419847723537881948452978825] sub18_15 (by decide +kernel)
  theorem end18_15_9 : Remainder graph18_15.1 s18_15_9 18 reps18_15 := by
    apply split_at [x11]
    have h : ends graph18_15.1 s18_15_9 [x11] = [u18_15_9x0,u18_15_9x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_9x0,List.forall_mem_cons.mpr ⟨end18_15_9x1,(by simp)⟩⟩
  private theorem end18_15_10x0x0 : Remainder graph18_15.1 u18_15_10x0x0 18 reps18_15 :=
    close reps18_15 [x17,x23,x24,x25,x30,x37,x31,x32,x34,x44,x38,x40,x41,x55,x59,x64,x45,x46,x47,x48,x51,x52,x53,x56,x57] [860547152611873371021380493017216, 860547152611873371021380493017215, 167434139235533304142626537750532, 860547152611873371021380493017217, 860547152611873371021380493017218, 167434139235533304142626537750528, 941379612863789439016897463451689, 91373938119511694209210500661250, 941379612863789439016897463451690, 941379612863789439016897463451691] sub18_15 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_10x0x1 : Remainder graph18_15.1 u18_15_10x0x1 18 reps18_15 :=
    close reps18_15 [x19,x23,x25,x27,x30,x34,x37,x31,x36,x44,x38,x40,x42,x47,x56,x60,x61,x59,x64,x46,x48] [167434139235533304142626537750542, 860547152611873371021380493017210, 860547152611873371021380493017212, 860547152611873371021380493017211, 81829419847723537881948452978699, 860547152611873371021380493017213, 860547152611873371021380493017129, 10541477867595626213693530226690, 91373938119511694209210500661284, 941379612863789439016897463451692] sub18_15 (by decide +kernel)
  private theorem end18_15_10x0 : Remainder graph18_15.1 u18_15_10x0 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 u18_15_10x0 [x13] = [u18_15_10x0x0,u18_15_10x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_10x0x0,List.forall_mem_cons.mpr ⟨end18_15_10x0x1,(by simp)⟩⟩
  private theorem end18_15_10x1 : Remainder graph18_15.1 u18_15_10x1 18 reps18_15 :=
    close reps18_15 [x21,x12,x13,x17,x25,x37,x44,x55,x59,x64,x30,x32,x34,x38,x39,x40,x41,x45,x46,x47,x48,x51,x53,x56,x60] [941379612863789439016897463451694, 941379612863789439016897463451693, 81829419847723537881948452978788, 941379612863789439016897463451695] sub18_15 (by decide +kernel)
  theorem end18_15_10 : Remainder graph18_15.1 s18_15_10 18 reps18_15 := by
    apply split_at [x11]
    have h : ends graph18_15.1 s18_15_10 [x11] = [u18_15_10x0,u18_15_10x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_10x0,List.forall_mem_cons.mpr ⟨end18_15_10x1,(by simp)⟩⟩
  private theorem end18_15_11x0x0 : Remainder graph18_15.1 u18_15_11x0x0 18 reps18_15 :=
    close reps18_15 [x17,x23,x24,x25,x30,x37,x31,x33,x34,x38,x39,x40,x41,x55,x59,x62,x64,x45,x46,x47,x48,x51,x53,x57] [167434139235533304142626537750549, 5769218731701674682885809553442, 10541477867595626213693530226826, 10541477867595626213693530226793, 10541477867595626213693530226830, 784486951495851761087964455927964, 5769218731701674682885809553441, 784486951495851761087964455927965, 167434139235533304142626537750646, 10541477867595626213693530226845] sub18_15 (by decide +kernel)
  private theorem end18_15_11x0x1 : Remainder graph18_15.1 u18_15_11x0x1 18 reps18_15 :=
    close reps18_15 [x19,x23,x25,x27,x30,x37,x31,x33,x36,x41,x38,x40,x42,x62,x47,x60,x61,x59,x64,x46,x48,x57] [10541477867595626213693530226808, 784486951495851761087964455927959, 5769218731701674682885809553452, 91373938119511694209210500661295] sub18_15 (by decide +kernel)
  private theorem end18_15_11x0x2 : Remainder graph18_15.1 u18_15_11x0x2 18 reps18_15 :=
    close reps18_15 [x17,x23,x25,x27,x30,x37,x31,x33,x34,x38,x40,x41,x42,x65,x49,x58,x61,x63,x59,x62,x64] [5769218731701674682885809553455, 162661880099639099346172210741292, 10541477867595626213693530226806, 81829419847723537881948452978845, 81829419847723537881948452978813, 91373938119511694209210500661297, 167434139235533304142626537750637, 10541477867595626213693530226813, 167434139235533304142626537750653, 167434139235533304142626537750683] sub18_15 (by decide +kernel)
  private theorem end18_15_11x0 : Remainder graph18_15.1 u18_15_11x0 18 reps18_15 := by
    apply split_at [x12]
    have h : ends graph18_15.1 u18_15_11x0 [x12] = [u18_15_11x0x0,u18_15_11x0x1,u18_15_11x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_11x0x0,List.forall_mem_cons.mpr ⟨end18_15_11x0x1,List.forall_mem_cons.mpr ⟨end18_15_11x0x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_11x1x0 : Remainder graph18_15.1 u18_15_11x1x0 18 reps18_15 :=
    close reps18_15 [x17,x22,x23,x25,x37,x31,x32,x33,x34,x38,x39,x40,x41,x55,x59,x62,x64,x45,x46,x47,x48,x51,x52,x53,x57] [5769218731701674682885809553446, 5769218731701674682885809553459, 167434139235533304142626537750606, 10541477867595626213693530226844, 167434139235533304142626537750687, 167434139235533304142626537750645, 10541477867595626213693530226839, 10541477867595626213693530226823] sub18_15 (by decide +kernel)
  private theorem end18_15_11x1x1 : Remainder graph18_15.1 u18_15_11x1x1 18 reps18_15 :=
    close reps18_15 [x12,x22,x23,x25,x30,x38,x39,x40,x62,x34,x47,x52,x60,x37,x55,x59,x64,x31,x32,x45,x46,x48,x51,x57] [81829419847723537881948452978755, 10541477867595626213693530226834, 10541477867595626213693530226812, 167434139235533304142626537750682, 10541477867595626213693530226838, 81829419847723537881948452978818, 10541477867595626213693530226832, 10541477867595626213693530226799] sub18_15 (by decide +kernel)
  private theorem end18_15_11x1 : Remainder graph18_15.1 u18_15_11x1 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 u18_15_11x1 [x13] = [u18_15_11x1x0,u18_15_11x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_11x1x0,List.forall_mem_cons.mpr ⟨end18_15_11x1x1,(by simp)⟩⟩
  theorem end18_15_11 : Remainder graph18_15.1 s18_15_11 18 reps18_15 := by
    apply split_at [x11]
    have h : ends graph18_15.1 s18_15_11 [x11] = [u18_15_11x0,u18_15_11x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_11x0,List.forall_mem_cons.mpr ⟨end18_15_11x1,(by simp)⟩⟩
  private theorem end18_15_12x0x0x0x0 : Remainder graph18_15.1 u18_15_12x0x0x0x0 18 reps18_15 :=
    close reps18_15 [x25,x30,x31,x34,x36,x38,x39,x44,x40,x47,x49,x52,x54,x62,x65] [162661880099639099346172210741273, 941379612863789439016897463451797, 167434139235533304142626537750550, 162661880099639099346172210741254, 941379612863789439016897463451798, 162661880099639099346172210741249] sub18_15 (by decide +kernel)
  private theorem end18_15_12x0x0x0x1 : Remainder graph18_15.1 u18_15_12x0x0x0x1 18 reps18_15 :=
    close reps18_15 [x24,x30,x31,x33,x34,x36,x38,x40,x44,x47,x49,x56,x58,x62,x65] [941379612863789439016897463451800, 870091670883661527348642540699800, 784486951495851761087964455927960, 91373938119511694209210500661267, 941379612863789439016897463451801, 870091670883661527348642540699802, 941379612863789439016897463451802, 162661880099639099346172210741258, 784486951495851761087964455927962, 91373938119511694209210500661258, 5769218731701674682885809553418, 941379612863789439016897463451803] sub18_15 (by decide +kernel)
  private theorem end18_15_12x0x0x0x2 : Remainder graph18_15.1 u18_15_12x0x0x0x2 18 reps18_15 :=
    close reps18_15 [x24,x30,x31,x34,x36,x38,x42,x44,x39,x47,x49,x60,x62,x52,x63,x65] [167434139235533304142626537750666, 167434139235533304142626537750633, 167434139235533304142626537750670, 870091670883661527348642540699804, 91373938119511694209210500661281, 870091670883661527348642540699805] sub18_15 (by decide +kernel)
  private theorem end18_15_12x0x0x0 : Remainder graph18_15.1 u18_15_12x0x0x0 18 reps18_15 := by
    apply split_at [x23]
    have h : ends graph18_15.1 u18_15_12x0x0x0 [x23] = [u18_15_12x0x0x0x0,u18_15_12x0x0x0x1,u18_15_12x0x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_12x0x0x0x0,List.forall_mem_cons.mpr ⟨end18_15_12x0x0x0x1,List.forall_mem_cons.mpr ⟨end18_15_12x0x0x0x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_12x0x0 : Remainder graph18_15.1 u18_15_12x0x0 18 reps18_15 := by
    apply split_at [x17]
    have h : ends graph18_15.1 u18_15_12x0x0 [x17] = [u18_15_12x0x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_12x0x0x0,(by simp)⟩
  private theorem end18_15_12x0x1 : Remainder graph18_15.1 u18_15_12x0x1 18 reps18_15 :=
    close reps18_15 [x19,x23,x25,x27,x30,x37,x31,x33,x36,x44,x38,x40,x42,x62,x47,x56,x60,x64,x48,x57] [81829419847723537881948452978715, 5769218731701674682885809553415, 5769218731701674682885809553433, 784486951495851761087964455927957, 81829419847723537881948452978710, 784486951495851761087964455927958, 5769218731701674682885809553409, 5769218731701674682885809553414, 81829419847723537881948452978709, 91373938119511694209210500661282] sub18_15 (by decide +kernel)
  private theorem end18_15_12x0x2 : Remainder graph18_15.1 u18_15_12x0x2 18 reps18_15 :=
    close reps18_15 [x17,x23,x25,x27,x30,x37,x31,x33,x34,x44,x38,x40,x42,x65,x49,x58,x63,x62,x47,x56] [81829419847723537881948452978808, 941379612863789439016897463451799, 81829419847723537881948452978826, 81829419847723537881948452978793, 81829419847723537881948452978830, 162661880099639099346172210741281, 941379612863789439016897463451805, 941379612863789439016897463451804, 81829419847723537881948452978806, 167434139235533304142626537750685] sub18_15 (by decide +kernel)
  private theorem end18_15_12x0 : Remainder graph18_15.1 u18_15_12x0 18 reps18_15 := by
    apply split_at [x12]
    have h : ends graph18_15.1 u18_15_12x0 [x12] = [u18_15_12x0x0,u18_15_12x0x1,u18_15_12x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_12x0x0,List.forall_mem_cons.mpr ⟨end18_15_12x0x1,List.forall_mem_cons.mpr ⟨end18_15_12x0x2,(by simp)⟩⟩⟩
  private theorem end18_15_12x1 : Remainder graph18_15.1 u18_15_12x1 18 reps18_15 :=
    close reps18_15 [x13,x17,x22,x23,x25,x37,x44,x55,x62,x64,x31,x32,x33,x38,x39,x40,x46,x47,x48,x52,x53,x56,x57] [941379612863789439016897463451806, 162661880099639099346172210741272, 941379612863789439016897463451807, 167434139235533304142626537750669] sub18_15 (by decide +kernel)
  theorem end18_15_12 : Remainder graph18_15.1 s18_15_12 18 reps18_15 := by
    apply split_at [x11]
    have h : ends graph18_15.1 s18_15_12 [x11] = [u18_15_12x0,u18_15_12x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_12x0,List.forall_mem_cons.mpr ⟨end18_15_12x1,(by simp)⟩⟩
  private theorem end18_15_13x0x0 : Remainder graph18_15.1 u18_15_13x0x0 18 reps18_15 :=
    close reps18_15 [x17,x23,x24,x25,x30,x37,x31,x33,x34,x44,x38,x39,x41,x55,x59,x64,x45,x46,x47,x48,x51,x52,x53,x56,x57] [167434139235533304142626537750555, 162661880099639099346172210741255, 91373938119511694209210500661273, 870091670883661527348642540699797, 91373938119511694209210500661249, 870091670883661527348642540699798, 10541477867595626213693530226710, 91373938119511694209210500661254, 167434139235533304142626537750648, 870091670883661527348642540699799] sub18_15 (by decide +kernel)
  private theorem end18_15_13x0x1 : Remainder graph18_15.1 u18_15_13x0x1 18 reps18_15 :=
    close reps18_15 [x19,x23,x25,x27,x30,x37,x31,x33,x36,x41,x44,x38,x42,x47,x56,x60,x61,x59,x64,x65,x48] [941379612863789439016897463451696, 941379612863789439016897463451697, 10541477867595626213693530226715, 91373938119511694209210500661255] sub18_15 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_13x0x2 : Remainder graph18_15.1 u18_15_13x0x2 18 reps18_15 :=
    close reps18_15 [x17,x23,x25,x27,x30,x37,x31,x33,x34,x44,x38,x41,x42,x65,x49,x58,x61,x63,x59,x56] [162661880099639099346172210741282, 10541477867595626213693530226709, 162661880099639099346172210741295, 91373938119511694209210500661292] sub18_15 (by decide +kernel)
  private theorem end18_15_13x0 : Remainder graph18_15.1 u18_15_13x0 18 reps18_15 := by
    apply split_at [x12]
    have h : ends graph18_15.1 u18_15_13x0 [x12] = [u18_15_13x0x0,u18_15_13x0x1,u18_15_13x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_13x0x0,List.forall_mem_cons.mpr ⟨end18_15_13x0x1,List.forall_mem_cons.mpr ⟨end18_15_13x0x2,(by simp)⟩⟩⟩
  private theorem end18_15_13x1 : Remainder graph18_15.1 u18_15_13x1 18 reps18_15 :=
    close reps18_15 [x13,x12,x17,x22,x23,x25,x37,x44,x55,x59,x64,x30,x31,x32,x33,x34,x38,x39,x41,x45,x46,x47,x48,x51,x52,x53,x56,x60] [162661880099639099346172210741271, 162661880099639099346172210741266, 162661880099639099346172210741257, 167434139235533304142626537750554, 91373938119511694209210500661341, 91373938119511694209210500661387, 81829419847723537881948452978758, 81829419847723537881948452978789, 941379612863789439016897463451698, 81829419847723537881948452978836, 941379612863789439016897463451699, 10541477867595626213693530226708, 91373938119511694209210500661340, 91373938119511694209210500661328] sub18_15 (by decide +kernel)
  theorem end18_15_13 : Remainder graph18_15.1 s18_15_13 18 reps18_15 := by
    apply split_at [x11]
    have h : ends graph18_15.1 s18_15_13 [x11] = [u18_15_13x0,u18_15_13x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_13x0,List.forall_mem_cons.mpr ⟨end18_15_13x1,(by simp)⟩⟩
  private theorem end18_15_14x0x0 : Remainder graph18_15.1 u18_15_14x0x0 18 reps18_15 :=
    close reps18_15 [x17,x22,x24,x25,x31,x37,x30,x33,x34,x38,x45,x46,x48,x44,x55,x62,x64,x39,x40,x41,x51,x52,x56,x57] [784486951495851761087964455927849, 162661880099639099346172210741250, 784486951495851761087964455927930, 91373938119511694209210500661262, 784486951495851761087964455927931, 784486951495851761087964455927932, 5769218731701674682885809553419, 784486951495851761087964455927933, 167434139235533304142626537750564, 789259210631745965884418782937132] sub18_15 (by decide +kernel)
  private theorem end18_15_14x0x1 : Remainder graph18_15.1 u18_15_14x0x1 18 reps18_15 :=
    close reps18_15 [x19,x22,x25,x27,x31,x37,x30,x33,x36,x38,x46,x48,x49,x62,x41,x56,x60,x61,x44,x64] [789259210631745965884418782937215, 789259210631745965884418782937216, 789259210631745965884418782937217, 789259210631745965884418782937218, 81829419847723537881948452978692, 81829419847723537881948452978688, 784486951495851761087964455927929, 81829419847723537881948452978693, 789259210631745965884418782937219, 167434139235533304142626537750563] sub18_15 (by decide +kernel)
  private theorem end18_15_14x0x2 : Remainder graph18_15.1 u18_15_14x0x2 18 reps18_15 :=
    close reps18_15 [x17,x22,x25,x27,x31,x37,x30,x33,x34,x49,x38,x46,x48,x65,x58,x61,x63,x44,x62,x64,x40,x41,x56] [784486951495851761087964455927850, 784486951495851761087964455927851, 81829419847723537881948452978782, 784486951495851761087964455927934] sub18_15 (by decide +kernel)
  private theorem end18_15_14x0 : Remainder graph18_15.1 u18_15_14x0 18 reps18_15 := by
    apply split_at [x12]
    have h : ends graph18_15.1 u18_15_14x0 [x12] = [u18_15_14x0x0,u18_15_14x0x1,u18_15_14x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_14x0x0,List.forall_mem_cons.mpr ⟨end18_15_14x0x1,List.forall_mem_cons.mpr ⟨end18_15_14x0x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_14x1x0 : Remainder graph18_15.1 u18_15_14x1x0 18 reps18_15 :=
    close reps18_15 [x17,x23,x22,x25,x37,x30,x32,x33,x34,x38,x45,x46,x48,x44,x55,x62,x64,x39,x40,x41,x51,x52,x53,x56] [941379612863789439016897463451792, 5769218731701674682885809553420, 941379612863789439016897463451791, 162661880099639099346172210741263, 941379612863789439016897463451794, 941379612863789439016897463451793, 167434139235533304142626537750605, 167434139235533304142626537750668] sub18_15 (by decide +kernel)
  private theorem end18_15_14x1x1 : Remainder graph18_15.1 u18_15_14x1x1 18 reps18_15 :=
    close reps18_15 [x12,x23,x22,x25,x31,x38,x45,x46,x65,x36,x54,x58,x61,x37,x44,x55,x62,x30,x32,x39,x40,x41,x51,x56] [941379612863789439016897463451795, 81829419847723537881948452978717, 941379612863789439016897463451796, 162661880099639099346172210741314, 162661880099639099346172210741361, 162661880099639099346172210741305, 81829419847723537881948452978730, 167434139235533304142626537750581] sub18_15 (by decide +kernel)
  private theorem end18_15_14x1 : Remainder graph18_15.1 u18_15_14x1 18 reps18_15 := by
    apply split_at [x14]
    have h : ends graph18_15.1 u18_15_14x1 [x14] = [u18_15_14x1x0,u18_15_14x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_14x1x0,List.forall_mem_cons.mpr ⟨end18_15_14x1x1,(by simp)⟩⟩
  theorem end18_15_14 : Remainder graph18_15.1 s18_15_14 18 reps18_15 := by
    apply split_at [x11]
    have h : ends graph18_15.1 s18_15_14 [x11] = [u18_15_14x0,u18_15_14x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_14x0,List.forall_mem_cons.mpr ⟨end18_15_14x1,(by simp)⟩⟩
  private theorem end18_15_15x0x0 : Remainder graph18_15.1 u18_15_15x0x0 18 reps18_15 :=
    close reps18_15 [x17,x21,x24,x25,x38,x44,x30,x40,x41,x31,x45,x46,x48,x37,x55,x62,x64,x32,x33,x34,x51,x52,x56,x57] [941379612863789439016897463451755, 162661880099639099346172210741251, 941379612863789439016897463451756, 941379612863789439016897463451757] sub18_15 (by decide +kernel)
  private theorem end18_15_15x0x1 : Remainder graph18_15.1 u18_15_15x0x1 18 reps18_15 :=
    close reps18_15 [x19,x21,x25,x27,x38,x44,x30,x40,x42,x31,x46,x48,x49,x62,x34,x56,x60,x37,x64] [860547152611873371021380493017195, 81829419847723537881948452978691, 784486951495851761087964455927915, 5769218731701674682885809553411] sub18_15 (by decide +kernel)
  private theorem end18_15_15x0 : Remainder graph18_15.1 u18_15_15x0 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 u18_15_15x0 [x13] = [u18_15_15x0x0,u18_15_15x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_15x0x0,List.forall_mem_cons.mpr ⟨end18_15_15x0x1,(by simp)⟩⟩
  private theorem end18_15_15x1x0 : Remainder graph18_15.1 u18_15_15x1x0 18 reps18_15 :=
    close reps18_15 [x17,x23,x21,x25,x44,x30,x39,x40,x41,x31,x45,x46,x48,x37,x55,x62,x64,x32,x33,x34,x51,x52,x53,x56,x57] [5769218731701674682885809553421, 941379612863789439016897463451759, 162661880099639099346172210741264, 941379612863789439016897463451758, 941379612863789439016897463451766, 941379612863789439016897463451764, 941379612863789439016897463451765, 941379612863789439016897463451763] sub18_15 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_15x1x1 : Remainder graph18_15.1 u18_15_15x1x1 18 reps18_15 :=
    close reps18_15 [x14,x21,x23,x25,x44,x30,x38,x39,x40,x62,x34,x52,x56,x60,x37,x55,x64,x31,x32,x33,x45,x51,x53,x57] [81829419847723537881948452978725, 941379612863789439016897463451762, 941379612863789439016897463451761, 941379612863789439016897463451760, 162661880099639099346172210741333, 941379612863789439016897463451768, 167434139235533304142626537750632, 941379612863789439016897463451767] sub18_15 (by decide +kernel)
  private theorem end18_15_15x1 : Remainder graph18_15.1 u18_15_15x1 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 u18_15_15x1 [x13] = [u18_15_15x1x0,u18_15_15x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_15x1x0,List.forall_mem_cons.mpr ⟨end18_15_15x1x1,(by simp)⟩⟩
  theorem end18_15_15 : Remainder graph18_15.1 s18_15_15 18 reps18_15 := by
    apply split_at [x11]
    have h : ends graph18_15.1 s18_15_15 [x11] = [u18_15_15x0,u18_15_15x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_15x0,List.forall_mem_cons.mpr ⟨end18_15_15x1,(by simp)⟩⟩
  private theorem end18_15_16x0x0 : Remainder graph18_15.1 u18_15_16x0x0 18 reps18_15 :=
    close reps18_15 [x17,x21,x22,x23,x24,x25,x31,x32,x33,x34,x38,x44,x39,x40,x47,x48,x55,x59,x62,x64,x51,x52,x53,x56,x57] [860547152611873371021380493017168, 860547152611873371021380493017164, 860547152611873371021380493017169, 860547152611873371021380493017167, 784486951495851761087964455927874, 784486951495851761087964455927873, 784486951495851761087964455927876, 784486951495851761087964455927875] sub18_15 (by decide +kernel)
  private theorem end18_15_16x0x1 : Remainder graph18_15.1 u18_15_16x0x1 18 reps18_15 :=
    close reps18_15 [x19,x21,x22,x23,x25,x27,x31,x34,x33,x36,x38,x44,x40,x42,x48,x49,x62,x56,x60,x59,x64,x57] [784486951495851761087964455927906, 784486951495851761087964455927907, 870091670883661527348642540699688, 860547152611873371021380493017166, 870091670883661527348642540699686, 870091670883661527348642540699687, 784486951495851761087964455927865, 784486951495851761087964455927864] sub18_15 (by decide +kernel)
  private theorem end18_15_16x0x2 : Remainder graph18_15.1 u18_15_16x0x2 18 reps18_15 :=
    close reps18_15 [x17,x21,x22,x23,x25,x27,x31,x36,x33,x34,x38,x44,x40,x42,x47,x48,x65,x58,x61,x63,x59,x64,x56,x57] [784486951495851761087964455927908, 784486951495851761087964455927909, 784486951495851761087964455927819, 860547152611873371021380493017165, 870091670883661527348642540699660, 870091670883661527348642540699661, 5769218731701674682885809553472, 784486951495851761087964455927878] sub18_15 (by decide +kernel)
  private theorem end18_15_16x0 : Remainder graph18_15.1 u18_15_16x0 18 reps18_15 := by
    apply split_at [x14]
    have h : ends graph18_15.1 u18_15_16x0 [x14] = [u18_15_16x0x0,u18_15_16x0x1,u18_15_16x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_16x0x0,List.forall_mem_cons.mpr ⟨end18_15_16x0x1,List.forall_mem_cons.mpr ⟨end18_15_16x0x2,(by simp)⟩⟩⟩
  private theorem end18_15_16x1x0 : Remainder graph18_15.1 u18_15_16x1x0 18 reps18_15 :=
    close reps18_15 [x17,x21,x22,x23,x24,x25,x30,x31,x33,x34,x44,x39,x40,x45,x47,x48,x55,x59,x62,x64,x51,x52,x53,x56,x57] [860547152611873371021380493017180, 860547152611873371021380493017179, 860547152611873371021380493017175, 860547152611873371021380493017174, 5769218731701674682885809553491, 5769218731701674682885809553496, 789259210631745965884418782937123, 789259210631745965884418782937122] sub18_15 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_16x1x1 : Remainder graph18_15.1 u18_15_16x1x1 18 reps18_15 :=
    close reps18_15 [x19,x21,x22,x23,x25,x27,x30,x31,x33,x36,x44,x40,x42,x47,x48,x49,x62,x56,x60,x59,x64,x57] [5769218731701674682885809553505, 5769218731701674682885809553489, 5769218731701674682885809553495, 789259210631745965884418782937183, 789259210631745965884418782937184, 789259210631745965884418782937185, 91373938119511694209210500661311, 789259210631745965884418782937182] sub18_15 (by decide +kernel)
  private theorem end18_15_16x1x2 : Remainder graph18_15.1 u18_15_16x1x2 18 reps18_15 :=
    close reps18_15 [x17,x21,x22,x23,x25,x27,x30,x31,x33,x34,x44,x40,x42,x49,x47,x48,x65,x58,x61,x63,x59,x62,x64,x56,x57] [860547152611873371021380493017181, 860547152611873371021380493017088, 860547152611873371021380493017089, 784486951495851761087964455927910, 789259210631745965884418782937093, 789259210631745965884418782937095, 789259210631745965884418782937097, 789259210631745965884418782937096] sub18_15 (by decide +kernel)
  private theorem end18_15_16x1 : Remainder graph18_15.1 u18_15_16x1 18 reps18_15 := by
    apply split_at [x12]
    have h : ends graph18_15.1 u18_15_16x1 [x12] = [u18_15_16x1x0,u18_15_16x1x1,u18_15_16x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_16x1x0,List.forall_mem_cons.mpr ⟨end18_15_16x1x1,List.forall_mem_cons.mpr ⟨end18_15_16x1x2,(by simp)⟩⟩⟩
  private theorem end18_15_16x2 : Remainder graph18_15.1 u18_15_16x2 18 reps18_15 :=
    close reps18_15 [x44,x12,x14,x17,x22,x21,x23,x24,x25,x30,x38,x55,x59,x62,x64,x31,x32,x33,x34,x45,x47,x48,x51,x52,x53,x56,x57,x60] [91373938119511694209210500661310, 941379612863789439016897463451662, 789259210631745965884418782937105, 789259210631745965884418782937106, 941379612863789439016897463451664, 941379612863789439016897463451663, 941379612863789439016897463451665, 941379612863789439016897463451666] sub18_15 (by decide +kernel)
  theorem end18_15_16 : Remainder graph18_15.1 s18_15_16 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 s18_15_16 [x13] = [u18_15_16x0,u18_15_16x1,u18_15_16x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_16x0,List.forall_mem_cons.mpr ⟨end18_15_16x1,List.forall_mem_cons.mpr ⟨end18_15_16x2,(by simp)⟩⟩⟩
  private theorem end18_15_17x0x0 : Remainder graph18_15.1 u18_15_17x0x0 18 reps18_15 :=
    close reps18_15 [x64,x13,x17,x12,x14,x15,x22,x25,x21,x23,x24,x41,x30,x38,x33,x46,x51,x57,x34,x52,x60,x31,x45] [5769218731701674682885809553476, 5769218731701674682885809553477, 784486951495851761087964455927872, 5769218731701674682885809553479, 5769218731701674682885809553490, 789259210631745965884418782937157, 5769218731701674682885809553471, 5769218731701674682885809553470] sub18_15 (by decide +kernel)
  private theorem end18_15_17x0x1 : Remainder graph18_15.1 u18_15_17x0x1 18 reps18_15 :=
    close reps18_15 [x62,x13,x12,x14,x15,x17,x22,x25,x27,x21,x23,x42,x30,x38,x33,x46,x51,x56,x48,x53,x60,x31] [789259210631745965884418782937192, 860547152611873371021380493017125, 860547152611873371021380493017091, 784486951495851761087964455927824] sub18_15 (by decide +kernel)
  private theorem end18_15_17x0x2 : Remainder graph18_15.1 u18_15_17x0x2 18 reps18_15 :=
    close reps18_15 [x62,x13,x19,x12,x14,x15,x22,x25,x21,x23,x24,x30,x38,x41,x33,x46,x51,x56,x36,x49,x54] [789259210631745965884418782937124, 784486951495851761087964455927823, 860547152611873371021380493017182, 870091670883661527348642540699662] sub18_15 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_17x0 : Remainder graph18_15.1 u18_15_17x0 18 reps18_15 := by
    apply split_at [x59]
    have h : ends graph18_15.1 u18_15_17x0 [x59] = [u18_15_17x0x0,u18_15_17x0x1,u18_15_17x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_17x0x0,List.forall_mem_cons.mpr ⟨end18_15_17x0x1,List.forall_mem_cons.mpr ⟨end18_15_17x0x2,(by simp)⟩⟩⟩
  private theorem end18_15_17x1x0 : Remainder graph18_15.1 u18_15_17x1x0 18 reps18_15 :=
    close reps18_15 [x64,x13,x17,x12,x14,x15,x22,x25,x21,x23,x24,x30,x38,x39,x56,x33,x46,x57,x34,x52,x60,x31,x32,x45] [870091670883661527348642540699736, 789259210631745965884418782937194, 162661880099639099346172210741319, 860547152611873371021380493017194, 167434139235533304142626537750560, 162661880099639099346172210741310, 870091670883661527348642540699730, 870091670883661527348642540699731] sub18_15 (by decide +kernel)
  private theorem end18_15_17x1x1 : Remainder graph18_15.1 u18_15_17x1x1 18 reps18_15 :=
    close reps18_15 [x65,x13,x17,x12,x14,x19,x22,x25,x27,x21,x23,x42,x30,x38,x56,x33,x46,x58,x60,x48,x31] [860547152611873371021380493017090, 784486951495851761087964455927812, 860547152611873371021380493017124, 784486951495851761087964455927822] sub18_15 (by decide +kernel)
  private theorem end18_15_17x1x2 : Remainder graph18_15.1 u18_15_17x1x2 18 reps18_15 :=
    close reps18_15 [x64,x13,x17,x19,x12,x14,x22,x25,x21,x23,x27,x30,x38,x42,x56,x33,x46,x57,x61,x36,x49] [784486951495851761087964455927841, 784486951495851761087964455927818, 789259210631745965884418782937193, 784486951495851761087964455927814, 860547152611873371021380493017193, 941379612863789439016897463451667] sub18_15 (by decide +kernel)
  private theorem end18_15_17x1 : Remainder graph18_15.1 u18_15_17x1 18 reps18_15 := by
    apply split_at [x59]
    have h : ends graph18_15.1 u18_15_17x1 [x59] = [u18_15_17x1x0,u18_15_17x1x1,u18_15_17x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_17x1x0,List.forall_mem_cons.mpr ⟨end18_15_17x1x1,List.forall_mem_cons.mpr ⟨end18_15_17x1x2,(by simp)⟩⟩⟩
  private theorem end18_15_17x2x0 : Remainder graph18_15.1 u18_15_17x2x0 18 reps18_15 :=
    close reps18_15 [x62,x13,x12,x14,x15,x17,x22,x25,x27,x21,x23,x30,x38,x39,x57,x33,x46,x56,x48,x53,x31,x32] [789259210631745965884418782937191, 789259210631745965884418782937101, 789259210631745965884418782937147, 860547152611873371021380493017104] sub18_15 (by decide +kernel)
  private theorem end18_15_17x2x1 : Remainder graph18_15.1 u18_15_17x2x1 18 reps18_15 :=
    close reps18_15 [x65,x13,x17,x12,x14,x19,x22,x25,x27,x21,x23,x41,x30,x38,x57,x33,x46,x58,x60,x34,x48,x31] [789259210631745965884418782937100, 784486951495851761087964455927837, 789259210631745965884418782937126, 784486951495851761087964455927836, 860547152611873371021380493017161, 860547152611873371021380493017097, 860547152611873371021380493017106, 860547152611873371021380493017103] sub18_15 (by decide +kernel)
  private theorem end18_15_17x2x2 : Remainder graph18_15.1 u18_15_17x2x2 18 reps18_15 :=
    close reps18_15 [x62,x13,x19,x12,x14,x17,x22,x25,x27,x21,x23,x30,x38,x41,x57,x33,x46,x56,x63,x36] [789259210631745965884418782937127, 784486951495851761087964455927883, 860547152611873371021380493017096, 860547152611873371021380493017105, 789259210631745965884418782937146, 784486951495851761087964455927882] sub18_15 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_17x2 : Remainder graph18_15.1 u18_15_17x2 18 reps18_15 := by
    apply split_at [x59]
    have h : ends graph18_15.1 u18_15_17x2 [x59] = [u18_15_17x2x0,u18_15_17x2x1,u18_15_17x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_17x2x0,List.forall_mem_cons.mpr ⟨end18_15_17x2x1,List.forall_mem_cons.mpr ⟨end18_15_17x2x2,(by simp)⟩⟩⟩
  theorem end18_15_17 : Remainder graph18_15.1 s18_15_17 18 reps18_15 := by
    apply split_at [x44]
    have h : ends graph18_15.1 s18_15_17 [x44] = [u18_15_17x0,u18_15_17x1,u18_15_17x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_17x0,List.forall_mem_cons.mpr ⟨end18_15_17x1,List.forall_mem_cons.mpr ⟨end18_15_17x2,(by simp)⟩⟩⟩
  private theorem end18_15_18x0x0 : Remainder graph18_15.1 u18_15_18x0x0 18 reps18_15 :=
    close reps18_15 [x17,x21,x22,x23,x24,x25,x31,x32,x33,x34,x44,x39,x40,x41,x46,x47,x48,x55,x59,x62,x64,x51,x52] [870091670883661527348642540699749, 870091670883661527348642540699748, 167434139235533304142626537750609, 167434139235533304142626537750615] sub18_15 (by decide +kernel)
  private theorem end18_15_18x0x1 : Remainder graph18_15.1 u18_15_18x0x1 18 reps18_15 :=
    close reps18_15 [x19,x21,x22,x23,x25,x27,x31,x34,x33,x41,x44,x40,x42,x46,x48,x49,x62,x60,x59,x64,x57] [784486951495851761087964455927839, 5769218731701674682885809553514, 784486951495851761087964455927893, 167434139235533304142626537750611, 167434139235533304142626537750616, 870091670883661527348642540699683, 870091670883661527348642540699682, 870091670883661527348642540699681] sub18_15 (by decide +kernel)
  private theorem end18_15_18x0x2 : Remainder graph18_15.1 u18_15_18x0x2 18 reps18_15 :=
    close reps18_15 [x17,x21,x22,x23,x25,x27,x31,x36,x33,x34,x44,x40,x41,x42,x46,x47,x48,x65,x58,x61,x63,x59,x64] [941379612863789439016897463451651, 941379612863789439016897463451650, 870091670883661527348642540699659, 941379612863789439016897463451648, 941379612863789439016897463451649, 870091670883661527348642540699658] sub18_15 (by decide +kernel)
  private theorem end18_15_18x0 : Remainder graph18_15.1 u18_15_18x0 18 reps18_15 := by
    apply split_at [x14]
    have h : ends graph18_15.1 u18_15_18x0 [x14] = [u18_15_18x0x0,u18_15_18x0x1,u18_15_18x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_18x0x0,List.forall_mem_cons.mpr ⟨end18_15_18x0x1,List.forall_mem_cons.mpr ⟨end18_15_18x0x2,(by simp)⟩⟩⟩
  private theorem end18_15_18x1x0 : Remainder graph18_15.1 u18_15_18x1x0 18 reps18_15 :=
    close reps18_15 [x17,x21,x22,x23,x24,x25,x30,x32,x33,x34,x44,x40,x41,x45,x46,x47,x48,x55,x62,x64,x51] [870091670883661527348642540699719, 870091670883661527348642540699718, 91373938119511694209210500661312, 91373938119511694209210500661316] sub18_15 (by decide +kernel)
  private theorem end18_15_18x1x1 : Remainder graph18_15.1 u18_15_18x1x1 18 reps18_15 :=
    close reps18_15 [x14,x21,x22,x23,x24,x25,x30,x31,x32,x33,x41,x44,x40,x62,x47,x52,x60,x55,x59,x64,x46,x57] [162661880099639099346172210741330, 941379612863789439016897463451652, 941379612863789439016897463451654, 941379612863789439016897463451658] sub18_15 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_18x1x2 : Remainder graph18_15.1 u18_15_18x1x2 18 reps18_15 :=
    close reps18_15 [x14,x21,x22,x23,x24,x25,x30,x31,x32,x33,x44,x40,x41,x65,x49,x54,x58,x61,x55,x59,x45,x46,x51,x52] [860547152611873371021380493017190, 941379612863789439016897463451653, 941379612863789439016897463451655, 784486951495851761087964455927901, 784486951495851761087964455927808, 784486951495851761087964455927809, 941379612863789439016897463451657, 941379612863789439016897463451656] sub18_15 (by decide +kernel)
  private theorem end18_15_18x1 : Remainder graph18_15.1 u18_15_18x1 18 reps18_15 := by
    apply split_at [x12]
    have h : ends graph18_15.1 u18_15_18x1 [x12] = [u18_15_18x1x0,u18_15_18x1x1,u18_15_18x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_18x1x0,List.forall_mem_cons.mpr ⟨end18_15_18x1x1,List.forall_mem_cons.mpr ⟨end18_15_18x1x2,(by simp)⟩⟩⟩
  private theorem end18_15_18x2x0 : Remainder graph18_15.1 u18_15_18x2x0 18 reps18_15 :=
    close reps18_15 [x19,x21,x22,x23,x25,x27,x30,x34,x33,x44,x40,x42,x47,x46,x48,x49,x62,x59,x64,x57] [789259210631745965884418782937151, 789259210631745965884418782937141, 789259210631745965884418782937165, 91373938119511694209210500661317] sub18_15 (by decide +kernel)
  private theorem end18_15_18x2x1 : Remainder graph18_15.1 u18_15_18x2x1 18 reps18_15 :=
    close reps18_15 [x14,x21,x22,x23,x24,x25,x30,x34,x31,x33,x44,x39,x40,x62,x47,x52,x60,x55,x59,x64,x45,x46,x51,x53,x57] [860547152611873371021380493017185, 860547152611873371021380493017184, 860547152611873371021380493017093, 860547152611873371021380493017095, 784486951495851761087964455927848, 941379612863789439016897463451659] sub18_15 (by decide +kernel)
  private theorem end18_15_18x2x2 : Remainder graph18_15.1 u18_15_18x2x2 18 reps18_15 :=
    close reps18_15 [x14,x21,x22,x23,x25,x27,x30,x34,x31,x33,x44,x40,x42,x61,x62,x47,x60,x65,x49,x58,x63,x59,x46,x57] [860547152611873371021380493017117, 860547152611873371021380493017092, 860547152611873371021380493017094, 784486951495851761087964455927845, 784486951495851761087964455927810, 784486951495851761087964455927811, 941379612863789439016897463451660, 941379612863789439016897463451661] sub18_15 (by decide +kernel)
  private theorem end18_15_18x2 : Remainder graph18_15.1 u18_15_18x2 18 reps18_15 := by
    apply split_at [x12]
    have h : ends graph18_15.1 u18_15_18x2 [x12] = [u18_15_18x2x0,u18_15_18x2x1,u18_15_18x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_18x2x0,List.forall_mem_cons.mpr ⟨end18_15_18x2x1,List.forall_mem_cons.mpr ⟨end18_15_18x2x2,(by simp)⟩⟩⟩
  theorem end18_15_18 : Remainder graph18_15.1 s18_15_18 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 s18_15_18 [x13] = [u18_15_18x0,u18_15_18x1,u18_15_18x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_18x0,List.forall_mem_cons.mpr ⟨end18_15_18x1,List.forall_mem_cons.mpr ⟨end18_15_18x2,(by simp)⟩⟩⟩
  private theorem end18_15_19x0 : Remainder graph18_15.1 u18_15_19x0 18 reps18_15 :=
    close reps18_15 [x37,x14,x17,x19,x21,x22,x23,x25,x27,x31,x33,x44,x40,x41,x42,x62,x64,x46,x47,x48,x49,x56,x57,x58,x60,x63] [167434139235533304142626537750625, 941379612863789439016897463451732, 784486951495851761087964455927897, 941379612863789439016897463451735, 941379612863789439016897463451734, 941379612863789439016897463451736, 941379612863789439016897463451733, 941379612863789439016897463451737, 941379612863789439016897463451738, 941379612863789439016897463451740, 941379612863789439016897463451739, 941379612863789439016897463451741] sub18_15 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_19x1x0 : Remainder graph18_15.1 u18_15_19x1x0 18 reps18_15 :=
    close reps18_15 [x17,x21,x22,x23,x24,x25,x30,x37,x32,x33,x44,x40,x41,x45,x46,x47,x48,x55,x62,x64,x51,x52,x53,x56,x57] [870091670883661527348642540699709, 870091670883661527348642540699710, 870091670883661527348642540699708, 870091670883661527348642540699711, 870091670883661527348642540699717, 870091670883661527348642540699713, 870091670883661527348642540699714, 870091670883661527348642540699715, 870091670883661527348642540699716, 870091670883661527348642540699712] sub18_15 (by decide +kernel)
  private theorem end18_15_19x1x1 : Remainder graph18_15.1 u18_15_19x1x1 18 reps18_15 :=
    close reps18_15 [x14,x21,x22,x23,x24,x25,x30,x37,x31,x32,x44,x40,x41,x65,x49,x54,x58,x61,x55,x62,x45,x46,x51,x52,x56] [941379612863789439016897463451743, 941379612863789439016897463451745, 941379612863789439016897463451744, 81829419847723537881948452978785, 81829419847723537881948452978775, 81829419847723537881948452978769, 941379612863789439016897463451742, 167434139235533304142626537750591] sub18_15 (by decide +kernel)
  private theorem end18_15_19x1 : Remainder graph18_15.1 u18_15_19x1 18 reps18_15 := by
    apply split_at [x12]
    have h : ends graph18_15.1 u18_15_19x1 [x12] = [u18_15_19x1x0,u18_15_19x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_19x1x0,List.forall_mem_cons.mpr ⟨end18_15_19x1x1,(by simp)⟩⟩
  private theorem end18_15_19x2x0 : Remainder graph18_15.1 u18_15_19x2x0 18 reps18_15 :=
    close reps18_15 [x19,x21,x22,x23,x25,x27,x30,x37,x33,x36,x44,x40,x42,x47,x46,x48,x49,x62,x56,x60,x64,x57] [789259210631745965884418782937149, 789259210631745965884418782937143, 789259210631745965884418782937140, 789259210631745965884418782937171, 789259210631745965884418782937164, 789259210631745965884418782937168, 789259210631745965884418782937167, 789259210631745965884418782937169] sub18_15 (by decide +kernel)
  private theorem end18_15_19x2x1 : Remainder graph18_15.1 u18_15_19x2x1 18 reps18_15 :=
    close reps18_15 [x14,x21,x22,x23,x24,x25,x30,x37,x31,x33,x44,x39,x40,x62,x47,x52,x56,x60,x45,x46,x51,x53,x57] [860547152611873371021380493017183, 941379612863789439016897463451750, 941379612863789439016897463451747, 941379612863789439016897463451746, 941379612863789439016897463451748, 941379612863789439016897463451749] sub18_15 (by decide +kernel)
  private theorem end18_15_19x2x2 : Remainder graph18_15.1 u18_15_19x2x2 18 reps18_15 :=
    close reps18_15 [x14,x21,x22,x23,x25,x27,x30,x37,x31,x33,x44,x40,x42,x61,x62,x47,x56,x60,x65,x49,x58,x63] [941379612863789439016897463451751, 941379612863789439016897463451752, 941379612863789439016897463451754, 941379612863789439016897463451753] sub18_15 (by decide +kernel)
  private theorem end18_15_19x2 : Remainder graph18_15.1 u18_15_19x2 18 reps18_15 := by
    apply split_at [x12]
    have h : ends graph18_15.1 u18_15_19x2 [x12] = [u18_15_19x2x0,u18_15_19x2x1,u18_15_19x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_19x2x0,List.forall_mem_cons.mpr ⟨end18_15_19x2x1,List.forall_mem_cons.mpr ⟨end18_15_19x2x2,(by simp)⟩⟩⟩
  theorem end18_15_19 : Remainder graph18_15.1 s18_15_19 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 s18_15_19 [x13] = [u18_15_19x0,u18_15_19x1,u18_15_19x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_19x0,List.forall_mem_cons.mpr ⟨end18_15_19x1,List.forall_mem_cons.mpr ⟨end18_15_19x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_20x0x0 : Remainder graph18_15.1 u18_15_20x0x0 18 reps18_15 :=
    close reps18_15 [x37,x14,x17,x19,x22,x25,x27,x34,x44,x40,x41,x46,x47,x48,x49,x59,x64,x56,x58,x60,x63] [941379612863789439016897463451680, 784486951495851761087964455927838, 784486951495851761087964455927898, 91373938119511694209210500661354, 162661880099639099346172210741354, 941379612863789439016897463451679, 870091670883661527348642540699738, 870091670883661527348642540699732, 870091670883661527348642540699737, 870091670883661527348642540699733, 870091670883661527348642540699678, 941379612863789439016897463451678, 784486951495851761087964455927892, 870091670883661527348642540699679] sub18_15 (by decide +kernel)
  private theorem end18_15_20x0x1 : Remainder graph18_15.1 u18_15_20x0x1 18 reps18_15 :=
    close reps18_15 [x37,x14,x15,x17,x22,x23,x31,x44,x39,x40,x41,x55,x59,x45,x46,x48,x51,x52,x53,x56,x60] [870091670883661527348642540699752, 870091670883661527348642540699751, 870091670883661527348642540699746, 870091670883661527348642540699747, 941379612863789439016897463451685, 941379612863789439016897463451688] sub18_15 (by decide +kernel)
  private theorem end18_15_20x0 : Remainder graph18_15.1 u18_15_20x0 18 reps18_15 := by
    apply split_at [x21]
    have h : ends graph18_15.1 u18_15_20x0 [x21] = [u18_15_20x0x0,u18_15_20x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_20x0x0,List.forall_mem_cons.mpr ⟨end18_15_20x0x1,(by simp)⟩⟩
  private theorem end18_15_20x1x0 : Remainder graph18_15.1 u18_15_20x1x0 18 reps18_15 :=
    close reps18_15 [x17,x21,x22,x23,x24,x25,x30,x37,x32,x34,x44,x40,x41,x45,x46,x47,x48,x55,x51,x52,x53,x56,x57] [870091670883661527348642540699700, 870091670883661527348642540699703, 870091670883661527348642540699702, 870091670883661527348642540699701, 870091670883661527348642540699707, 870091670883661527348642540699706, 870091670883661527348642540699704, 870091670883661527348642540699705] sub18_15 (by decide +kernel)
  private theorem end18_15_20x1x1 : Remainder graph18_15.1 u18_15_20x1x1 18 reps18_15 :=
    close reps18_15 [x14,x21,x22,x23,x24,x25,x30,x37,x31,x32,x41,x44,x47,x52,x56,x60,x55,x59,x64,x46,x57] [941379612863789439016897463451676, 941379612863789439016897463451677, 784486951495851761087964455927896, 941379612863789439016897463451681] sub18_15 (by decide +kernel)
  private theorem end18_15_20x1x2 : Remainder graph18_15.1 u18_15_20x1x2 18 reps18_15 :=
    close reps18_15 [x14,x21,x22,x23,x24,x25,x30,x37,x31,x32,x44,x40,x41,x65,x49,x54,x58,x61,x55,x59,x45,x46,x51,x52,x56] [784486951495851761087964455927900, 784486951495851761087964455927899, 784486951495851761087964455927894, 784486951495851761087964455927895, 81829419847723537881948452978776, 81829419847723537881948452978771, 941379612863789439016897463451683, 941379612863789439016897463451682] sub18_15 (by decide +kernel)
  private theorem end18_15_20x1 : Remainder graph18_15.1 u18_15_20x1 18 reps18_15 := by
    apply split_at [x12]
    have h : ends graph18_15.1 u18_15_20x1 [x12] = [u18_15_20x1x0,u18_15_20x1x1,u18_15_20x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_20x1x0,List.forall_mem_cons.mpr ⟨end18_15_20x1x1,List.forall_mem_cons.mpr ⟨end18_15_20x1x2,(by simp)⟩⟩⟩
  private theorem end18_15_20x2x0 : Remainder graph18_15.1 u18_15_20x2x0 18 reps18_15 :=
    close reps18_15 [x19,x21,x22,x23,x25,x27,x30,x34,x37,x44,x40,x42,x47,x46,x48,x49,x56,x60,x59,x64] [789259210631745965884418782937150, 789259210631745965884418782937148, 789259210631745965884418782937142, 789259210631745965884418782937159, 789259210631745965884418782937170, 789259210631745965884418782937166] sub18_15 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_20x2x1 : Remainder graph18_15.1 u18_15_20x2x1 18 reps18_15 :=
    close reps18_15 [x14,x21,x22,x23,x24,x25,x30,x34,x37,x44,x39,x40,x52,x56,x60,x55,x59] [] sub18_15 (by decide +kernel)
  private theorem end18_15_20x2x2 : Remainder graph18_15.1 u18_15_20x2x2 18 reps18_15 :=
    close reps18_15 [x14,x21,x22,x23,x25,x27,x30,x34,x37,x44,x40,x42,x61,x56,x60,x65,x49,x59,x64] [860547152611873371021380493017116, 81829419847723537881948452978770, 81829419847723537881948452978759, 941379612863789439016897463451684, 941379612863789439016897463451686, 941379612863789439016897463451687] sub18_15 (by decide +kernel)
  private theorem end18_15_20x2 : Remainder graph18_15.1 u18_15_20x2 18 reps18_15 := by
    apply split_at [x12]
    have h : ends graph18_15.1 u18_15_20x2 [x12] = [u18_15_20x2x0,u18_15_20x2x1,u18_15_20x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_20x2x0,List.forall_mem_cons.mpr ⟨end18_15_20x2x1,List.forall_mem_cons.mpr ⟨end18_15_20x2x2,(by simp)⟩⟩⟩
  theorem end18_15_20 : Remainder graph18_15.1 s18_15_20 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 s18_15_20 [x13] = [u18_15_20x0,u18_15_20x1,u18_15_20x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_20x0,List.forall_mem_cons.mpr ⟨end18_15_20x1,List.forall_mem_cons.mpr ⟨end18_15_20x2,(by simp)⟩⟩⟩
  private theorem end18_15_21x0x0 : Remainder graph18_15.1 u18_15_21x0x0 18 reps18_15 :=
    close reps18_15 [x17,x21,x22,x23,x24,x25,x31,x37,x33,x44,x39,x40,x41,x45,x46,x48,x55,x62,x64,x51,x52,x56,x57] [941379612863789439016897463451702, 941379612863789439016897463451710, 941379612863789439016897463451708, 941379612863789439016897463451719, 941379612863789439016897463451726, 941379612863789439016897463451730] sub18_15 (by decide +kernel)
  private theorem end18_15_21x0x1 : Remainder graph18_15.1 u18_15_21x0x1 18 reps18_15 :=
    close reps18_15 [x19,x21,x22,x23,x25,x27,x31,x37,x33,x41,x44,x40,x42,x46,x48,x49,x62,x56,x60,x64,x57] [941379612863789439016897463451703, 941379612863789439016897463451700, 941379612863789439016897463451709, 941379612863789439016897463451724, 941379612863789439016897463451728, 941379612863789439016897463451727, 941379612863789439016897463451729, 941379612863789439016897463451731] sub18_15 (by decide +kernel)
  private theorem end18_15_21x0x2 : Remainder graph18_15.1 u18_15_21x0x2 18 reps18_15 :=
    close reps18_15 [x17,x21,x22,x23,x25,x27,x31,x37,x33,x44,x40,x41,x42,x49,x46,x48,x65,x58,x61,x57] [941379612863789439016897463451701, 941379612863789439016897463451711, 167434139235533304142626537750597, 941379612863789439016897463451725] sub18_15 (by decide +kernel)
  private theorem end18_15_21x0 : Remainder graph18_15.1 u18_15_21x0 18 reps18_15 := by
    apply split_at [x12]
    have h : ends graph18_15.1 u18_15_21x0 [x12] = [u18_15_21x0x0,u18_15_21x0x1,u18_15_21x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_21x0x0,List.forall_mem_cons.mpr ⟨end18_15_21x0x1,List.forall_mem_cons.mpr ⟨end18_15_21x0x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_15_21x1 : Remainder graph18_15.1 u18_15_21x1 18 reps18_15 :=
    close reps18_15 [x14,x12,x17,x22,x21,x23,x24,x25,x44,x38,x40,x37,x55,x62,x64,x31,x32,x33,x34,x45,x46,x48,x51,x52,x56,x60] [941379612863789439016897463451720, 870091670883661527348642540699723, 941379612863789439016897463451722, 941379612863789439016897463451723, 941379612863789439016897463451712, 162661880099639099346172210741316] sub18_15 (by decide +kernel)
  private theorem end18_15_21x2x0 : Remainder graph18_15.1 u18_15_21x2x0 18 reps18_15 :=
    close reps18_15 [x37,x12,x14,x15,x22,x38,x40,x62,x64,x21,x23,x24,x25,x34,x52,x56,x60,x31,x32,x33,x45,x46,x48,x51,x57] [941379612863789439016897463451716, 162661880099639099346172210741312, 941379612863789439016897463451717, 784486951495851761087964455927880, 789259210631745965884418782937161, 941379612863789439016897463451715, 941379612863789439016897463451718] sub18_15 (by decide +kernel)
  private theorem end18_15_21x2x1 : Remainder graph18_15.1 u18_15_21x2x1 18 reps18_15 :=
    close reps18_15 [x12,x14,x19,x22,x38,x40,x62,x37,x65,x27,x21,x60,x34,x56,x61,x48,x57,x31,x33,x46,x58] [860547152611873371021380493017160, 941379612863789439016897463451721, 941379612863789439016897463451705, 941379612863789439016897463451704, 941379612863789439016897463451714, 941379612863789439016897463451713, 860547152611873371021380493017162, 941379612863789439016897463451706, 941379612863789439016897463451707] sub18_15 (by decide +kernel)
  private theorem end18_15_21x2 : Remainder graph18_15.1 u18_15_21x2 18 reps18_15 := by
    apply split_at [x44]
    have h : ends graph18_15.1 u18_15_21x2 [x44] = [u18_15_21x2x0,u18_15_21x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_21x2x0,List.forall_mem_cons.mpr ⟨end18_15_21x2x1,(by simp)⟩⟩
  theorem end18_15_21 : Remainder graph18_15.1 s18_15_21 18 reps18_15 := by
    apply split_at [x13]
    have h : ends graph18_15.1 s18_15_21 [x13] = [u18_15_21x0,u18_15_21x1,u18_15_21x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_15_21x0,List.forall_mem_cons.mpr ⟨end18_15_21x1,List.forall_mem_cons.mpr ⟨end18_15_21x2,(by simp)⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxHeartbeats 4000000 in
private theorem joined18_15_0 : Remainder graph18_15.1 s18_15_22 18 reps18_15 := by
  apply branch18_15_0
  unfold kids18_15_0
  exact List.forall_mem_cons.mpr ⟨end18_15_0,List.forall_mem_cons.mpr ⟨end18_15_1,List.forall_mem_cons.mpr ⟨end18_15_2,List.forall_mem_cons.mpr ⟨end18_15_3,List.forall_mem_cons.mpr ⟨end18_15_4,List.forall_mem_cons.mpr ⟨end18_15_5,List.forall_mem_cons.mpr ⟨end18_15_6,List.forall_mem_cons.mpr ⟨end18_15_7,List.forall_mem_cons.mpr ⟨end18_15_8,List.forall_mem_cons.mpr ⟨end18_15_9,List.forall_mem_cons.mpr ⟨end18_15_10,List.forall_mem_cons.mpr ⟨end18_15_11,List.forall_mem_cons.mpr ⟨end18_15_12,List.forall_mem_cons.mpr ⟨end18_15_13,List.forall_mem_cons.mpr ⟨end18_15_14,List.forall_mem_cons.mpr ⟨end18_15_15,List.forall_mem_cons.mpr ⟨end18_15_16,List.forall_mem_cons.mpr ⟨end18_15_17,List.forall_mem_cons.mpr ⟨end18_15_18,List.forall_mem_cons.mpr ⟨end18_15_19,List.forall_mem_cons.mpr ⟨end18_15_20,List.forall_mem_cons.mpr ⟨end18_15_21,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem checked18_15 : Pack.Checked graph18_15.1 18 reps18_15 :=
  Orchard.Stage.finish joined18_15_0
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases18_15 : List Nat := [0x89b79a6ab67858a46937b34525924723615614813a05704b038012,0x78968b67a59a49b4583ab35734626924718a15612307b038025014,0x89b79a6ab57846845936735a34b26924718a15612307b038025014,0x78a68967b59a49b4563ab35834727923616a14812508b057024013,0x89a7ab69b56846745937835a34b27923616a14812508b057024013,0x78a68967b59a49b4573ab35634827924616a15812308b037025014,0x89a7ab69b56747845936835a34b27924616a15812308b037025014]
def set18_15_0 : List Pair := (Classify.Pack.Term.reps18_15.drop 0).zip [.a 0xb0438a1537925468071472645f6130f42300123512350 0x60850000 7 [0x1030a020ec206420a410e810682030100830409568,0x1410d81090104036ab,0x200040179b,0x14108c1040289a],.a 0xb0437a1538925468071472645f6130f42300123512350 0x20850000 1 [0x8000016ab],.s 0x1050700060102020a03110211035001c2053a00200056004c00d80472003001100609,.s 0x40517010302000241065000100148092809120c44004e010c00360012010e0604,.s 0x10002000000030300000000010100000601a40026002a0030018c006201120000010d,.s 0x1008001800820043010100000501210010000006000a0812091c0006185001500201,.a 0xb0437a1538925468071672456f6230f41300123512350 0x41030000 2 [0x20834089000982160416102c10c07458,0x40848104026ab,0x141000179a,0x4084c1040289b],.s 0x4050d000a0009024b0001016300230500140000d8010a0072009e0072082200020600]
def set18_15_8 : List Pair := (Classify.Pack.Term.reps18_15.drop 8).zip [.s 0x10040012050300820804000600e02100020009de0014054203000006005003100301,.s 0x20002601330023300a0001000603600842061400d8090604cc014200720228010a0202,.a 0xb0437a1358925468071672456f6230f45100123512350 0x8085012a 3 [0x40843041284118204046ab,0x14104d041302134204a08040c238609c2000879a,0x58211c009c00300412841182040689b],.s 0x100100011010002c302030900010809060306002c02a2003e00280070003004140308,.s 0x400002200240206000000021042012b0106020a00f20006020609001124004801060203,.s 0x2a0121000300030003100600020142110608b80020022e000c113212180104030a,.a 0xb0438a1357925468051461523f5340f47200123712370 0xa0830125 1 [0x1420d3082a410b70411400890433c10070015420409678,0x400348009c001300000479b,0x50412c1000289a],.s 0x50100900452209010811004308200210b00000061a4085010020206106a0048606c0206]
def set18_15_16 : List Pair := (Classify.Pack.Term.reps18_15.drop 16).zip [.s 0x110000010100060000000502410000000405061212018200941004022804040109,.s 0x10080013010300820000000203012106100001de001401c0010c080a104800ca0301,.s 0xa0812000300060041000603620042121405de0b00118e0104084a020000000300,.k,.a 0xb0438a1836927488075673546f6120451230132513250 0x60040786 5 [0x143024201810280000459a,0x10501c300c2000369b,0x146018402030145008200057ab],.s 0x40004041c008d0009081a085a002800d0040200b80000051400060264097802200012,.s 0x100080000020400040042000405000136030204220005006002400061121008360598,.a 0xb043aa156892456612344815780735f72300132513250 0x20060134 1 [0xc0000179a]]
def set18_15_24 : List Pair := (Classify.Pack.Term.reps18_15.drop 24).zip [.a 0xb043aa156892546612355807481437f42300132713270 0x120000000 44 [0x754401d40c0e1c202d004050c0000567b,0xea0c0754201ea0408040000479a,0x2230c0c9820397040ba80000489b],.s 0x1000000240045000904001000100a04c204000082020000a1011a006c0121018c021c,.s 0x1002c002800001003002900081108049a040202220204106100120065180103b406d7,.s 0x50000040401090001000b0050002004000000020200040871021000050048001e0047,.s 0x500290488008110080182092011610500080001000082007800120a56080a400e0201,.s 0x500002b04030108040b01c2014311430506048001fa01b2045a21b01142049a01560600,.s 0xc000104000900001001e1002100210000010000020000050a00de0614002811180303,.s 0x103110093000000010110090100030d0a0948001400c6006a00ca0c1201a040080605]
def set18_15_32 : List Pair := (Classify.Pack.Term.reps18_15.drop 32).zip [.s 0x1e001b06930342065303400841064100e2096a00260000013a00de0000088200020301,.a 0xb0734a1358925468041672456f6230f45100123512350 0x2003012a 1 [0x800001378,0xc004016ab],.a 0xb0734a1358924568041672546f6230f45100123512350 0x40850127 1 [0x18414043a084c10404378,0xc104016ab,0x18405043808541000479a,0x10204003a00500000489b],.s 0x11000612030590002300070027020201420090029601a0001c10240006020a104c0602,.s 0xa00210025100a0043000201021004150608e0040001a8080a1106042800540005,.s 0x8001400090402022300100042030a0c0020ae08000508000400441410014a0501,.s 0x4000230125220300000103000701090106010a0172001600ac0990309002a2010e0303,.s 0x440020022021050000000400050220000200880b000000030228183056000003020106]
def set18_15_40 : List Pair := (Classify.Pack.Term.reps18_15.drop 40).zip [.s 0x240000011121010001020200002120000a0900000c002201a0200c00060028004c0300,.s 0x24000b0081220400140225092601660060060206f9218808100d0c0a100a19053c48c1,.s 0x1b0015008408100a6501020506247a040004d809890a180d1c0040028100181a86,.s 0x400010018018908800c08040c01a004800000000000180a1000000a9000b100120042,.s 0x120000020900011000000a011200000002007102091200001c00000418092c0402,.s 0x5008000040084000001001820004800200001000112010000007a0a100009003810ce,.s 0xc00411224004400120560000a060020c80c430cb918000010012a0000010028040004,.s 0x1051b050c010400140945010c114608881000226300e50649005a000002b901100746]
def set18_15_48 : List Pair := (Classify.Pack.Term.reps18_15.drop 48).zip [.k,.k,.s 0x140884001800c0080c00c4100008a306000800080002110001148202c002010016,.s 0x208080801080205000c0040004600242a0124a30a2200020481096800d002c00000019f,.s 0x20000a009111010a0009800000000018840802000e0006257001500c000962000e0108,.a 0xb083aa1856924588374670526f6130514230123412340 0xa0040576 6 [0x980000147b,0x401000169b,0x24300c080c01000379a],.s 0x3000411100008203031020000006030024080000160042012001480c0a008209960103,.s 0x4040000051101c10112082000a002400c06001220040a44044000120c5a009001820002]
def set18_15_56 : List Pair := (Classify.Pack.Term.reps18_15.drop 56).zip [.s 0xa022202400000102010c0000a03c10022282200ea060000100000065a009200980008,.a 0xb083aa1856925488356770523f5140613240123412340 0x40040578 1 [0x30c08080c0000347b,0x4080c0000279a],.a 0xb083aa185992478835467052361325f51400123412340 0x80040129 28 [0x91006060502000347b,0x1c080b0201c0000367a,0xc18041002040081000469b],.s 0x203280263110200020020000a02c02056092201e2124201200148060a00e8008e0002,.s 0x500140011008200210420000003e20600000a00160a14016411120c0a008208920102,.a 0xb083aa16599264881356f673070524514230123412340 0x60000128 44 [0x182010101c0000346b,0x18103c0000279b],.a 0xb0836a16379274881367f7051f6240514230123412340 0x4a0010128 145991409024 [0x4f7e8764104048bfe95bd00003550d9311006035a1f66e001444742912704505f652a33c214323f7fd1a0460401dd9080218034b196500470563786eb401c02af8c9ac0872ded412a100101e4cf12e50440439bd4a4c210f3b2a85840032ae11c48b410c376296a21083073250c944008ebb19fc520421486697b502096bd07fce900111993064b81041aecc2c5a0810389b7ac1c2001847b,0xce0d23a18118cae3b7949045082b01f93c11027117e7f00435b720b3bc81086a12079430411a62ec0ddc100822095edf0040bc8bba41c00cc6cce75b60024aa394fbf80068fe372ffd00011d9da5ce00181d9f9130c0050456217ae801c00d497d6f009064813cf6c02003486c94304b0202c700a01280cfc36d230490a372395a812012c70c02b04701087a56c822c0076c5b6908a0479a6778022427a89a755088045b0fddf821c3d4fdc58308619464782d821400ef225b304c0078c91c0c028012bb545d00b005ee2ef54230007f0462804d0013193d3423400fe08c5000c08a444f16c2103599de6240830b01b9ea5c2081b3b3359f08102c072696820029569,0x3454e4cc50c303d2b40f8c3085a79b29bd0850b85605ab82102fa69dedf082030092c5ac2041834a987a0462e55b66558114f3f28a6da044757ec5239410805a8d559f0411d863d1ee81011d8c5d157043120d4438080056ce3cd9080000f98861e9c0145670aa0ec003605bbeda40008109e8a1e2083015efe7b200186dcdcc96100402f12c8f6801c272e9d1ae0880326f2d1ec21c031610e2604a03426de7401246484ef11d047005cc5b8a402802156994d00900afccc5340200c809b8050c802775db1c031c007e6474f08a01076cd14c22412a872389086000b0b77ac12c046128d8704800379b3af842004872386010700fbd27b5c3280088192ae0c902afc4558031804645ad3108b00027cdf381300028abf0e00b00851569b4424017b8bbd40cb003f21d6b0230007f0462904d001fc118a0030004c64f4d10a0013193d30330004c64f4c08d02020afe884181e8c201c00c500bdf950544140f7f35f000c403074a04fc410016b523b51030064a2a15840804b79f9020c1025bcfc8142003e58a,0x1f8f1206c10036c6ac91500001472f736411402a65d9de085001c077e2c118014f60a6c0050071fc2c84218007f046280470013193d3421c00fe08c5000600993de9d811001e0c5e8208400a53578d401004a7a97f80430189d9848020c0514ef64900304aac98608108091f4b5350820143999ee40080e156190504100bf77302c20408d01b87c0010064a2a158200179ab],.s 0x104020e0112050102100812005307400286113004500ac00426114400d800a804860108]
def set18_15_64 : List Pair := (Classify.Pack.Term.reps18_15.drop 64).zip [.s 0x18008500110a20000200000900080604840000052404060c000900019c0303,.s 0x2a002402230804002201c0010200630206008201e4128211080c12149a01f001180100,.a 0xb083aa165892548813677052362435f51400123412340 0xa0040000 41 [0x30c09c1012080600000447b,0x7040880000269b,0x3040300000279a],.s 0x10012208060083042200811b42200a200009a600ce1290010c04060cc0016820320008,.s 0xc09020006028500630240084301420300003609da0006016605d6081800d000820308,.s 0x1400210206008000101001044141480206000a09201214014200920812002a059a010a,.a 0xb0836a135692567681248354770523f51400123412340 0x1c0060000 220 [0xf260800b240000249b,0x4028a02dc7100af5e180e1bc200047ab,0x301a180c49c2000289a],.s 0x10e021108130500016002600103006100c0010a04580a36101241cc06ca09d8010e0101]
def set18_15_72 : List Pair := (Classify.Pack.Term.reps18_15.drop 72).zip [.s 0x120042111103e109220000002204c21406100200f40a42001000400a00001209020006,.s 0x50300000203000506010100008201230384010021e4005001ae0414000a019a20ae0403,.s 0x20002100031208000900c2002212c10400011208cc060004b8010a06000860010e0103,.a 0xb083aa165892568814377052462345f51300123412340 0x20020000 1 [0xc0000167b],.s 0x20010902890002000a00e2100100031406088201320406084241ca009a00e200180003,.s 0x4024a01881502020b10c8102001a104800982113004060cf4401202d800f801840108,.s 0x1020204900102120300031020018200840880011e080600f2491002d2095a01040006,.s 0x2000000000002020000000101000601a00022000000120100000a00b2018e0101]
def set18_15_80 : List Pair := (Classify.Pack.Term.reps18_15.drop 80).zip [.s 0x2000210083028008020121000302011424008201500100000000de184800e801820200,.s 0x2000000000002020000000200000600b20022000001000100000a00b200960100,.s 0xa03210205000b020801c31202000010e40012015601280524090c000a04ea00800308,.s 0x42000440060002020201004200011311c0008201540126000a09000012007801820602,.s 0x200012031100a1091018200000000014480802000e0044155201060c0009a2000e0108,.a 0xb083aa1857925488375670426f6130451230123512350 0x40080476 1 [0x8200c3000246b,0xc0000169a,0xc2000179b],.s 0x110020001100821801220b00000201140a0818002c280604e6004e080009b2001a0002,.a 0xb0837a15389264581456f613070425f42300123512350 0x40850000 2 [0x600580040246b,0x101000167a,0x800401789]]
def set18_15_88 : List Pair := (Classify.Pack.Term.reps18_15.drop 88).zip [.a 0xb0837a13589264581436f615070425f42300123512350 0x20830000 1 [0x304180040246b,0xc1000167a,0x30418004029ab],.s 0x2200090281110208000383000103021028087a00120022213801980c420820004c010c,.s 0x5050000011200000410098100a003810c0a001220040060041200120644000001120001,.a 0xb083aa156892658814377042561345f42300123512350 0xa0060126 46 [0xc080681000249b,0x342016040a40000379a],.a 0xb0837a153892658814677042561345f42300123512350 0x140060000 94 [0x7a0300d60402e304030e2004c80000549b,0x61820114c300026ab,0x1061013241000279a],.s 0x5030042040a02890402022111410a4200d2051820a800560c4401001844051208040200,.s 0x20000000921100080400000001000201000018000004240380100600a80310010b,.s 0x20002100030009120801c0002210c00104040008ca060004780110060009b0001e0208]
def set18_15_96 : List Pair := (Classify.Pack.Term.reps18_15.drop 96).zip [.s 0x200503120a12080180002200810900040609ee000a0018000a060008a001100201,.s 0x1405040011038b0a000001004100420802040600a60030480a001200000032000a0009,.s 0x621024212130041140600860140004420a200c20a06014a21640006018a004a010d,.s 0x1200120220100000300000000603c11806003600ec0a00001000001214009200080008,.s 0x19000110011011220000004008118000200000200360016000c2242210800040008,.s 0x1400000212001300200004000401212806022400260000001820000006012a005c0008,.s 0x1000005010804010003001100410000041000020330000a21b20044051a000a040d,.s 0x1203220341112111c10000000603c12806002e00ec0a66004000500a00000200080008]
def set18_15_104 : List Pair := (Classify.Pack.Term.reps18_15.drop 104).zip [.a 0xb083aa1857924588346770423f4510613250123512350 0xa004012a 2 [0x3450271007c300a080401000546b,0x61401040090c0082000469a,0x4820120404c0000379b],.s 0x804020201000400000046000403820106218848c0040002a60a0000d4008803460302,.s 0x30002100061061108b0205500101010116040c09044012008c0a92101204a2025c020d,.s 0x500050004000400040000007a0001040000010001007c0001020001b800c5,.k,.k,.s 0x1501110000003010000000003000002102000080060002009080000096811300805,.s 0xc0511006209100414041200600808000220110a44105004000001001900b6108a]
def set18_15_112 : List Pair := (Classify.Pack.Term.reps18_15.drop 112).zip [.s 0x5010330005000801400110008800a402804082222000260020914100080086001021197,.s 0x1400050581000500000804004000f409000801020502600558008000010002119f,.s 0x20011018100000105080409000082080302350005005804780a10013800040298,.s 0x5020c040a0208018000100020080a0083103000010400086400490088219c00d7,.s 0x280161108a080c11e1110204240120020200700504005100160a5000310028114c,.s 0x240411000910050014002001840caa1400000108010694094802080cd8090a09d8,.s 0x40018008904090818010400120830040000400100041401060a0900f808960801,.s 0x110000000400040004000400620a0102000a01020004640001000100bc03df]
def set18_15_120 : List Pair := (Classify.Pack.Term.reps18_15.drop 120).zip [.s 0x220028000c10000061140a00080802040000c006000800010000010021039e0292,.s 0x82002411240004030010060106007a08004098082008100504008400300904084f,.s 0x5000018000509950c14030100840122246a0a00061100480039041000000a1108000809,.s 0x40a000c000800c5000a00a6000002000ac905000000010200000aa901000001,.s 0x103000c00080140000a012000000200005805000618000400000038000c0008,.s 0x40404040800010108000d0120002408d00203220100000618012c00d002b0000e0a91,.s 0x3004a0104100800a0000200240106120200f001290008011000540a09002001c0,.s 0x4200532114036403140024000603020074052204f800501238141024000010050c061c]
def set18_15_128 : List Pair := (Classify.Pack.Term.reps18_15.drop 128).zip [.s 0x1201c0210002e5200000c424020c020002090014c90c400030010c24402009000800d7,.a 0xb083aa165792645635788153470423f41200132513250 0x20060256 1 [0xc0000146b,0x81000179b],.s 0x240030000302800a04012412041104016024830c2830080001241200040021092603c7,.s 0x10200000901050284000804040502010c0582042102310028001800d00831000a078f,.s 0x90044020000241000054200080a0a009a102104100c0100100a7200400021111000c1,.s 0x14009100010c000880000004400908000224080004247901060c100100002c02c2,.s 0x2000240021000500051404000c00a4004c01000401120500790058000008a10100101f,.s 0x1000000011012000450c08114400000100040106040270000e00000038010a134c]
def set18_15_136 : List Pair := (Classify.Pack.Term.reps18_15.drop 136).zip [.s 0xc0400048408000461001800a200aa020002100600010001020a4400a900040205,.s 0x2400681008040810811110044000000002240800040840010000540909002610d0,.s 0x104020208000400000046050c000c0a82098148c006050260214000d4008802020700,.s 0x28400861012008200000c020030022208a00000000112001840002106040089,.s 0x50000040000040004000001580000040100010201015200040005000a00c6,.s 0x402100084041201901002102008e0080a008300210000000121140ad5001406b40081,.s 0x104040208000001020003010600040a900981001200040271241600d101100390094c,.s 0x900000004000001004100400010841000000010800001900010089088100980185]
def set18_15_144 : List Pair := (Classify.Pack.Term.reps18_15.drop 144).zip [.a 0xb0834a1836927488375670546f6120513240142314230 0x20040576 1 [0xc0000159a,0x81000169b],.s 0x7004403c5120112000126020820a0001904e10021003318141229000902f808900509,.s 0x80000000900010312006402000005100004240201002100050051000800f10908108f,.s 0x404300074008910040846082002a020980800021404004240040412c10970099c119c,.a 0xb0836a135692567612848153770524f53400142314230 0x40060000 2 [0xc3000149b,0x8000017ab,0x20203000618102000489a],.s 0x2400c511000005050000001010006100100000000102482048000400820c0000041001,.a 0xb0834a1836927488356770345f3120615240142514250 0x40060378 2 [0x106030404100c0000459a,0x810101000269b],.s 0x4a00420006240c0304204803490001102804d50018000906500458220202d800090696]
def set18_15_152 : List Pair := (Classify.Pack.Term.reps18_15.drop 152).zip [.a 0xb083aa1657927567038481536f6240312450142514250 0xa0020000 2 [0x381004000c02000349b,0x801000167b,0x500000189a],.k,.a 0xb083aa165792745703868153462435f31200142514250 0x40080146 3 [0x100000147b,0xc2000169b,0x620103000289a],.k,.s 0x2010a020e000502080114000105600a0800d1189003090031015e005002d100080212,.a 0xb0834a1635924578153670326f6450f31200142514250 0x40050258 2 [0x4101410002478,0x81000169b,0xc000017ab,0x81000189a],.a 0xb083aa18599274883657f703161245351420142514250 0x80020379 20 [0x441000147b,0x641000167a,0x300000169b],.a 0xb083aa156792745703858134661235f34200142514250 0x60060146 1 [0x240000147b,0x181000169b,0x18200c100c0000389a]]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_15_0 : good 18 openCases18_15 set18_15_0 = true := by decide +kernel
  private theorem pass18_15_8 : good 18 openCases18_15 set18_15_8 = true := by decide +kernel
  private theorem pass18_15_16 : good 18 openCases18_15 set18_15_16 = true := by decide +kernel
  private theorem pass18_15_24 : good 18 openCases18_15 set18_15_24 = true := by decide +kernel
  private theorem pass18_15_32 : good 18 openCases18_15 set18_15_32 = true := by decide +kernel
  private theorem pass18_15_40 : good 18 openCases18_15 set18_15_40 = true := by decide +kernel
  private theorem pass18_15_48 : good 18 openCases18_15 set18_15_48 = true := by decide +kernel
  private theorem pass18_15_56 : good 18 openCases18_15 set18_15_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_15_64 : good 18 openCases18_15 set18_15_64 = true := by decide +kernel
  private theorem pass18_15_72 : good 18 openCases18_15 set18_15_72 = true := by decide +kernel
  private theorem pass18_15_80 : good 18 openCases18_15 set18_15_80 = true := by decide +kernel
  private theorem pass18_15_88 : good 18 openCases18_15 set18_15_88 = true := by decide +kernel
  private theorem pass18_15_96 : good 18 openCases18_15 set18_15_96 = true := by decide +kernel
  private theorem pass18_15_104 : good 18 openCases18_15 set18_15_104 = true := by decide +kernel
  private theorem pass18_15_112 : good 18 openCases18_15 set18_15_112 = true := by decide +kernel
  private theorem pass18_15_120 : good 18 openCases18_15 set18_15_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_15_128 : good 18 openCases18_15 set18_15_128 = true := by decide +kernel
  private theorem pass18_15_136 : good 18 openCases18_15 set18_15_136 = true := by decide +kernel
  private theorem pass18_15_144 : good 18 openCases18_15 set18_15_144 = true := by decide +kernel
  private theorem pass18_15_152 : good 18 openCases18_15 set18_15_152 = true := by decide +kernel
end
def table18_15 := set18_15_0 ++ set18_15_8 ++ set18_15_16 ++ set18_15_24 ++ set18_15_32 ++ set18_15_40 ++ set18_15_48 ++ set18_15_56 ++ set18_15_64 ++ set18_15_72 ++ set18_15_80 ++ set18_15_88 ++ set18_15_96 ++ set18_15_104 ++ set18_15_112 ++ set18_15_120 ++ set18_15_128 ++ set18_15_136 ++ set18_15_144 ++ set18_15_152
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_15 : Eliminate 18 Classify.Pack.Term.reps18_15 openCases18_15 := by
  exact Audit.Short.finish table18_15 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_15_0 pass18_15_8) pass18_15_16) pass18_15_24) pass18_15_32) pass18_15_40) pass18_15_48) pass18_15_56) pass18_15_64) pass18_15_72) pass18_15_80) pass18_15_88) pass18_15_96) pass18_15_104) pass18_15_112) pass18_15_120) pass18_15_128) pass18_15_136) pass18_15_144) pass18_15_152) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_15 : List Nat := [0x89b79a6ab67858a46937b34525924723615614813a05704b038012,0x78968b67a59a49b4583ab35734626924718a15612307b038025014,0x89b79a6ab57846845936735a34b26924718a15612307b038025014,0x78a68967b59a49b4563ab35834727923616a14812508b057024013,0x89a7ab69b56846745937835a34b27923616a14812508b057024013]
theorem final18_15 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_15 retained18_15 :=
  finish18 _ _ _ screened18_15 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_16 : Certificate := ([(0,6),(0,9),(0,11),(1,7),(1,10),(1,11),(2,8),(2,10),(2,11),(3,9),(4,9),(5,10)],[9,0,6,10,5,11,1,2,7,8,3,4],1084580,4)
end Orchard.Orbit
namespace Orchard.Stage
def s18_16_0 : List Triple := Classify.Keys.row 7 0x1802703a0454ab69a78a
def s18_16_1 : List Triple := Classify.Keys.row 7 0x1802703a0454ab68a79a
def s18_16_2 : List Triple := Classify.Keys.row 7 0x1802703a04548a6ab79a
def s18_16_3 : List Triple := Classify.Keys.row 7 0x1802703a04548a69a7ab
def s18_16_4 : List Triple := Classify.Keys.row 7 0x1802703a04548a67a9ab
def s18_16_5 : List Triple := Classify.Keys.row 7 0x1802703a04546a7ab89a
def s18_16_6 : List Triple := Classify.Keys.row 7 0x1802703a04546a78a9ab
def s18_16_7 : List Triple := Classify.Keys.row 4 0x1802503a047
def s18_16_8 : List Triple := Classify.Keys.row 7 0x1802503407a129136145
def s18_16_9 : List Triple := Classify.Keys.row 7 0x1802503407a124136159
def s18_16_10 : List Triple := Classify.Keys.row 7 0x1802503407a124135169
def s18_16_11 : List Triple := Classify.Keys.row 4 0x1802403a057
def s18_16_12 : List Triple := Classify.Keys.row 4 0x1802403507a
def s18_16_13 : List Triple := Classify.Keys.row 4 0x1502403a078
def s18_16_14 : List Triple := Classify.Keys.row 4 0x1502403807a
def s18_16_15 : List Triple := Classify.Keys.row 4 0x1502403708a
def s18_16_16 : List Triple := Classify.Keys.row 4 0x1402305807a
def s18_16_17 : List Triple := Classify.Keys.row 4 0x1203a048057
def s18_16_18 : List Triple := Classify.Keys.row 7 0x1203a0450784ab68a79a
def s18_16_19 : List Triple := Classify.Keys.row 7 0x1203a04507848a6ab79a
def s18_16_20 : List Triple := Classify.Keys.row 7 0x1203a04507848a69a7ab
def s18_16_21 : List Triple := Classify.Keys.row 7 0x1203a04507848a67a9ab
def s18_16_22 : List Triple := Classify.Keys.row 7 0x1203a04507846a7ab89a
def s18_16_23 : List Triple := Classify.Keys.row 4 0x1203804507a
def s18_16_24 : List Triple := Classify.Keys.row 7 0x1203405807a138146159
def s18_16_25 : List Triple := Classify.Keys.row 7 0x1203405807a138145169
def s18_16_26 : List Triple := Classify.Keys.row 7 0x1203405807a136145189
def s18_16_27 : List Triple := Classify.Keys.row 4 0x1802703a045
def s18_16_28 : List Triple := Classify.Keys.row 4 0x1802503407a
def s18_16_29 : List Triple := Classify.Keys.row 4 0x1203a045078
def s18_16_30 : List Triple := Classify.Keys.row 4 0x1203405807a
def s18_16_31 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_16_0 : List (List Triple) := [s18_16_0,s18_16_1,s18_16_2,s18_16_3,s18_16_4,s18_16_5,s18_16_6]
private def maps18_16_0 : List Nat := [946133302897987305133188422565894,946133302897987305133188422565893,946151871999683390547705184124933,946133302897987305133188422565892,946133302897987305133188422565891,946133302897987305133188422565890,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946133302897987305133188422565889,946151871999683390547705184124929,946133302897987305133188422565888]
def kids18_16_1 : List (List Triple) := [s18_16_8,s18_16_9,s18_16_10]
private def maps18_16_1 : List Nat := [946151871716341401575525464670210,946151871716341401575525464670209,946151871999683390547705184124930,946151871999683390547705184124929,946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_16_2 : List (List Triple) := [s18_16_18,s18_16_19,s18_16_20,s18_16_21,s18_16_22]
private def maps18_16_2 : List Nat := [946133302897987305133188422565892,946151871999683390547705184124932,946133302897987305133188422565891,946133302897987305133188422565890,946133302897987305133188422565889,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946133302897987305133188422565888,946151871999683390547705184124928]
def kids18_16_3 : List (List Triple) := [s18_16_24,s18_16_25,s18_16_26]
private def maps18_16_3 : List Nat := [946151871716341401575525464670210,946151871716341401575525464670209,946151871999683390547705184124930,946151871716341401575525464670208,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_16_4 : List (List Triple) := [s18_16_27,s18_16_7,s18_16_28,s18_16_11,s18_16_12,s18_16_13,s18_16_14,s18_16_15,s18_16_16,s18_16_17,s18_16_29,s18_16_23,s18_16_30]
private def maps18_16_4 : List Nat := [946133302897987305133188422565900,946151871716341401575525464670220,946133302614645316161008703111179,946151871716341401575525464670219,946151871716341401575525464670218,946133302897987305133188422565899,946133302614645316161008703111177,946151871999683390547705184124939,946151871716341401575525464670217,946133302897987305133188422565898,946133302897987305133188422565897,946151871999683390547705184124937,946133302897987305133188422565896,946151871716341401575525464670216,946133302614645316161008703111174,946133302614645316161008703111175,946133302614645316161008703111173,946133302614645316161008703111172,946133302614645316161008703111171,946133302614645316161008703111176,946151871999683390547705184124936,946133302897987305133188422565894,946133302897987305133188422565895,946133302897987305133188422565893,946133302897987305133188422565892,946133302897987305133188422565891,946151871716341401575525464670215,946151871716341401575525464670214,946151871716341401575525464670213,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946133302897987305133188422565890,946133302614645316161008703111169,946133302897987305133188422565889,946151871716341401575525464670212,946151871716341401575525464670211,946151871999683390547705184124932,946151871999683390547705184124931,946151871716341401575525464670210,946151871716341401575525464670209,946151871999683390547705184124929,946151871716341401575525464670208,946133302897987305133188422565888]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_16_0 : allSteps graph18_16.1 kids18_16_0 (starPaths graph18_16.1 s18_16_27 0xb9876543210a 8) maps18_16_0 = true := by decide +kernel
  theorem branch18_16_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_16_0, Remainder graph18_16.1 B m keys) :
      Remainder graph18_16.1 s18_16_27 m keys :=
    reduce 0xb9876543210a 8 maps18_16_0 pass18_16_0 h
  private theorem pass18_16_1 : allSteps graph18_16.1 kids18_16_1 (starPaths graph18_16.1 s18_16_28 0xba9876543201 8) maps18_16_1 = true := by decide +kernel
  theorem branch18_16_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_16_1, Remainder graph18_16.1 B m keys) :
      Remainder graph18_16.1 s18_16_28 m keys :=
    reduce 0xba9876543201 8 maps18_16_1 pass18_16_1 h
  private theorem pass18_16_2 : allSteps graph18_16.1 kids18_16_2 (starPaths graph18_16.1 s18_16_29 0xb9876543210a 8) maps18_16_2 = true := by decide +kernel
  theorem branch18_16_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_16_2, Remainder graph18_16.1 B m keys) :
      Remainder graph18_16.1 s18_16_29 m keys :=
    reduce 0xb9876543210a 8 maps18_16_2 pass18_16_2 h
  private theorem pass18_16_3 : allSteps graph18_16.1 kids18_16_3 (starPaths graph18_16.1 s18_16_30 0xba9876543201 8) maps18_16_3 = true := by decide +kernel
  theorem branch18_16_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_16_3, Remainder graph18_16.1 B m keys) :
      Remainder graph18_16.1 s18_16_30 m keys :=
    reduce 0xba9876543201 8 maps18_16_3 pass18_16_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_16_4LL : allSteps graph18_16.1 kids18_16_4 (List.take 11 (List.take 22 (starPaths graph18_16.1 s18_16_31 0xba9876543210 8))) (List.take 11 (List.take 22 maps18_16_4)) = true := by decide +kernel
  private theorem pass18_16_4LR : allSteps graph18_16.1 kids18_16_4 (List.drop 11 (List.take 22 (starPaths graph18_16.1 s18_16_31 0xba9876543210 8))) (List.drop 11 (List.take 22 maps18_16_4)) = true := by decide +kernel
  private theorem pass18_16_4L : allSteps graph18_16.1 kids18_16_4 (List.take 22 (starPaths graph18_16.1 s18_16_31 0xba9876543210 8)) (List.take 22 maps18_16_4) = true := divide 11 pass18_16_4LL pass18_16_4LR
  private theorem pass18_16_4RL : allSteps graph18_16.1 kids18_16_4 (List.take 11 (List.drop 22 (starPaths graph18_16.1 s18_16_31 0xba9876543210 8))) (List.take 11 (List.drop 22 maps18_16_4)) = true := by decide +kernel
  private theorem pass18_16_4RR : allSteps graph18_16.1 kids18_16_4 (List.drop 11 (List.drop 22 (starPaths graph18_16.1 s18_16_31 0xba9876543210 8))) (List.drop 11 (List.drop 22 maps18_16_4)) = true := by decide +kernel
  private theorem pass18_16_4R : allSteps graph18_16.1 kids18_16_4 (List.drop 22 (starPaths graph18_16.1 s18_16_31 0xba9876543210 8)) (List.drop 22 maps18_16_4) = true := divide 11 pass18_16_4RL pass18_16_4RR
  private theorem pass18_16_4 : allSteps graph18_16.1 kids18_16_4 (starPaths graph18_16.1 s18_16_31 0xba9876543210 8) maps18_16_4 = true := divide 22 pass18_16_4L pass18_16_4R
  theorem branch18_16_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_16_4, Remainder graph18_16.1 B m keys) :
      Remainder graph18_16.1 s18_16_31 m keys :=
    reduce 0xba9876543210 8 maps18_16_4 pass18_16_4 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_16 : List Nat := [0x89a6ab59b56747b46838b37a27924523616915813407804a035012,0x9ab68a67957b46b45838b37a25924723618915613407804a035012,0x89a79b6ab56746845b38b37a25924723616915813407804a035012,0x89b79a6ab56746845b38a37b25924723616915813407804a035012,0x9ab67a58b57947b46838a36b26924523718915613407804a035012,0x89a79b67a56b48b4573ab36825924623716915813407804a035012,0x79a69b68a58b56747b3ab34825924623718914513607804a035012,0x89b79a6ab57b56846738a34b26924523715914813607804a035012,0x89b79a6ab67847b45638a35b26925723415914813605804a037012,0x9ab78968b67a47b45638a35b26925723415914813605804a037012,0x89a79b68b67a47845b3ab35626925723415914613805804a037012,0x89b79a68a67b47845b3ab35626925723415914613805804a037012,0x9ab78967a57b48b45638a36b26924723516815913405804a037012,0x89b79a6ab67857b45638a34b26924723515914813605804a037012,0x9ab78968b67a57b45638a34b26924723515914813605804a037012,0x89a7ab69b56747845b38b36a27924623516815913405804a037012,0x89b7ab69a56747845b38a36b27924623516815913405804a037012,0x89b7ab69a56747846b38a35b27924523616815913405804a037012,0x89b7ab69a67846b45738a35b27925623415914813605804a037012,0x9ab78b68967a46b45738a35b27925623415914813605804a037012,0x89b7ab69a67856b45738a34b27924623515914813605804a037012,0x9ab78b68967a56b45738a34b27924623515914813605804a037012,0x89a7ab69b67848b45736a35b27925623415914613805804a037012,0x9ab78a68967b48b45736a35b27925623415914613805804a037012,0x89a78b67a59b46b4573ab36827925623416914813505804a037012,0x89a7ab67859b46b45738b36a27925623416914813505804a037012,0x89b79a6ab67857b45638a34b25924723616914813505804a037012,0x9ab78968b67a57b45638a34b25924723616914813505804a037012,0x89b79a68a57b47846b3ab35626725923416914513805804a037012,0x89a7ab68b59b56747836a34b27924623516914513805804a037012,0x78a69a67b59b48b4573ab36827924623518915613405804a037012,0x7ab69a67859b48b45738a36b27924623518915613405804a037012,0x9ab78a67b57946845b38b36a26924723518915613405804a037012,0x9ab78b67a57946845b38a36b26924723518915613405804a037012,0x78a69a67b59b48b4573ab36827925623418914613505804a037012,0x7ab69a67859b48b45738a36b27925623418914613505804a037012,0x79b78a69a56b48b4573ab36826725923418914613505804a037012,0x78a69a68b59b56747b3ab34827924523618914613505804a037012,0x7ab69a68b59b56747838a34b27924523618914613505804a037012,0x9ab68b67a57b56947838a34b27924523618914613505804a037012,0x79a78b69b68a56745b3ab34825924723618914613505804a037012,0x79b78a69a68b56745b3ab34825924723618914613505804a037012,0x78a69a68b59b56747b3ab34827924623518914513605804a037012,0x7ab69a68b59b56747838a34b27924623518914513605804a037012,0x9ab68b67a57b56947838a34b27924623518914513605804a037012,0x79a78b68a59b56746b3ab34826924723518914513605804a037012,0x79a78b6ab59b56746838a34b26924723518914513605804a037012,0x9ab78b67a57956b46838a34b26924723518914513605804a037012,0x7ab69a68b59b46745838a35734b27923618915612407804a025013,0x8ab69a67b59b46845737a35834b27923618915612407804a025013,0x89a6ab59b56747b46838b37a34527923616915812407804a025013,0x89a68b67a59b47b4563ab35734827923616915812407804a025013,0x89b7ab69a56746b45838a35b34727923616815912407804a025013,0x89b7ab69a56b46745838a35734b27923616815912407804a025013,0x89a69b67a57b48b4563ab35834727923616815912407804a025013,0x89a69b67a58b47b4563ab35734827923616815912407804a025013,0x9ab67a58b57947b46838a36b34526923718915612407804a025013,0x9ab68b67a57947b45838a35b34626923718915612407804a025013,0x79a68a67b59b48b4573ab35834626923718915612407804a025013,0x8ab79a67b59b46845736a35834b26923718915612407804a025013,0x89b79a6ab56747b45838a35b34626923716815912407804a025013,0x89b79a6ab57b46745838a35634b26923716815912407804a025013,0x89a79b67a56b48b4573ab35834626923716815912407804a025013,0x89a79b67a58b46b4573ab35634826923716815912407804a025013,0x7ab69a59b56848b46738a36b35727923418914512607804a025013,0x9ab68a57b56948b46737a36b35827923418914512607804a025013,0x9ab67a58b56947b46838a36b35727923418914512607804a025013,0x8ab69a59b56747b46837a36b35827923418914512607804a025013,0x89a69b67a58b47b4563ab36835727923415914812607804a025013,0x9ab68967a58b47b45638a36b35727923415914812607804a025013,0x9ab68967a58b46b45738a37b35627923415914812607804a025013,0x89b7ab69a56846b45738a36735b27923415914812607804a025013,0x89a7ab69b56846745b38b36a35727923415914812607804a025013,0x89b7ab69a56846745b38a36b35727923415914812607804a025013,0x89a79b67a58b56946b3ab35734824723616814512907804a025013,0x8ab79b69a58956746b37a35b34824723616814512907804a025013,0x89a69b67a58b57947b3ab35634824623716814512907804a025013,0x8ab79a69b58956747b36a35b34824623716814512907804a025013,0x79a6ab68959b48b45738a37b35626723415814612907804a025013,0x89a79b6ab56948b45737a36835b26723415814612907804a025013,0x79a6ab68959b56748b38a37b34524723615814612907804a025013,0x9ab68967a57956b48b38a37b34524723615814612907804a025013,0x89a79b68b67a56945b3ab35734824723615814612907804a025013,0x89b79a68a67b56945b3ab35734824723615814612907804a025013,0x8ab79a68959b46b45737b36a35826723415614812907804a025013,0x8ab79b69a58946b45737a36835b26723415614812907804a025013,0x9ab68a67958957b46b38b37a34524723615614812907804a025013,0x9ab68967a58b57946b38a37b34524723615614812907804a025013,0x89a69b67a58b57947b3ab36834524623715614812907804a025013,0x9ab68967a58b57947b38a36b34524623715614812907804a025013,0x89a7ab68b67959b45736a35834b24623715614812907804a025013,0x8ab79a68967b59b45736a35834b24623715614812907804a025013,0x89a78b69b67a57945b3ab36834724623515614812905804a027013,0x89b78a69a67b57945b3ab36834724623515614812905804a027013,0x89a7ab69b67857945b38b36a34724623515614812905804a027013,0x9ab78a68967b57945b38b36a34724623515614812905804a027013,0x89b7ab69a67857945b38a36b34724623515614812905804a027013,0x9ab78b68967a57945b38a36b34724623515614812905804a027013,0x79a78b6ab68959b45738a36734b24623515614812905804a027013,0x7ab78969a68b59b45738a36734b24623515614812905804a027013,0x89a78b6ab67959b45737a36834b24623515614812905804a027013,0x8ab78969a67b59b45737a36834b24623515614812905804a027013,0x89a7ab68b67959b45737836a34b24623515614812905804a027013,0x8ab79a68967b59b45737836a34b24623515614812905804a027013,0x89b7ab69a67857946b38a35b34724523615614812905804a027013,0x9ab78b68967a57946b38a35b34724523615614812905804a027013,0x79a78b6ab68959b46738a35734b24523615614812905804a027013,0x7ab78969a68b59b46738a35734b24523615614812905804a027013,0x9ab78967a57b48b45638a36b34726923516815912405804a027013,0x89b79a6ab57b47845638a36734b26923516815912405804a027013,0x89a79b67a56b48b4573ab37834626923516815912405804a027013,0x9ab78967a56b48b45738a37b34626923516815912405804a027013,0x89a79b6ab56747845b38b37a34626923516815912405804a027013,0x89b79a6ab56747845b38a37b34626923516815912405804a027013,0x89a7ab67959b47846b38b36a35725623416814512905804a027013,0x7ab78969a59b48b46738a36b35725623416814512905804a027013,0x89b7ab69a57947846b38a36735b25623416814512905804a027013,0x89a7ab69b57948b46737836a35b25623416814512905804a027013,0x7ab78969a59b56748b38a36b34724623516814512905804a027013,0x9ab78967a57b56948b38a36b34724623516814512905804a027013,0x89b78a69a57956b47b3ab36734824623516814512905804a027013,0x8ab78969a59b56747b37a36b34824623516814512905804a027013,0x89b79a6ab57b56947838a36734b24623516814512905804a027013,0x89b7ab69a57956b47838a36734b24623516814512905804a027013,0x79a69b68a57b48b4673ab37834525923618915612405804a027013,0x9ab68a67957b47846b38b37a34525923618915612405804a027013,0x79a78b69b68a46745b3ab35734825923618915612405804a027013,0x79b78a69a68b46745b3ab35734825923618915612405804a027013,0x8ab79b69a67846b45737a35b34825923618915612405804a027013,0x9ab78b68a67946b45737a35b34825923618915612405804a027013,0x79a69b68a57b48b4673ab37835625923418914512605804a027013,0x9ab68a67957b47846b38b37a35625923418914512605804a027013,0x79b78a69a56b48b4673ab36835725923418914512605804a027013,0x9ab78a67956b47b46838b36a35725923418914512605804a027013,0x8ab79b69a56747846b37a36835b25923418914512605804a027013,0x8ab79a69b56747b46837836a35b25923418914512605804a027013,0x79a68a67b59b48b4573ab37834626923518915612405804a027013,0x79a6ab67859b48b45738a37b34626923518915612405804a027013,0x79a78b68a59b46b4573ab36734826923518915612405804a027013,0x8ab79a67859b46b45737b36a34826923518915612405804a027013,0x79a78b6ab59b46845738a36734b26923518915612405804a027013,0x8ab79a67b59b46845737836a34b26923518915612405804a027013,0x9ab68a67b57947845b38b37a34626923518915612405804a027013,0x9ab68b67a57947845b38a37b34626923518915612405804a027013,0x9ab78a67b57946845b38b36a34726923518915612405804a027013,0x9ab78b67a57946845b38a36b34726923518915612405804a027013,0x9ab78a68b57946745b37b36a34826923518915612405804a027013,0x9ab78b68a57946745b37a36b34826923518915612405804a027013,0x79a68a67b59b48b4573ab37835626923418914612505804a027013,0x79a6ab67859b48b45738a37b35626923418914612505804a027013,0x9ab68a67b57947845b38b37a35626923418914612505804a027013,0x9ab68b67a57947845b38a37b35626923418914612505804a027013,0x79a68a67b59b57848b3ab35634726924518914612304a038027015,0x9ab78a67b57956848b36a35b34726924518914612304a038027015,0x9ab68a67b58b57947837a35634b26924518914612304a038027015,0x8ab79a67b59b56847836a35734b26924518914612304a038027015,0x89b79a68a57856b47b3ab36734525924616914812304a038027015,0x9ab78968a58b56747b37a36b34525924616914812304a038027015,0x89a79b68b67a57845b3ab35634725924616914812304a038027015,0x89b79a68a67b57845b3ab35634725924616914812304a038027015,0x89a79b6ab67858b45737a35634b25924616914812304a038027015,0x9ab78968a67b58b45737a35634b25924616914812304a038027015,0x79b78a69a58956b48b4573ab36724623516813412904a038027015,0x89b78a69a57956b47b4583ab36724623516813412904a038027015,0x9ab78a67958956b48b45737b36a24623516813412904a038027015,0x8ab79a69b58956747845b37b36a24623516813412904a038027015,0x8ab78969a59b56747b45837a36b24623516813412904a038027015,0x8ab79b69a58956747845b37a36b24623516813412904a038027015,0x79b78a69a58956b48b4673ab35724523616813412904a038027015,0x89a79b67a58b56947846b3ab35724523616813412904a038027015,0x89a79b6ab57856948b46737a35b24523616813412904a038027015,0x8ab79b69a58956747846b37a35b24523616813412904a038027015,0x79a68a67b59b57848b4563ab34726923518913612404a038027015,0x79a78b68a59b56746b4583ab34726923518913612404a038027015,0x9ab68a67b58b57947845637a34b26923518913612404a038027015,0x9ab78b68a57956b46745837a34b26923518913612404a038027015,0x79a78b69b68a58946745b3ab35725623414813612904a038027015,0x79b78a69a68b58946745b3ab35725623414813612904a038027015,0x8ab79b69a67858946b45737a35b25623414813612904a038027015,0x9ab78b68a67958946b45737a35b25623414813612904a038027015,0x79a78b69b68a58956745b3ab34724623514813612904a038027015,0x79b78a69a68b58956745b3ab34724623514813612904a038027015,0x89a78b69b67a57956845b3ab34724623514813612904a038027015,0x89b78a69a67b57956845b3ab34724623514813612904a038027015,0x89a79b68b67a57856945b3ab34724623514813612904a038027015,0x89b79a68a67b57856945b3ab34724623514813612904a038027015,0x89a78b6ab67959b56845737a34b24623514813612904a038027015,0x8ab78969a67b59b56845737a34b24623514813612904a038027015,0x89a79b6ab67858b56945737a34b24623514813612904a038027015,0x9ab78968a67b58b56945737a34b24623514813612904a038027015,0x8ab79b69a67858956b45737a34b24623514813612904a038027015,0x9ab78b68a67958956b45737a34b24623514813612904a038027015,0x89a79b67a57856b48b3ab36834725924616914512304a035027018,0x9ab78967a57b56848b38a36b34725924616914512304a035027018,0x89b79a68a57856b47b3ab36734825924616914512304a035027018,0x9ab78968a58b56747b37a36b34825924616914512304a035027018,0x89b79a6ab57b56847838a36734b25924616914512304a035027018,0x89a79b6ab58b56747837a36834b25924616914512304a035027018,0x79a69b68a58957b48b4673ab37824523615613412904a035027018,0x89a69b67a58b57947b4683ab37824523615613412904a035027018,0x89a6ab67959b57847b46838b37a24523615613412904a035027018,0x9ab68a67958957b47846b38b37a24523615613412904a035027018,0x79a6ab68959b57848b46738a37b24523615613412904a035027018,0x9ab68967a58b57947846b38a37b24523615613412904a035027018,0x8ab78969a59b56746b37b35834a24723616814512907a048025013,0x8ab79b69a58956746b37835b34a24723616814512907a048025013,0x8ab78969a59b56747b36b35834a24623716814512907a048025013,0x78969a68b59b4ab45738a37b35626723415814612907a048025013,0x78969a68b59b5674ab38a37b34524723615814612907a048025013,0x89b69a67857956b4ab38a37b34524723615814612907a048025013,0x89b69a57856b4ab46738a37b34527923616815912407a048025013,0x89b69a67b5784ab45638a35b34727923616815912407a048025013,0x8ab69a67859b46b45737b35834a27923618915612407a048025013,0x78b69a59b5684ab46738a36b35727923418914512607a048025013,0x69a68b59b5784ab46738a37b34527923618915612407a048025013,0x69a68b59b5784ab46738a37b35627923418914512607a048025013,0x89a69b58b57947b46a3ab37835626723416814512907a048025013,0x89a6ab67959b57847b38b35634a24623716814512907a048025013,0x89a79b68b5694ab45737836a35b26723415814612907a048025013,0x89a79b6ab67856945b38b35734a24723615814612907a048025013,0x89a79b57856b4ab46738b36a34526923716815912407a048025013,0x89a79b6ab57846745b38b35634a26923716815912407a048025013,0x89a69b58b56747b46a3ab37834527923616815912407a048025013,0x89a78b69b56746a45b3ab35834727923616815912407a048025013,0x89a6ab67859b47b45638b35734a27923616915812407a048025013,0x89a68b59b56747b46a3ab37834527923616915812407a048025013,0x9ab78b68a57946745b36b35834a26923718915612407a048025013,0x9ab78968a67b56945b38b35734a24723615814612907a048025013,0x9ab67858b57947b46a38a36b34526923718915612407a048025013,0x9ab78958b56747b46a38a36b34526923716815912407a048025013,0x9ab78967b58b46a45738a35634b26923716815912407a048025013,0x9ab67858b56947b46a38a36b35727923418914512607a048025013,0x9ab68b57856947b46a38a36735b27923418914512607a048025013,0x9ab78958b56947b46a38a36b35726723416814512907a048025013,0x9ab78967b58b56946a38a35734b24723616814512907a048025013,0x9ab78b67958956b46a38a35734b24723616814512907a048025013,0x79b69a58956b48b47a3ab37834626723516814512908a057024013,0x79b69a58956b4ab47838b37a34626723516814512908a057024013,0x79b69a68b58947a45b3ab37834626723515614812908a057024013,0x78969a67b59b48b47a3ab35834625623716814512908a057024013,0x7ab78969a59b48b46736b35834a25623716814512908a057024013,0x78969a67b59b48b47a3ab36834525623715814612908a057024013,0x7ab78969a59b56748b36b35834a24623716814512908a047025013,0x89b7ab69a67857945b36b35834a24623715614812908a047025013,0x78969a67b59b48b47a3ab36835725623415814612908a045027013,0x89b69a67b5794ab47837a36835b25623415814612908a045027013,0x79b69a68b58956747a45b3ab37824623514813612908a034027015,0x89b69a67b57956847a45b3ab37824623514813612908a034027015,0x78969a67b59b5684ab45738b37a24623514813612908a034027015,0x79b69a67858956b4ab45738b37a24623514813612908a034027015,0x89b69a67b56847a45b3ab37827924623515914813608a057034012,0x89b69a67857b4ab45837a36b27925623415914613808a047035012,0x89b69a67b56847a45b3ab37834627923515914812608a057024013,0x89b7ab69a56846745b37836b34a27923515914812608a057024013,0x89b69a67b5784ab45637a35b34827923616815912408a047025013,0x89b7ab69a56746b45837835b34a27923616815912408a047025013,0x89b69a67857b4ab45637a36b35827923415914812608a047025013,0x89b69a67b5784ab45637a36835b27923415914812608a047025013,0x79b69a68b5784ab46737a35b34825923618915612408a045027013,0x79b69a57856b4ab46838b37a26725923418914513608a047035012,0x79b69a67856b4ab45838b37a25924723618914613508a057034012,0x79b69a67858b47a46b3ab35734825923618915612408a045027013,0x79b69a67856b48b47a3ab35834625923718914512608a057024013,0x79b69a67858b47a46b3ab35634825923718914512608a057024013,0x7ab69a67859b46b45838b35734a27923618915612408a047025013,0x78b69a59b5674ab46837a36b35827923418914512608a047025013,0x69a67b59b5784ab46838b37a27924523618915613408a047035012,0x69a67b59b5784ab46838b37a27925623418914513608a047035012,0x69a67b59b5784ab46838b37a34527923618915612408a047025013,0x69a67b59b5784ab46838b37a35627923418914512608a047025013,0x69a67b59b56848b47a3ab37827924523618914613508a057034012,0x69a67b59b5684ab47838b37a27924523618914613508a057034012,0x69a67b59b56848b47a3ab37834527923618914612508a057024013,0x69a67b59b5684ab47838b37a34527923618914612508a057024013,0x69a67b59b56848b47a3ab37834627923518914512608a057024013,0x69a67b59b5684ab47838b37a34627923518914512608a057024013,0x78b69a59b56847a46b3ab36734827923518914512608a057024013,0x7ab69a59b56847846b38b36734a27923518914512608a057024013,0x78b69a59b5684ab46737a36b34827923518914512608a057024013,0x7ab69a59b56848b46737836b34a27923518914512608a057024013,0x89b79a6ab56947845b37b36834a26723515814612908a057024013,0x79a78b69b58946a45b3ab36834726723515614812908a057024013,0x79a78b69b5894ab46736a35b34825623716814512908a057024013,0x79a68967b59b4ab47838b36a34525623715814612908a057024013,0x79a69b58957b48b46a3ab37835626723416814512908a047025013,0x79a78b69b58946a45b3ab36835726723415614812908a047025013,0x79a78b69b5895674ab36a35b34824623716814512908a047025013,0x89b79a67b5785694ab36a35b34824623716814512908a047025013,0x79a68967b59b5784ab38b36a34524623715614812908a047025013,0x79a69b67858957b4ab38b36a34524623715614812908a047025013,0x79a68967b59b4ab47838b36a35725623415814612908a045027013,0x79a68967b59b5784ab38b36a34724623515614812908a045027013,0x79a69b67858957b4ab38b36a34724623515614812908a045027013,0x79a6ab68959b57847b38b36734a24623515614812908a045027013,0x89b79a67b56846a45b3ab37825924723616914813508a057034012,0x89b79a57856b4ab46837b36a26725923416914513808a047035012,0x89b79a67856b4ab45737b36a35825924616914812308a034027015,0x89b79a67b5684ab45737836a35b25924616914812308a034027015,0x89b79a67856b47b46a3ab35734825923616915812408a045027013,0x89b79a6ab56747b46837835b34a25923616915812408a045027013,0x79a78b69b5684ab46736a35b34825923718914512608a057024013,0x79a69b67857b4ab45838b36a25924623718915613408a047035012,0x79a69b67858b47b46a3ab35634825923718914512608a057024013,0x79a69b57b56848b46a3ab37826725923418914513608a047035012,0x79a69b67857b48b46a3ab35834725923618915612408a045027013,0x79a69b67858b47b46a3ab35734825923618915612408a045027013,0x89b79a67b56846a45b3ab37826924723515914813608a057034012,0x89b79a67856b47b46a3ab35826924523715914813608a057034012,0x89b79a67b56846a45b3ab37826925723415914813608a047035012,0x89b79a67856b4ab45837b36a26925723415914613808a047035012,0x89b79a67b57846a45b3ab35634826923716815912408a047025013,0x89b79a67b5784ab45636a35b34826923716815912408a047025013,0x89b79a57856b47b46a3ab36734826923516815912408a045027013,0x89b79a57856b4ab46737b36a34826923516815912408a045027013,0x79a67b59b56848b46a3ab37826925723418914513608a047035012,0x79a6ab67859b47b45838b35634a26923718914612508a057024013,0x79a68b59b5674ab47837b36a35826923418914612508a045027013,0x79a68b59b5674ab47837b36a35826924518914612308a034027015,0x79a67b59b5684ab47838b36a26924523718914613508a057034012,0x79a67b59b5684ab47838b36a34526923718914612508a057024013,0x79a67b59b5684ab47838b36a35726923418914612508a045027013,0x79a67b59b5684ab47838b36a35726924518914612308a034027015,0x79a67b59b57848b46a3ab36826924523718915613408a047035012,0x79a67b59b5784ab46838b36a26924523718915613408a047035012,0x79a67b59b57848b46a3ab36834526923718915612408a047025013,0x79a67b59b5784ab46838b36a34526923718915612408a047025013,0x79a67b59b57848b46a3ab36834726923518915612408a045027013,0x79a67b59b5784ab46838b36a34726923518915612408a045027013,0x79a68b59b57847b46a3ab36734826923518915612408a045027013,0x79a6ab59b57847b46838b36734a26923518915612408a045027013,0x79a68b59b5784ab46737b36a34826923518915612408a045027013,0x79a6ab59b57848b46737b36834a26923518915612408a045027013,0x9ab68967a57856b48b37b34a27924523615914613808a047035012,0x9ab68b67a56947845b37b35834a27923618914612508a057024013,0x9ab68b67a56947b45837835b34a27923618914612508a057024013,0x9ab68b67a58947b45637835b34a27923616914812508a057024013,0x9ab67a58b56947846b37b36834a27923518914512608a057024013,0x9ab67a58b56947b46837836b34a27923518914512608a057024013,0x9ab68967a58b47b45637836b34a27923515914812608a057024013,0x9ab78b68967a57945b36b35834a24623715614812908a047025013,0x9ab68967a58b57947b37836b34a24623515614812908a045027013,0x9ab67a58b57947846b37b36834a26923518915612408a045027013,0x9ab67a58b57947b46837836b34a26923518915612408a045027013,0x9ab78b67a57946845b36b35834a26923718915612408a047025013,0x9ab78b67a57946b45836835b34a26923718915612408a047025013,0x9ab78967a57b56948b36b35834a24623716814512908a047025013,0x9ab78967a57b56846b38b34a26924523715914813608a047035012,0x9ab78967a57b56848b36b34a26924523715914613808a047035012,0x9ab78967a57b46b45838b35634a26923716815912408a047025013,0x9ab78967a57b48b45636b35834a26923716815912408a047025013,0x9ab78967a56b47b46838b35734a25923616915812408a045027013,0x9ab78967a57b56848b36b34a25924623716914513808a047035012,0x9ab67857956b48b47a37b36a35826923418914612508a045027013,0x9ab67b57956848b47a37836a35b26923418914612508a045027013,0x9ab68967b57948b47a37836a35b25623415814612908a045027013,0x9ab67858b57947a46b37b36a34826923518915612408a045027013,0x9ab67b58b57947a46837836a34b26923518915612408a045027013,0x9ab78958b56747a46b37b36a34826923516815912408a045027013,0x9ab68967b58b57947a37836a34b24623515614812908a045027013,0x9ab68b67958957b47a37836a34b24623515614812908a045027013,0x9ab67857956b48b47a37b36a35826924518914612308a034027015,0x9ab67b57956848b47a37836a35b26924518914612308a034027015,0x9ab78967b56847a45b38b36a35725924616914812308a034027015,0x9ab78968b56747a45b37b36a35825924616914812308a034027015,0x9ab78967b56847a45b38b36a25924623716914813508a057034012,0x9ab67858b56947a46b37b36a34827923518914512608a057024013,0x9ab67b58b56947a46837836a34b27923518914512608a057024013,0x9ab68967b58b47a45637836a34b27923515914812608a057024013,0x9ab78958b56947a46b37b36a34826723516814512908a057024013,0x9ab78968b56947a45b37b36a34826723515814612908a057024013,0x9ab78b67956847a46b36a35b34825923718914512608a057024013,0x9ab78b67956b47a46836a35834b25923718914512608a057024013,0x9ab78b67958947a46b36a35b34825623716814512908a057024013,0x9ab67858b57947b46a37a36b34826923518915612408a045027013,0x9ab67b58b57947846a37a36834b26923518915612408a045027013,0x9ab78958b56747b46a37a36b34826923516815912408a045027013,0x9ab68b67957847b46a37a35b34825923618915612408a045027013,0x9ab68b67957b47846a37a35834b25923618915612408a045027013,0x9ab78968b56747b46a37a35b34825923616915812408a045027013,0x9ab68967b57846a45b38b37a27925623415914813608a047035012,0x9ab78967b56846a45b38b37a26925723415914813608a047035012,0x9ab67858957b48b46a37a36b27925623416914513808a047035012,0x9ab78957b56848b46a37a36b26725923416914513808a047035012,0x9ab67857b56948b46a37a36b35827923418914512608a047025013,0x9ab67b57856948b46a37a36835b27923418914512608a047025013,0x9ab68967b57846a45b38b37a35627923415914812608a047025013,0x9ab78b68956746a45b37a36b35827923415914812608a047025013,0x9ab78957b56948b46a37a36b35826723416814512908a047025013,0x9ab78b68957946a45b37a36b35826723415614812908a047025013,0x9ab67858956b47b46a38b37a27924523616914813508a057034012,0x9ab78967b56846a45b38b37a25924723616914813508a057034012,0x9ab78967b56846a45b38b37a26924723515914813608a057034012,0x9ab67858b56947b46a37a36b34827923518914512608a057024013,0x9ab67b58b56947846a37a36834b27923518914512608a057024013,0x9ab78958b56947b46a37a36b34826723516814512908a057024013,0x9ab67858956b47b46a38b37a34527923616914812508a057024013]
theorem sub18_16 : reps18_16 ⊆ reps18_16 := fun _ h => h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_16_0 : Remainder graph18_16.1 s18_16_0 18 reps18_16 :=
    close reps18_16 [x18,x11,x13,x12,x14,x22,x27,x21,x23,x40] [] sub18_16 (by decide +kernel)
  theorem end18_16_1 : Remainder graph18_16.1 s18_16_1 18 reps18_16 :=
    close reps18_16 [x41,x11,x13,x18,x12,x14,x22,x27,x21,x23,x40,x30,x56,x59,x33,x46,x60,x62,x34,x64,x50] [946133302614645316161008703111360, 946151871716341401575525464670402, 946151871716341401575525464670406, 946133302614645316161008703111367] sub18_16 (by decide +kernel)
  theorem end18_16_2 : Remainder graph18_16.1 s18_16_2 18 reps18_16 :=
    close reps18_16 [x44,x11,x13,x18,x12,x14,x22,x27,x21,x23,x40,x30,x56,x59,x33,x46,x60,x62,x34,x47,x64] [946133302614645316161008703111365, 946151871716341401575525464670404, 946151871716341401575525464670410, 946133302614645316161008703111368] sub18_16 (by decide +kernel)
  theorem end18_16_3 : Remainder graph18_16.1 s18_16_3 18 reps18_16 :=
    close reps18_16 [x18,x11,x13,x12,x14,x22,x27,x21,x23,x40] [] sub18_16 (by decide +kernel)
  theorem end18_16_4 : Remainder graph18_16.1 s18_16_4 18 reps18_16 :=
    close reps18_16 [x40,x11,x13,x18,x12,x14,x22,x27,x21,x23,x44,x30,x56,x57,x59,x33,x60,x62,x47,x37] [946133302614645316161008703111363, 946151871716341401575525464670401, 946151871716341401575525464670411, 946133302614645316161008703111369] sub18_16 (by decide +kernel)
  theorem end18_16_5 : Remainder graph18_16.1 s18_16_5 18 reps18_16 :=
    close reps18_16 [x13,x11,x18,x12,x14,x22,x27,x21,x40,x41,x44,x56,x57] [] sub18_16 (by decide +kernel)
  theorem end18_16_6 : Remainder graph18_16.1 s18_16_6 18 reps18_16 :=
    close reps18_16 [x13,x11,x18,x12,x14,x22,x27,x21,x40,x41,x57] [] sub18_16 (by decide +kernel)
end
private def u18_16_7x0 := Classify.Keys.row 5 0x01802503a047129
private def u18_16_7x0x0 := Classify.Keys.row 6 0x01802503a047129234
private def u18_16_7x0x1 := Classify.Keys.row 6 0x01802503a047129246
private def u18_16_7x1 := Classify.Keys.row 5 0x01802503a047159
private def u18_16_7x2 := Classify.Keys.row 5 0x01802503a047169
private def u18_16_11x0 := Classify.Keys.row 5 0x01802403a057134
private def u18_16_11x1 := Classify.Keys.row 5 0x01802403a057145
private def u18_16_11x1x0 := Classify.Keys.row 6 0x01802403a057145123
private def u18_16_11x1x1 := Classify.Keys.row 6 0x01802403a057145136
private def u18_16_11x2 := Classify.Keys.row 5 0x01802403a057146
private def u18_16_12x0 := Classify.Keys.row 5 0x01802403507a123
private def u18_16_12x0x0 := Classify.Keys.row 6 0x01802403507a123145
private def u18_16_12x0x1 := Classify.Keys.row 6 0x01802403507a123146
private def u18_16_12x1 := Classify.Keys.row 5 0x01802403507a134
private def u18_16_12x2 := Classify.Keys.row 5 0x01802403507a136
private def u18_16_13x0 := Classify.Keys.row 5 0x01502403a078123
private def u18_16_13x0x0 := Classify.Keys.row 6 0x01502403a078123146
private def u18_16_13x0x1 := Classify.Keys.row 6 0x01502403a078123148
private def u18_16_13x1 := Classify.Keys.row 5 0x01502403a078126
private def u18_16_13x2 := Classify.Keys.row 5 0x01502403a078129
private def u18_16_13x2x0 := Classify.Keys.row 6 0x01502403a078129134
private def u18_16_13x2x1 := Classify.Keys.row 6 0x01502403a078129136
private def u18_16_13x2x2 := Classify.Keys.row 6 0x01502403a078129138
private def u18_16_14x0 := Classify.Keys.row 5 0x01502403807a123
private def u18_16_14x0x0 := Classify.Keys.row 6 0x01502403807a123146
private def u18_16_14x0x1 := Classify.Keys.row 6 0x01502403807a123148
private def u18_16_14x1 := Classify.Keys.row 5 0x01502403807a126
private def u18_16_14x2 := Classify.Keys.row 5 0x01502403807a129
private def u18_16_15x0 := Classify.Keys.row 5 0x01502403708a123
private def u18_16_15x0x0 := Classify.Keys.row 6 0x01502403708a123146
private def u18_16_15x0x1 := Classify.Keys.row 6 0x01502403708a123148
private def u18_16_15x1 := Classify.Keys.row 5 0x01502403708a126
private def u18_16_15x2 := Classify.Keys.row 5 0x01502403708a129
private def u18_16_15x2x0 := Classify.Keys.row 6 0x01502403708a129235
private def u18_16_15x2x1 := Classify.Keys.row 6 0x01502403708a129236
private def u18_16_16x0 := Classify.Keys.row 5 0x01402305807a125
private def u18_16_16x1 := Classify.Keys.row 5 0x01402305807a126
private def u18_16_16x1x0 := Classify.Keys.row 6 0x01402305807a126135
private def u18_16_16x1x1 := Classify.Keys.row 6 0x01402305807a126138
private def u18_16_16x2 := Classify.Keys.row 5 0x01402305807a129
private def u18_16_16x2x0 := Classify.Keys.row 6 0x01402305807a129135
private def u18_16_16x2x1 := Classify.Keys.row 6 0x01402305807a129156
private def u18_16_17x0 := Classify.Keys.row 5 0x01203a048057134
private def u18_16_17x0x0 := Classify.Keys.row 6 0x01203a048057134156
private def u18_16_17x0x1 := Classify.Keys.row 6 0x01203a048057134158
private def u18_16_17x0x2 := Classify.Keys.row 6 0x01203a048057134159
private def u18_16_17x1 := Classify.Keys.row 5 0x01203a048057145
private def u18_16_17x1x0 := Classify.Keys.row 6 0x01203a048057145136
private def u18_16_17x1x1 := Classify.Keys.row 6 0x01203a048057145138
private def u18_16_17x2 := Classify.Keys.row 5 0x01203a048057146
private def u18_16_23x0 := Classify.Keys.row 5 0x01203804507a134
private def u18_16_23x1 := Classify.Keys.row 5 0x01203804507a135
private def u18_16_23x2 := Classify.Keys.row 5 0x01203804507a136
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_16_7x0x0 : Remainder graph18_16.1 u18_16_7x0x0 18 reps18_16 :=
    close reps18_16 [x25,x12,x13,x31,x33,x34,x37,x43,x38,x41,x44,x63,x48,x57,x60,x64,x58,x61,x65,x46,x47,x50] [946133302614645316161008703111339, 946133302614645316161008703111337, 946133302614645316161008703111338, 946133302614645316161008703111336, 946133302614645316161008703111334, 946133302614645316161008703111331, 946133302614645316161008703111332, 946133302614645316161008703111330, 946133302614645316161008703111333, 946133302614645316161008703111335] sub18_16 (by decide +kernel)
  private theorem end18_16_7x0x1 : Remainder graph18_16.1 u18_16_7x0x1 18 reps18_16 :=
    close reps18_16 [x21,x13,x12,x14,x43,x30,x38,x63,x48,x53,x57,x60,x54,x58,x31,x32,x45,x46,x51,x52,x56] [946133302614645316161008703111346, 946133302614645316161008703111347, 946133302614645316161008703111345, 946133302614645316161008703111344, 946133302614645316161008703111358, 946133302614645316161008703111355, 946133302614645316161008703111356, 946133302614645316161008703111354, 946133302614645316161008703111357, 946133302614645316161008703111359, 946133302614645316161008703111349, 946133302614645316161008703111351, 946133302614645316161008703111352, 946133302614645316161008703111350, 946133302614645316161008703111353, 946133302614645316161008703111348] sub18_16 (by decide +kernel)
  private theorem end18_16_7x0 : Remainder graph18_16.1 u18_16_7x0 18 reps18_16 := by
    apply split_at [x22]
    have h : ends graph18_16.1 u18_16_7x0 [x22] = [u18_16_7x0x0,u18_16_7x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_7x0x0,List.forall_mem_cons.mpr ⟨end18_16_7x0x1,(by simp)⟩⟩
  private theorem end18_16_7x1 : Remainder graph18_16.1 u18_16_7x1 18 reps18_16 :=
    close reps18_16 [x27,x11,x12,x13,x21,x22,x31,x38,x46,x47,x50,x63,x57,x60,x43,x58,x61,x65,x30,x34,x41,x44,x56,x59,x62] [946133302614645316161008703111324, 946133302614645316161008703111325, 946133302614645316161008703111328, 946133302614645316161008703111329, 946133302614645316161008703111326, 946133302614645316161008703111327] sub18_16 (by decide +kernel)
  private theorem end18_16_7x2 : Remainder graph18_16.1 u18_16_7x2 18 reps18_16 :=
    close reps18_16 [x27,x11,x12,x13,x21,x22,x63,x48,x43,x54,x58,x30,x31,x32,x33,x38,x45,x46,x52,x56] [946133302614645316161008703111340, 946133302614645316161008703111341, 946133302614645316161008703111342, 946133302614645316161008703111343, 946133302614645316161008703111323, 946133302614645316161008703111320, 946133302614645316161008703111321, 946133302614645316161008703111322] sub18_16 (by decide +kernel)
  theorem end18_16_7 : Remainder graph18_16.1 s18_16_7 18 reps18_16 := by
    apply split_at [x18]
    have h : ends graph18_16.1 s18_16_7 [x18] = [u18_16_7x0,u18_16_7x1,u18_16_7x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_7x0,List.forall_mem_cons.mpr ⟨end18_16_7x1,List.forall_mem_cons.mpr ⟨end18_16_7x2,(by simp)⟩⟩⟩
  theorem end18_16_8 : Remainder graph18_16.1 s18_16_8 18 reps18_16 :=
    close reps18_16 [x21,x22,x31,x36,x43,x40,x48,x45,x46,x63,x57,x60,x51,x52] [946133302614645316161008703111417, 946133302614645316161008703111416, 946133302614645316161008703111414, 946133302614645316161008703111415] sub18_16 (by decide +kernel)
  theorem end18_16_9 : Remainder graph18_16.1 s18_16_9 18 reps18_16 :=
    close reps18_16 [x21,x27,x31,x36,x38,x43,x39,x40,x41,x45,x46,x63,x57,x51,x52] [946133302614645316161008703111464, 946133302614645316161008703111465, 946133302614645316161008703111531, 946133302614645316161008703111530] sub18_16 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_16_10 : Remainder graph18_16.1 s18_16_10 18 reps18_16 :=
    close reps18_16 [x27,x21,x36,x33,x38,x43,x39,x40,x41,x48,x45,x46,x63,x51,x52] [946133302614645316161008703111528, 946133302614645316161008703111529, 946133302614645316161008703111485, 946133302614645316161008703111489] sub18_16 (by decide +kernel)
  private theorem end18_16_11x0 : Remainder graph18_16.1 u18_16_11x0 18 reps18_16 :=
    close reps18_16 [x11,x14,x18,x21,x23,x25,x27,x31,x33,x34,x37,x43,x38,x40,x41,x44,x58,x61,x63,x65,x47,x48,x50,x56,x57,x59,x60,x62,x64] [946133302614645316161008703111317, 946133302614645316161008703111316, 946133302614645316161008703111319, 946133302614645316161008703111318, 946133302614645316161008703111301, 946133302614645316161008703111303, 946133302614645316161008703111299, 946133302614645316161008703111302, 946133302614645316161008703111298, 946133302614645316161008703111300, 946133302614645316161008703111282, 946133302614645316161008703111284, 946133302614645316161008703111285, 946133302614645316161008703111283] sub18_16 (by decide +kernel)
  private theorem end18_16_11x1x0 : Remainder graph18_16.1 u18_16_11x1x0 18 reps18_16 :=
    close reps18_16 [x18,x23,x25,x30,x31,x33,x34,x37,x43,x40,x41,x44,x47,x48,x50,x58,x61,x63,x65,x56,x57,x59,x60,x62] [946133302614645316161008703111305, 946133302614645316161008703111304, 946133302614645316161008703111311, 946133302614645316161008703111310, 946133302614645316161008703111307, 946133302614645316161008703111306, 946133302614645316161008703111314, 946133302614645316161008703111315, 946133302614645316161008703111312, 946133302614645316161008703111313, 946133302614645316161008703111309, 946133302614645316161008703111308, 946133302614645316161008703111279, 946133302614645316161008703111278, 946133302614645316161008703111281, 946133302614645316161008703111280, 946133302614645316161008703111276, 946133302614645316161008703111277] sub18_16 (by decide +kernel)
  private theorem end18_16_11x1x1 : Remainder graph18_16.1 u18_16_11x1x1 18 reps18_16 :=
    close reps18_16 [x11,x21,x23,x24,x30,x31,x33,x34,x43,x39,x40,x41,x45,x47,x48,x54,x58,x61,x63,x51,x52,x53,x56,x57] [946133302614645316161008703111289, 946133302614645316161008703111288, 946133302614645316161008703111286, 946133302614645316161008703111287, 946133302614645316161008703111290, 946133302614645316161008703111291, 946133302614645316161008703111263, 946133302614645316161008703111262, 946133302614645316161008703111265, 946133302614645316161008703111264, 946133302614645316161008703111260, 946133302614645316161008703111261, 946133302614645316161008703111270, 946133302614645316161008703111271, 946133302614645316161008703111267, 946133302614645316161008703111266, 946133302614645316161008703111269, 946133302614645316161008703111268] sub18_16 (by decide +kernel)
  private theorem end18_16_11x1 : Remainder graph18_16.1 u18_16_11x1 18 reps18_16 := by
    apply split_at [x12]
    have h : ends graph18_16.1 u18_16_11x1 [x12] = [u18_16_11x1x0,u18_16_11x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_11x1x0,List.forall_mem_cons.mpr ⟨end18_16_11x1x1,(by simp)⟩⟩
  private theorem end18_16_11x2 : Remainder graph18_16.1 u18_16_11x2 18 reps18_16 :=
    close reps18_16 [x12,x11,x14,x21,x23,x25,x43,x30,x38,x40,x41,x54,x58,x61,x63,x31,x32,x33,x34,x47,x48,x51,x52,x53,x56,x57,x60] [946133302614645316161008703111293, 946133302614645316161008703111297, 946133302614645316161008703111296, 946133302614645316161008703111292, 946133302614645316161008703111294, 946133302614645316161008703111295, 946133302614645316161008703111273, 946133302614645316161008703111272, 946133302614645316161008703111275, 946133302614645316161008703111274] sub18_16 (by decide +kernel)
  theorem end18_16_11 : Remainder graph18_16.1 s18_16_11 18 reps18_16 := by
    apply split_at [x13]
    have h : ends graph18_16.1 s18_16_11 [x13] = [u18_16_11x0,u18_16_11x1,u18_16_11x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_11x0,List.forall_mem_cons.mpr ⟨end18_16_11x1,List.forall_mem_cons.mpr ⟨end18_16_11x2,(by simp)⟩⟩⟩
  private theorem end18_16_12x0x0 : Remainder graph18_16.1 u18_16_12x0x0 18 reps18_16 :=
    close reps18_16 [x18,x23,x25,x27,x30,x36,x33,x34,x37,x43,x40,x41,x44,x46,x47,x48,x50,x61,x63,x65,x56,x57,x59,x62] [946133302614645316161008703111541, 946133302614645316161008703111496, 946133302614645316161008703111523, 946133302614645316161008703111498, 946133302614645316161008703111494, 946133302614645316161008703111495, 946133302614645316161008703111510, 946133302614645316161008703111497, 946133302614645316161008703111509, 946133302614645316161008703111499, 946133302614645316161008703111542, 946133302614645316161008703111524, 946133302614645316161008703111543, 946133302614645316161008703111480, 946133302614645316161008703111525, 946133302614645316161008703111481] sub18_16 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_16_12x0x1 : Remainder graph18_16.1 u18_16_12x0x1 18 reps18_16 :=
    close reps18_16 [x14,x23,x24,x25,x30,x36,x32,x33,x34,x43,x38,x40,x41,x54,x61,x63,x45,x46,x47,x51,x52,x53,x56,x57,x60] [946133302614645316161008703111544, 946133302614645316161008703111473, 946133302614645316161008703111429, 946133302614645316161008703111426, 946133302614645316161008703111472, 946133302614645316161008703111545, 946133302614645316161008703111546, 946133302614645316161008703111466, 946133302614645316161008703111518, 946133302614645316161008703111467] sub18_16 (by decide +kernel)
  private theorem end18_16_12x0 : Remainder graph18_16.1 u18_16_12x0 18 reps18_16 := by
    apply split_at [x13]
    have h : ends graph18_16.1 u18_16_12x0 [x13] = [u18_16_12x0x0,u18_16_12x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_12x0x0,List.forall_mem_cons.mpr ⟨end18_16_12x0x1,(by simp)⟩⟩
  private theorem end18_16_12x1 : Remainder graph18_16.1 u18_16_12x1 18 reps18_16 :=
    close reps18_16 [x21,x11,x14,x18,x23,x25,x27,x36,x33,x43,x38,x40,x41,x44,x61,x63,x46,x47,x48,x50,x56,x57,x59,x62] [946133302614645316161008703111520, 946133302614645316161008703111521, 946133302614645316161008703111484, 946133302614645316161008703111488, 946133302614645316161008703111522, 946133302614645316161008703111412, 946133302614645316161008703111458, 946133302614645316161008703111413] sub18_16 (by decide +kernel)
  private theorem end18_16_12x2 : Remainder graph18_16.1 u18_16_12x2 18 reps18_16 :=
    close reps18_16 [x13,x11,x21,x23,x36,x30,x34,x43,x54,x61,x63,x39,x40,x41,x46,x47,x48,x51,x52,x53] [946133302614645316161008703111508, 946133302614645316161008703111461, 946133302614645316161008703111527, 946133302614645316161008703111526, 946133302614645316161008703111459, 946133302614645316161008703111460] sub18_16 (by decide +kernel)
  theorem end18_16_12 : Remainder graph18_16.1 s18_16_12 18 reps18_16 := by
    apply split_at [x12]
    have h : ends graph18_16.1 s18_16_12 [x12] = [u18_16_12x0,u18_16_12x1,u18_16_12x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_12x0,List.forall_mem_cons.mpr ⟨end18_16_12x1,List.forall_mem_cons.mpr ⟨end18_16_12x2,(by simp)⟩⟩⟩
  private theorem end18_16_13x0x0 : Remainder graph18_16.1 u18_16_13x0x0 18 reps18_16 :=
    close reps18_16 [x17,x23,x24,x25,x30,x31,x32,x33,x34,x43,x38,x40,x41,x54,x58,x61,x63,x45,x46,x47,x48,x51,x52,x53,x57] [946133302614645316161008703111216, 946133302614645316161008703111217, 946133302614645316161008703111218, 946133302614645316161008703111219, 946133302614645316161008703111223, 946133302614645316161008703111222, 946133302614645316161008703111220, 946133302614645316161008703111221] sub18_16 (by decide +kernel)
  private theorem end18_16_13x0x1 : Remainder graph18_16.1 u18_16_13x0x1 18 reps18_16 :=
    close reps18_16 [x18,x23,x25,x27,x30,x34,x31,x33,x37,x43,x38,x40,x44,x61,x47,x60,x62,x58,x63,x65,x46,x48,x50,x57,x59] [946133302614645316161008703111224, 946133302614645316161008703111226, 946133302614645316161008703111225, 946133302614645316161008703111227, 946133302614645316161008703111230, 946133302614645316161008703111228, 946133302614645316161008703111231, 946133302614645316161008703111229] sub18_16 (by decide +kernel)
  private theorem end18_16_13x0 : Remainder graph18_16.1 u18_16_13x0 18 reps18_16 := by
    apply split_at [x13]
    have h : ends graph18_16.1 u18_16_13x0 [x13] = [u18_16_13x0x0,u18_16_13x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_13x0x0,List.forall_mem_cons.mpr ⟨end18_16_13x0x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_16_13x1 : Remainder graph18_16.1 u18_16_13x1 18 reps18_16 :=
    close reps18_16 [x18,x12,x21,x23,x25,x43,x54,x58,x61,x63,x31,x32,x33,x34,x38,x39,x40,x41,x45,x46,x47,x48,x51,x53,x57] [946133302614645316161008703111234, 946133302614645316161008703111232, 946133302614645316161008703111233, 946133302614645316161008703111235, 946133302614645316161008703111240, 946133302614645316161008703111237, 946133302614645316161008703111238, 946133302614645316161008703111239, 946133302614645316161008703111241, 946133302614645316161008703111236] sub18_16 (by decide +kernel)
  private theorem end18_16_13x2x0 : Remainder graph18_16.1 u18_16_13x2x0 18 reps18_16 :=
    close reps18_16 [x17,x21,x23,x25,x31,x33,x34,x37,x43,x38,x40,x41,x44,x63,x48,x57,x60,x58,x65] [946133302614645316161008703111246, 946133302614645316161008703111247, 946133302614645316161008703111252, 946133302614645316161008703111253] sub18_16 (by decide +kernel)
  private theorem end18_16_13x2x1 : Remainder graph18_16.1 u18_16_13x2x1 18 reps18_16 :=
    close reps18_16 [x13,x21,x23,x24,x30,x31,x33,x34,x63,x48,x53,x57,x60,x43,x54,x58,x61,x38,x39,x40,x45,x46,x51,x52] [946133302614645316161008703111244, 946133302614645316161008703111245, 946133302614645316161008703111256, 946133302614645316161008703111257, 946133302614645316161008703111258, 946133302614645316161008703111259] sub18_16 (by decide +kernel)
  private theorem end18_16_13x2x2 : Remainder graph18_16.1 u18_16_13x2x2 18 reps18_16 :=
    close reps18_16 [x13,x21,x23,x25,x30,x31,x33,x37,x60,x61,x41,x47,x62,x63,x48,x57,x64,x43,x58,x65,x38,x40,x46,x50,x59] [946133302614645316161008703111243, 946133302614645316161008703111242, 946133302614645316161008703111249, 946133302614645316161008703111248, 946133302614645316161008703111251, 946133302614645316161008703111250, 946133302614645316161008703111255, 946133302614645316161008703111254] sub18_16 (by decide +kernel)
  private theorem end18_16_13x2 : Remainder graph18_16.1 u18_16_13x2 18 reps18_16 := by
    apply split_at [x12]
    have h : ends graph18_16.1 u18_16_13x2 [x12] = [u18_16_13x2x0,u18_16_13x2x1,u18_16_13x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_13x2x0,List.forall_mem_cons.mpr ⟨end18_16_13x2x1,List.forall_mem_cons.mpr ⟨end18_16_13x2x2,(by simp)⟩⟩⟩
  theorem end18_16_13 : Remainder graph18_16.1 s18_16_13 18 reps18_16 := by
    apply split_at [x11]
    have h : ends graph18_16.1 s18_16_13 [x11] = [u18_16_13x0,u18_16_13x1,u18_16_13x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_13x0,List.forall_mem_cons.mpr ⟨end18_16_13x1,List.forall_mem_cons.mpr ⟨end18_16_13x2,(by simp)⟩⟩⟩
  private theorem end18_16_14x0x0 : Remainder graph18_16.1 u18_16_14x0x0 18 reps18_16 :=
    close reps18_16 [x17,x23,x24,x25,x30,x36,x31,x32,x33,x43,x38,x40,x41,x54,x61,x63,x45,x46,x47,x48,x51,x52,x57] [946133302614645316161008703111436, 946133302614645316161008703111432, 946133302614645316161008703111422, 946133302614645316161008703111423] sub18_16 (by decide +kernel)
  private theorem end18_16_14x0x1 : Remainder graph18_16.1 u18_16_14x0x1 18 reps18_16 :=
    close reps18_16 [x18,x23,x25,x27,x30,x36,x31,x33,x37,x43,x38,x40,x44,x61,x47,x56,x62,x63,x48,x57] [946133302614645316161008703111492, 946133302614645316161008703111493, 946133302614645316161008703111512, 946133302614645316161008703111511, 946133302614645316161008703111478, 946133302614645316161008703111479, 946133302614645316161008703111517, 946133302614645316161008703111516] sub18_16 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_16_14x0 : Remainder graph18_16.1 u18_16_14x0 18 reps18_16 := by
    apply split_at [x13]
    have h : ends graph18_16.1 u18_16_14x0 [x13] = [u18_16_14x0x0,u18_16_14x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_14x0x0,List.forall_mem_cons.mpr ⟨end18_16_14x0x1,(by simp)⟩⟩
  private theorem end18_16_14x1 : Remainder graph18_16.1 u18_16_14x1 18 reps18_16 :=
    close reps18_16 [x12,x17,x21,x23,x25,x36,x43,x54,x61,x63,x31,x32,x33,x38,x39,x40,x45,x46,x47,x48,x51,x52,x56,x57] [946133302614645316161008703111551, 946133302614645316161008703111552, 946133302614645316161008703111437, 946133302614645316161008703111433, 946133302614645316161008703111553, 946133302614645316161008703111554, 946133302614645316161008703111424, 946133302614645316161008703111425] sub18_16 (by decide +kernel)
  private theorem end18_16_14x2 : Remainder graph18_16.1 u18_16_14x2 18 reps18_16 :=
    close reps18_16 [x12,x13,x17,x21,x23,x25,x63,x48,x57,x60,x64,x36,x43,x61,x65,x30,x31,x33,x38,x40,x44,x46,x47,x56,x62] [946133302614645316161008703111452, 946133302614645316161008703111555, 946133302614645316161008703111453, 946133302614645316161008703111556, 946133302614645316161008703111410, 946133302614645316161008703111455, 946133302614645316161008703111454, 946133302614645316161008703111513, 946133302614645316161008703111411, 946133302614645316161008703111457, 946133302614645316161008703111456, 946133302614645316161008703111507] sub18_16 (by decide +kernel)
  theorem end18_16_14 : Remainder graph18_16.1 s18_16_14 18 reps18_16 := by
    apply split_at [x11]
    have h : ends graph18_16.1 s18_16_14 [x11] = [u18_16_14x0,u18_16_14x1,u18_16_14x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_14x0,List.forall_mem_cons.mpr ⟨end18_16_14x1,List.forall_mem_cons.mpr ⟨end18_16_14x2,(by simp)⟩⟩⟩
  private theorem end18_16_15x0x0 : Remainder graph18_16.1 u18_16_15x0x0 18 reps18_16 :=
    close reps18_16 [x17,x23,x24,x25,x30,x36,x31,x32,x34,x43,x38,x40,x41,x54,x58,x63,x45,x46,x47,x48,x51,x52,x53,x56,x57] [946133302614645316161008703111382, 946133302614645316161008703111380, 946133302614645316161008703111393, 946133302614645316161008703111392, 946133302614645316161008703111390, 946133302614645316161008703111378, 946133302614645316161008703111391, 946133302614645316161008703111379] sub18_16 (by decide +kernel)
  private theorem end18_16_15x0x1 : Remainder graph18_16.1 u18_16_15x0x1 18 reps18_16 :=
    close reps18_16 [x18,x23,x25,x27,x30,x34,x36,x31,x37,x43,x38,x40,x44,x47,x56,x60,x62,x58,x63,x65,x46,x50] [946133302614645316161008703111396, 946133302614645316161008703111394, 946133302614645316161008703111388, 946133302614645316161008703111397, 946133302614645316161008703111389, 946133302614645316161008703111398] sub18_16 (by decide +kernel)
  private theorem end18_16_15x0 : Remainder graph18_16.1 u18_16_15x0 18 reps18_16 := by
    apply split_at [x13]
    have h : ends graph18_16.1 u18_16_15x0 [x13] = [u18_16_15x0x0,u18_16_15x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_15x0x0,List.forall_mem_cons.mpr ⟨end18_16_15x0x1,(by simp)⟩⟩
  private theorem end18_16_15x1 : Remainder graph18_16.1 u18_16_15x1 18 reps18_16 :=
    close reps18_16 [x18,x12,x21,x25,x36,x43,x54,x58,x63,x32,x34,x38,x39,x41,x45,x46,x47,x48,x51,x56] [946133302614645316161008703111399, 946133302614645316161008703111400, 946133302614645316161008703111383, 946133302614645316161008703111381] sub18_16 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_16_15x2x0 : Remainder graph18_16.1 u18_16_15x2x0 18 reps18_16 :=
    close reps18_16 [x25,x12,x13,x17,x36,x30,x34,x37,x48,x38,x46,x47,x50,x63,x57,x60,x64,x43,x58,x65,x40,x41,x44,x56,x62] [946133302614645316161008703111401, 946133302614645316161008703111384, 946133302614645316161008703111385, 946133302614645316161008703111374, 946133302614645316161008703111373, 946133302614645316161008703111372, 946133302614645316161008703111402, 946133302614645316161008703111403] sub18_16 (by decide +kernel)
  private theorem end18_16_15x2x1 : Remainder graph18_16.1 u18_16_15x2x1 18 reps18_16 :=
    close reps18_16 [x23,x12,x13,x15,x36,x30,x31,x63,x48,x53,x57,x60,x43,x54,x58,x38,x40,x41,x45,x51,x52] [946133302614645316161008703111375, 946133302614645316161008703111386, 946133302614645316161008703111387, 946133302614645316161008703111395, 946133302614645316161008703111377, 946133302614645316161008703111376] sub18_16 (by decide +kernel)
  private theorem end18_16_15x2 : Remainder graph18_16.1 u18_16_15x2 18 reps18_16 := by
    apply split_at [x21]
    have h : ends graph18_16.1 u18_16_15x2 [x21] = [u18_16_15x2x0,u18_16_15x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_15x2x0,List.forall_mem_cons.mpr ⟨end18_16_15x2x1,(by simp)⟩⟩
  theorem end18_16_15 : Remainder graph18_16.1 s18_16_15 18 reps18_16 := by
    apply split_at [x11]
    have h : ends graph18_16.1 s18_16_15 [x11] = [u18_16_15x0,u18_16_15x1,u18_16_15x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_15x0,List.forall_mem_cons.mpr ⟨end18_16_15x1,List.forall_mem_cons.mpr ⟨end18_16_15x2,(by simp)⟩⟩⟩
  private theorem end18_16_16x0 : Remainder graph18_16.1 u18_16_16x0 18 reps18_16 :=
    close reps18_16 [x12,x17,x18,x22,x25,x27,x31,x38,x46,x48,x50,x36,x43,x61,x63,x65,x33,x34,x40,x41,x56,x59,x62] [946133302897987305133188422566161, 946133302897987305133188422566160, 946133302897987305133188422566221, 946133302897987305133188422566222, 946133302897987305133188422566283, 946133302897987305133188422566223, 946133302897987305133188422566207, 946133302897987305133188422566203] sub18_16 (by decide +kernel)
  private theorem end18_16_16x1x0 : Remainder graph18_16.1 u18_16_16x1x0 18 reps18_16 :=
    close reps18_16 [x17,x23,x22,x25,x36,x30,x32,x33,x34,x38,x45,x46,x48,x43,x54,x61,x63,x39,x40,x41,x51,x52,x56,x57] [946133302897987305133188422566224, 946133302897987305133188422566165, 946133302897987305133188422566167, 946133302897987305133188422566225, 946133302897987305133188422566253, 946133302897987305133188422566254, 946133302897987305133188422566163, 946133302897987305133188422566166, 946133302897987305133188422566280, 946133302897987305133188422566281, 946133302897987305133188422566162, 946133302897987305133188422566164, 946133302897987305133188422566226, 946133302897987305133188422566141, 946133302897987305133188422566255, 946133302897987305133188422566140] sub18_16 (by decide +kernel)
  private theorem end18_16_16x1x1 : Remainder graph18_16.1 u18_16_16x1x1 18 reps18_16 :=
    close reps18_16 [x14,x22,x23,x25,x36,x30,x31,x32,x33,x61,x41,x52,x56,x60,x43,x54,x63,x39,x40,x45,x46,x53] [946133302897987305133188422566258, 946133302897987305133188422566188, 946133302897987305133188422566259, 946133302897987305133188422566150, 946133302897987305133188422566151, 946133302897987305133188422566190] sub18_16 (by decide +kernel)
  private theorem end18_16_16x1 : Remainder graph18_16.1 u18_16_16x1 18 reps18_16 := by
    apply split_at [x12]
    have h : ends graph18_16.1 u18_16_16x1 [x12] = [u18_16_16x1x0,u18_16_16x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_16x1x0,List.forall_mem_cons.mpr ⟨end18_16_16x1x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_16_16x2x0 : Remainder graph18_16.1 u18_16_16x2x0 18 reps18_16 :=
    close reps18_16 [x17,x23,x22,x25,x36,x30,x33,x34,x37,x48,x38,x46,x50,x63,x57,x60,x64,x43,x61,x65,x40,x41,x44,x56,x59] [946133302897987305133188422566256, 946133302897987305133188422566125, 946133302897987305133188422566282, 946133302897987305133188422566124, 946133302897987305133188422566126, 946133302897987305133188422566169, 946133302897987305133188422566168, 946133302897987305133188422566257] sub18_16 (by decide +kernel)
  private theorem end18_16_16x2x1 : Remainder graph18_16.1 u18_16_16x2x1 18 reps18_16 :=
    close reps18_16 [x12,x23,x22,x24,x48,x31,x63,x53,x57,x60,x36,x43,x54,x61,x30,x32,x33,x39,x40,x52,x56] [946133302897987305133188422566170, 946133302897987305133188422566260, 946133302897987305133188422566128, 946133302897987305133188422566127, 946133302897987305133188422566129, 946133302897987305133188422566171] sub18_16 (by decide +kernel)
  private theorem end18_16_16x2 : Remainder graph18_16.1 u18_16_16x2 18 reps18_16 := by
    apply split_at [x14]
    have h : ends graph18_16.1 u18_16_16x2 [x14] = [u18_16_16x2x0,u18_16_16x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_16x2x0,List.forall_mem_cons.mpr ⟨end18_16_16x2x1,(by simp)⟩⟩
  theorem end18_16_16 : Remainder graph18_16.1 s18_16_16 18 reps18_16 := by
    apply split_at [x11]
    have h : ends graph18_16.1 s18_16_16 [x11] = [u18_16_16x0,u18_16_16x1,u18_16_16x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_16x0,List.forall_mem_cons.mpr ⟨end18_16_16x1,List.forall_mem_cons.mpr ⟨end18_16_16x2,(by simp)⟩⟩⟩
  private theorem end18_16_17x0x0 : Remainder graph18_16.1 u18_16_17x0x0 18 reps18_16 :=
    close reps18_16 [x17,x21,x22,x23,x24,x25,x31,x32,x33,x34,x38,x43,x39,x40,x47,x48,x54,x58,x61,x63,x51,x52,x53,x56,x57] [946133302614645316161008703111203, 946133302614645316161008703111202, 946133302614645316161008703111191, 946133302614645316161008703111190, 946133302614645316161008703111193, 946133302614645316161008703111192, 946133302614645316161008703111187, 946133302614645316161008703111186] sub18_16 (by decide +kernel)
  private theorem end18_16_17x0x1 : Remainder graph18_16.1 u18_16_17x0x1 18 reps18_16 :=
    close reps18_16 [x18,x21,x22,x23,x25,x27,x31,x34,x33,x37,x38,x43,x40,x44,x48,x61,x56,x60,x62,x58,x63,x65,x57,x59] [946133302614645316161008703111178, 946133302614645316161008703111179, 946133302614645316161008703111177, 946133302614645316161008703111176] sub18_16 (by decide +kernel)
  private theorem end18_16_17x0x2 : Remainder graph18_16.1 u18_16_17x0x2 18 reps18_16 :=
    close reps18_16 [x17,x21,x22,x23,x27,x31,x33,x34,x37,x38,x43,x40,x44,x47,x50,x63,x57,x60,x64,x58] [946133302614645316161008703111196, 946133302614645316161008703111204] sub18_16 (by decide +kernel)
  private theorem end18_16_17x0 : Remainder graph18_16.1 u18_16_17x0 18 reps18_16 := by
    apply split_at [x14]
    have h : ends graph18_16.1 u18_16_17x0 [x14] = [u18_16_17x0x0,u18_16_17x0x1,u18_16_17x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_17x0x0,List.forall_mem_cons.mpr ⟨end18_16_17x0x1,List.forall_mem_cons.mpr ⟨end18_16_17x0x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_16_17x1x0 : Remainder graph18_16.1 u18_16_17x1x0 18 reps18_16 :=
    close reps18_16 [x17,x21,x22,x23,x24,x25,x30,x31,x33,x34,x43,x39,x40,x45,x47,x48,x54,x58,x61,x63,x51,x52,x53,x56,x57] [946133302614645316161008703111199, 946133302614645316161008703111198, 946133302614645316161008703111183, 946133302614645316161008703111184, 946133302614645316161008703111210, 946133302614645316161008703111211, 946133302614645316161008703111212, 946133302614645316161008703111197, 946133302614645316161008703111189, 946133302614645316161008703111188] sub18_16 (by decide +kernel)
  private theorem end18_16_17x1x1 : Remainder graph18_16.1 u18_16_17x1x1 18 reps18_16 :=
    close reps18_16 [x18,x21,x22,x23,x25,x27,x30,x31,x33,x37,x43,x40,x44,x47,x48,x50,x61,x56,x60,x62,x58,x63,x65,x57,x59] [946133302614645316161008703111200, 946133302614645316161008703111201, 946133302614645316161008703111180, 946133302614645316161008703111213, 946133302614645316161008703111214, 946133302614645316161008703111215, 946133302614645316161008703111182, 946133302614645316161008703111181] sub18_16 (by decide +kernel)
  private theorem end18_16_17x1 : Remainder graph18_16.1 u18_16_17x1 18 reps18_16 := by
    apply split_at [x12]
    have h : ends graph18_16.1 u18_16_17x1 [x12] = [u18_16_17x1x0,u18_16_17x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_17x1x0,List.forall_mem_cons.mpr ⟨end18_16_17x1x1,(by simp)⟩⟩
  private theorem end18_16_17x2 : Remainder graph18_16.1 u18_16_17x2 18 reps18_16 :=
    close reps18_16 [x12,x14,x17,x22,x21,x23,x24,x25,x43,x30,x38,x54,x58,x61,x63,x31,x32,x33,x34,x45,x47,x48,x51,x53,x56,x57,x60] [946133302614645316161008703111185, 946133302614645316161008703111207, 946133302614645316161008703111206, 946133302614645316161008703111205, 946133302614645316161008703111208, 946133302614645316161008703111209, 946133302614645316161008703111195, 946133302614645316161008703111194] sub18_16 (by decide +kernel)
  theorem end18_16_17 : Remainder graph18_16.1 s18_16_17 18 reps18_16 := by
    apply split_at [x13]
    have h : ends graph18_16.1 s18_16_17 [x13] = [u18_16_17x0,u18_16_17x1,u18_16_17x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_17x0,List.forall_mem_cons.mpr ⟨end18_16_17x1,List.forall_mem_cons.mpr ⟨end18_16_17x2,(by simp)⟩⟩⟩
  theorem end18_16_18 : Remainder graph18_16.1 s18_16_18 18 reps18_16 :=
    close reps18_16 [x27,x13,x17,x18,x12,x14,x22,x25,x21,x40,x41,x30,x59,x33,x46,x60,x62,x34,x64,x50] [946151871716341401575525464670214, 946133302614645316161008703111173] sub18_16 (by decide +kernel)
  theorem end18_16_19 : Remainder graph18_16.1 s18_16_19 18 reps18_16 :=
    close reps18_16 [x13,x17,x18,x12,x14,x22,x25,x27,x21,x40,x44,x59,x33,x46,x60,x62,x34,x47,x64,x37] [946151871716341401575525464670211, 946133302614645316161008703111170, 946151871716341401575525464670215, 946133302614645316161008703111168] sub18_16 (by decide +kernel)
  theorem end18_16_20 : Remainder graph18_16.1 s18_16_20 18 reps18_16 :=
    close reps18_16 [x13,x17,x18,x12,x14,x22,x25,x27,x21,x23,x40,x44,x57] [] sub18_16 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_16_21 : Remainder graph18_16.1 s18_16_21 18 reps18_16 :=
    close reps18_16 [x13,x17,x18,x12,x14,x22,x25,x27,x21,x23,x40,x44,x57,x59,x33,x60,x62,x34,x37] [946151871716341401575525464670212, 946133302614645316161008703111169] sub18_16 (by decide +kernel)
  theorem end18_16_22 : Remainder graph18_16.1 s18_16_22 18 reps18_16 :=
    close reps18_16 [x13,x17,x18,x12,x22,x25,x27,x21,x23,x40,x41,x44,x57] [] sub18_16 (by decide +kernel)
  private theorem end18_16_23x0 : Remainder graph18_16.1 u18_16_23x0 18 reps18_16 :=
    close reps18_16 [x22,x14,x17,x18,x21,x23,x25,x27,x36,x31,x33,x43,x40,x41,x44,x61,x63,x46,x47,x48,x50,x56,x57,x60,x62,x64] [946133302614645316161008703111435, 946133302614645316161008703111547, 946133302614645316161008703111482, 946133302614645316161008703111548, 946133302614645316161008703111476, 946133302614645316161008703111471, 946133302614645316161008703111427, 946133302614645316161008703111549, 946133302614645316161008703111419, 946133302614645316161008703111477, 946133302614645316161008703111550, 946133302614645316161008703111463] sub18_16 (by decide +kernel)
  private theorem end18_16_23x1 : Remainder graph18_16.1 u18_16_23x1 18 reps18_16 :=
    close reps18_16 [x13,x17,x18,x21,x23,x22,x25,x27,x36,x30,x33,x37,x46,x47,x48,x50,x43,x61,x63,x65,x40,x41,x44,x56,x57,x62] [946133302614645316161008703111434, 946133302614645316161008703111500, 946133302614645316161008703111490, 946133302614645316161008703111491, 946133302614645316161008703111515, 946133302614645316161008703111514] sub18_16 (by decide +kernel)
  private theorem end18_16_23x2 : Remainder graph18_16.1 u18_16_23x2 18 reps18_16 :=
    close reps18_16 [x13,x14,x21,x22,x23,x24,x25,x36,x30,x31,x33,x43,x54,x61,x63,x39,x40,x45,x47,x51,x53,x56] [946133302614645316161008703111469, 946133302614645316161008703111519] sub18_16 (by decide +kernel)
  theorem end18_16_23 : Remainder graph18_16.1 s18_16_23 18 reps18_16 := by
    apply split_at [x12]
    have h : ends graph18_16.1 s18_16_23 [x12] = [u18_16_23x0,u18_16_23x1,u18_16_23x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_16_23x0,List.forall_mem_cons.mpr ⟨end18_16_23x1,List.forall_mem_cons.mpr ⟨end18_16_23x2,(by simp)⟩⟩⟩
  theorem end18_16_24 : Remainder graph18_16.1 s18_16_24 18 reps18_16 :=
    close reps18_16 [x22,x21,x23,x27,x31,x36,x32,x33,x38,x41,x43,x40,x45,x46,x60,x61,x52,x56,x63,x57] [946133302614645316161008703111428, 946133302614645316161008703111462, 946133302614645316161008703111558, 946133302897987305133188422566252] sub18_16 (by decide +kernel)
  theorem end18_16_25 : Remainder graph18_16.1 s18_16_25 18 reps18_16 :=
    close reps18_16 [x22,x21,x23,x27,x31,x36,x32,x33,x41,x43,x39,x40,x48,x45,x46,x60,x61,x52,x63,x57] [946133302897987305133188422566206, 946133302614645316161008703111474, 946133302614645316161008703111559, 946133302897987305133188422566195] sub18_16 (by decide +kernel)
  theorem end18_16_26 : Remainder graph18_16.1 s18_16_26 18 reps18_16 :=
    close reps18_16 [x21,x22,x23,x27,x31,x34,x36,x33,x41,x43,x39,x40,x48,x45,x46,x61,x52,x56,x63,x57] [946133302897987305133188422566158, 946133302897987305133188422566159, 946133302897987305133188422566277, 946133302614645316161008703111418] sub18_16 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_16_0 : Remainder graph18_16.1 s18_16_27 18 reps18_16 := by
    apply branch18_16_0
    unfold kids18_16_0
    exact List.forall_mem_cons.mpr ⟨end18_16_0,List.forall_mem_cons.mpr ⟨end18_16_1,List.forall_mem_cons.mpr ⟨end18_16_2,List.forall_mem_cons.mpr ⟨end18_16_3,List.forall_mem_cons.mpr ⟨end18_16_4,List.forall_mem_cons.mpr ⟨end18_16_5,List.forall_mem_cons.mpr ⟨end18_16_6,(by simp)⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_16_1 : Remainder graph18_16.1 s18_16_28 18 reps18_16 := by
    apply branch18_16_1
    unfold kids18_16_1
    exact List.forall_mem_cons.mpr ⟨end18_16_8,List.forall_mem_cons.mpr ⟨end18_16_9,List.forall_mem_cons.mpr ⟨end18_16_10,(by simp)⟩⟩⟩
  private theorem joined18_16_2 : Remainder graph18_16.1 s18_16_29 18 reps18_16 := by
    apply branch18_16_2
    unfold kids18_16_2
    exact List.forall_mem_cons.mpr ⟨end18_16_18,List.forall_mem_cons.mpr ⟨end18_16_19,List.forall_mem_cons.mpr ⟨end18_16_20,List.forall_mem_cons.mpr ⟨end18_16_21,List.forall_mem_cons.mpr ⟨end18_16_22,(by simp)⟩⟩⟩⟩⟩
  private theorem joined18_16_3 : Remainder graph18_16.1 s18_16_30 18 reps18_16 := by
    apply branch18_16_3
    unfold kids18_16_3
    exact List.forall_mem_cons.mpr ⟨end18_16_24,List.forall_mem_cons.mpr ⟨end18_16_25,List.forall_mem_cons.mpr ⟨end18_16_26,(by simp)⟩⟩⟩
  private theorem joined18_16_4 : Remainder graph18_16.1 s18_16_31 18 reps18_16 := by
    apply branch18_16_4
    unfold kids18_16_4
    exact List.forall_mem_cons.mpr ⟨joined18_16_0,List.forall_mem_cons.mpr ⟨end18_16_7,List.forall_mem_cons.mpr ⟨joined18_16_1,List.forall_mem_cons.mpr ⟨end18_16_11,List.forall_mem_cons.mpr ⟨end18_16_12,List.forall_mem_cons.mpr ⟨end18_16_13,List.forall_mem_cons.mpr ⟨end18_16_14,List.forall_mem_cons.mpr ⟨end18_16_15,List.forall_mem_cons.mpr ⟨end18_16_16,List.forall_mem_cons.mpr ⟨end18_16_17,List.forall_mem_cons.mpr ⟨joined18_16_2,List.forall_mem_cons.mpr ⟨end18_16_23,List.forall_mem_cons.mpr ⟨joined18_16_3,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_16 : Pack.Checked graph18_16.1 18 reps18_16 :=
  Orchard.Stage.finish joined18_16_4
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases18_16 : List Nat := []
def set18_16_0 : List Pair := (Classify.Pack.Term.reps18_16.drop 0).zip [.a 0xb3847a0437916277805681546f6230413520123512350 0xe0040786 79 [0x28303e0100f0203180000459b,0xc50034400cc300a4200046ab,0xc600445012c40234301442000589a],.s 0x5010004000208000a01000140004000000486080202c00410000000b600220096000c,.a 0xb3845a0437916258071572456f6230f41300123512350 0xc1830000 4 [0x2b0c4ac1097411158029a0041408640008a841990425610a60114400088082120820830c0f468,0x6021048222a045540860c20c056ab,0x1810c482108041100804c2080579b,0x1c10c402108041261064c1100589a],.s 0x400000103010001002200810000010040120000001a019a02040088000e0101,.a 0x9182620137134565038bb3647f38a06847a04a784a780 0x60040123 1 [0xc4020302c201010004245,0x8301c2020101400004579],.s 0x8092000061108044808200010008005040060080811980402100200a42122009c062b,.s 0x20001010100050004030000000150030000000098000a0012030a00980100,.s 0xa0011001000420927080700010502041403720002031203e801061222108a052d]
def set18_16_8 : List Pair := (Classify.Pack.Term.reps18_16.drop 8).zip [.s 0x10000002101481009002210010401050004020300040608b010ea00a20022019e0408,.s 0x2101090029000301aa100304031408050803d80510099010ce008e09280108012f,.s 0x240081100a0002100a00c30000040200dc0000094809040402018200160108,.s 0x321000001010027100a0503000300a222a8040802d8038008c801c4040401280916022d,.s 0x420003400b4202010300220101030314c408b0018200d0141001c2008008280046002c,.s 0x200000002100ca00020000100100032102080a01a80102080011e200a0002200060627,.s 0x42020300224023500009071001000011e40522020010120010126e0026002801500500,.a 0x9152720135134686a375580b4b387af84700374a374a0 0x60000129 1 [0xc501840243018200c1000569b,0x8401c3020201c10080000589a]]
def set18_16_16 : List Pair := (Classify.Pack.Term.reps18_16.drop 16).zip [.s 0x304041206170042020a1301014100a300e00050008e034008a801c004a401a041520429,.s 0x100180011004600120311010110030000011a058604c0082800c601ac102200060104,.s 0x20000000210061210a01201001040305000402038e0412080210f800a80022010e0804,.a 0x9152720134136486b47ab3578805a3f57400374a374a0 0x400a0000 1 [0x2140e201030003256,0xa080800002689,0x8200019ab],.s 0x800030000000a0006000114020004056201840002000200620002110000c2012c,.s 0x800210020000a0021100014021402040a03a60502100010300000002803980229,.s 0x290000092100a5104101212003010005000000004c04963188006800a4212809040900,.a 0x9152720134138466a37bb3548805a7f57400374a374a0 0x40040123 2 [0x31006081030003256,0x60810000029ab]]
def set18_16_24 : List Pair := (Classify.Pack.Term.reps18_16.drop 24).zip [.s 0x5040128000d0508110300a2008211430500000001d600d411ba212000a40928001a0900,.s 0x1000800040002060902820110000000080480050e000400e2010000ac102209ce002d,.s 0xa010b0009010200060c0300000d0003d800000a18028e000a0a0001120101,.s 0x11200000008000000050004000010040934020200040332021210200a0a001c002d,.s 0x20001200020285021122010808010104d8101801082100008c000a00aa0088059a0407,.s 0x2100080000000301230001200511020902020200a6281601ac086a0006120a03cc092c,.s 0x2060602030601040301000091028200e000d221340108018811d201ae010000dc1229,.s 0x2401610508010900231010004105020002200610a80102008a04aa002201120a2d]
def set18_16_32 : List Pair := (Classify.Pack.Term.reps18_16.drop 32).zip [.s 0x50100020903000021010a01400040060408aa010e06e0058a000400860022009a0227,.s 0x2000000002102900090000140105020800002c040801220486042e000009960627,.s 0x20000502c51208040b0023100210a01480200011d2020400e8011204aa018200da002b,.s 0x8000001260002040902830002032011080192114810200098010605ac110009d40a2f,.s 0xa00060008040a0211001202a00158002810d6030005080110018c1100000e150a,.s 0x2064200810600010102011080000100e6002061401102008a20080000008201dc102f,.a 0xb3459a043891827805474615262375f51300123712370 0x1c0060000 441 [0xfd0210020801000268b,0x42b00808b4a08019980000369a,0x2b5010004ec100027ab],.s 0x1000003030007000400000006013201220006016a01320106020a030a0000]
def set18_16_40 : List Pair := (Classify.Pack.Term.reps18_16.drop 40).zip [.s 0x2000000010002000600040300000000940006000001500300000a020a00940109,.s 0x120080000020001001100220000000102404a4010001000000000c09aa0082405e1008,.s 0x80003045312100202020600011282008600f800381002000010e009aa110000dc002c,.s 0x42040300010001000310040321000400f00102100401a8008400ac03220004012b,.s 0x1101110012000203d20105010400030906006800a200e2011200a4088e032203160906,.s 0x50204520108241000a3000600800a83000601f2201e2060010a001411a4092830e6000b,.s 0x1000090011008200040005090109000002000a000601b000e010060a0000940509,.s 0x100001001200120001000100020902000001aa00020112016a1004000a019c0524]
def set18_16_48 : List Pair := (Classify.Pack.Term.reps18_16.drop 48).zip [.s 0xa0300004812000005011c01040402180000e3002111412430000c0501122021181049,.a 0xb3459a0437918277804583546f4120615230132513250 0x100040139 7 [0x802011f0c03b8403a01000467b,0x100600442808d100030601d02000569a,0x102180050800382020c000048ab],.s 0x80012000001c1081402b0040608060808010300f005110010040404b42230000a001b,.s 0xa000a0000000c008c000600060902000000d800000001011000000a0001020110,.a 0x9152725041130686b475b357af58403478a04a784a780 0x20000256 3 [0x810001236],.s 0x100c00180084002501010000406610140600060000090a00091c0005189000180203,.s 0x500030081100c01080811100a00660016000240b005d90228011202800080012e0245,.s 0x22000a000c140c0004000604a00504120202e100010200011000000a00002a0316]
def set18_16_56 : List Pair := (Classify.Pack.Term.reps18_16.drop 56).zip [.s 0x5000c012400000800053101540044089206000a0006c0001104000c810a20011a0043,.s 0x2400240000120000041004000609c200000a810000000108040000002001020145,.s 0x508010000210509110c01250084052011020003220102e10098001c1034123000081316,.a 0xb3459a043691826615848073572345f41200132513250 0x40000136 1 [0x81000167b,0x106070808080c0000479a],.a 0x91526250411306804a78a38b6f84507b4563465b465b3 0x60000132 1 [0x1490308014703c60205010400c30007237,0x10502440102000389b],.s 0x80008000c02000020012c00080450280a0501008006080409050400a51810083c0452,.s 0x220204110c050c0801000604800144110308e100810009001e0001001800180119,.s 0x100002020c01840504000d080604c6010c00020ae902812000011e00b10ab001360542]
def set18_16_64 : List Pair := (Classify.Pack.Term.reps18_16.drop 64).zip [.s 0x80000001400a4081200900002000a0032020000d108001011010006a5111001160052,.s 0x3010802050015010309110202000a013208c100d102c504b8011e06a10938013e1258,.s 0x3020801050025020309120102000a013202c100d108c504b80b1406a50938013e1240,.s 0x10300031100210211051202000c00000a08e0001801c00088223605a4003029000008,.s 0x1030000040409020a00010012018a042a028002d102840565213200b50128003a0619,.s 0x6052d020c04000200042a00520060043812c0005906050920022212810910021c0250,.s 0x2c01000009048b100a0400005800000a5800000194000210810928031a001e,.a 0x91527250611304804a78a38b7f85604576b35b675b673 0x40000132 3 [0x6401860186030806200810006234,0x850108050c0610081000569a]]
def set18_16_72 : List Pair := (Classify.Pack.Term.reps18_16.drop 72).zip [.a 0x91527250611304804a788b356b457af46703576a576a3 0x60020132 1 [0x8401c3020201c10080000569b],.s 0x4000018044904280002081a00820468060006d90a0005040000001509b0031a0248,.s 0x10004000b010500050305000600a001160a0206d801d50284002402b10a2801120019,.a 0x250911304504a784836b895ab9a6b7f675035b7a5b7a3 0x180040132 1 [0x66800183000439600730a0086e4807102004518e01eb06009b228021010004486000402000c168,0xcc0003458009f280129120180c80168c380fb31808270a03214400dd018029908004c02000440000d236,0x6580018280043920073080086e3807101804518a01eb04009b218021008004482000400000c247],.s 0x1000300010121010108030000000000080281000302d10881083c08b50028003a0411,.s 0x1000a0c050005020402440106004e010c200106cb02c00010120c0090122804080104,.s 0x4400050005110000021008000001e00002000c02841115000c0005002002160044,.s 0x4000804050509010104b2001a0070058800000049048004c1000c06a501a8021a0254]
def set18_16_80 : List Pair := (Classify.Pack.Term.reps18_16.drop 80).zip [.a 0xb3748a043891268807157245661423f45300132513250 0xc0080000 1 [0x240808408070000036ab,0xdc1000179a],.s 0x24041100601500421101001040084200020003008008900011001810b100200518004b,.s 0x200002013300a12101090710060004010203814091008404c8100c00b002a80226015f,.s 0x22000300811101000110000804000603414451020400d8100c00010180013e0248,.s 0x4000005000005030000000200000800ea00820014008001090024008000200100005e,.a 0x250911304804a784576b7a39ba69b8f958035b685b683 0x360000132 958 [0x295854000207a353000c133fd2002d6183510079c101d000fba817cf01aac40bce02742d254d033f8d2ecc03daccb6cb03f52de5ca035d4e1d4902477c12c80130cd9cc70076a3a8c60020e5a34500060f55c40000a70ac3000007b7420013156,0x66980e000432fb0d0014c7618c004032e60b0089818b8a00d61bb78900f787fd0800d5f7ea07008a341f0600428244050017e4db8400067ffc0300015b2d82000033fd810000041600000f234,0x52b00f0003a7260e0013a5db0d00428ecc0c009e248f0b01158dc70a017154ea09017901b4080127d02e0700b1430806004fd02f05001a2fd8040005eb73030000d3330200000dac01000f267],.s 0x1410220421156002410303014210420112009200d100880385002809b5003009121019,.s 0x24040900600005150041001040004400980011000108840b0c001811300020000c0143]
def set18_16_88 : List Pair := (Classify.Pack.Term.reps18_16.drop 88).zip [.s 0x100030004042101010806001401860810028108130085004d083c09b50228003a041b,.s 0x122000604211001080600140324081400d2080a0a85010d082418b50300003a0608,.a 0xb3459a043691267615244815780735f72300132513250 0x60040134 1 [0x143014202010140000468b,0x1c000017ab,0x101000189a],.a 0xb3459a043691268615244815780735f72300132513250 0x200c0136 1 [0xc000018ab],.s 0x10000002200861001000210000000000a02c30006090000410824002401a809280040,.s 0x504200024000610030003000010e2001000830013080102850424010800210c64010d,.s 0x2400210103100301050100100401c80112020409810198040c008500080c3e115a,.a 0x270911304804a585b479968abb3867f8a703476a476a3 0x40040000 4 [0x1000001156,0xc00001246]]
def set18_16_96 : List Pair := (Classify.Pack.Term.reps18_16.drop 96).zip [.s 0x400000000040000000400140084004800020205010002000000000c008100480102,.s 0x24012200001001000600001200009803930203080003090824002800000020010b,.s 0xc000600000000000300140012121803c300030005120000000000030003000101,.s 0x8000422141300920021004100205000040020621810280080000010320033e004b,.s 0x4010c00060806000800240004007017180ac0000100011090080000a103200a38015d,.a 0xb3459a0437912787024548162f2350615830135813580 0xa0000139 7 [0x21100b4300c080601000467b,0x200c0b0200d040640000469a,0x4420370409c000038ab],.s 0x20000c0106082200080022100220141718089302170104018c080001a91228093a0117,.s 0x2000040403002100010102102220100000011200160188010c080c01a9002903760048]
def set18_16_104 : List Pair := (Classify.Pack.Term.reps18_16.drop 104).zip [.s 0x24003014000062104130061040122408060080301729050804010002080020092e0043,.s 0x140030040310220043110610425344080400930053088101080c0c112800210c4a0218,.s 0x4000c0000000000060005000800741214009102000004110404000100000100600054,.a 0xb3459a043891278805144526761523f57300132713270 0x160060000 91 [0x4c4202fe41000268b,0x3882026d01020700000369a,0x1fc1013dc000027ab],.s 0x420010400a4400000c00a100040600088214c2082100000500050414010a01007e0052,.a 0x91526270411306804a58a38b6f84705647b34b674b673 0xa0000132 3 [0x430048b01628034902f2006c700c1803050008235,0x10800e1c03060051401c4000579a,0x247011180204000389b],.a 0xb3a48a046791526681348053752374f41200132713270 0x20020586 1 [0x80000179b,0x8203040c0000389a],.a 0x91526270411306804a58a3867f8b405746b3467b467b3 0x20060000 2 [0xc20001235,0x2040c000029ab]]
def set18_16_112 : List Pair := (Classify.Pack.Term.reps18_16.drop 112).zip [.s 0x4000002040100040024008401520000020402010000001c000d008804140506,.a 0x91526270411306804a58a38b6f84705b4673467b467b3 0xa0000132 5 [0x92005070031805450041001830006235,0x443020080440000379a],.a 0xb3846a043691267681258054751473f42300132713270 0x60040139 1 [0x8300c2000259b,0xc5018402c3020200c100057ab,0x840143020202410080000589a],.s 0xc0088000c2400210000a20018054820c202000404028000100000020818000304000b,.s 0xc00000000000200120012044a0012020204d7020001000000000c110003080409,.s 0x8000c0c060804005300b104120010035a02810892020409810800002930200032064d,.s 0x1910005240100012005011000441102030020000241009d013c10a800200120154b,.s 0x440401400744001413000001540044009a01400c06025001040414002c032908601441]
def set18_16_120 : List Pair := (Classify.Pack.Term.reps18_16.drop 120).zip [.s 0xc0000000000110c05001408c010120002041000040894000001041200000a0006,.s 0x40100001200130141000308000a0600c800c20c83021101890c2400ad032103580418,.s 0x10101400930012010200100100010a021300870310018804000005008906780155,.s 0xc000000000003000600140046111203110084030000840000000012000302050d,.s 0x342008800020104001510060400001000a0428111880030011c03810a8004160048,.s 0x501220522000101010300014210420000000300f412e1018804140089002109540018,.s 0x8000c004b0080002c051c100600841014002342a5110901b10102030c128900600042,.s 0xc00880048208b10210118300a04e610020200409110000480010c00ac1800010e001c]
def set18_16_128 : List Pair := (Classify.Pack.Term.reps18_16.drop 128).zip [.s 0x1032405220102110c050810420714000600802a7500e801a80006028d00212852020c,.s 0x24002a0003110c050910060514091600030875000901a8011c02080a090840031e,.s 0x40300008c000215020402102200a8011800a114d103810010232401880989066e125a,.s 0x50124052400010102000301421048017a0221009013e10088030e03a900210254021e,.a 0xb3a48a046991825805366127451473f42300132713270 0x180020000 22 [0x141c1813f9080a300202a8c0000456b,0x9c084021381000278a,0x555020263c0000279b],.a 0x91825270611304504a584687bb3856f8a703576a576a3 0x160020132 1 [0x24f000ece00314d0062cc006e4b010e89027008037b0703a68602f20501d80400e183004e82001201000200000f234,0x24c000ccb0026ca004cc9006b48006d47005146002ac5000ec40002c3000a679],.a 0x91825270611304504a58a37b878456f46b035b685b683 0xe0000132 17 [0x107005c600f8501d4402083016c2008010007234,0x850014400103000c2000479b],.a 0x91825270611304504a584687b837abf756035b6a5b6a3 0x120020132 11 [0x6c800aa1c07846031c140dec402c20c064c200a404009c0000969b,0x68800771c0438601ab140818401ed0c0570200a50400980000979a]]
def set18_16_136 : List Pair := (Classify.Pack.Term.reps18_16.drop 136).zip [.a 0xb3a48a046891826805376153452374f41200132713270 0x2000013a 1 [0xc0000179a],.a 0xb3748a043891826805676153452374f41200132713270 0x1c002013b 3 [0x271060113b080218808011b40000459b,0xfa00805c490c09d8010046e4100046ab,0x3e80501d6b8804fac0c05aa210023681000579a],.s 0x4000c00080000000c008c001404e4191203010215000901200010010c0a09006a0106,.s 0x4000c00020608060c00210050001001c000a0202101000401041800a81220080a0146,.s 0x3040044000a220a00252004011400720c1206c0008024600000050400000a2121661011,.s 0x1032000060302002d000501041200000a14c0028504e80500040c04a5002120700812,.s 0x500030005012404000000008a0003022000090089001a0480000004000017,.a 0x918262704113056580b4f04a1a3867847b63467b467b3 0x20040000 2 [0x800001235,0xc000019ab]]
def set18_16_144 : List Pair := (Classify.Pack.Term.reps18_16.drop 144).zip [.a 0x918262704113056580b4f04a1b3867846a73476a476a3 0x60040000 2 [0x2000001235,0x141028000029ab],.s 0x2400000002102c000c00001400089a05030224040901210410042c000005060003,.s 0x3010c010301010400010000000214111200e0001401e80180011201ad1228003a0105,.s 0xc00000003050900140000001411120003023500090509001a0100000004000102,.s 0xc000000000008040a0032002204a00000000018d102000000020000a5110003101008,.s 0x8002100c600081009042210000000000a00200204010011c0021004a010210a660011,.s 0x5000500030003000a000000aa03000091000500a9033a0200000002000002,.s 0x500000005000000030000000a00b203000081000500b1033a0200000001000002]
def set18_16_152 : List Pair := (Classify.Pack.Term.reps18_16.drop 152).zip [.s 0x1010000006032400c20900000010a1000803851030008503200415000304480c61211f,.s 0x4001400100102000600040a0c004809000290000400310300000312090051043a,.s 0x1101000005012200c008030800000d030800000a9000c000990005000300c900531111,.s 0x800000014001201000000000408082208090500a5000500300110220002ca0001040c,.s 0x40002000400140c00001408e40a88000402700300010100140309040a00680019,.s 0x41000c000501000006440340100310020d0000038400c0108804050003188206411113,.s 0x1000002000400050004000100050000014100000089001d030a048808080318,.s 0x101024008210440002100018210000120400a1030000010210008108490c70010a]
def set18_16_160 : List Pair := (Classify.Pack.Term.reps18_16.drop 160).zip [.a 0x9162527031150480384aa37b68b567f745034b564b563 0x1c0020000 361 [0x352c501d190804ed50c06d68100159410005246,0x237860107208045060804cf80000479b,0x46e06006510800f060802c200000489a],.s 0x41000400234421100000005004102000100201015012c101080204030a148b00300035,.a 0xb3a48a046991258803166247341357f35200152715270 0x2000015a 1 [],.s 0x90104001704180382000b00a30803096100d24c8201d100d808280181104803620609,.a 0x27091150340384a4578b895a7f56b0967ab36a7b6a7b3 0xe0000152 2 [0x13cf00151006d00224e022cd00ccc0130b0248a01f89010080048700086000c168,0x10e0068d0130c01f8b01d0a0060901648021c70194600ac500244000b235,0x8b0028a00589006880030700346006c5005c4002c3000c2000a246],.s 0x1001000110002007808020a00000209000012049209c200000408000301c303710431,.s 0x8001800140c0a00e80c42109308110a5205932c80010209540500200300ca03410213,.a 0x27091150340384a45b78895abf56709a6b736b7a6b7a3 0x40000152 3 [0x88038e02180c281440005168,0x10c031406200830004235]]
def set18_16_168 : List Pair := (Classify.Pack.Term.reps18_16.drop 168).zip [.s 0xc00040018001400a6081300a2080100e210820406040200d400000881148903530003,.a 0xb3a46a046791256681238034741352f35700152715270 0x400c0000 3 [0x206060804080c0000458b,0x50804080c0000379b],.a 0x27091150340384a4678b8579a956b7f6ab035b7a5b7a3 0xe0000152 1 [0x8c0040b00e8a020090310803807031060200500e840040300082000b168,0xcb0044a00ec9020480314703846031450204400ec300442000c1000b236],.s 0x80000000000000000000100210001000100010011050000d90000200001c000030101,.a 0xb3a48a046891826803576134541273f35200152715270 0x20040154 1 [0x80000179a],.s 0x90200100001182090418042005044300000005000003d901040088024205030402,.s 0x800000000000a000d003000040000050300200003012104180a0a020a04030000,.s 0xc00090012000a090d001d00051412090300a10003037801190a00120004030200]
def set18_16_176 : List Pair := (Classify.Pack.Term.reps18_16.drop 176).zip [.s 0x80084004820811102102a000a300a04c2100202d6090340520420110311480368103c,.a 0xb3a45a046991258803144236761325f35700152715270 0xa00c0000 1 [0xb8200a040200000368b,0x141402c3002100786000478a,0x70807c3000279b],.a 0x27091150360384a4576b6789a958b7f8ab035b7a5b7a3 0x200040000 86 [0x262f0a03d718402665c180d0600802e040200586800006148,0x262f8601467c20002234,0xecf040092f810002256],.a 0x27091150360384a4576b6798a958abf8b7035b7a5b7a3 0x60080000 12 [0x20200c10002148,0x1800001234],.s 0x14001200000012001a18060000008200820217000000010c00000011000501000d,.s 0x10001201000012005000050004000000420210008001110c000303018900500201,.s 0x110024002100111012106000000005008300030001004301c80428020010080520000c,.s 0x110024002200121010102028030000004205c200000483010308200300100a09210030]
def set18_16_184 : List Pair := (Classify.Pack.Term.reps18_16.drop 184).zip [.s 0x21000001000020101021000005000400000102020000c301130028020a008900180611,.s 0x21002000200022001a3002000300000400018002170483010204200009010a0c62003d,.s 0x2800210800000a10020827100114030c020094100208c004000003010a0068021a,.s 0x11101000000120012002a1804000403020083029500c300010430020001c108330017,.s 0x28000301901000110800210005120105c10002001000ca00080300008100180634,.s 0x9000200000000000800260004000004530200111001010010030a000802030027,.s 0x20002800220052000a300a00220004140205500294050201030c00030001c80a090201,.a 0x27091150360384a34b7aa68b995867f8b705746b746b5 0xe00a0000 32 [0x36450090401083030c20004148,0x28c00001246]]
def set18_16_192 : List Pair := (Classify.Pack.Term.reps18_16.drop 192).zip [.s 0x20400000100050004000100110000014100000085000f030a0885080d0311,.a 0x9162527031180450354aa38678b456f57b03476b476b3 0x240000182 1024 [0x1acd000193980032c72c01c386500976bc9023851900649df1c0dea6e301833dc5020c3588020f8f0c016a76100084941000d246,0x4c3480020df8e008c17180197fa280374c44005b8c86006cc1080059b60800226c00009789,0x96b880040ca0e0113b2180321582806c700400b3320600d4460800ae9808004228000099ab],.s 0x101004005100100c000010008500091101010000050828000d000b008704650544,.s 0x110006001001930c00001400100209110003540014092900010300008400081106,.s 0x6000100010405001400100308000003c00000008c00010300008500070614,.a 0x9162527031180450354aa37b678456f58b034b684b683 0x120060000 55 [0xf02407f0802c01c0ca8602941409c0401840c028020008246,0xf10800741000279b,0x1380400580000289a],.s 0x4000300880400000114010100102300a000024085018b11c4080808811084006c0327,.s 0x82002200001802021310000c0308934054010209050000008208060903030a]
def set18_16_200 : List Pair := (Classify.Pack.Term.reps18_16.drop 200).zip [.s 0xc0022008b140200830c1202a20c621023089008d0200818400c0c200330a60c44050c,.s 0x1410220421146300430802030300431042089300d000890181040c00011182056d055a,.s 0x1400420081142000c20c00000018220062101010c020011000000c000030a705050905,.s 0x140c22102a00211cc00830030010430042000000d3008201440800080b080109670550,.s 0x40006000a0c0500050045004400920822031104500100208d1806000003c800020016,.a 0x25091130450487a4a36ba69b8f6750958b735b785b783 0xa0000132 1 [0xcc0102c0b4a02424088802d1c08c601414090400f080141000b168,0xc900e20084701018080501d1003c300a0801010009247],.s 0x400000000000000000004000c008c002002000200020002000000000400c80002055b,.s 0x3000300030000000901c200000600000200d20808001400d018180500000003080007]
def set18_16_208 : List Pair := (Classify.Pack.Term.reps18_16.drop 208).zip [.s 0x1100110011000000e4000300000a00000200c30400181400d500180900000000080007,.a 0xb374aa073891257724868041561423f45300132513250 0x600a0000 2 [0x8501040242000356b,0xc40143000269a,0xc0000189b],.a 0xb374aa0738915277468580416f6230412530132513250 0x40040486 2 [0x3100408083000356b,0x6101c1000269a,0x808140000289b],.s 0xa000a0008000c00e0000600060c00000202f90100040001020000060901380005,.s 0x10b0009030c002c00060006000005000299002800910d0400000a1801020005,.s 0x40018001404400412002008100c8200b0060044c8000000000000008000590010004a,.s 0x102000300210045001401c109060c060002080300f0004100b801180c50020109101002,.s 0xc008400240004100000221008080000e20c0000010000000003000080004109180048]
def set18_16_216 : List Pair := (Classify.Pack.Term.reps18_16.drop 216).zip [.s 0x50003010005010210019204000060000a0283404c00c50010083c0694008101380049,.s 0x6098118050084184308002084020800c1040300002a80001e000400800106015a,.s 0xa01170008000b00e302120112090a019300d8088404cc10000614019903360604,.s 0x220022011211010006000601040012018300d90814000c100c12000211023c0201,.a 0xb384aa0736915266817480457f7230412530132513250 0x40020486 1 [0x618102000256b,0xc0000189a],.a 0x9152625041130680487a8b357f7460b456a34a564a563 0x120000132 2 [0x38c002d2c00bca00fa240064802031c0368601ec14043c400df0c0200200260400540000d237,0x609000b2001f47002c1803585003b100264300180800981000979b,0x38900072001247001a1801f0500231001643000e0800581000989a],.s 0x4010600000000500214099004840822040a028122300948002108040cc40050010a0049,.s 0x11400110144080418040000110005d0000106010099080901180a140290012e0300]
def set18_16_224 : List Pair := (Classify.Pack.Term.reps18_16.drop 224).zip [.s 0x280083000c000401a1100c00220810030312380511020901101204028901140259,.s 0x109031101e50a100810000001000c08098006000090009109100c1408982900080b,.s 0xc0018000000090309115c05441004404003000409000000a8040a0004120101100459,.s 0xc050000200022000900401042011040500202108802110404002412140089001a0015,.s 0x9000401000a000040044401140000080005030a2000c900210510001402c908121010,.s 0x11400000004000400040900009400000200088800000100000400890010045b,.s 0x22000901000008004d0002000408001103027910880009010a050400890010005f,.s 0x1d000c01140ce400400c52015a00480068060004590ac000000300060009c100100013]
def set18_16_232 : List Pair := (Classify.Pack.Term.reps18_16.drop 232).zip [.s 0x1d010c00550971005108400950044a41480c0004090ac500a900300a14088808080201,.s 0x500050005000301020102000a0132010100dc0050009c00140010014001081248,.s 0xc050000110114090000400040081640440202040008950410002800040089001a005d,.a 0x25091130450487a4b36a6b579b789af95803578a578a3 0x160000132 1 [0x24a0019090083c8017c87029a4602db0501f74400d103002fc2000481000a168,0x44700240600804500e80400e8430080020024410004000008236],.s 0x11001100a3080500240806050400080300408500541094000c048000000002085f,.s 0x40416011300a10805004108240660005a024010190205408d0c2406d101a901520402,.a 0xb3a45a084791258814377052661534f52300132413240 0x80020000 5 [0x8100a060181000368b,0x28401c1000269a,0x50807820140000379b],.a 0xb3a48a084791278816357052362534f51400132413240 0x1c0040000 1024 [0x1faa08031e00802cc80000359b,0xcd108021c20c08bbc100d9481000467b,0x18201008680180cc802000369a]]
def set18_16_240 : List Pair := (Classify.Pack.Term.reps18_16.drop 240).zip [.s 0x44b2001000600142131060c002c00000083101402500208141820500101000e051a,.s 0x102042502c51404002102a1149601460090200208dd021102d91428065901e908540708,.s 0x1000110011000001e100020a00110c002001920403035402190018020401c801060759,.s 0x10412100200040040110303060008028002c348c222800081082400d00548022a0652,.s 0x21002100810000002100a314001148010800004041021000d900180600001102040419,.s 0xc002400001800002200a2141200220022080008d70200010000000000091406000201,.s 0x3000300020000000200020001000200d10013010200d10c08000001d003030032,.a 0xb3a45a084791257702838145661324f23500153415340 0x40060000 1 [0x4080608100000367b,0xa10140000269a]]
def set18_16_248 : List Pair := (Classify.Pack.Term.reps18_16.drop 248).zip [.s 0x800000000000a000a000800610002040004000097140001000400000309c400720002,.s 0x3005200020328000b08420901140100d1101601c009c10c08100009d10a08043b,.a 0xb3a45a0847915277058381456f5230613240123412340 0x60060578 5 [0x14302420141000367b,0x8201810100000369a,0xc100c0000289b],.s 0x5000024004300810c000242080200c011000012411c0090010a21281406014a09120900,.a 0xb3a45a0847915277058381456f5230612340132413240 0x20040578 1 [0x3040c0000267b],.a 0x9152724061130480578a83756f5b40746ab34a6b4a6b3 0x100000132 22 [0x252400d1003487015a300fb1409908015430007235,0x4c600f628024100710601ec2000569a,0x94600a6280481004006014c2000589b],.a 0xb354aa083791527704858163462345f41200132513250 0x4004013b 1 [0x83000167b,0x104000169a,0x1c0000189b],.s 0x30104160213014403040505030a111200a200e006d001d90888041402d0008900240a51]
def set18_16_256 : List Pair := (Classify.Pack.Term.reps18_16.drop 256).zip [.a 0xb364aa083791527704868143561245f42300132513250 0xc0040000 32 [0xc50038802e0c02e100101000557b,0x30c012100901000369a,0x90804e081a00000389b],.s 0x3010220020c0249040104821a0a0102058811e14011009005c5231008d40cd90a040619,.s 0x14044000000000000400010040101401401103200510090110001e125402850402014f,.s 0x12000300500330001200c10c030a0301c0111810c00006002200ee0c00000a18100604,.s 0x11000303810809008004030000090001020098000600f800a000820002115a030c,.s 0x50c0c0a0140010510400390048201800044000020e100a000890406128502110054025d,.a 0xb3a48a0847918258356770523f5140612340132413240 0x40020578 1 [0x50c0410081000356b,0xa08100000279b],.s 0x2000000450085121400810c0a0106000c01030ae1000500b1001e180000a909000202]
def set18_16_264 : List Pair := (Classify.Pack.Term.reps18_16.drop 264).zip [.s 0x2022001420309030400a505060106002011c202b104a00089050e125402d821081256,.a 0xb364aa0837918278354670456f6120451230132513250 0x20000000 2 [0x80000159b,0x80000169a],.a 0xb384aa08379182784657f704161523413520123512350 0x80020000 44 [0x480000159b,0x6820280000267b],.s 0x9008800000122100003a2040010010900001210100c22001a09720082085201080801,.s 0x22a0000000001450000016400001a02001211410a480421001100140c54005001000040,.s 0x2800cc112400a5100000a20d0000002088000010110c84002802000084080000041013,.s 0x30004111000041012110a0040000000000000200020082098a01340c88004240080107,.s 0x450110100a0000001610921042015000008080a0ca001001090060a09fa09040909]
def set18_16_272 : List Pair := (Classify.Pack.Term.reps18_16.drop 272).zip [.s 0x30003000000050005000500060000001a000304e8000500e9001c0000020001000005,.s 0x2230053110002a50005000509061206000000410cd8088400e8052c0050080000001000,.a 0xb3a48a08479182783756f705161234514230132413240 0x2000013b 6 [0xc2000167b,0x81000169a],.s 0x30004411000041002400c4050010040080000000010084003000040c08004100081045,.s 0x600180a00006304100044001405c2015200a3003109052001050c0a0900400152050c,.a 0xb3846a0834918278475670536f6120514230132413240 0x40000249 1 [0x408140000259b,0x8000017ab],.s 0x608080a0004010084054504040014001800a3042901052018010c00580141000e0042,.s 0x20210030104610505000501040024002001c3042808a0008921060a5801f100000843]
def set18_16_280 : List Pair := (Classify.Pack.Term.reps18_16.drop 280).zip [.s 0x110000414004102050900001402060080031200190185060d002400d0213008080145,.s 0x2008000050502020c018424140160004a024312110484000d1428221800e90406041d,.a 0xb354aa083691258816346257470523f51400132413240 0xc0040136 2 [0x28080840000278b,0x28101101000279a],.a 0xb384aa083691268815477052361425f53400132413240 0x80060000 12 [0xe180a0807020080000467b,0x3840581000279a],.s 0x21081100820400080801100002404c0600108c00000080011100060655,.s 0x40200000c0c010d020100480090014a002000410014060105491024025000400020060a,.a 0xb354aa083691258816346247570423f45100132513250 0x8004013b 1 [0x18200c0000269b,0x18a02c402618040405840100000679a],.s 0x104200203011114010402124c0082000801c128800a950010012400c400d8012c0455]
def set18_16_288 : List Pair := (Classify.Pack.Term.reps18_16.drop 288).zip [.s 0x1200030021002110c40000180000220004031204410a880108180c0a0000100100021b,.s 0x22000302a011001205000311061222008602c10cd91a8102c118280200001808041313,.a 0xb384aa083691268815476142550473f42300132713270 0x100040000 474 [0x60c0458403081000359b,0x1820013080cd02040c3000467b,0x6080498205b80000379a],.s 0x824042100050c011101008000501004216002002002088d001c010c005421b400240142,.s 0x10002201a1112100a2080719060224010202c31083100402dd0824029541850576100e,.a 0xb3847a083491268814574506261573f52300132713270 0x140060000 97 [0x2c1080950080aac0000359b,0xb0080218080452180358100046ab,0x1610c04501007041000379a],.s 0x41200410a000800002201400000010009ca00000012001c0a00089a010a0101,.s 0x9000001000010001000e30801000108020008001c0502000a01f204060198088c042a]
def set18_16_296 : List Pair := (Classify.Pack.Term.reps18_16.drop 296).zip [.s 0x10100000300880809000200000908004100010410005501e9001402c000540a220102,.s 0x5000c0014014c00090862002108100c2804000000000404e900190812021002020629,.s 0x50404240011030400101280048e08400080000200e411880828040000c4009400260059,.a 0x9162527041130580458a837467b456f6ab034a5b4a5b3 0x2a0000132 20 [0xcc4c00029212000412a440043b9100033ee43c01f4b88e00f643c340652a90c0232f362c0a6cb90a02a1e5a2409057588019f6c01c03dc188600767581400b06a04000bf7a0c0008640200002c804000001c00014236,0x289380006484d00077bd30005a924b00306f1280134b649005e0652001618e47003fd1d18008ad045000da4110000e5443000088d0800001e41000e79a,0x355380008414d0009d3f300076decb003f871280194a949007b2a72001cecbc7005377f1800b55dc50011cc5100012a8430000b1708000026c1000e89b],.s 0xa00000045001401850c00000611460000009500000019000c0a00010901080101,.s 0x2100a30001000900e314010021050000120008140000aa11c206000002008a0208,.s 0x4000500050404000c0146010c00000a040000009900040011010901500305,.s 0x3000013009109030002000208030108008800dc00821098012c0006011a089e0408]
def set18_16_304 : List Pair := (Classify.Pack.Term.reps18_16.drop 304).zip [.s 0x10002204291484001402840c0a00200890120208e11200080804000011000405721017,.s 0x8090a0402018400500214080a0004005600020af40088012104000a9100050970005a,.a 0xb3a45a084691526613858143770524f52300123412340 0x60040126 1 [0x104008301c2000367b,0x2010240000279a],.s 0x402220008008002001a00080a00a01140040000ca02020800012200d200aa011e0425,.s 0x102200011004b1b0b088104010201114808384148000604e600ec08c00952009a0409,.s 0x8022000000002040800e202101283114000aa411205040022014004c600c000840624,.s 0x100202020c00000208248c040600a60508034108c902092209041800d008c801020759,.a 0xb354aa083691526681458345770423f41200132513250 0x6002013b 9 [0x14200c103c0000367b,0x181000179a,0xc1000189b]]
def set18_16_312 : List Pair := (Classify.Pack.Term.reps18_16.drop 312).zip [.a 0xb3a47a084691526681738345750423f41200132713270 0x6002013b 10 [0xc3018200c10140000456b,0x28402c302c2000379a,0x20201c3010100c0000489b],.a 0xb374aa083691526681748345750423f41200132713270 0x2002013b 2 [0xc20200081000356b,0x82000179a,0x81000189b],.s 0x1101c3081108a204000200090000124044000614b201320c96001201140400,.s 0x8002400430904104801a1050001a010280321020905840a39003c120904e9015a131b,.s 0x100005000004650003040200120902011a090108d5000501f0051c0001001402780655,.s 0x1800110014006600010062000809080a6100000014060001d10204060000c406030101,.s 0x603000000002000c0051000200084002208080082010001200600000211d40108,.a 0xb384aa08369182684756f614070523512340132413240 0x60020000 36 [0x1020281000267b,0xc100c0000279a]]
def set18_16_320 : List Pair := (Classify.Pack.Term.reps18_16.drop 320).zip [.s 0x280017030000a400030063091211220802188100d50c8101c825300600001403041418,.s 0x80017030001a000010461091001200819098500240c8500f9001d061108c00870350c,.s 0x30000a03000260010010a1040004221284002600140a88010045540c960012001c0203,.s 0x20200000000000200000123000002020540001200440408003001000056004200180424,.s 0x420000c052402a0091410200090014210821103281808810030011006500050090a0415,.s 0x30000603000064001400a5051414240014148004000c88020004040a000001210c1218,.s 0x100006030004620114008004140562001a038308350a81013001100a8500050c70144f,.s 0x30000603000060001400a1051414240000148200250c88010004040a00001500001010]
def set18_16_328 : List Pair := (Classify.Pack.Term.reps18_16.drop 328).zip [.a 0xb3a47a084691826834576157350423f41200132713270 0x2000013b 2 [0x82000159b,0x82000168b],.a 0xb3847a083491826846576157350423f41200132713270 0x20060278 1 [0x3040c0000259b,0x81000179a],.s 0x800090003040100140160000600040810050208a4000001b904040001001500780056,.a 0xb3748a083491826836576157450423f41200132713270 0x40060278 1 [0xc2000159b,0x14000016ab],.s 0x30020100203120007080600010002009a00b2000401a6034a1012039809100129,.s 0x300230001110d0005000605020122010000d9002108d8013e12110428015e0303,.s 0x1200200001000c090011060c06002001000c9100210400003c1210042900060851,.s 0x3002b02290001120c008400060006082001c0009900d1080901381219046008520050]
def set18_16_336 : List Pair := (Classify.Pack.Term.reps18_16.drop 336).zip [.s 0x30208050300030401001106120194082000c310b900c500a90c160219015000500442,.s 0xc000c0002052104440914042600564848060004910a050431003000000090080a1012,.s 0xc032400200002044401040212005640601421029000050220191412110098095c011b,.s 0x205030006000400040006002e020800520c9802000301082800040090002e0340,.a 0x27091130480458a5798b968abf83707b4a634a6b4a6b3 0x140000132 31 [0x26500210900d89003921c0b0a301958502c088039e0c03361001581000a156,0x60e00471801582803ec400820600cb0800c808005c00008235,0x390002c1c00f63002f0500658800a40c00ae10005010008246],.a 0x9182627041130565048bf08a1b3746784a634a684a683 0x20020000 2 [0xc00001235],.a 0x9182627041130565048bf08a1837467b4a634a6b4a6b3 0xa0020000 6 [0x110c060202d0409800004235,0x84000019ab],.a 0x918262504113056583b4b3678f34a06847a0478a478a0 0xa0020132 6 [0x180c0a420002237,0x2400001579]]
def set18_16_344 : List Pair := (Classify.Pack.Term.reps18_16.drop 344).zip [.s 0x30502000a03010308000c05080522082000c210b900e80290040c02040891092c044c,.a 0x25091130450478a4a38ba67b995678f7b503586b586b3 0x300000132 1562 [0x67e81300114ae090006907844002859a2001a3a280f027ec9c0701ba826c340abd59618026d4800b004a89105000272a824000639890000087147000d168,0x23af09a0094ab44c00dd7b52580a72efd28047a04092011a5ec480023ba3a38000e7991800047fa0a00005f904000a237,0x29909a000ad044c001015925800c1c3d280052a8a9200143274800027f92380000c511800005ae0a000007404000a246],.s 0x420021400b401210010a020000080100c405a0010c11100014034c001208c001180324,.s 0x502000000000400060108000000020886000000480200000601800008000a,.s 0x420021400e400c03040088050c0414080800c10c0816901011040000100cc0012e1442,.s 0xc09000009020c004c0010004e000848600300048106580028000c02001c800908040a,.s 0xc050c000a000000440014004401264842030000400000003001020000020109040209,.s 0x60200000000040006020800000042088c0000000202000006008001080008]
def set18_16_352 : List Pair := (Classify.Pack.Term.reps18_16.drop 352).zip [.a 0x9182627051130460458a47a8bb3756f78603586a586a3 0xe0000132 5 [0x114802ac7004c6029850008401ac300082007010008234,0x5c500b44005820003579,0x1106022050114300039ab],.s 0x5001100050115050100230c02014208600300184100c500f90038041400900202041e,.s 0xc09240000180500420040111a00400042080000920211101000240004091405000a5c,.s 0x3000905030003001403000006060009c000c310b100c9009904140200000105000112,.s 0xc00000002092100440025090600444042060008940c28010005060000089500020803,.a 0x9152627041130680458a5678bb3746f7a403486a486a3 0x100020132 44 [0x48401481805c0e01f85022e200fd0c01704012810008235,0x128c017c5003e200400c00b04003c10006789,0x2d0a04f04027c18002080448200bc000069ab],.s 0xc0505000000020c00004400260044404202030897010002010028000009950002011b,.s 0xc0006080600000000004400140044424808930005010003000800000000040a280100]
def set18_16_360 : List Pair := (Classify.Pack.Term.reps18_16.drop 360).zip [.s 0x1200110042065600220c210c1803180a4109c508b40005007806140600001006000102,.s 0x5001100060116050300210c0101400a60030500b400c500f8061c0412181004000410,.s 0x505010017004804000c02005809680859000401a103d4042000080a030a950873031a,.s 0x500150003014a08010002004009481051100405b503d001590010020300d10079053a,.s 0x14014802000900001108220000010008460000040a05840a180940011c010b,.s 0x409000101130c2300500c55040604c40042040304b108c500b1051e02d000a80900005a,.a 0x9182724061130455708bf08a1837467a4b634b6a4b6a3 0x80040000 28 [0x4810001235,0x1400001569,0x308040201c000039ab],.s 0x40001240028100a0009114c010204640c82100300b101050071081402d0003101060840]
def set18_16_368 : List Pair := (Classify.Pack.Term.reps18_16.drop 368).zip [.s 0xc000e00030c020250004100420640111a04530494030004911400000800780d0a0557,.a 0x24091130460578a5b469978abb3768f7a403486a486a3 0x1e0020132 3 [0x329400090130002692002cfd10069f50000061500355cf00b980e019ae0d011d70c00d3a4b028ab4a0267d4900a8948011680701b0986014a30500a2d840035483000ac0200010810015158,0xc4f0004ace000804d0008d8c003318b003ee8a0012249008b4c800a2a47002fe46005bb85008ce840065d83002c502000b58100015800010235,0x6110002c900006d0f000068e001eecd003e5cc001cf4b0050a8a00a5909007a4080010fc7007dfc600882c50053c4400207c300078c20000d410011267],.s 0x28000008050141025044444c06000c0040010008410005023100380a180068080a010d,.s 0x20011000402000145040a00460006090000d5000500200538061809d109080006,.s 0x140020000500410014120504404344004000830a0010040290000c0a10009005020343,.s 0x2000000040004000400060002000000950000010001000004009400020059,.s 0xc00000002052109040044004400264042060008900a280001050a0000089001001017,.a 0x9152627041130680458aa37467b456f58b03486b486b3 0xc0000132 1 [0x2030120503e080660c0501001810006235,0x100c0401004010003789]]
def set18_16_376 : List Pair := (Classify.Pack.Term.reps18_16.drop 376).zip [.s 0x210509008b0041141042100c02011409820003126400c901a90412080402940902034b,.s 0xc0003052800011104004400440126404203000a9012280088000a0000029101061210,.s 0x41001c00110005440403004002081410141101004100c91a0804040001009005720243,.s 0x60500020a00410003020800400a4203c00482014c0014006410120800098a09940802,.s 0x60505001200410a0308000040004200c0090a01400014006400060800000001920201,.s 0x3000600030203000105000210030000c80098040800c400aa0806000601c20008002e,.s 0x21000000002000200020a02088a000000d60000010001000006008a05820109,.a 0x9182725061130455837bb3648f37a06a4780478a478a0 0x60020132 3 [0x34500c303820003234,0x14101000002569,0x342030100029ab]]
def set18_16_384 : List Pair := (Classify.Pack.Term.reps18_16.drop 384).zip [.s 0x900000154093105420042080200000022090110d80ce4043802220804015009260041,.s 0x60500020000450001000200420a40001203c0009100140165091208040089030a0048,.s 0x220002031d0040480300080a0a4400094800e0044008050865132402000090002e0211,.s 0x110200001100100022000a0600114009830445001400150014060000810c080203,.s 0xc0002000f05080043004a004a0642004a019104dd060c09480818020405980328024b,.s 0x300030002000000010000000400b000040002010001b4000000020098012f,.s 0x20018000100000908000100000104083400020002010000b600000932019a032e,.s 0x60505001200430a010a000042004000c0000801960014006401060800080201440009]
def set18_16_392 : List Pair := (Classify.Pack.Term.reps18_16.drop 392).zip [.a 0x9182724061130455708bf08a1a37467b4863486b486b3 0x60000139 1 [0x104020301020003235],.s 0x30218051300030011002002000904092200c314b100c500a90d14040908c80154051c,.a 0x24091130450578a5698b978aba3746f7b403486b486b3 0x80000132 1 [0x10b0125007240a1000c7022300614020800c30009168],.s 0x30000000009000614031500240626040000c0004100c002400004020100010c560159]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_16_0 : good 18 openCases18_16 set18_16_0 = true := by decide +kernel
  private theorem pass18_16_8 : good 18 openCases18_16 set18_16_8 = true := by decide +kernel
  private theorem pass18_16_16 : good 18 openCases18_16 set18_16_16 = true := by decide +kernel
  private theorem pass18_16_24 : good 18 openCases18_16 set18_16_24 = true := by decide +kernel
  private theorem pass18_16_32 : good 18 openCases18_16 set18_16_32 = true := by decide +kernel
  private theorem pass18_16_40 : good 18 openCases18_16 set18_16_40 = true := by decide +kernel
  private theorem pass18_16_48 : good 18 openCases18_16 set18_16_48 = true := by decide +kernel
  private theorem pass18_16_56 : good 18 openCases18_16 set18_16_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_16_64 : good 18 openCases18_16 set18_16_64 = true := by decide +kernel
  private theorem pass18_16_72 : good 18 openCases18_16 set18_16_72 = true := by decide +kernel
  private theorem pass18_16_80 : good 18 openCases18_16 set18_16_80 = true := by decide +kernel
  private theorem pass18_16_88 : good 18 openCases18_16 set18_16_88 = true := by decide +kernel
  private theorem pass18_16_96 : good 18 openCases18_16 set18_16_96 = true := by decide +kernel
  private theorem pass18_16_104 : good 18 openCases18_16 set18_16_104 = true := by decide +kernel
  private theorem pass18_16_112 : good 18 openCases18_16 set18_16_112 = true := by decide +kernel
  private theorem pass18_16_120 : good 18 openCases18_16 set18_16_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_16_128 : good 18 openCases18_16 set18_16_128 = true := by decide +kernel
  private theorem pass18_16_136 : good 18 openCases18_16 set18_16_136 = true := by decide +kernel
  private theorem pass18_16_144 : good 18 openCases18_16 set18_16_144 = true := by decide +kernel
  private theorem pass18_16_152 : good 18 openCases18_16 set18_16_152 = true := by decide +kernel
  private theorem pass18_16_160 : good 18 openCases18_16 set18_16_160 = true := by decide +kernel
  private theorem pass18_16_168 : good 18 openCases18_16 set18_16_168 = true := by decide +kernel
  private theorem pass18_16_176 : good 18 openCases18_16 set18_16_176 = true := by decide +kernel
  private theorem pass18_16_184 : good 18 openCases18_16 set18_16_184 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_16_192 : good 18 openCases18_16 set18_16_192 = true := by decide +kernel
  private theorem pass18_16_200 : good 18 openCases18_16 set18_16_200 = true := by decide +kernel
  private theorem pass18_16_208 : good 18 openCases18_16 set18_16_208 = true := by decide +kernel
  private theorem pass18_16_216 : good 18 openCases18_16 set18_16_216 = true := by decide +kernel
  private theorem pass18_16_224 : good 18 openCases18_16 set18_16_224 = true := by decide +kernel
  private theorem pass18_16_232 : good 18 openCases18_16 set18_16_232 = true := by decide +kernel
  private theorem pass18_16_240 : good 18 openCases18_16 set18_16_240 = true := by decide +kernel
  private theorem pass18_16_248 : good 18 openCases18_16 set18_16_248 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_16_256 : good 18 openCases18_16 set18_16_256 = true := by decide +kernel
  private theorem pass18_16_264 : good 18 openCases18_16 set18_16_264 = true := by decide +kernel
  private theorem pass18_16_272 : good 18 openCases18_16 set18_16_272 = true := by decide +kernel
  private theorem pass18_16_280 : good 18 openCases18_16 set18_16_280 = true := by decide +kernel
  private theorem pass18_16_288 : good 18 openCases18_16 set18_16_288 = true := by decide +kernel
  private theorem pass18_16_296 : good 18 openCases18_16 set18_16_296 = true := by decide +kernel
  private theorem pass18_16_304 : good 18 openCases18_16 set18_16_304 = true := by decide +kernel
  private theorem pass18_16_312 : good 18 openCases18_16 set18_16_312 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_16_320 : good 18 openCases18_16 set18_16_320 = true := by decide +kernel
  private theorem pass18_16_328 : good 18 openCases18_16 set18_16_328 = true := by decide +kernel
  private theorem pass18_16_336 : good 18 openCases18_16 set18_16_336 = true := by decide +kernel
  private theorem pass18_16_344 : good 18 openCases18_16 set18_16_344 = true := by decide +kernel
  private theorem pass18_16_352 : good 18 openCases18_16 set18_16_352 = true := by decide +kernel
  private theorem pass18_16_360 : good 18 openCases18_16 set18_16_360 = true := by decide +kernel
  private theorem pass18_16_368 : good 18 openCases18_16 set18_16_368 = true := by decide +kernel
  private theorem pass18_16_376 : good 18 openCases18_16 set18_16_376 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_16_384 : good 18 openCases18_16 set18_16_384 = true := by decide +kernel
  private theorem pass18_16_392 : good 18 openCases18_16 set18_16_392 = true := by decide +kernel
end
def table18_16 := set18_16_0 ++ set18_16_8 ++ set18_16_16 ++ set18_16_24 ++ set18_16_32 ++ set18_16_40 ++ set18_16_48 ++ set18_16_56 ++ set18_16_64 ++ set18_16_72 ++ set18_16_80 ++ set18_16_88 ++ set18_16_96 ++ set18_16_104 ++ set18_16_112 ++ set18_16_120 ++ set18_16_128 ++ set18_16_136 ++ set18_16_144 ++ set18_16_152 ++ set18_16_160 ++ set18_16_168 ++ set18_16_176 ++ set18_16_184 ++ set18_16_192 ++ set18_16_200 ++ set18_16_208 ++ set18_16_216 ++ set18_16_224 ++ set18_16_232 ++ set18_16_240 ++ set18_16_248 ++ set18_16_256 ++ set18_16_264 ++ set18_16_272 ++ set18_16_280 ++ set18_16_288 ++ set18_16_296 ++ set18_16_304 ++ set18_16_312 ++ set18_16_320 ++ set18_16_328 ++ set18_16_336 ++ set18_16_344 ++ set18_16_352 ++ set18_16_360 ++ set18_16_368 ++ set18_16_376 ++ set18_16_384 ++ set18_16_392
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_16 : Eliminate 18 Classify.Pack.Term.reps18_16 openCases18_16 := by
  exact Audit.Short.finish table18_16 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_16_0 pass18_16_8) pass18_16_16) pass18_16_24) pass18_16_32) pass18_16_40) pass18_16_48) pass18_16_56) pass18_16_64) pass18_16_72) pass18_16_80) pass18_16_88) pass18_16_96) pass18_16_104) pass18_16_112) pass18_16_120) pass18_16_128) pass18_16_136) pass18_16_144) pass18_16_152) pass18_16_160) pass18_16_168) pass18_16_176) pass18_16_184) pass18_16_192) pass18_16_200) pass18_16_208) pass18_16_216) pass18_16_224) pass18_16_232) pass18_16_240) pass18_16_248) pass18_16_256) pass18_16_264) pass18_16_272) pass18_16_280) pass18_16_288) pass18_16_296) pass18_16_304) pass18_16_312) pass18_16_320) pass18_16_328) pass18_16_336) pass18_16_344) pass18_16_352) pass18_16_360) pass18_16_368) pass18_16_376) pass18_16_384) pass18_16_392) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_16 : List Nat := []
theorem final18_16 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_16 retained18_16 :=
  finish18 _ _ _ screened18_16 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_17 : Certificate := ([(0,6),(0,9),(0,11),(1,7),(1,10),(1,11),(2,8),(3,9),(3,10),(3,11),(4,9),(5,10)],[2,8,3,11,0,1,6,7,9,4,5,10],1320844,8)
end Orchard.Orbit
namespace Orchard.Stage
def s18_17_0 : List Triple := Classify.Keys.row 4 0x38136237345
def s18_17_1 : List Triple := Classify.Keys.row 4 0x38136235347
def s18_17_2 : List Triple := Classify.Keys.row 4 0x38136234357
def s18_17_3 : List Triple := Classify.Keys.row 4 0x38135237346
def s18_17_4 : List Triple := Classify.Keys.row 4 0x38135236347
def s18_17_5 : List Triple := Classify.Keys.row 4 0x38135234367
def s18_17_6 : List Triple := Classify.Keys.row 4 0x38134237356
def s18_17_7 : List Triple := Classify.Keys.row 4 0x38134236357
def s18_17_8 : List Triple := Classify.Keys.row 4 0x38134235367
def s18_17_9 : List Triple := Classify.Keys.row 8 0x381233473562ab48b59b67b
def s18_17_10 : List Triple := Classify.Keys.row 8 0x381233473562ab48b57b69b
def s18_17_11 : List Triple := Classify.Keys.row 8 0x381233473562ab46b59b78b
def s18_17_12 : List Triple := Classify.Keys.row 8 0x381233473562ab46b58b79b
def s18_17_13 : List Triple := Classify.Keys.row 8 0x381233473562ab46b57b89b
def s18_17_14 : List Triple := Classify.Keys.row 8 0x381233473562ab45b69b78b
def s18_17_15 : List Triple := Classify.Keys.row 8 0x381233473562ab45b68b79b
def s18_17_16 : List Triple := Classify.Keys.row 8 0x381233473562ab45b67b89b
def s18_17_17 : List Triple := Classify.Keys.row 8 0x3812334735629b4ab58b67b
def s18_17_18 : List Triple := Classify.Keys.row 8 0x3812334735629b4ab57b68b
def s18_17_19 : List Triple := Classify.Keys.row 8 0x3812334735629b48b57b6ab
def s18_17_20 : List Triple := Classify.Keys.row 8 0x3812334735629b46b58b7ab
def s18_17_21 : List Triple := Classify.Keys.row 8 0x3812334735629b46b57b8ab
def s18_17_22 : List Triple := Classify.Keys.row 8 0x3812334735629b45b6ab78b
def s18_17_23 : List Triple := Classify.Keys.row 8 0x3812334735629b45b68b7ab
def s18_17_24 : List Triple := Classify.Keys.row 8 0x3812334735629b45b67b8ab
def s18_17_25 : List Triple := Classify.Keys.row 8 0x3812334735627b4ab59b68b
def s18_17_26 : List Triple := Classify.Keys.row 8 0x3812334735627b4ab58b69b
def s18_17_27 : List Triple := Classify.Keys.row 8 0x3812334735627b48b59b6ab
def s18_17_28 : List Triple := Classify.Keys.row 8 0x3812334735627b46b58b9ab
def s18_17_29 : List Triple := Classify.Keys.row 8 0x3812334735627b45b68b9ab
def s18_17_30 : List Triple := Classify.Keys.row 8 0x3812334735626b4ab59b78b
def s18_17_31 : List Triple := Classify.Keys.row 8 0x3812334735626b4ab58b79b
def s18_17_32 : List Triple := Classify.Keys.row 8 0x3812334735626b48b59b7ab
def s18_17_33 : List Triple := Classify.Keys.row 8 0x3812334735626b48b57b9ab
def s18_17_34 : List Triple := Classify.Keys.row 8 0x3812334735626b45b78b9ab
def s18_17_35 : List Triple := Classify.Keys.row 8 0x3812334735625b48b6ab79b
def s18_17_36 : List Triple := Classify.Keys.row 8 0x3812334735625b48b69b7ab
def s18_17_37 : List Triple := Classify.Keys.row 8 0x3812334735625b48b67b9ab
def s18_17_38 : List Triple := Classify.Keys.row 8 0x3812334735624b58b6ab79b
def s18_17_39 : List Triple := Classify.Keys.row 8 0x3812334735624b58b69b7ab
def s18_17_40 : List Triple := Classify.Keys.row 8 0x3812334735624b58b67b9ab
def s18_17_41 : List Triple := Classify.Keys.row 8 0x381233463572ab48b59b67b
def s18_17_42 : List Triple := Classify.Keys.row 8 0x381233463572ab48b56b79b
def s18_17_43 : List Triple := Classify.Keys.row 8 0x381233463572ab47b59b68b
def s18_17_44 : List Triple := Classify.Keys.row 8 0x381233463572ab47b58b69b
def s18_17_45 : List Triple := Classify.Keys.row 8 0x381233463572ab47b56b89b
def s18_17_46 : List Triple := Classify.Keys.row 8 0x381233463572ab45b69b78b
def s18_17_47 : List Triple := Classify.Keys.row 8 0x381233463572ab45b68b79b
def s18_17_48 : List Triple := Classify.Keys.row 8 0x381233463572ab45b67b89b
def s18_17_49 : List Triple := Classify.Keys.row 8 0x3812334635729b4ab58b67b
def s18_17_50 : List Triple := Classify.Keys.row 8 0x3812334635729b4ab56b78b
def s18_17_51 : List Triple := Classify.Keys.row 8 0x3812334635729b48b56b7ab
def s18_17_52 : List Triple := Classify.Keys.row 8 0x3812334635729b47b58b6ab
def s18_17_53 : List Triple := Classify.Keys.row 8 0x3812334635729b47b56b8ab
def s18_17_54 : List Triple := Classify.Keys.row 8 0x3812334635729b45b6ab78b
def s18_17_55 : List Triple := Classify.Keys.row 8 0x3812334635729b45b68b7ab
def s18_17_56 : List Triple := Classify.Keys.row 8 0x3812334635729b45b67b8ab
def s18_17_57 : List Triple := Classify.Keys.row 8 0x3812334635727b4ab59b68b
def s18_17_58 : List Triple := Classify.Keys.row 8 0x3812334635727b4ab58b69b
def s18_17_59 : List Triple := Classify.Keys.row 8 0x3812334635727b48b59b6ab
def s18_17_60 : List Triple := Classify.Keys.row 8 0x3812334635727b48b56b9ab
def s18_17_61 : List Triple := Classify.Keys.row 8 0x3812334635727b45b68b9ab
def s18_17_62 : List Triple := Classify.Keys.row 8 0x3812334635726b4ab59b78b
def s18_17_63 : List Triple := Classify.Keys.row 8 0x3812334635726b4ab58b79b
def s18_17_64 : List Triple := Classify.Keys.row 8 0x3812334635726b48b59b7ab
def s18_17_65 : List Triple := Classify.Keys.row 8 0x3812334635726b47b58b9ab
def s18_17_66 : List Triple := Classify.Keys.row 8 0x3812334635726b45b78b9ab
def s18_17_67 : List Triple := Classify.Keys.row 8 0x3812334635725b48b6ab79b
def s18_17_68 : List Triple := Classify.Keys.row 8 0x3812334635725b48b69b7ab
def s18_17_69 : List Triple := Classify.Keys.row 8 0x3812334635725b48b67b9ab
def s18_17_70 : List Triple := Classify.Keys.row 8 0x3812334635724b58b6ab79b
def s18_17_71 : List Triple := Classify.Keys.row 8 0x3812334635724b58b69b7ab
def s18_17_72 : List Triple := Classify.Keys.row 8 0x3812334635724b58b67b9ab
def s18_17_73 : List Triple := Classify.Keys.row 8 0x381233453672ab48b57b69b
def s18_17_74 : List Triple := Classify.Keys.row 8 0x381233453672ab48b56b79b
def s18_17_75 : List Triple := Classify.Keys.row 8 0x381233453672ab47b59b68b
def s18_17_76 : List Triple := Classify.Keys.row 8 0x381233453672ab47b58b69b
def s18_17_77 : List Triple := Classify.Keys.row 8 0x381233453672ab47b56b89b
def s18_17_78 : List Triple := Classify.Keys.row 8 0x381233453672ab46b59b78b
def s18_17_79 : List Triple := Classify.Keys.row 8 0x381233453672ab46b58b79b
def s18_17_80 : List Triple := Classify.Keys.row 8 0x381233453672ab46b57b89b
def s18_17_81 : List Triple := Classify.Keys.row 8 0x3812334536729b4ab57b68b
def s18_17_82 : List Triple := Classify.Keys.row 8 0x3812334536729b4ab56b78b
def s18_17_83 : List Triple := Classify.Keys.row 8 0x3812334536729b48b57b6ab
def s18_17_84 : List Triple := Classify.Keys.row 8 0x3812334536729b48b56b7ab
def s18_17_85 : List Triple := Classify.Keys.row 8 0x3812334536729b47b58b6ab
def s18_17_86 : List Triple := Classify.Keys.row 8 0x3812334536729b47b56b8ab
def s18_17_87 : List Triple := Classify.Keys.row 8 0x3812334536729b46b58b7ab
def s18_17_88 : List Triple := Classify.Keys.row 8 0x3812334536729b46b57b8ab
def s18_17_89 : List Triple := Classify.Keys.row 8 0x3812334536727b4ab59b68b
def s18_17_90 : List Triple := Classify.Keys.row 8 0x3812334536727b4ab58b69b
def s18_17_91 : List Triple := Classify.Keys.row 8 0x3812334536727b48b59b6ab
def s18_17_92 : List Triple := Classify.Keys.row 8 0x3812334536727b48b56b9ab
def s18_17_93 : List Triple := Classify.Keys.row 8 0x3812334536727b46b58b9ab
def s18_17_94 : List Triple := Classify.Keys.row 8 0x3812334536726b4ab59b78b
def s18_17_95 : List Triple := Classify.Keys.row 8 0x3812334536726b4ab58b79b
def s18_17_96 : List Triple := Classify.Keys.row 8 0x3812334536726b48b59b7ab
def s18_17_97 : List Triple := Classify.Keys.row 8 0x3812334536726b48b57b9ab
def s18_17_98 : List Triple := Classify.Keys.row 8 0x3812334536726b47b58b9ab
def s18_17_99 : List Triple := Classify.Keys.row 8 0x3812334536725b48b6ab79b
def s18_17_100 : List Triple := Classify.Keys.row 8 0x3812334536725b48b69b7ab
def s18_17_101 : List Triple := Classify.Keys.row 8 0x3812334536724b58b6ab79b
def s18_17_102 : List Triple := Classify.Keys.row 8 0x3812334536724b58b69b7ab
def s18_17_103 : List Triple := Classify.Keys.row 8 0x371362353482ab47b59b68b
def s18_17_104 : List Triple := Classify.Keys.row 8 0x371362353482ab47b58b69b
def s18_17_105 : List Triple := Classify.Keys.row 8 0x371362353482ab47b56b89b
def s18_17_106 : List Triple := Classify.Keys.row 8 0x371362353482ab46b59b78b
def s18_17_107 : List Triple := Classify.Keys.row 8 0x371362353482ab46b58b79b
def s18_17_108 : List Triple := Classify.Keys.row 8 0x371362353482ab46b57b89b
def s18_17_109 : List Triple := Classify.Keys.row 8 0x371362353482ab45b69b78b
def s18_17_110 : List Triple := Classify.Keys.row 8 0x371362353482ab45b68b79b
def s18_17_111 : List Triple := Classify.Keys.row 8 0x371362353482ab45b67b89b
def s18_17_112 : List Triple := Classify.Keys.row 8 0x3713623534829b4ab58b67b
def s18_17_113 : List Triple := Classify.Keys.row 8 0x3713623534829b4ab57b68b
def s18_17_114 : List Triple := Classify.Keys.row 8 0x3713623534829b4ab56b78b
def s18_17_115 : List Triple := Classify.Keys.row 8 0x3713623534829b47b58b6ab
def s18_17_116 : List Triple := Classify.Keys.row 8 0x3713623534829b47b56b8ab
def s18_17_117 : List Triple := Classify.Keys.row 8 0x3713623534829b46b58b7ab
def s18_17_118 : List Triple := Classify.Keys.row 8 0x3713623534829b46b57b8ab
def s18_17_119 : List Triple := Classify.Keys.row 8 0x3713623534829b45b6ab78b
def s18_17_120 : List Triple := Classify.Keys.row 8 0x3713623534829b45b68b7ab
def s18_17_121 : List Triple := Classify.Keys.row 8 0x3713623534829b45b67b8ab
def s18_17_122 : List Triple := Classify.Keys.row 8 0x3713623534827b4ab59b68b
def s18_17_123 : List Triple := Classify.Keys.row 8 0x3713623534827b4ab58b69b
def s18_17_124 : List Triple := Classify.Keys.row 8 0x3713623534827b46b58b9ab
def s18_17_125 : List Triple := Classify.Keys.row 8 0x3713623534827b45b68b9ab
def s18_17_126 : List Triple := Classify.Keys.row 8 0x3713623534826b4ab59b78b
def s18_17_127 : List Triple := Classify.Keys.row 8 0x3713623534826b4ab58b79b
def s18_17_128 : List Triple := Classify.Keys.row 8 0x3713623534826b47b58b9ab
def s18_17_129 : List Triple := Classify.Keys.row 8 0x3713623534826b45b78b9ab
def s18_17_130 : List Triple := Classify.Keys.row 8 0x3713623534824b58b6ab79b
def s18_17_131 : List Triple := Classify.Keys.row 8 0x3713623534824b58b69b7ab
def s18_17_132 : List Triple := Classify.Keys.row 8 0x3713623534824b58b67b9ab
def s18_17_133 : List Triple := Classify.Keys.row 4 0x37135236348
def s18_17_134 : List Triple := Classify.Keys.row 4 0x37134236358
def s18_17_135 : List Triple := Classify.Keys.row 8 0x351342373682ab48b59b67b
def s18_17_136 : List Triple := Classify.Keys.row 8 0x351342373682ab48b57b69b
def s18_17_137 : List Triple := Classify.Keys.row 8 0x351342373682ab48b56b79b
def s18_17_138 : List Triple := Classify.Keys.row 8 0x351342373682ab47b58b69b
def s18_17_139 : List Triple := Classify.Keys.row 8 0x351342373682ab47b56b89b
def s18_17_140 : List Triple := Classify.Keys.row 8 0x351342373682ab46b59b78b
def s18_17_141 : List Triple := Classify.Keys.row 8 0x351342373682ab46b58b79b
def s18_17_142 : List Triple := Classify.Keys.row 8 0x351342373682ab46b57b89b
def s18_17_143 : List Triple := Classify.Keys.row 8 0x351342373682ab45b69b78b
def s18_17_144 : List Triple := Classify.Keys.row 8 0x351342373682ab45b67b89b
def s18_17_145 : List Triple := Classify.Keys.row 8 0x3513423736829b4ab58b67b
def s18_17_146 : List Triple := Classify.Keys.row 8 0x3513423736829b4ab56b78b
def s18_17_147 : List Triple := Classify.Keys.row 8 0x3513423736829b48b57b6ab
def s18_17_148 : List Triple := Classify.Keys.row 8 0x3513423736829b48b56b7ab
def s18_17_149 : List Triple := Classify.Keys.row 8 0x3513423736829b47b58b6ab
def s18_17_150 : List Triple := Classify.Keys.row 8 0x3513423736829b47b56b8ab
def s18_17_151 : List Triple := Classify.Keys.row 8 0x3513423736829b46b58b7ab
def s18_17_152 : List Triple := Classify.Keys.row 8 0x3513423736829b46b57b8ab
def s18_17_153 : List Triple := Classify.Keys.row 8 0x3513423736829b45b6ab78b
def s18_17_154 : List Triple := Classify.Keys.row 8 0x3513423736829b45b67b8ab
def s18_17_155 : List Triple := Classify.Keys.row 8 0x3513423736826b4ab59b78b
def s18_17_156 : List Triple := Classify.Keys.row 8 0x3513423736826b4ab58b79b
def s18_17_157 : List Triple := Classify.Keys.row 8 0x3513423736826b48b59b7ab
def s18_17_158 : List Triple := Classify.Keys.row 8 0x3513423736826b48b57b9ab
def s18_17_159 : List Triple := Classify.Keys.row 8 0x3513423736826b47b58b9ab
def s18_17_160 : List Triple := Classify.Keys.row 8 0x3513423736826b45b78b9ab
def s18_17_161 : List Triple := Classify.Keys.row 8 0x3513423736825b48b6ab79b
def s18_17_162 : List Triple := Classify.Keys.row 8 0x3513423736825b48b69b7ab
def s18_17_163 : List Triple := Classify.Keys.row 8 0x3513423736825b48b67b9ab
def s18_17_164 : List Triple := Classify.Keys.row 8 0x3513423736824b58b6ab79b
def s18_17_165 : List Triple := Classify.Keys.row 8 0x3513423736824b58b69b7ab
def s18_17_166 : List Triple := Classify.Keys.row 8 0x3513423736824b58b67b9ab
def s18_17_167 : List Triple := Classify.Keys.row 8 0x341352373682ab48b59b67b
def s18_17_168 : List Triple := Classify.Keys.row 8 0x341352373682ab48b57b69b
def s18_17_169 : List Triple := Classify.Keys.row 8 0x341352373682ab48b56b79b
def s18_17_170 : List Triple := Classify.Keys.row 8 0x341352373682ab47b58b69b
def s18_17_171 : List Triple := Classify.Keys.row 8 0x341352373682ab47b56b89b
def s18_17_172 : List Triple := Classify.Keys.row 8 0x341352373682ab46b59b78b
def s18_17_173 : List Triple := Classify.Keys.row 8 0x341352373682ab46b58b79b
def s18_17_174 : List Triple := Classify.Keys.row 8 0x341352373682ab46b57b89b
def s18_17_175 : List Triple := Classify.Keys.row 8 0x341352373682ab45b69b78b
def s18_17_176 : List Triple := Classify.Keys.row 8 0x341352373682ab45b67b89b
def s18_17_177 : List Triple := Classify.Keys.row 8 0x3413523736829b4ab58b67b
def s18_17_178 : List Triple := Classify.Keys.row 8 0x3413523736829b4ab56b78b
def s18_17_179 : List Triple := Classify.Keys.row 8 0x3413523736829b48b57b6ab
def s18_17_180 : List Triple := Classify.Keys.row 8 0x3413523736829b48b56b7ab
def s18_17_181 : List Triple := Classify.Keys.row 8 0x3413523736829b47b58b6ab
def s18_17_182 : List Triple := Classify.Keys.row 8 0x3413523736829b47b56b8ab
def s18_17_183 : List Triple := Classify.Keys.row 8 0x3413523736829b46b58b7ab
def s18_17_184 : List Triple := Classify.Keys.row 8 0x3413523736829b46b57b8ab
def s18_17_185 : List Triple := Classify.Keys.row 8 0x3413523736829b45b6ab78b
def s18_17_186 : List Triple := Classify.Keys.row 8 0x3413523736829b45b67b8ab
def s18_17_187 : List Triple := Classify.Keys.row 8 0x3413523736826b4ab59b78b
def s18_17_188 : List Triple := Classify.Keys.row 8 0x3413523736826b4ab58b79b
def s18_17_189 : List Triple := Classify.Keys.row 8 0x3413523736826b48b59b7ab
def s18_17_190 : List Triple := Classify.Keys.row 8 0x3413523736826b48b57b9ab
def s18_17_191 : List Triple := Classify.Keys.row 8 0x3413523736826b47b58b9ab
def s18_17_192 : List Triple := Classify.Keys.row 8 0x3413523736826b45b78b9ab
def s18_17_193 : List Triple := Classify.Keys.row 8 0x3413523736825b48b6ab79b
def s18_17_194 : List Triple := Classify.Keys.row 8 0x3413523736825b48b69b7ab
def s18_17_195 : List Triple := Classify.Keys.row 8 0x3413523736825b48b67b9ab
def s18_17_196 : List Triple := Classify.Keys.row 8 0x3413523736824b58b6ab79b
def s18_17_197 : List Triple := Classify.Keys.row 8 0x3413523736824b58b69b7ab
def s18_17_198 : List Triple := Classify.Keys.row 8 0x3413523736824b58b67b9ab
def s18_17_199 : List Triple := Classify.Keys.row 4 0x13237348356
def s18_17_200 : List Triple := Classify.Keys.row 4 0x13237346358
def s18_17_201 : List Triple := Classify.Keys.row 8 0x132373453682ab48b59b67b
def s18_17_202 : List Triple := Classify.Keys.row 8 0x132373453682ab48b57b69b
def s18_17_203 : List Triple := Classify.Keys.row 8 0x132373453682ab48b56b79b
def s18_17_204 : List Triple := Classify.Keys.row 8 0x132373453682ab47b58b69b
def s18_17_205 : List Triple := Classify.Keys.row 8 0x132373453682ab47b56b89b
def s18_17_206 : List Triple := Classify.Keys.row 8 0x132373453682ab46b59b78b
def s18_17_207 : List Triple := Classify.Keys.row 8 0x132373453682ab46b58b79b
def s18_17_208 : List Triple := Classify.Keys.row 8 0x132373453682ab46b57b89b
def s18_17_209 : List Triple := Classify.Keys.row 8 0x1323734536829b4ab58b67b
def s18_17_210 : List Triple := Classify.Keys.row 8 0x1323734536829b4ab56b78b
def s18_17_211 : List Triple := Classify.Keys.row 8 0x1323734536829b48b57b6ab
def s18_17_212 : List Triple := Classify.Keys.row 8 0x1323734536829b48b56b7ab
def s18_17_213 : List Triple := Classify.Keys.row 8 0x1323734536829b47b58b6ab
def s18_17_214 : List Triple := Classify.Keys.row 8 0x1323734536829b47b56b8ab
def s18_17_215 : List Triple := Classify.Keys.row 8 0x1323734536829b46b58b7ab
def s18_17_216 : List Triple := Classify.Keys.row 8 0x1323734536829b46b57b8ab
def s18_17_217 : List Triple := Classify.Keys.row 8 0x1323734536826b4ab59b78b
def s18_17_218 : List Triple := Classify.Keys.row 8 0x1323734536826b4ab58b79b
def s18_17_219 : List Triple := Classify.Keys.row 8 0x1323734536826b48b59b7ab
def s18_17_220 : List Triple := Classify.Keys.row 8 0x1323734536826b48b57b9ab
def s18_17_221 : List Triple := Classify.Keys.row 8 0x1323734536826b47b58b9ab
def s18_17_222 : List Triple := Classify.Keys.row 8 0x1323734536825b48b6ab79b
def s18_17_223 : List Triple := Classify.Keys.row 8 0x1323734536825b48b69b7ab
def s18_17_224 : List Triple := Classify.Keys.row 8 0x1323734536825b48b67b9ab
def s18_17_225 : List Triple := Classify.Keys.row 8 0x1323734536824b58b6ab79b
def s18_17_226 : List Triple := Classify.Keys.row 8 0x1323734536824b58b69b7ab
def s18_17_227 : List Triple := Classify.Keys.row 8 0x1323734536824b58b67b9ab
def s18_17_228 : List Triple := Classify.Keys.row 8 0x132353483672ab47b59b68b
def s18_17_229 : List Triple := Classify.Keys.row 8 0x132353483672ab47b58b69b
def s18_17_230 : List Triple := Classify.Keys.row 8 0x132353483672ab47b56b89b
def s18_17_231 : List Triple := Classify.Keys.row 8 0x132353483672ab46b59b78b
def s18_17_232 : List Triple := Classify.Keys.row 8 0x132353483672ab46b58b79b
def s18_17_233 : List Triple := Classify.Keys.row 8 0x132353483672ab46b57b89b
def s18_17_234 : List Triple := Classify.Keys.row 8 0x132353483672ab45b69b78b
def s18_17_235 : List Triple := Classify.Keys.row 8 0x132353483672ab45b68b79b
def s18_17_236 : List Triple := Classify.Keys.row 8 0x1323534836729b4ab57b68b
def s18_17_237 : List Triple := Classify.Keys.row 8 0x1323534836729b4ab56b78b
def s18_17_238 : List Triple := Classify.Keys.row 8 0x1323534836729b47b58b6ab
def s18_17_239 : List Triple := Classify.Keys.row 8 0x1323534836729b47b56b8ab
def s18_17_240 : List Triple := Classify.Keys.row 8 0x1323534836729b46b58b7ab
def s18_17_241 : List Triple := Classify.Keys.row 8 0x1323534836729b46b57b8ab
def s18_17_242 : List Triple := Classify.Keys.row 8 0x1323534836729b45b6ab78b
def s18_17_243 : List Triple := Classify.Keys.row 8 0x1323534836729b45b68b7ab
def s18_17_244 : List Triple := Classify.Keys.row 8 0x1323534836727b4ab59b68b
def s18_17_245 : List Triple := Classify.Keys.row 8 0x1323534836727b4ab58b69b
def s18_17_246 : List Triple := Classify.Keys.row 8 0x1323534836727b46b58b9ab
def s18_17_247 : List Triple := Classify.Keys.row 8 0x1323534836727b45b68b9ab
def s18_17_248 : List Triple := Classify.Keys.row 8 0x1323534836726b4ab59b78b
def s18_17_249 : List Triple := Classify.Keys.row 8 0x1323534836726b4ab58b79b
def s18_17_250 : List Triple := Classify.Keys.row 8 0x1323534836726b47b58b9ab
def s18_17_251 : List Triple := Classify.Keys.row 8 0x1323534836726b45b78b9ab
def s18_17_252 : List Triple := Classify.Keys.row 8 0x1323534836724b58b6ab79b
def s18_17_253 : List Triple := Classify.Keys.row 8 0x1323534836724b58b69b7ab
def s18_17_254 : List Triple := Classify.Keys.row 4 0x38123347356
def s18_17_255 : List Triple := Classify.Keys.row 4 0x38123346357
def s18_17_256 : List Triple := Classify.Keys.row 4 0x38123345367
def s18_17_257 : List Triple := Classify.Keys.row 4 0x37136235348
def s18_17_258 : List Triple := Classify.Keys.row 4 0x35134237368
def s18_17_259 : List Triple := Classify.Keys.row 4 0x34135237368
def s18_17_260 : List Triple := Classify.Keys.row 4 0x13237345368
def s18_17_261 : List Triple := Classify.Keys.row 4 0x13235348367
def s18_17_262 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_17_0 : List (List Triple) := [s18_17_9,s18_17_10,s18_17_11,s18_17_12,s18_17_13,s18_17_14,s18_17_15,s18_17_16,s18_17_17,s18_17_18,s18_17_19,s18_17_20,s18_17_21,s18_17_22,s18_17_23,s18_17_24,s18_17_25,s18_17_26,s18_17_27,s18_17_28,s18_17_29,s18_17_30,s18_17_31,s18_17_32,s18_17_33,s18_17_34,s18_17_35,s18_17_36,s18_17_37,s18_17_38,s18_17_39,s18_17_40]
private def maps18_17_0 : List Nat := [941278174909811837306012847587347,941278174909811837306012847587339,941278174909811837306012847587331,941278174909811837306012847587359,941278174909811837306012847587358,941278174909811837306012847587357,941278174909811837306012847587336,941278174909811837306012847587345,941278174909811837306012847587350,941278174909811837306012847587352,941278174909811837306012847587338,941278174909811837306012847587329,941278174909811837306012847587356,941278174909811837306012847587355,941278174909811837306012847587354,941278174909811837306012847587328,941278174909811837306012847587346,941278174909811837306012847587351,941278174909811837306012847587353,941278174909811837306012847587341,941278174909811837306012847587333,946151871999683390547705184124952,946151871999683390547705184124951,941278174909811837306012847587330,946151871999683390547705184124950,941278174909811837306012847587349,941278174909811837306012847587348,941278174909811837306012847587342,941278174909811837306012847587334,946151871999683390547705184124947,941278174909811837306012847587337,946151871999683390547705184124946,946151871999683390547705184124945,941278174909811837306012847587344,941278174909811837306012847587343,946151871999683390547705184124942,946151871999683390547705184124941,941278174909811837306012847587340,946151871999683390547705184124939,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,941278174909811837306012847587335,946151871999683390547705184124934,946151871999683390547705184124933,941278174909811837306012847587332,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_17_1 : List (List Triple) := [s18_17_41,s18_17_42,s18_17_43,s18_17_44,s18_17_45,s18_17_46,s18_17_47,s18_17_48,s18_17_49,s18_17_50,s18_17_51,s18_17_52,s18_17_53,s18_17_54,s18_17_55,s18_17_56,s18_17_57,s18_17_58,s18_17_59,s18_17_60,s18_17_61,s18_17_62,s18_17_63,s18_17_64,s18_17_65,s18_17_66,s18_17_67,s18_17_68,s18_17_69,s18_17_70,s18_17_71,s18_17_72]
private def maps18_17_1 : List Nat := [941278174909811837306012847587352,941278174909811837306012847587339,941278174909811837306012847587331,941278174909811837306012847587359,941278174909811837306012847587358,941278174909811837306012847587357,941278174909811837306012847587336,941278174909811837306012847587345,941278174909811837306012847587350,941278174909811837306012847587347,941278174909811837306012847587338,941278174909811837306012847587329,941278174909811837306012847587356,941278174909811837306012847587355,941278174909811837306012847587354,941278174909811837306012847587328,941278174909811837306012847587346,941278174909811837306012847587351,941278174909811837306012847587353,941278174909811837306012847587341,941278174909811837306012847587333,946151871999683390547705184124952,941278174909811837306012847587337,946151871999683390547705184124951,946151871999683390547705184124950,941278174909811837306012847587349,941278174909811837306012847587348,941278174909811837306012847587342,941278174909811837306012847587334,946151871999683390547705184124947,946151871999683390547705184124946,941278174909811837306012847587330,946151871999683390547705184124945,941278174909811837306012847587344,941278174909811837306012847587343,946151871999683390547705184124942,946151871999683390547705184124941,941278174909811837306012847587340,946151871999683390547705184124939,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,941278174909811837306012847587335,946151871999683390547705184124934,946151871999683390547705184124933,941278174909811837306012847587332,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_17_2 : List (List Triple) := [s18_17_73,s18_17_74,s18_17_75,s18_17_76,s18_17_77,s18_17_78,s18_17_79,s18_17_80,s18_17_81,s18_17_82,s18_17_83,s18_17_84,s18_17_85,s18_17_86,s18_17_87,s18_17_88,s18_17_89,s18_17_90,s18_17_91,s18_17_92,s18_17_93,s18_17_94,s18_17_95,s18_17_96,s18_17_97,s18_17_98,s18_17_99,s18_17_100,s18_17_101,s18_17_102]
private def maps18_17_2 : List Nat := [941278174909811837306012847587353,941278174909811837306012847587340,941278174909811837306012847587331,941278174909811837306012847587348,941278174909811837306012847587342,941278174909811837306012847587334,941278174909811837306012847587357,941278174909811837306012847587356,941278174909811837306012847587345,941278174909811837306012847587350,941278174909811837306012847587352,941278174909811837306012847587338,941278174909811837306012847587328,941278174909811837306012847587347,941278174909811837306012847587339,941278174909811837306012847587329,941278174909811837306012847587355,941278174909811837306012847587354,941278174909811837306012847587346,941278174909811837306012847587351,946151871999683390547705184124953,941278174909811837306012847587337,946151871999683390547705184124952,946151871999683390547705184124951,941278174909811837306012847587333,946151871999683390547705184124950,941278174909811837306012847587349,946151871999683390547705184124948,941278174909811837306012847587336,946151871999683390547705184124947,946151871999683390547705184124946,941278174909811837306012847587330,946151871999683390547705184124945,941278174909811837306012847587344,941278174909811837306012847587343,946151871999683390547705184124942,941278174909811837306012847587341,946151871999683390547705184124940,946151871999683390547705184124939,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,941278174909811837306012847587335,946151871999683390547705184124934,946151871999683390547705184124933,941278174909811837306012847587332,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_17_3 : List (List Triple) := [s18_17_103,s18_17_104,s18_17_105,s18_17_106,s18_17_107,s18_17_108,s18_17_109,s18_17_110,s18_17_111,s18_17_112,s18_17_113,s18_17_114,s18_17_115,s18_17_116,s18_17_117,s18_17_118,s18_17_119,s18_17_120,s18_17_121,s18_17_122,s18_17_123,s18_17_124,s18_17_125,s18_17_126,s18_17_127,s18_17_128,s18_17_129,s18_17_130,s18_17_131,s18_17_132]
private def maps18_17_3 : List Nat := [941278174909811837306012847587353,941278174909811837306012847587340,941278174909811837306012847587329,941278174909811837306012847587349,941278174909811837306012847587342,941278174909811837306012847587332,941278174909811837306012847587357,941278174909811837306012847587356,941278174909811837306012847587355,941278174909811837306012847587337,941278174909811837306012847587348,941278174909811837306012847587352,941278174909811837306012847587354,941278174909811837306012847587344,941278174909811837306012847587334,946151871999683390547705184124953,941278174909811837306012847587339,941278174909811837306012847587331,946151871999683390547705184124952,941278174909811837306012847587351,941278174909811837306012847587350,941278174909811837306012847587345,941278174909811837306012847587335,946151871999683390547705184124949,941278174909811837306012847587338,941278174909811837306012847587328,946151871999683390547705184124948,941278174909811837306012847587347,941278174909811837306012847587346,946151871999683390547705184124945,946151871999683390547705184124944,941278174909811837306012847587343,946151871999683390547705184124942,941278174909811837306012847587341,946151871999683390547705184124940,946151871999683390547705184124939,946151871999683390547705184124938,946151871999683390547705184124937,941278174909811837306012847587336,946151871999683390547705184124935,946151871999683390547705184124934,941278174909811837306012847587333,946151871999683390547705184124932,946151871999683390547705184124931,941278174909811837306012847587330,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_17_4 : List (List Triple) := [s18_17_135,s18_17_136,s18_17_137,s18_17_138,s18_17_139,s18_17_140,s18_17_141,s18_17_142,s18_17_143,s18_17_144,s18_17_145,s18_17_146,s18_17_147,s18_17_148,s18_17_149,s18_17_150,s18_17_151,s18_17_152,s18_17_153,s18_17_154,s18_17_155,s18_17_156,s18_17_157,s18_17_158,s18_17_159,s18_17_160,s18_17_161,s18_17_162,s18_17_163,s18_17_164,s18_17_165,s18_17_166]
private def maps18_17_4 : List Nat := [941278174909811837306012847587352,941278174909811837306012847587342,941278174909811837306012847587331,941278174909811837306012847587344,941278174909811837306012847587334,941278174909811837306012847587359,941278174909811837306012847587358,941278174909811837306012847587357,941278174909811837306012847587338,941278174909811837306012847587349,941278174909811837306012847587351,941278174909811837306012847587340,941278174909811837306012847587329,941278174909811837306012847587341,941278174909811837306012847587330,941278174909811837306012847587356,941278174909811837306012847587355,941278174909811837306012847587354,941278174909811837306012847587328,941278174909811837306012847587350,941278174909811837306012847587353,941278174909811837306012847587346,941278174909811837306012847587336,946151871999683390547705184124952,941278174909811837306012847587339,946151871999683390547705184124951,946151871999683390547705184124950,941278174909811837306012847587333,946151871999683390547705184124949,941278174909811837306012847587348,941278174909811837306012847587347,946151871999683390547705184124946,941278174909811837306012847587345,946151871999683390547705184124944,941278174909811837306012847587343,946151871999683390547705184124942,946151871999683390547705184124941,946151871999683390547705184124940,946151871999683390547705184124939,946151871999683390547705184124938,941278174909811837306012847587337,946151871999683390547705184124936,941278174909811837306012847587335,946151871999683390547705184124934,946151871999683390547705184124933,941278174909811837306012847587332,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_17_5 : List (List Triple) := [s18_17_167,s18_17_168,s18_17_169,s18_17_170,s18_17_171,s18_17_172,s18_17_173,s18_17_174,s18_17_175,s18_17_176,s18_17_177,s18_17_178,s18_17_179,s18_17_180,s18_17_181,s18_17_182,s18_17_183,s18_17_184,s18_17_185,s18_17_186,s18_17_187,s18_17_188,s18_17_189,s18_17_190,s18_17_191,s18_17_192,s18_17_193,s18_17_194,s18_17_195,s18_17_196,s18_17_197,s18_17_198]
private def maps18_17_5 : List Nat := [941278174909811837306012847587352,941278174909811837306012847587342,941278174909811837306012847587331,941278174909811837306012847587344,941278174909811837306012847587334,941278174909811837306012847587359,941278174909811837306012847587358,941278174909811837306012847587357,941278174909811837306012847587338,941278174909811837306012847587349,941278174909811837306012847587351,941278174909811837306012847587340,941278174909811837306012847587329,941278174909811837306012847587341,941278174909811837306012847587330,941278174909811837306012847587356,941278174909811837306012847587355,941278174909811837306012847587354,941278174909811837306012847587328,941278174909811837306012847587350,941278174909811837306012847587353,941278174909811837306012847587346,941278174909811837306012847587336,946151871999683390547705184124952,941278174909811837306012847587339,946151871999683390547705184124951,946151871999683390547705184124950,941278174909811837306012847587333,946151871999683390547705184124949,941278174909811837306012847587348,941278174909811837306012847587347,946151871999683390547705184124946,941278174909811837306012847587345,946151871999683390547705184124944,941278174909811837306012847587343,946151871999683390547705184124942,946151871999683390547705184124941,946151871999683390547705184124940,946151871999683390547705184124939,946151871999683390547705184124938,941278174909811837306012847587337,946151871999683390547705184124936,941278174909811837306012847587335,946151871999683390547705184124934,946151871999683390547705184124933,941278174909811837306012847587332,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_17_6 : List (List Triple) := [s18_17_201,s18_17_202,s18_17_203,s18_17_204,s18_17_205,s18_17_206,s18_17_207,s18_17_208,s18_17_209,s18_17_210,s18_17_211,s18_17_212,s18_17_213,s18_17_214,s18_17_215,s18_17_216,s18_17_217,s18_17_218,s18_17_219,s18_17_220,s18_17_221,s18_17_222,s18_17_223,s18_17_224,s18_17_225,s18_17_226,s18_17_227]
private def maps18_17_6 : List Nat := [941278174909811837306012847587348,941278174909811837306012847587340,941278174909811837306012847587331,941278174909811837306012847587342,941278174909811837306012847587334,941278174909811837306012847587354,941278174909811837306012847587353,941278174909811837306012847587352,941278174909811837306012847587336,941278174909811837306012847587345,941278174909811837306012847587347,941278174909811837306012847587338,941278174909811837306012847587329,941278174909811837306012847587339,941278174909811837306012847587330,941278174909811837306012847587351,941278174909811837306012847587350,941278174909811837306012847587349,941278174909811837306012847587328,941278174909811837306012847587346,946151871999683390547705184124948,941278174909811837306012847587337,946151871999683390547705184124947,946151871999683390547705184124946,941278174909811837306012847587333,946151871999683390547705184124945,941278174909811837306012847587344,941278174909811837306012847587343,946151871999683390547705184124942,941278174909811837306012847587341,946151871999683390547705184124940,946151871999683390547705184124939,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,941278174909811837306012847587335,946151871999683390547705184124934,946151871999683390547705184124933,941278174909811837306012847587332,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_17_7 : List (List Triple) := [s18_17_228,s18_17_229,s18_17_230,s18_17_231,s18_17_232,s18_17_233,s18_17_234,s18_17_235,s18_17_236,s18_17_237,s18_17_238,s18_17_239,s18_17_240,s18_17_241,s18_17_242,s18_17_243,s18_17_244,s18_17_245,s18_17_246,s18_17_247,s18_17_248,s18_17_249,s18_17_250,s18_17_251,s18_17_252,s18_17_253]
private def maps18_17_7 : List Nat := [941278174909811837306012847587350,941278174909811837306012847587338,941278174909811837306012847587329,941278174909811837306012847587346,941278174909811837306012847587340,941278174909811837306012847587332,941278174909811837306012847587353,941278174909811837306012847587352,941278174909811837306012847587345,941278174909811837306012847587349,941278174909811837306012847587351,941278174909811837306012847587342,941278174909811837306012847587334,946151871999683390547705184124950,941278174909811837306012847587337,941278174909811837306012847587331,946151871999683390547705184124949,941278174909811837306012847587348,941278174909811837306012847587347,941278174909811837306012847587343,941278174909811837306012847587335,946151871999683390547705184124946,941278174909811837306012847587336,941278174909811837306012847587328,946151871999683390547705184124945,941278174909811837306012847587344,946151871999683390547705184124943,946151871999683390547705184124942,941278174909811837306012847587341,946151871999683390547705184124940,941278174909811837306012847587339,946151871999683390547705184124938,946151871999683390547705184124937,946151871999683390547705184124936,946151871999683390547705184124935,946151871999683390547705184124934,941278174909811837306012847587333,946151871999683390547705184124932,946151871999683390547705184124931,941278174909811837306012847587330,946151871999683390547705184124929,946151871999683390547705184124928]
def kids18_17_8 : List (List Triple) := [s18_17_0,s18_17_1,s18_17_2,s18_17_3,s18_17_4,s18_17_5,s18_17_6,s18_17_7,s18_17_8,s18_17_254,s18_17_255,s18_17_256,s18_17_257,s18_17_133,s18_17_134,s18_17_258,s18_17_259,s18_17_199,s18_17_200,s18_17_260,s18_17_261]
private def maps18_17_8 : List Nat := [946033029762995543343406896119825,941278174909811837306012847587346,941397017146499684510311135592468,946033029762995543343406896119826,941278174909811837306012847587345,941278174909811837306012847587348,941397017146499684510311135592467,941397017146499684510311135592465,941397017146499684510311135592466,941278174909811837306012847587347,946151871999683390547705184124946,946151871999683390547705184124945,946033029762995543343406896119814,946033029762995543343406896119815,946033029762995543343406896119816,946033029762995543343406896119811,946033029762995543343406896119812,946033029762995543343406896119813,946033029762995543343406896119808,946033029762995543343406896119809,946033029762995543343406896119810,941397017146499684510311135592459,941397017146499684510311135592458,941397017146499684510311135592457,941278174909811837306012847587332,941278174909811837306012847587331,941278174909811837306012847587333,941397017146499684510311135592464,941278174909811837306012847587344,941278174909811837306012847587341,941397017146499684510311135592461,941397017146499684510311135592453,941397017146499684510311135592451,941397017146499684510311135592452,941278174909811837306012847587335,941278174909811837306012847587334,941278174909811837306012847587336,941397017146499684510311135592463,941278174909811837306012847587343,941278174909811837306012847587342,941397017146499684510311135592462,941397017146499684510311135592456,941397017146499684510311135592454,941397017146499684510311135592455,941278174909811837306012847587328,941278174909811837306012847587330,941278174909811837306012847587329,946033029762995543343406896119822,946151871999683390547705184124942,946033029762995543343406896119821,946151871999683390547705184124941,941397017146499684510311135592460,941278174909811837306012847587340,941397017146499684510311135592449,941397017146499684510311135592450,941397017146499684510311135592448,941278174909811837306012847587339,941278174909811837306012847587338,941278174909811837306012847587337,946151871999683390547705184124936,946151871999683390547705184124935,946151871999683390547705184124934,946151871999683390547705184124933,946151871999683390547705184124932,946151871999683390547705184124931,946151871999683390547705184124930,946151871999683390547705184124929,946151871999683390547705184124928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_17_0LL : allSteps graph18_17.1 kids18_17_0 (List.take 12 (List.take 25 (starPaths graph18_17.1 s18_17_254 0xa9876543210b 8))) (List.take 12 (List.take 25 maps18_17_0)) = true := by decide +kernel
  private theorem pass18_17_0LR : allSteps graph18_17.1 kids18_17_0 (List.drop 12 (List.take 25 (starPaths graph18_17.1 s18_17_254 0xa9876543210b 8))) (List.drop 12 (List.take 25 maps18_17_0)) = true := by decide +kernel
  private theorem pass18_17_0L : allSteps graph18_17.1 kids18_17_0 (List.take 25 (starPaths graph18_17.1 s18_17_254 0xa9876543210b 8)) (List.take 25 maps18_17_0) = true := divide 12 pass18_17_0LL pass18_17_0LR
  private theorem pass18_17_0RL : allSteps graph18_17.1 kids18_17_0 (List.take 12 (List.drop 25 (starPaths graph18_17.1 s18_17_254 0xa9876543210b 8))) (List.take 12 (List.drop 25 maps18_17_0)) = true := by decide +kernel
  private theorem pass18_17_0RR : allSteps graph18_17.1 kids18_17_0 (List.drop 12 (List.drop 25 (starPaths graph18_17.1 s18_17_254 0xa9876543210b 8))) (List.drop 12 (List.drop 25 maps18_17_0)) = true := by decide +kernel
  private theorem pass18_17_0R : allSteps graph18_17.1 kids18_17_0 (List.drop 25 (starPaths graph18_17.1 s18_17_254 0xa9876543210b 8)) (List.drop 25 maps18_17_0) = true := divide 12 pass18_17_0RL pass18_17_0RR
  private theorem pass18_17_0 : allSteps graph18_17.1 kids18_17_0 (starPaths graph18_17.1 s18_17_254 0xa9876543210b 8) maps18_17_0 = true := divide 25 pass18_17_0L pass18_17_0R
  theorem branch18_17_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_17_0, Remainder graph18_17.1 B m keys) :
      Remainder graph18_17.1 s18_17_254 m keys :=
    reduce 0xa9876543210b 8 maps18_17_0 pass18_17_0 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_17_1LL : allSteps graph18_17.1 kids18_17_1 (List.take 12 (List.take 25 (starPaths graph18_17.1 s18_17_255 0xa9876543210b 8))) (List.take 12 (List.take 25 maps18_17_1)) = true := by decide +kernel
  private theorem pass18_17_1LR : allSteps graph18_17.1 kids18_17_1 (List.drop 12 (List.take 25 (starPaths graph18_17.1 s18_17_255 0xa9876543210b 8))) (List.drop 12 (List.take 25 maps18_17_1)) = true := by decide +kernel
  private theorem pass18_17_1L : allSteps graph18_17.1 kids18_17_1 (List.take 25 (starPaths graph18_17.1 s18_17_255 0xa9876543210b 8)) (List.take 25 maps18_17_1) = true := divide 12 pass18_17_1LL pass18_17_1LR
  private theorem pass18_17_1RL : allSteps graph18_17.1 kids18_17_1 (List.take 12 (List.drop 25 (starPaths graph18_17.1 s18_17_255 0xa9876543210b 8))) (List.take 12 (List.drop 25 maps18_17_1)) = true := by decide +kernel
  private theorem pass18_17_1RR : allSteps graph18_17.1 kids18_17_1 (List.drop 12 (List.drop 25 (starPaths graph18_17.1 s18_17_255 0xa9876543210b 8))) (List.drop 12 (List.drop 25 maps18_17_1)) = true := by decide +kernel
  private theorem pass18_17_1R : allSteps graph18_17.1 kids18_17_1 (List.drop 25 (starPaths graph18_17.1 s18_17_255 0xa9876543210b 8)) (List.drop 25 maps18_17_1) = true := divide 12 pass18_17_1RL pass18_17_1RR
  private theorem pass18_17_1 : allSteps graph18_17.1 kids18_17_1 (starPaths graph18_17.1 s18_17_255 0xa9876543210b 8) maps18_17_1 = true := divide 25 pass18_17_1L pass18_17_1R
  theorem branch18_17_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_17_1, Remainder graph18_17.1 B m keys) :
      Remainder graph18_17.1 s18_17_255 m keys :=
    reduce 0xa9876543210b 8 maps18_17_1 pass18_17_1 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_17_2LL : allSteps graph18_17.1 kids18_17_2 (List.take 12 (List.take 25 (starPaths graph18_17.1 s18_17_256 0xa9876543210b 8))) (List.take 12 (List.take 25 maps18_17_2)) = true := by decide +kernel
  private theorem pass18_17_2LR : allSteps graph18_17.1 kids18_17_2 (List.drop 12 (List.take 25 (starPaths graph18_17.1 s18_17_256 0xa9876543210b 8))) (List.drop 12 (List.take 25 maps18_17_2)) = true := by decide +kernel
  private theorem pass18_17_2L : allSteps graph18_17.1 kids18_17_2 (List.take 25 (starPaths graph18_17.1 s18_17_256 0xa9876543210b 8)) (List.take 25 maps18_17_2) = true := divide 12 pass18_17_2LL pass18_17_2LR
  private theorem pass18_17_2RL : allSteps graph18_17.1 kids18_17_2 (List.take 12 (List.drop 25 (starPaths graph18_17.1 s18_17_256 0xa9876543210b 8))) (List.take 12 (List.drop 25 maps18_17_2)) = true := by decide +kernel
  private theorem pass18_17_2RR : allSteps graph18_17.1 kids18_17_2 (List.drop 12 (List.drop 25 (starPaths graph18_17.1 s18_17_256 0xa9876543210b 8))) (List.drop 12 (List.drop 25 maps18_17_2)) = true := by decide +kernel
  private theorem pass18_17_2R : allSteps graph18_17.1 kids18_17_2 (List.drop 25 (starPaths graph18_17.1 s18_17_256 0xa9876543210b 8)) (List.drop 25 maps18_17_2) = true := divide 12 pass18_17_2RL pass18_17_2RR
  private theorem pass18_17_2 : allSteps graph18_17.1 kids18_17_2 (starPaths graph18_17.1 s18_17_256 0xa9876543210b 8) maps18_17_2 = true := divide 25 pass18_17_2L pass18_17_2R
  theorem branch18_17_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_17_2, Remainder graph18_17.1 B m keys) :
      Remainder graph18_17.1 s18_17_256 m keys :=
    reduce 0xa9876543210b 8 maps18_17_2 pass18_17_2 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_17_3LL : allSteps graph18_17.1 kids18_17_3 (List.take 11 (List.take 23 (starPaths graph18_17.1 s18_17_257 0xa9876543210b 8))) (List.take 11 (List.take 23 maps18_17_3)) = true := by decide +kernel
  private theorem pass18_17_3LR : allSteps graph18_17.1 kids18_17_3 (List.drop 11 (List.take 23 (starPaths graph18_17.1 s18_17_257 0xa9876543210b 8))) (List.drop 11 (List.take 23 maps18_17_3)) = true := by decide +kernel
  private theorem pass18_17_3L : allSteps graph18_17.1 kids18_17_3 (List.take 23 (starPaths graph18_17.1 s18_17_257 0xa9876543210b 8)) (List.take 23 maps18_17_3) = true := divide 11 pass18_17_3LL pass18_17_3LR
  private theorem pass18_17_3RL : allSteps graph18_17.1 kids18_17_3 (List.take 12 (List.drop 23 (starPaths graph18_17.1 s18_17_257 0xa9876543210b 8))) (List.take 12 (List.drop 23 maps18_17_3)) = true := by decide +kernel
  private theorem pass18_17_3RR : allSteps graph18_17.1 kids18_17_3 (List.drop 12 (List.drop 23 (starPaths graph18_17.1 s18_17_257 0xa9876543210b 8))) (List.drop 12 (List.drop 23 maps18_17_3)) = true := by decide +kernel
  private theorem pass18_17_3R : allSteps graph18_17.1 kids18_17_3 (List.drop 23 (starPaths graph18_17.1 s18_17_257 0xa9876543210b 8)) (List.drop 23 maps18_17_3) = true := divide 12 pass18_17_3RL pass18_17_3RR
  private theorem pass18_17_3 : allSteps graph18_17.1 kids18_17_3 (starPaths graph18_17.1 s18_17_257 0xa9876543210b 8) maps18_17_3 = true := divide 23 pass18_17_3L pass18_17_3R
  theorem branch18_17_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_17_3, Remainder graph18_17.1 B m keys) :
      Remainder graph18_17.1 s18_17_257 m keys :=
    reduce 0xa9876543210b 8 maps18_17_3 pass18_17_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_17_4LL : allSteps graph18_17.1 kids18_17_4 (List.take 12 (List.take 25 (starPaths graph18_17.1 s18_17_258 0xa9876543210b 8))) (List.take 12 (List.take 25 maps18_17_4)) = true := by decide +kernel
  private theorem pass18_17_4LR : allSteps graph18_17.1 kids18_17_4 (List.drop 12 (List.take 25 (starPaths graph18_17.1 s18_17_258 0xa9876543210b 8))) (List.drop 12 (List.take 25 maps18_17_4)) = true := by decide +kernel
  private theorem pass18_17_4L : allSteps graph18_17.1 kids18_17_4 (List.take 25 (starPaths graph18_17.1 s18_17_258 0xa9876543210b 8)) (List.take 25 maps18_17_4) = true := divide 12 pass18_17_4LL pass18_17_4LR
  private theorem pass18_17_4RL : allSteps graph18_17.1 kids18_17_4 (List.take 12 (List.drop 25 (starPaths graph18_17.1 s18_17_258 0xa9876543210b 8))) (List.take 12 (List.drop 25 maps18_17_4)) = true := by decide +kernel
  private theorem pass18_17_4RR : allSteps graph18_17.1 kids18_17_4 (List.drop 12 (List.drop 25 (starPaths graph18_17.1 s18_17_258 0xa9876543210b 8))) (List.drop 12 (List.drop 25 maps18_17_4)) = true := by decide +kernel
  private theorem pass18_17_4R : allSteps graph18_17.1 kids18_17_4 (List.drop 25 (starPaths graph18_17.1 s18_17_258 0xa9876543210b 8)) (List.drop 25 maps18_17_4) = true := divide 12 pass18_17_4RL pass18_17_4RR
  private theorem pass18_17_4 : allSteps graph18_17.1 kids18_17_4 (starPaths graph18_17.1 s18_17_258 0xa9876543210b 8) maps18_17_4 = true := divide 25 pass18_17_4L pass18_17_4R
  theorem branch18_17_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_17_4, Remainder graph18_17.1 B m keys) :
      Remainder graph18_17.1 s18_17_258 m keys :=
    reduce 0xa9876543210b 8 maps18_17_4 pass18_17_4 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_17_5LL : allSteps graph18_17.1 kids18_17_5 (List.take 12 (List.take 25 (starPaths graph18_17.1 s18_17_259 0xa9876543210b 8))) (List.take 12 (List.take 25 maps18_17_5)) = true := by decide +kernel
  private theorem pass18_17_5LR : allSteps graph18_17.1 kids18_17_5 (List.drop 12 (List.take 25 (starPaths graph18_17.1 s18_17_259 0xa9876543210b 8))) (List.drop 12 (List.take 25 maps18_17_5)) = true := by decide +kernel
  private theorem pass18_17_5L : allSteps graph18_17.1 kids18_17_5 (List.take 25 (starPaths graph18_17.1 s18_17_259 0xa9876543210b 8)) (List.take 25 maps18_17_5) = true := divide 12 pass18_17_5LL pass18_17_5LR
  private theorem pass18_17_5RL : allSteps graph18_17.1 kids18_17_5 (List.take 12 (List.drop 25 (starPaths graph18_17.1 s18_17_259 0xa9876543210b 8))) (List.take 12 (List.drop 25 maps18_17_5)) = true := by decide +kernel
  private theorem pass18_17_5RR : allSteps graph18_17.1 kids18_17_5 (List.drop 12 (List.drop 25 (starPaths graph18_17.1 s18_17_259 0xa9876543210b 8))) (List.drop 12 (List.drop 25 maps18_17_5)) = true := by decide +kernel
  private theorem pass18_17_5R : allSteps graph18_17.1 kids18_17_5 (List.drop 25 (starPaths graph18_17.1 s18_17_259 0xa9876543210b 8)) (List.drop 25 maps18_17_5) = true := divide 12 pass18_17_5RL pass18_17_5RR
  private theorem pass18_17_5 : allSteps graph18_17.1 kids18_17_5 (starPaths graph18_17.1 s18_17_259 0xa9876543210b 8) maps18_17_5 = true := divide 25 pass18_17_5L pass18_17_5R
  theorem branch18_17_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_17_5, Remainder graph18_17.1 B m keys) :
      Remainder graph18_17.1 s18_17_259 m keys :=
    reduce 0xa9876543210b 8 maps18_17_5 pass18_17_5 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_17_6LL : allSteps graph18_17.1 kids18_17_6 (List.take 10 (List.take 21 (starPaths graph18_17.1 s18_17_260 0xa9876543210b 8))) (List.take 10 (List.take 21 maps18_17_6)) = true := by decide +kernel
  private theorem pass18_17_6LR : allSteps graph18_17.1 kids18_17_6 (List.drop 10 (List.take 21 (starPaths graph18_17.1 s18_17_260 0xa9876543210b 8))) (List.drop 10 (List.take 21 maps18_17_6)) = true := by decide +kernel
  private theorem pass18_17_6L : allSteps graph18_17.1 kids18_17_6 (List.take 21 (starPaths graph18_17.1 s18_17_260 0xa9876543210b 8)) (List.take 21 maps18_17_6) = true := divide 10 pass18_17_6LL pass18_17_6LR
  private theorem pass18_17_6RL : allSteps graph18_17.1 kids18_17_6 (List.take 11 (List.drop 21 (starPaths graph18_17.1 s18_17_260 0xa9876543210b 8))) (List.take 11 (List.drop 21 maps18_17_6)) = true := by decide +kernel
  private theorem pass18_17_6RR : allSteps graph18_17.1 kids18_17_6 (List.drop 11 (List.drop 21 (starPaths graph18_17.1 s18_17_260 0xa9876543210b 8))) (List.drop 11 (List.drop 21 maps18_17_6)) = true := by decide +kernel
  private theorem pass18_17_6R : allSteps graph18_17.1 kids18_17_6 (List.drop 21 (starPaths graph18_17.1 s18_17_260 0xa9876543210b 8)) (List.drop 21 maps18_17_6) = true := divide 11 pass18_17_6RL pass18_17_6RR
  private theorem pass18_17_6 : allSteps graph18_17.1 kids18_17_6 (starPaths graph18_17.1 s18_17_260 0xa9876543210b 8) maps18_17_6 = true := divide 21 pass18_17_6L pass18_17_6R
  theorem branch18_17_6 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_17_6, Remainder graph18_17.1 B m keys) :
      Remainder graph18_17.1 s18_17_260 m keys :=
    reduce 0xa9876543210b 8 maps18_17_6 pass18_17_6 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_17_7LL : allSteps graph18_17.1 kids18_17_7 (List.take 10 (List.take 21 (starPaths graph18_17.1 s18_17_261 0xa9876543210b 8))) (List.take 10 (List.take 21 maps18_17_7)) = true := by decide +kernel
  private theorem pass18_17_7LR : allSteps graph18_17.1 kids18_17_7 (List.drop 10 (List.take 21 (starPaths graph18_17.1 s18_17_261 0xa9876543210b 8))) (List.drop 10 (List.take 21 maps18_17_7)) = true := by decide +kernel
  private theorem pass18_17_7L : allSteps graph18_17.1 kids18_17_7 (List.take 21 (starPaths graph18_17.1 s18_17_261 0xa9876543210b 8)) (List.take 21 maps18_17_7) = true := divide 10 pass18_17_7LL pass18_17_7LR
  private theorem pass18_17_7RL : allSteps graph18_17.1 kids18_17_7 (List.take 10 (List.drop 21 (starPaths graph18_17.1 s18_17_261 0xa9876543210b 8))) (List.take 10 (List.drop 21 maps18_17_7)) = true := by decide +kernel
  private theorem pass18_17_7RR : allSteps graph18_17.1 kids18_17_7 (List.drop 10 (List.drop 21 (starPaths graph18_17.1 s18_17_261 0xa9876543210b 8))) (List.drop 10 (List.drop 21 maps18_17_7)) = true := by decide +kernel
  private theorem pass18_17_7R : allSteps graph18_17.1 kids18_17_7 (List.drop 21 (starPaths graph18_17.1 s18_17_261 0xa9876543210b 8)) (List.drop 21 maps18_17_7) = true := divide 10 pass18_17_7RL pass18_17_7RR
  private theorem pass18_17_7 : allSteps graph18_17.1 kids18_17_7 (starPaths graph18_17.1 s18_17_261 0xa9876543210b 8) maps18_17_7 = true := divide 21 pass18_17_7L pass18_17_7R
  theorem branch18_17_7 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_17_7, Remainder graph18_17.1 B m keys) :
      Remainder graph18_17.1 s18_17_261 m keys :=
    reduce 0xa9876543210b 8 maps18_17_7 pass18_17_7 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_17_8LLL : allSteps graph18_17.1 kids18_17_8 (List.take 8 (List.take 17 (List.take 34 (starPaths graph18_17.1 s18_17_262 0xba9876542103 8)))) (List.take 8 (List.take 17 (List.take 34 maps18_17_8))) = true := by decide +kernel
  private theorem pass18_17_8LLR : allSteps graph18_17.1 kids18_17_8 (List.drop 8 (List.take 17 (List.take 34 (starPaths graph18_17.1 s18_17_262 0xba9876542103 8)))) (List.drop 8 (List.take 17 (List.take 34 maps18_17_8))) = true := by decide +kernel
  private theorem pass18_17_8LL : allSteps graph18_17.1 kids18_17_8 (List.take 17 (List.take 34 (starPaths graph18_17.1 s18_17_262 0xba9876542103 8))) (List.take 17 (List.take 34 maps18_17_8)) = true := divide 8 pass18_17_8LLL pass18_17_8LLR
  private theorem pass18_17_8LRL : allSteps graph18_17.1 kids18_17_8 (List.take 8 (List.drop 17 (List.take 34 (starPaths graph18_17.1 s18_17_262 0xba9876542103 8)))) (List.take 8 (List.drop 17 (List.take 34 maps18_17_8))) = true := by decide +kernel
  private theorem pass18_17_8LRR : allSteps graph18_17.1 kids18_17_8 (List.drop 8 (List.drop 17 (List.take 34 (starPaths graph18_17.1 s18_17_262 0xba9876542103 8)))) (List.drop 8 (List.drop 17 (List.take 34 maps18_17_8))) = true := by decide +kernel
  private theorem pass18_17_8LR : allSteps graph18_17.1 kids18_17_8 (List.drop 17 (List.take 34 (starPaths graph18_17.1 s18_17_262 0xba9876542103 8))) (List.drop 17 (List.take 34 maps18_17_8)) = true := divide 8 pass18_17_8LRL pass18_17_8LRR
  private theorem pass18_17_8L : allSteps graph18_17.1 kids18_17_8 (List.take 34 (starPaths graph18_17.1 s18_17_262 0xba9876542103 8)) (List.take 34 maps18_17_8) = true := divide 17 pass18_17_8LL pass18_17_8LR
  private theorem pass18_17_8RLL : allSteps graph18_17.1 kids18_17_8 (List.take 8 (List.take 17 (List.drop 34 (starPaths graph18_17.1 s18_17_262 0xba9876542103 8)))) (List.take 8 (List.take 17 (List.drop 34 maps18_17_8))) = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_17_8RLR : allSteps graph18_17.1 kids18_17_8 (List.drop 8 (List.take 17 (List.drop 34 (starPaths graph18_17.1 s18_17_262 0xba9876542103 8)))) (List.drop 8 (List.take 17 (List.drop 34 maps18_17_8))) = true := by decide +kernel
  private theorem pass18_17_8RL : allSteps graph18_17.1 kids18_17_8 (List.take 17 (List.drop 34 (starPaths graph18_17.1 s18_17_262 0xba9876542103 8))) (List.take 17 (List.drop 34 maps18_17_8)) = true := divide 8 pass18_17_8RLL pass18_17_8RLR
  private theorem pass18_17_8RRL : allSteps graph18_17.1 kids18_17_8 (List.take 8 (List.drop 17 (List.drop 34 (starPaths graph18_17.1 s18_17_262 0xba9876542103 8)))) (List.take 8 (List.drop 17 (List.drop 34 maps18_17_8))) = true := by decide +kernel
  private theorem pass18_17_8RRR : allSteps graph18_17.1 kids18_17_8 (List.drop 8 (List.drop 17 (List.drop 34 (starPaths graph18_17.1 s18_17_262 0xba9876542103 8)))) (List.drop 8 (List.drop 17 (List.drop 34 maps18_17_8))) = true := by decide +kernel
  private theorem pass18_17_8RR : allSteps graph18_17.1 kids18_17_8 (List.drop 17 (List.drop 34 (starPaths graph18_17.1 s18_17_262 0xba9876542103 8))) (List.drop 17 (List.drop 34 maps18_17_8)) = true := divide 8 pass18_17_8RRL pass18_17_8RRR
  private theorem pass18_17_8R : allSteps graph18_17.1 kids18_17_8 (List.drop 34 (starPaths graph18_17.1 s18_17_262 0xba9876542103 8)) (List.drop 34 maps18_17_8) = true := divide 17 pass18_17_8RL pass18_17_8RR
  private theorem pass18_17_8 : allSteps graph18_17.1 kids18_17_8 (starPaths graph18_17.1 s18_17_262 0xba9876542103 8) maps18_17_8 = true := divide 34 pass18_17_8L pass18_17_8R
  theorem branch18_17_8 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_17_8, Remainder graph18_17.1 B m keys) :
      Remainder graph18_17.1 s18_17_262 m keys :=
    reduce 0xba9876542103 8 maps18_17_8 pass18_17_8 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_17 : List Nat := [0x79a69b68a58b56747b3482ab25924623718914513607804a035012,0x8ab79a69b57b56846734826a25924b23718914513607804a035012,0x8ab79a58956b47b46836729b26a25723416914513807804a035012,0x8ab79b67a58956b46834729a25724b23616914513807804a035012,0x89b79a68a56b47b4583672ab26925723415914613807804a035012,0x8ab79a68956b47b45836729b26a25723415914613807804a035012,0x89b79a68a67b47845b3562ab26925723415914613805804a037012,0x8ab79a68967b47845b35629b26a25723415914613805804a037012,0x9ab78968a67b48b45735627a26925b23415914613805804a037012,0x9ab78a68967b48b45735627926a25b23415914613805804a037012,0x8ab78967a59b47b46835629a26b25723416914513805804a037012,0x89b79a68a57b47846b3562ab26725923416914513805804a037012,0x9ab78968a57b48b46735627a26b25923416914513805804a037012,0x8ab69a57956b47b46836735829b27a23418914512607804a025013,0x8ab79b69a58956b46735734827a24b23616814512907804a025013,0x8ab79a69b58957b46735634826a24b23716814512907804a025013,0x89b68a57956b4ab46737829a27b24523616914813507a058034012,0x89b68a67b5794ab45637829a25b24723616914813507a058034012,0x89a68b59b56747b46a3782ab27924523616914813507a058034012,0x89a79b68b56746a45b3782ab25924723616914813507a058034012,0x9ab68a57956b48b46737827b26924a23518914513607a058034012,0x9ab68a57b56948b46737827926b24a23518914513607a058034012,0x9ab68b57b56948a46737827926a24b23518914513607a058034012,0x69a68b59b56748a47b3782ab27924623518914513607a058034012,0x8ab69a57956b47b46837829b26724a23518914513607a058034012,0x8ab69a59b56747b46837827926b24a23518914513607a058034012,0x89a68b67957b4ab45637829b26a24723515914813607a058034012,0x89b68a67957b4ab45637829a26b24723515914813607a058034012,0x89b68a67956b4ab45737829a27b24623515914813607a058034012,0x8ab79b68956b46a45737829a26724b23515914813607a058034012,0x89a79b68b56746a45b3782ab26924723515914813607a058034012,0x8ab79b68956746a45b37829a26b24723515914813607a058034012,0x89b68a57956b4ab47836729a27b24623516914513807a058034012,0x89a78b57956b4ab46836729b26a24723516914513807a058034012,0x89a79b67856b48b46a3572ab25924723616914513807a058034012,0x9ab78968a56b48b46735727b25924a23616914513807a058034012,0x9ab78968a57b48b46735626b25924a23716914513807a058034012,0x9ab78968b57b48a46735626a25924b23716914513807a058034012,0x89b68a67b5794ab47835629a25b24623716914513807a058034012,0x89b6ab67857948a47b35629a25b24623716914513807a058034012,0x9ab78968a56b48b45736727b26924a23515914613807a058034012,0x9ab78b68956b48a45736727926a24b23515914613807a058034012,0x89b69a67856b48a47b3572ab27924523615914613807a058034012,0x89b68a67956b4ab47835729a27b24523615914613807a058034012,0x89a68b67957b4ab47835629b26a24523715914613807a058034012,0x89b68a67957b4ab47835629a26b24523715914613807a058034012,0x89a79b6ab67848b45735626925b24a23715914613807a058034012,0x9ab78968a67b48b45735626925b24a23715914613807a058034012,0x89b68a57956b4ab46737829a27b24523616915813407a048035012,0x89b68a67b5794ab45637829a25b24723616915813407a048035012,0x89a68b59b56747b46a3782ab27924523616915813407a048035012,0x89a79b68b56746a45b3782ab25924723616915813407a048035012,0x89a6ab67958b47b45637829b25724a23616815913407a048035012,0x8ab67959b56847b46a37829a26b25723418914513607a048035012,0x89a68b59b57847b46a3672ab27925623416914513807a048035012,0x8ab78959b56847b46a36729a26b25723416914513807a048035012,0x9ab78968a58b56746b34727b25924a23616914513807a048035012,0x9ab78b68a58956746b34727925b24a23616914513807a048035012,0x8ab78967b59b56846a34729a25724b23616914513807a048035012,0x8ab79b67858956b46a34729a25724b23616914513807a048035012,0x89a6ab67858b57947b34629b25624a23716914513807a048035012,0x9ab78968a58b56747b34626b25924a23716914513807a048035012,0x89b68a67957856b4ab34729a27b24523615914613807a048035012,0x89a78b6ab67956845b34729b25724a23615914613807a048035012,0x8ab78969a67b56845b34729b25724a23615914613807a048035012,0x69a68b59b56748a47b3783452ab27924618913612507a058023014,0x8ab69a59b56747b46837834527926b24a18913612507a058023014,0x8ab69a67859b47b45635734827926b24a18913612507a058023014,0x69a68b59b56748a47b3783462ab27924518913512607a058023014,0x78b69a59b56748a46b3683472ab27924518913512607a058023014,0x79b69a68b56748a45b3783462ab25924718913512607a058023014,0x89b69a67856b48a47b3573462ab27924515913812607a058023014,0x8ab78969a56b47b46836734529b25724a15913812607a058023014,0x8ab78969a59b46b45736734827b25624a16813512907a058023014,0x8ab78969a59b47b45636734826b25724a16813512907a058023014,0x78969a68b59b48a47b3673452ab25724615613812907a058023014,0x8ab78969a59b47b46836734526b25724a15613812907a058023014,0x78969a68b59b48a47b3573462ab26724515613812907a058023014,0x69a68b59b56748a47b3783462ab27923518914512607a058024013,0x78b69a59b56748a46b3683472ab27923518914512607a058024013,0x89b69a57956b48a47b3783462ab26723516814512907a058024013,0x79b68b67a5694ab45837829a25b24723618914613508a057034012,0x9ab68b67a56947b45837827925b24a23618914613508a057034012,0x69a67b59b56848b47a3782ab27924523618914613508a057034012,0x6ab67959b56848b47a37829a27b24523618914613508a057034012,0x89b79a67b56846a45b3782ab25924723616914813508a057034012,0x89b79a6ab56846745b37827b25924a23616914813508a057034012,0x79b68b67a5894ab45637829a25b24723616914813508a057034012,0x9ab68b67a58947b45637827925b24a23616914813508a057034012,0x79a78b58956b4ab46736829b26a24523716914813508a057034012,0x79a78b6ab58946745b36829b25624a23716914813508a057034012,0x9ab78967a58b47b45636826b25924a23716914813508a057034012,0x9ab78967b58b47a45636826a25924b23716914813508a057034012,0x79a67b58b5694ab46837829b26a24723518914513608a057034012,0x79b67a58b5694ab46837829a26b24723518914513608a057034012,0x79a6ab58b56947b46837829b26724a23518914513608a057034012,0x9ab67a58b56947b46837827926b24a23518914513608a057034012,0x79b6ab58b56947a46837829a26724b23518914513608a057034012,0x9ab67b58b56947a46837827926a24b23518914513608a057034012,0x69a67b59b56848b47a3782ab27924623518914513608a057034012,0x6ab67959b56848b47a37829a27b24623518914513608a057034012,0x79a67b59b56848b46a3782ab26924723518914513608a057034012,0x7ab67959b56848b46a37829a26b24723518914513608a057034012,0x79a6ab59b56848b46737827b26924a23518914513608a057034012,0x7ab69a59b56848b46737827926b24a23518914513608a057034012,0x79b69a67856b48b47a3582ab25924623718914513608a057034012,0x79b68b67a5694ab47835829a25b24623718914513608a057034012,0x79b6ab67856948b47a35829a25b24623718914513608a057034012,0x78b6ab67959b47a46835829a25624b23718914513608a057034012,0x7ab68b67959b47846a35829a25624b23718914513608a057034012,0x9ab78b67956b47a46835826a25924b23718914513608a057034012,0x79a68967b58b4ab45637829b26a24723515914813608a057034012,0x79b68967a58b4ab45637829a26b24723515914813608a057034012,0x79a6ab68958b47b45637829b26724a23515914813608a057034012,0x9ab68967a58b47b45637827926b24a23515914813608a057034012,0x79b6ab68958b47a45637829a26724b23515914813608a057034012,0x9ab68967b58b47a45637827926a24b23515914813608a057034012,0x89b69a67b56847a45b3782ab27924623515914813608a057034012,0x89b6ab67956847a45b37829a27b24623515914813608a057034012,0x89b79a67b56846a45b3782ab26924723515914813608a057034012,0x89b7ab67956846a45b37829a26b24723515914813608a057034012,0x89b79a6ab56846745b37827b26924a23515914813608a057034012,0x89b7ab69a56846745b37827926b24a23515914813608a057034012,0x89b79a67856b47b46a3582ab26924523715914813608a057034012,0x79a78b68956b4ab46735829b26a24523715914813608a057034012,0x79a78b6ab68946745b35829b25624a23715914813608a057034012,0x7ab78969a68b46745b35829b25624a23715914813608a057034012,0x89b79a6ab67847b45635826925b24a23715914813608a057034012,0x9ab78968b67a47b45635826925b24a23715914813608a057034012,0x7896ab59b56848b47a36729a27b24623516914513808a057034012,0x79a78b58956b4ab46836729b26a24723516914513808a057034012,0x9ab78b58956b47a46836727926a24b23516914513808a057034012,0x9ab78967a58b47b46835626b25924a23716914513808a057034012,0x9ab78967b58b47a46835626a25924b23716914513808a057034012,0x79b68b67a5894ab47835629a25b24623716914513808a057034012,0x79b6ab67858948b47a35629a25b24623716914513808a057034012,0x79a78b68956b4ab45836729b26a24723515914613808a057034012,0x9ab78b68956b47a45836727926a24b23515914613808a057034012,0x89b79a6ab56847845b36727b26924a23515914613808a057034012,0x89b7ab69a56847845b36727926b24a23515914613808a057034012,0x79a68967b58b4ab47835629b26a24523715914613808a057034012,0x79b68967a58b4ab47835629a26b24523715914613808a057034012,0x89b79a6ab67847b45835626925b24a23715914613808a057034012,0x9ab78968b67a47b45835626925b24a23715914613808a057034012,0x9ab68b67957b46a45837827a25924b23618915613408a047035012,0x69a67b58b5794ab46837829b27a24523618915613408a047035012,0x89b67a57956b4ab46837829a27b24523616915813408a047035012,0x89b79a6ab56746845b37827b25924a23616915813408a047035012,0x89b7ab69a56746b45837827925b24a23616815913408a047035012,0x9ab78967a57b48b45636826b25924a23716915813408a047035012,0x69a67b58b5794ab46837829b27a25623418914513608a047035012,0x79a67b58b5694ab46837829b26a25723418914513608a047035012,0x79b67a58b5694ab46837829a26b25723418914513608a047035012,0x79a69b58b5674ab46837827b26a25923418914513608a047035012,0x79b69a58b5674ab46837827a26b25923418914513608a047035012,0x79a67b59b56848b46a3782ab26925723418914513608a047035012,0x79a69b57b56848b46a3782ab26725923418914513608a047035012,0x9ab67957b56848b46a37827a26b25923418914513608a047035012,0x9ab67b57956848b46a37827a26925b23418914513608a047035012,0x79b68b67a5785694ab34829a25b24623718914513608a047035012,0x7ab69a67858b57946b34829b25624a23718914513608a047035012,0x9ab78b67a57956846b34826925b24a23718914513608a047035012,0x79a68967b58b4ab45637829b26a25723415914813608a047035012,0x79b68967a58b4ab45637829a26b25723415914813608a047035012,0x89b79a67b56846a45b3782ab26925723415914813608a047035012,0x79a78b58956b4ab46836729b26a25723416914513808a047035012,0x89b79a57856b4ab46836727b26a25923416914513808a047035012,0x9ab78957b56848b46a36727a26b25923416914513808a047035012,0x79a6ab67858957b48b34629b25624a23716914513808a047035012,0x9ab78967a57b56848b34626b25924a23716914513808a047035012,0x78969a68b57b4ab45836729b27a25623415914613808a047035012,0x79a78b68956b4ab45836729b26a25723415914613808a047035012,0x79a68967b58b4ab47835629b26a25723415914613808a045037012,0x9ab68967b57848b47a35627926a25b23415914613808a045037012,0x89b69a67857b47a46b3582ab27925623415914813608a045037012,0x78969a68b57b4ab46735829b27a25623415914813608a045037012,0x89b79a67856b47b46a3582ab26925723415914813608a045037012,0x79a78b68956b4ab46735829b26a25723415914813608a045037012,0x9ab78968b56747b46a35827a26925b23415914813608a045037012,0x9ab78b68956747a46b35827926a25b23415914813608a045037012,0x69a67b59b56848b47a3783452ab27923618914612508a057024013,0x79a78b58956b4ab46736834529b26a23716914812508a057024013,0x69a67b59b56848b47a3783462ab27923518914512608a057024013,0x78b69a59b56847a46b3673482ab27923518914512608a057024013,0x79b69a67856b48b47a3583462ab25923718914512608a057024013,0x79a69b67858b47b46a3563482ab25923718914512608a057024013,0x79b69a67858b47a46b3563482ab25923718914512608a057024013,0x89b69a67b56847a45b3783462ab27923515914812608a057024013,0x78969a67b58b4ab45636834729b27a23515914812608a057024013,0x79b69a58956b48b47a3783462ab26723516814512908a057024013,0x9ab67958956b48b47a37834627b26a23516814512908a057024013,0x9ab78958b56947a46b36734827b26a23516814512908a057024013,0x9ab78958b56947b46a36734827a26b23516814512908a057024013,0x9ab78967b56948b46a35834727a25b23616814512908a057024013,0x78969a67b59b48b47a3583462ab25623716814512908a057024013,0x89b79a67b5694ab47835834626a25b23716814512908a057024013,0x9ab78967b56948b47a35834626a25b23716814512908a057024013,0x79a78b69b5894ab46735634826a25b23716814512908a057024013,0x9ab78b67958947a46b35634826a25b23716814512908a057024013,0x78969a67b59b48b47a3683452ab25623715814612908a057024013,0x9ab78967b56948b47a36834526a25b23715814612908a057024013,0x9ab78968b56947a45b36734827b26a23515814612908a057024013,0x79b69a68b58947a45b3783462ab26723515614812908a057024013,0x9ab68b67958947a45b37834627b26a23515614812908a057024013,0x79a78b69b58946a45b3683472ab26723515614812908a057024013,0x79b69a68b5894ab46737834527a25b23615614812908a057024013,0x79a78b69b5894ab46736834526a25b23715614812908a057024013,0x9ab78b67958947a46b36834526a25b23715614812908a057024013,0x69a67b58b5794ab46837834529b27a23618915612408a047025013,0x78969a67b58b4ab45635734829b27a23616815912408a047025013,0x89b79a67b57846a45b3563482ab26923716815912408a047025013,0x69a67b58b5794ab46837835629b27a23418914512608a047025013,0x78b69a57956b4ab46836735829b27a23418914512608a047025013,0x79a6ab67857b56948b35834629b24a23718914512608a047025013,0x7ab69a67857956b48b35834629b24a23718914512608a047025013,0x7ab69a67858b57946b35634829b24a23718914512608a047025013,0x78969a67b58b4ab45636835729b27a23415914812608a047025013,0x78969a68b57b4ab45636735829b27a23415914812608a047025013,0x7ab78969a58b56746b36834529b24a23715914812608a047025013,0x79a78b6ab68956745b35834629b24a23715914812608a047025013,0x7ab78969a68b56745b35834629b24a23715914812608a047025013,0x9ab78967a58b56946b35734827b24a23616814512908a047025013,0x79a69b58957b48b46a3783562ab26723416814512908a047025013,0x7ab78969a59b56748b35834626b24a23716814512908a047025013,0x79a78b69b58946a45b3683572ab26723415614812908a047025013,0x79a67b58b5694ab46837834529b26a24718913612508a057023014,0x79a6ab58b56947b46837834529b26724a18913612508a057023014,0x69a67b59b56848b47a3783452ab27924618913612508a057023014,0x79a67b59b56848b46a3783452ab26924718913612508a057023014,0x79a6ab59b56848b46737834527b26924a18913612508a057023014,0x7ab69a59b56848b46737834527926b24a18913612508a057023014,0x79a6ab67859b48b45635834727b26924a18913612508a057023014,0x7ab69a67859b48b45635834727926b24a18913612508a057023014,0x79a78b6ab56946845b35834729b26724a18913612508a057023014,0x79a78b58956b4ab46836734529b26a24716913812508a057023014,0x79a78b6ab58946845b35634729b26724a16913812508a057023014,0x69a67b59b56848b47a3783462ab27924518913512608a057023014,0x78b69a59b56847a46b3673482ab27924518913512608a057023014,0x79a78b69b56846a45b3673482ab25924718913512608a057023014,0x78969a67b58b4ab46835634729b27a24515913812608a057023014,0x89b7ab69a56847846b36734527925b24a15913812608a057023014,0x89b7ab69a67846b45835634727925b24a15913812608a057023014,0x89b79a67b5694ab45837834626a25b24716813512908a057023014,0x89b79a6ab56947b45837834626725b24a16813512908a057023014,0x79b69a58956b48b47a3783462ab26724516813512908a057023014,0x79a78b69b58946a45b3673482ab25624716813512908a057023014,0x79a78b69b5894ab45636734826a25b24716813512908a057023014,0x79a68967b59b48b46a3783452ab25624715813612908a057023014,0x79a6ab68959b48b46737834527b25624a15813612908a057023014,0x89b79a67b5694ab46837834526a25b24715813612908a057023014,0x89b79a6ab56947b46837834526725b24a15813612908a057023014,0x79b69a68b5894ab47836734527a25b24615613812908a057023014,0x79a78b69b5894ab46836734526a25b24715613812908a057023014,0x69a67b59b57848b47a3683452ab27924618915612308a037025014,0x79a6ab59b57848b46736834527b26924a18915612308a037025014,0x7ab69a59b57848b46736834527926b24a18915612308a037025014,0x79a6ab67859b48b45735834627b26924a18915612308a037025014,0x7ab69a67859b48b45735834627926b24a18915612308a037025014,0x89b79a6ab56747845b35834627b26924a16815912308a037025014,0x89b79a6ab57846745b35634827b26924a16815912308a037025014,0x89b79a6ab57856946745b34827b24a23616813512908a037025014,0x79a6ab68959b57848b46734527b24a23615613812908a037025014,0x79b69a68b57847a45b3673482ab25924618915612308a035027014,0x89b79a6ab56747b45837834626925b24a16815912308a035027014,0x89b79a6ab57847b45636734826925b24a16815912308a035027014]
theorem sub18_17 : reps18_17 ⊆ reps18_17 := fun _ h => h
private def u18_17_0x0 := Classify.Keys.row 5 0x038136237345012
private def u18_17_0x1 := Classify.Keys.row 5 0x038136237345014
private def u18_17_0x1x0 := Classify.Keys.row 6 0x038136237345014025
private def u18_17_0x1x1 := Classify.Keys.row 6 0x03813623734501402a
private def u18_17_0x2 := Classify.Keys.row 5 0x038136237345015
private def u18_17_0x2x0 := Classify.Keys.row 6 0x038136237345015024
private def u18_17_0x2x1 := Classify.Keys.row 6 0x03813623734501502a
private def u18_17_1x0 := Classify.Keys.row 5 0x038136235347012
private def u18_17_1x0x0 := Classify.Keys.row 6 0x038136235347012045
private def u18_17_1x0x1 := Classify.Keys.row 6 0x03813623534701204a
private def u18_17_1x1 := Classify.Keys.row 5 0x038136235347014
private def u18_17_1x2 := Classify.Keys.row 5 0x038136235347015
private def u18_17_1x2x0 := Classify.Keys.row 6 0x038136235347015024
private def u18_17_1x2x1 := Classify.Keys.row 6 0x03813623534701504a
private def u18_17_3x0 := Classify.Keys.row 5 0x038135237346012
private def u18_17_3x1 := Classify.Keys.row 5 0x038135237346014
private def u18_17_4x0 := Classify.Keys.row 5 0x038135236347012
private def u18_17_4x1 := Classify.Keys.row 5 0x038135236347014
private def u18_17_5x0 := Classify.Keys.row 5 0x038135234367012
private def u18_17_5x1 := Classify.Keys.row 5 0x038135234367014
private def u18_17_6x0 := Classify.Keys.row 5 0x038134237356012
private def u18_17_6x1 := Classify.Keys.row 5 0x038134237356015
private def u18_17_8x0 := Classify.Keys.row 5 0x038134235367012
private def u18_17_8x0x0 := Classify.Keys.row 6 0x038134235367012045
private def u18_17_8x0x1 := Classify.Keys.row 6 0x038134235367012057
private def u18_17_8x1 := Classify.Keys.row 5 0x038134235367015
private def u18_17_8x1x0 := Classify.Keys.row 6 0x038134235367015126
private def u18_17_8x1x1 := Classify.Keys.row 6 0x038134235367015129
private def u18_17_133x0 := Classify.Keys.row 5 0x037135236348012
private def u18_17_133x1 := Classify.Keys.row 5 0x037135236348014
private def u18_17_133x2 := Classify.Keys.row 5 0x037135236348018
private def u18_17_133x2x0 := Classify.Keys.row 6 0x037135236348018025
private def u18_17_133x2x1 := Classify.Keys.row 6 0x037135236348018045
private def u18_17_134x0 := Classify.Keys.row 5 0x037134236358012
private def u18_17_134x1 := Classify.Keys.row 5 0x037134236358015
private def u18_17_134x2 := Classify.Keys.row 5 0x037134236358018
private def u18_17_134x2x0 := Classify.Keys.row 6 0x037134236358018025
private def u18_17_134x2x1 := Classify.Keys.row 6 0x037134236358018045
private def u18_17_199x0 := Classify.Keys.row 5 0x013237348356024
private def u18_17_199x1 := Classify.Keys.row 5 0x013237348356025
private def u18_17_199x1x0 := Classify.Keys.row 6 0x013237348356025047
private def u18_17_199x1x1 := Classify.Keys.row 6 0x01323734835602504a
private def u18_17_199x2 := Classify.Keys.row 5 0x01323734835602a
private def u18_17_200x0 := Classify.Keys.row 5 0x013237346358024
private def u18_17_200x1 := Classify.Keys.row 5 0x013237346358025
private def u18_17_200x1x0 := Classify.Keys.row 6 0x013237346358025047
private def u18_17_200x1x1 := Classify.Keys.row 6 0x013237346358025048
private def u18_17_200x1x2 := Classify.Keys.row 6 0x01323734635802504a
private def u18_17_200x2 := Classify.Keys.row 5 0x01323734635802a
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_17_0x0 : Remainder graph18_17.1 u18_17_0x0 18 reps18_17 :=
    close reps18_17 [x4,x3,x13,x14,x22,x23,x27,x39,x40,x45,x47,x51,x52,x53,x54,x56,x57,x58,x60,x61] [243869654176021278925658295533626, 248624509029204984963052344066086, 248624509029204984963052344066097, 248624509029204984963052344066065] sub18_17 (by decide +kernel)
  private theorem end18_17_0x1x0 : Remainder graph18_17.1 u18_17_0x1x0 18 reps18_17 :=
    close reps18_17 [x6,x11,x14,x22,x24,x28,x39,x40,x41,x43,x45,x46,x48,x51,x52,x53,x54,x56,x60,x61,x63] [946033029762995543343406896119874, 248505666792517137758754056061167, 248505666792517137758754056061137, 946033029762995543343406896119873, 248505666792517137758754056061144, 248505666792517137758754056061116] sub18_17 (by decide +kernel)
  private theorem end18_17_0x1x1 : Remainder graph18_17.1 u18_17_0x1x1 18 reps18_17 :=
    close reps18_17 [x4,x11,x14,x17,x22,x23,x24,x27,x43,x39,x40,x41,x54,x58,x61,x63,x45,x47,x48,x51,x52,x56,x57,x60] [946033029762995543343406896120058, 946033029762995543343406896120057, 946033029762995543343406896120055, 946033029762995543343406896120056, 248505666792517137758754056061136, 248505666792517137758754056061073, 248505666792517137758754056061139, 946033029762995543343406896120034, 248505666792517137758754056061078, 946033029762995543343406896120033, 946033029762995543343406896120036, 243750811939333431721360007528549, 946033029762995543343406896120035, 243750811939333431721360007528603, 946033029762995543343406896120038, 946033029762995543343406896120037] sub18_17 (by decide +kernel)
  private theorem end18_17_0x1 : Remainder graph18_17.1 u18_17_0x1 18 reps18_17 := by
    apply split_at [x1]
    have h : ends graph18_17.1 u18_17_0x1 [x1] = [u18_17_0x1x0,u18_17_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_0x1x0,List.forall_mem_cons.mpr ⟨end18_17_0x1x1,(by simp)⟩⟩
  private theorem end18_17_0x2x0 : Remainder graph18_17.1 u18_17_0x2x0 18 reps18_17 :=
    close reps18_17 [x6,x11,x13,x23,x24,x28,x39,x40,x43,x45,x46,x47,x48,x51,x52,x53,x56,x57,x60] [248505666792517137758754056061100, 248505666792517137758754056061068, 248505666792517137758754056061039, 248505666792517137758754056061090] sub18_17 (by decide +kernel)
  private theorem end18_17_0x2x1 : Remainder graph18_17.1 u18_17_0x2x1 18 reps18_17 :=
    close reps18_17 [x3,x11,x13,x17,x23,x22,x24,x27,x45,x46,x47,x48,x43,x54,x58,x61,x63,x39,x41,x51,x52,x53,x56,x57,x60] [248624509029204984963052344066290, 248624509029204984963052344066297, 941397017146499684510311135592709, 243750811939333431721360007528642, 243750811939333431721360007528647, 248624509029204984963052344066243, 243750811939333431721360007528675, 243750811939333431721360007528547, 243750811939333431721360007528628, 243750811939333431721360007528531, 243750811939333431721360007528630, 243750811939333431721360007528684, 941278174909811837306012847587583, 941278174909811837306012847587582, 248505666792517137758754056061021, 248505666792517137758754056061153, 248505666792517137758754056061079, 941278174909811837306012847587581] sub18_17 (by decide +kernel)
  private theorem end18_17_0x2 : Remainder graph18_17.1 u18_17_0x2 18 reps18_17 := by
    apply split_at [x1]
    have h : ends graph18_17.1 u18_17_0x2 [x1] = [u18_17_0x2x0,u18_17_0x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_0x2x0,List.forall_mem_cons.mpr ⟨end18_17_0x2x1,(by simp)⟩⟩
  theorem end18_17_0 : Remainder graph18_17.1 s18_17_0 18 reps18_17 := by
    apply split_at [x0]
    have h : ends graph18_17.1 s18_17_0 [x0] = [u18_17_0x0,u18_17_0x1,u18_17_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_0x0,List.forall_mem_cons.mpr ⟨end18_17_0x1,List.forall_mem_cons.mpr ⟨end18_17_0x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_17_1x0x0 : Remainder graph18_17.1 u18_17_1x0x0 18 reps18_17 :=
    close reps18_17 [x6,x13,x14,x22,x24,x25,x27,x28,x39,x43,x45,x46,x47,x51,x52,x53,x54,x56,x57,x60,x61,x63] [248624509029204984963052344066076, 941397017146499684510311135592458, 941397017146499684510311135592459, 941397017146499684510311135592460, 248624509029204984963052344066091, 248624509029204984963052344066110] sub18_17 (by decide +kernel)
  private theorem end18_17_1x0x1 : Remainder graph18_17.1 u18_17_1x0x1 18 reps18_17 :=
    close reps18_17 [x4,x13,x14,x17,x22,x28,x24,x25,x27,x38,x39,x41,x54,x58,x61,x63,x45,x47,x48,x51,x52,x53,x56,x57,x60] [243869654176021278925658295533621, 941397017146499684510311135592620, 941397017146499684510311135592621, 248624509029204984963052344066194, 941397017146499684510311135592454, 243750811939333431721360007528502, 248624509029204984963052344066080, 243869654176021278925658295533623, 248505666792517137758754056060961, 941397017146499684510311135592455, 941397017146499684510311135592457, 243750811939333431721360007528466, 941397017146499684510311135592456, 243750811939333431721360007528498, 248624509029204984963052344066064, 248624509029204984963052344066096] sub18_17 (by decide +kernel)
  private theorem end18_17_1x0 : Remainder graph18_17.1 u18_17_1x0 18 reps18_17 := by
    apply split_at [x3]
    have h : ends graph18_17.1 u18_17_1x0 [x3] = [u18_17_1x0x0,u18_17_1x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_1x0x0,List.forall_mem_cons.mpr ⟨end18_17_1x0x1,(by simp)⟩⟩
  private theorem end18_17_1x1 : Remainder graph18_17.1 u18_17_1x1 18 reps18_17 :=
    close reps18_17 [x4,x1,x11,x14,x22,x38,x41,x24,x25,x45,x48,x51,x52,x53,x54,x56,x57,x58,x60,x63] [946033029762995543343406896120041, 248505666792517137758754056061140, 946033029762995543343406896120039, 946033029762995543343406896120040] sub18_17 (by decide +kernel)
  private theorem end18_17_1x2x0 : Remainder graph18_17.1 u18_17_1x2x0 18 reps18_17 :=
    close reps18_17 [x6,x11,x13,x24,x25,x28,x38,x39,x43,x45,x46,x47,x48,x51,x52,x53,x56,x57,x60] [248505666792517137758754056061064, 248505666792517137758754056061099, 248505666792517137758754056061105, 248505666792517137758754056061052] sub18_17 (by decide +kernel)
  private theorem end18_17_1x2x1 : Remainder graph18_17.1 u18_17_1x2x1 18 reps18_17 :=
    close reps18_17 [x1,x13,x11,x17,x38,x22,x39,x41,x45,x46,x47,x48,x28,x54,x58,x61,x63,x24,x27,x51,x52,x53,x56,x57,x60] [243869654176021278925658295533593, 243869654176021278925658295533634, 243869654176021278925658295533635, 243750811939333431721360007528525, 243750811939333431721360007528523, 248624509029204984963052344066214, 243750811939333431721360007528513, 243750811939333431721360007528471, 248505666792517137758754056061109, 248505666792517137758754056061017, 243750811939333431721360007528526, 243750811939333431721360007528516, 243869654176021278925658295533642, 941278174909811837306012847587587, 248505666792517137758754056061058, 248505666792517137758754056061162, 248505666792517137758754056061093, 243869654176021278925658295533644] sub18_17 (by decide +kernel)
  private theorem end18_17_1x2 : Remainder graph18_17.1 u18_17_1x2 18 reps18_17 := by
    apply split_at [x3]
    have h : ends graph18_17.1 u18_17_1x2 [x3] = [u18_17_1x2x0,u18_17_1x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_1x2x0,List.forall_mem_cons.mpr ⟨end18_17_1x2x1,(by simp)⟩⟩
  theorem end18_17_1 : Remainder graph18_17.1 s18_17_1 18 reps18_17 := by
    apply split_at [x0]
    have h : ends graph18_17.1 s18_17_1 [x0] = [u18_17_1x0,u18_17_1x1,u18_17_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_1x0,List.forall_mem_cons.mpr ⟨end18_17_1x1,List.forall_mem_cons.mpr ⟨end18_17_1x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_2 : Remainder graph18_17.1 s18_17_2 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x11,x13,x14,x23,x24,x25,x27,x28,x38,x39,x40,x41,x43,x45,x47,x48,x51,x52,x53,x54,x56,x57,x60,x61,x63] [248505666792517137758754056060972, 248624509029204984963052344066075, 248624509029204984963052344066093, 248505666792517137758754056060954, 946033029762995543343406896119875, 248505666792517137758754056061098, 248505666792517137758754056061103, 248505666792517137758754056061145, 243869654176021278925658295533641, 941278174909811837306012847587586, 243750811939333431721360007528517, 243750811939333431721360007528527, 243750811939333431721360007528685, 243750811939333431721360007528631, 941278174909811837306012847587585, 941278174909811837306012847587584] sub18_17 (by decide +kernel)
  private theorem end18_17_3x0 : Remainder graph18_17.1 u18_17_3x0 18 reps18_17 :=
    close reps18_17 [x13,x3,x4,x6,x15,x22,x23,x24,x27,x38,x40,x45,x46,x47,x48,x51,x52,x54,x56,x57,x60,x61,x63] [941397017146499684510311135592482, 941397017146499684510311135592483, 941397017146499684510311135592490, 941397017146499684510311135592491] sub18_17 (by decide +kernel)
  private theorem end18_17_3x1 : Remainder graph18_17.1 u18_17_3x1 18 reps18_17 :=
    close reps18_17 [x1,x4,x6,x11,x15,x17,x22,x38,x40,x41,x43,x23,x24,x27,x45,x46,x47,x48,x51,x52,x53,x54,x56,x57,x60,x61,x63] [248624509029204984963052344066289, 248624509029204984963052344066288, 243869654176021278925658295533569, 248624509029204984963052344066196, 946033029762995543343406896119876, 946033029762995543343406896119878, 248505666792517137758754056061146, 243869654176021278925658295533583, 946033029762995543343406896120050, 946033029762995543343406896120051, 946033029762995543343406896120052, 243750811939333431721360007528670, 248505666792517137758754056061088, 248505666792517137758754056061143, 243750811939333431721360007528604, 946033029762995543343406896120044] sub18_17 (by decide +kernel)
  theorem end18_17_3 : Remainder graph18_17.1 s18_17_3 18 reps18_17 := by
    apply split_at [x0]
    have h : ends graph18_17.1 s18_17_3 [x0] = [u18_17_3x0,u18_17_3x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_3x0,List.forall_mem_cons.mpr ⟨end18_17_3x1,(by simp)⟩⟩
  private theorem end18_17_4x0 : Remainder graph18_17.1 u18_17_4x0 18 reps18_17 :=
    close reps18_17 [x3,x4,x6,x13,x15,x17,x22,x23,x25,x27,x28,x38,x39,x41,x45,x46,x47,x48,x51,x52,x53,x54,x56,x57,x60,x61,x63] [941397017146499684510311135592580, 941397017146499684510311135592581, 941397017146499684510311135592582, 941397017146499684510311135592583, 941397017146499684510311135592484, 941397017146499684510311135592485, 941397017146499684510311135592486, 941397017146499684510311135592487, 941397017146499684510311135592588, 941397017146499684510311135592589, 941397017146499684510311135592590, 941397017146499684510311135592591, 941397017146499684510311135592492, 941397017146499684510311135592493, 941397017146499684510311135592494, 941397017146499684510311135592495] sub18_17 (by decide +kernel)
  private theorem end18_17_4x1 : Remainder graph18_17.1 u18_17_4x1 18 reps18_17 :=
    close reps18_17 [x11,x1,x4,x6,x15,x22,x38,x39,x41,x23,x25,x45,x46,x47,x48,x51,x53,x54,x56,x60,x61,x63] [243750811939333431721360007528448, 946033029762995543343406896119877, 243750811939333431721360007528633, 248505666792517137758754056061142] sub18_17 (by decide +kernel)
  theorem end18_17_4 : Remainder graph18_17.1 s18_17_4 18 reps18_17 := by
    apply split_at [x0]
    have h : ends graph18_17.1 s18_17_4 [x0] = [u18_17_4x0,u18_17_4x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_4x0,List.forall_mem_cons.mpr ⟨end18_17_4x1,(by simp)⟩⟩
  private theorem end18_17_5x0 : Remainder graph18_17.1 u18_17_5x0 18 reps18_17 :=
    close reps18_17 [x4,x3,x6,x13,x15,x17,x23,x24,x25,x27,x28,x38,x39,x40,x41,x43,x45,x46,x47,x48,x52,x53,x54,x56,x57,x60,x61,x63] [941397017146499684510311135592578, 248624509029204984963052344066168, 941397017146499684510311135592577, 941397017146499684510311135592579, 941397017146499684510311135592481, 941397017146499684510311135592480, 941397017146499684510311135592584, 941397017146499684510311135592587, 941397017146499684510311135592586, 941397017146499684510311135592585, 941397017146499684510311135592488, 941397017146499684510311135592489] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_17_5x1 : Remainder graph18_17.1 u18_17_5x1 18 reps18_17 :=
    close reps18_17 [x4,x1,x6,x11,x15,x17,x38,x39,x40,x41,x43,x23,x24,x25,x27,x28,x45,x46,x47,x48,x52,x53,x54,x56,x57,x60,x61,x63] [248624509029204984963052344066170, 946033029762995543343406896119882, 946033029762995543343406896119881, 248624509029204984963052344066187, 248505666792517137758754056061054, 248505666792517137758754056061148, 946033029762995543343406896120054, 243750811939333431721360007528652, 243750811939333431721360007528672, 946033029762995543343406896120053, 946033029762995543343406896120045, 946033029762995543343406896120046] sub18_17 (by decide +kernel)
  theorem end18_17_5 : Remainder graph18_17.1 s18_17_5 18 reps18_17 := by
    apply split_at [x0]
    have h : ends graph18_17.1 s18_17_5 [x0] = [u18_17_5x0,u18_17_5x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_5x0,List.forall_mem_cons.mpr ⟨end18_17_5x1,(by simp)⟩⟩
  private theorem end18_17_6x0 : Remainder graph18_17.1 u18_17_6x0 18 reps18_17 :=
    close reps18_17 [x4,x3,x6,x14,x15,x22,x23,x24,x27,x28,x38,x39,x40,x41,x43,x46,x47,x48,x51,x52,x53,x54,x56,x57,x58,x60,x61,x63] [941397017146499684510311135592506, 941397017146499684510311135592507, 941397017146499684510311135592504, 941397017146499684510311135592505, 941397017146499684510311135592451, 248505666792517137758754056060980, 243869654176021278925658295533597, 941397017146499684510311135592510, 941397017146499684510311135592511, 941397017146499684510311135592512, 248505666792517137758754056060988, 243750811939333431721360007528482, 243869654176021278925658295533627, 248624509029204984963052344066087] sub18_17 (by decide +kernel)
  private theorem end18_17_6x1 : Remainder graph18_17.1 u18_17_6x1 18 reps18_17 :=
    close reps18_17 [x1,x3,x6,x11,x15,x17,x23,x38,x46,x47,x48,x22,x24,x27,x28,x39,x40,x41,x43,x51,x52,x53,x56,x57,x58,x60,x61,x63] [248624509029204984963052344066311, 248624509029204984963052344066312, 248624509029204984963052344066175, 248624509029204984963052344066190, 243869654176021278925658295533582, 248505666792517137758754056061041, 248624509029204984963052344066298, 248624509029204984963052344066291, 243750811939333431721360007528692, 243750811939333431721360007528637, 243750811939333431721360007528553, 243750811939333431721360007528632, 248505666792517137758754056061023, 248505666792517137758754056061154] sub18_17 (by decide +kernel)
  theorem end18_17_6 : Remainder graph18_17.1 s18_17_6 18 reps18_17 := by
    apply split_at [x0]
    have h : ends graph18_17.1 s18_17_6 [x0] = [u18_17_6x0,u18_17_6x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_6x0,List.forall_mem_cons.mpr ⟨end18_17_6x1,(by simp)⟩⟩
  theorem end18_17_7 : Remainder graph18_17.1 s18_17_7 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x11,x14,x15,x17,x22,x23,x25,x27,x28,x39,x40,x41,x43,x45,x47,x51,x52,x53,x56,x57,x60,x63] [941397017146499684510311135592616, 941397017146499684510311135592617, 941397017146499684510311135592508, 941397017146499684510311135592509, 941278174909811837306012847587591, 248505666792517137758754056061096, 243750811939333431721360007528634, 248505666792517137758754056061141] sub18_17 (by decide +kernel)
  private theorem end18_17_8x0x0 : Remainder graph18_17.1 u18_17_8x0x0 18 reps18_17 :=
    close reps18_17 [x6,x14,x15,x17,x22,x24,x25,x27,x28,x39,x40,x41,x43,x45,x46,x47,x48,x52,x53,x56,x57,x60,x61,x63] [941397017146499684510311135592613, 248624509029204984963052344066166, 941397017146499684510311135592615, 941397017146499684510311135592614, 941397017146499684510311135592503, 941397017146499684510311135592502, 941397017146499684510311135592450, 248505666792517137758754056060991] sub18_17 (by decide +kernel)
  private theorem end18_17_8x0x1 : Remainder graph18_17.1 u18_17_8x0x1 18 reps18_17 :=
    close reps18_17 [x3,x14,x15,x17,x25,x22,x24,x27,x28,x38,x45,x47,x48,x40,x56,x57,x58,x39,x41,x52,x53,x54,x60,x61] [941397017146499684510311135592618, 941397017146499684510311135592619, 243869654176021278925658295533599, 243750811939333431721360007528478, 941397017146499684510311135592453, 243750811939333431721360007528467, 941397017146499684510311135592452, 243750811939333431721360007528499] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_17_8x0 : Remainder graph18_17.1 u18_17_8x0 18 reps18_17 := by
    apply split_at [x4]
    have h : ends graph18_17.1 u18_17_8x0 [x4] = [u18_17_8x0x0,u18_17_8x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_8x0x0,List.forall_mem_cons.mpr ⟨end18_17_8x0x1,(by simp)⟩⟩
  private theorem end18_17_8x1x0 : Remainder graph18_17.1 u18_17_8x1x0 18 reps18_17 :=
    close reps18_17 [x17,x1,x3,x6,x22,x25,x27,x28,x45,x38,x46,x47,x48,x39,x52,x53,x54,x40,x41,x43,x56,x57,x58,x61,x63] [248624509029204984963052344066307, 248624509029204984963052344066306, 248624509029204984963052344066169, 248624509029204984963052344066186, 248624509029204984963052344066134, 248624509029204984963052344066195, 248624509029204984963052344066308, 243750811939333431721360007528650] sub18_17 (by decide +kernel)
  private theorem end18_17_8x1x1 : Remainder graph18_17.1 u18_17_8x1x1 18 reps18_17 :=
    close reps18_17 [x15,x1,x3,x6,x22,x24,x25,x28,x48,x38,x45,x46,x47,x53,x57,x60,x63,x39,x40,x41,x43,x54,x56,x58,x61] [248505666792517137758754056061147, 248505666792517137758754056061053, 248505666792517137758754056061163, 941278174909811837306012847587592, 248505666792517137758754056061018, 243750811939333431721360007528518, 941278174909811837306012847587590, 248505666792517137758754056061161] sub18_17 (by decide +kernel)
  private theorem end18_17_8x1 : Remainder graph18_17.1 u18_17_8x1 18 reps18_17 := by
    apply split_at [x11]
    have h : ends graph18_17.1 u18_17_8x1 [x11] = [u18_17_8x1x0,u18_17_8x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_8x1x0,List.forall_mem_cons.mpr ⟨end18_17_8x1x1,(by simp)⟩⟩
  theorem end18_17_8 : Remainder graph18_17.1 s18_17_8 18 reps18_17 := by
    apply split_at [x0]
    have h : ends graph18_17.1 s18_17_8 [x0] = [u18_17_8x0,u18_17_8x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_8x0,List.forall_mem_cons.mpr ⟨end18_17_8x1,(by simp)⟩⟩
  theorem end18_17_9 : Remainder graph18_17.1 s18_17_9 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x38,x46,x52,x57] [941397017146499684510311135592687] sub18_17 (by decide +kernel)
  theorem end18_17_10 : Remainder graph18_17.1 s18_17_10 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_11 : Remainder graph18_17.1 s18_17_11 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x22,x23,x24] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_12 : Remainder graph18_17.1 s18_17_12 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x22,x23,x24,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_13 : Remainder graph18_17.1 s18_17_13 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x22,x23,x24,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_14 : Remainder graph18_17.1 s18_17_14 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x41,x46] [] sub18_17 (by decide +kernel)
  theorem end18_17_15 : Remainder graph18_17.1 s18_17_15 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x39,x41,x46,x47,x51,x53,x60] [941397017146499684510311135592683, 248505666792517137758754056060933, 248505666792517137758754056060930] sub18_17 (by decide +kernel)
  theorem end18_17_16 : Remainder graph18_17.1 s18_17_16 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x41,x46,x52,x53,x57] [248505666792517137758754056061000, 243869654176021278925658295533640] sub18_17 (by decide +kernel)
  theorem end18_17_17 : Remainder graph18_17.1 s18_17_17 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_18 : Remainder graph18_17.1 s18_17_18 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x25] [] sub18_17 (by decide +kernel)
  theorem end18_17_19 : Remainder graph18_17.1 s18_17_19 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x38] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_20 : Remainder graph18_17.1 s18_17_20 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x22,x24,x41,x46,x51,x53,x56,x60] [946033029762995543343406896120049, 243750811939333431721360007528490] sub18_17 (by decide +kernel)
  theorem end18_17_21 : Remainder graph18_17.1 s18_17_21 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x22,x23,x24,x38,x47,x51,x53,x56,x57] [248624509029204984963052344066119, 243750811939333431721360007528519] sub18_17 (by decide +kernel)
  theorem end18_17_22 : Remainder graph18_17.1 s18_17_22 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x39,x46,x60] [243750811939333431721360007528452] sub18_17 (by decide +kernel)
  theorem end18_17_23 : Remainder graph18_17.1 s18_17_23 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23] [] sub18_17 (by decide +kernel)
  theorem end18_17_24 : Remainder graph18_17.1 s18_17_24 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x39,x41] [] sub18_17 (by decide +kernel)
  theorem end18_17_25 : Remainder graph18_17.1 s18_17_25 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x27,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_26 : Remainder graph18_17.1 s18_17_26 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x27,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_27 : Remainder graph18_17.1 s18_17_27 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x27,x38] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_28 : Remainder graph18_17.1 s18_17_28 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x22,x23,x24,x38,x41,x51,x56] [248624509029204984963052344066128] sub18_17 (by decide +kernel)
  theorem end18_17_29 : Remainder graph18_17.1 s18_17_29 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x27,x39,x41,x46,x51,x56] [248505666792517137758754056060941, 243869654176021278925658295533581] sub18_17 (by decide +kernel)
  theorem end18_17_30 : Remainder graph18_17.1 s18_17_30 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x25,x27,x38,x39,x51,x52,x60] [243750811939333431721360007528624, 248624509029204984963052344066224] sub18_17 (by decide +kernel)
  theorem end18_17_31 : Remainder graph18_17.1 s18_17_31 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x25,x27,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_32 : Remainder graph18_17.1 s18_17_32 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x25,x27,x39,x46,x51,x52,x60] [243750811939333431721360007528571, 243869654176021278925658295533592] sub18_17 (by decide +kernel)
  theorem end18_17_33 : Remainder graph18_17.1 s18_17_33 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x25,x27,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_34 : Remainder graph18_17.1 s18_17_34 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x25,x27,x39,x46] [] sub18_17 (by decide +kernel)
  theorem end18_17_35 : Remainder graph18_17.1 s18_17_35 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x24,x25,x27,x38] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_36 : Remainder graph18_17.1 s18_17_36 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x25,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_37 : Remainder graph18_17.1 s18_17_37 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x24,x25,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_38 : Remainder graph18_17.1 s18_17_38 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x23,x24,x25,x27,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_39 : Remainder graph18_17.1 s18_17_39 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x23,x24,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_40 : Remainder graph18_17.1 s18_17_40 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x23,x24,x25,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_41 : Remainder graph18_17.1 s18_17_41 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x24,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_42 : Remainder graph18_17.1 s18_17_42 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x22,x24,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_43 : Remainder graph18_17.1 s18_17_43 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x38] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_44 : Remainder graph18_17.1 s18_17_44 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22] [] sub18_17 (by decide +kernel)
  theorem end18_17_45 : Remainder graph18_17.1 s18_17_45 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x22,x23,x24,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_46 : Remainder graph18_17.1 s18_17_46 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_47 : Remainder graph18_17.1 s18_17_47 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x40,x41,x47] [] sub18_17 (by decide +kernel)
  theorem end18_17_48 : Remainder graph18_17.1 s18_17_48 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x40,x41,x45] [] sub18_17 (by decide +kernel)
  theorem end18_17_49 : Remainder graph18_17.1 s18_17_49 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_50 : Remainder graph18_17.1 s18_17_50 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x22,x23,x24,x38,x47,x51,x52,x57,x60] [243750811939333431721360007528459, 941397017146499684510311135592525] sub18_17 (by decide +kernel)
  theorem end18_17_51 : Remainder graph18_17.1 s18_17_51 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_52 : Remainder graph18_17.1 s18_17_52 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_53 : Remainder graph18_17.1 s18_17_53 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x22,x23,x24,x38,x47,x51,x53,x56,x57] [946033029762995543343406896119879, 941397017146499684510311135592519] sub18_17 (by decide +kernel)
  theorem end18_17_54 : Remainder graph18_17.1 s18_17_54 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x40] [] sub18_17 (by decide +kernel)
  theorem end18_17_55 : Remainder graph18_17.1 s18_17_55 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x15,x22] [] sub18_17 (by decide +kernel)
  theorem end18_17_56 : Remainder graph18_17.1 s18_17_56 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x41] [] sub18_17 (by decide +kernel)
  theorem end18_17_57 : Remainder graph18_17.1 s18_17_57 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x27,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_58 : Remainder graph18_17.1 s18_17_58 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22] [] sub18_17 (by decide +kernel)
  theorem end18_17_59 : Remainder graph18_17.1 s18_17_59 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x24,x38] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_60 : Remainder graph18_17.1 s18_17_60 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x22,x24,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_61 : Remainder graph18_17.1 s18_17_61 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x27,x40,x47] [] sub18_17 (by decide +kernel)
  theorem end18_17_62 : Remainder graph18_17.1 s18_17_62 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x25,x27,x38,x45,x51,x52,x60] [248624509029204984963052344066222, 243750811939333431721360007528622] sub18_17 (by decide +kernel)
  theorem end18_17_63 : Remainder graph18_17.1 s18_17_63 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x25,x27,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_64 : Remainder graph18_17.1 s18_17_64 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13] [] sub18_17 (by decide +kernel)
  theorem end18_17_65 : Remainder graph18_17.1 s18_17_65 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x25,x27,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_66 : Remainder graph18_17.1 s18_17_66 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x25,x27,x40] [] sub18_17 (by decide +kernel)
  theorem end18_17_67 : Remainder graph18_17.1 s18_17_67 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_68 : Remainder graph18_17.1 s18_17_68 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13] [] sub18_17 (by decide +kernel)
  theorem end18_17_69 : Remainder graph18_17.1 s18_17_69 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13] [] sub18_17 (by decide +kernel)
  theorem end18_17_70 : Remainder graph18_17.1 s18_17_70 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x23,x24,x25,x27,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_71 : Remainder graph18_17.1 s18_17_71 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x15] [] sub18_17 (by decide +kernel)
  theorem end18_17_72 : Remainder graph18_17.1 s18_17_72 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x23,x24,x25,x27,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_73 : Remainder graph18_17.1 s18_17_73 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x40] [] sub18_17 (by decide +kernel)
  theorem end18_17_74 : Remainder graph18_17.1 s18_17_74 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x39,x40,x46,x60] [248505666792517137758754056060992] sub18_17 (by decide +kernel)
  theorem end18_17_75 : Remainder graph18_17.1 s18_17_75 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x39,x41,x45,x46,x53,x60] [946033029762995543343406896119884, 941397017146499684510311135592682, 248505666792517137758754056060935] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_76 : Remainder graph18_17.1 s18_17_76 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x41,x45,x46] [] sub18_17 (by decide +kernel)
  theorem end18_17_77 : Remainder graph18_17.1 s18_17_77 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x41,x46,x52,x53,x57] [946033029762995543343406896119880, 941397017146499684510311135592520] sub18_17 (by decide +kernel)
  theorem end18_17_78 : Remainder graph18_17.1 s18_17_78 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x40,x41,x46] [] sub18_17 (by decide +kernel)
  theorem end18_17_79 : Remainder graph18_17.1 s18_17_79 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x41,x45,x46] [] sub18_17 (by decide +kernel)
  theorem end18_17_80 : Remainder graph18_17.1 s18_17_80 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x40,x41,x45] [] sub18_17 (by decide +kernel)
  theorem end18_17_81 : Remainder graph18_17.1 s18_17_81 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_82 : Remainder graph18_17.1 s18_17_82 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x39,x40,x46,x47,x52,x57,x60] [243750811939333431721360007528454, 941397017146499684510311135592523] sub18_17 (by decide +kernel)
  theorem end18_17_83 : Remainder graph18_17.1 s18_17_83 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_84 : Remainder graph18_17.1 s18_17_84 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23] [] sub18_17 (by decide +kernel)
  theorem end18_17_85 : Remainder graph18_17.1 s18_17_85 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25] [] sub18_17 (by decide +kernel)
  theorem end18_17_86 : Remainder graph18_17.1 s18_17_86 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x39,x41] [] sub18_17 (by decide +kernel)
  theorem end18_17_87 : Remainder graph18_17.1 s18_17_87 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x41,x53,x56] [946033029762995543343406896120048] sub18_17 (by decide +kernel)
  theorem end18_17_88 : Remainder graph18_17.1 s18_17_88 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x25,x41] [] sub18_17 (by decide +kernel)
  theorem end18_17_89 : Remainder graph18_17.1 s18_17_89 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x27,x39,x40,x45,x46] [] sub18_17 (by decide +kernel)
  theorem end18_17_90 : Remainder graph18_17.1 s18_17_90 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x27,x40,x45,x46,x52,x57] [248624509029204984963052344066165, 946033029762995543343406896120060, 248624509029204984963052344066167] sub18_17 (by decide +kernel)
  theorem end18_17_91 : Remainder graph18_17.1 s18_17_91 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x27,x39,x40] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_92 : Remainder graph18_17.1 s18_17_92 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x27,x39,x40,x52,x56] [243750811939333431721360007528658] sub18_17 (by decide +kernel)
  theorem end18_17_93 : Remainder graph18_17.1 s18_17_93 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x24,x27,x40,x45,x46,x52] [248624509029204984963052344066235] sub18_17 (by decide +kernel)
  theorem end18_17_94 : Remainder graph18_17.1 s18_17_94 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x27,x39,x40,x45,x46] [] sub18_17 (by decide +kernel)
  theorem end18_17_95 : Remainder graph18_17.1 s18_17_95 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x25,x27,x39,x40,x45,x46,x52,x53,x56] [946033029762995543343406896120059, 248624509029204984963052344066212] sub18_17 (by decide +kernel)
  theorem end18_17_96 : Remainder graph18_17.1 s18_17_96 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23] [] sub18_17 (by decide +kernel)
  theorem end18_17_97 : Remainder graph18_17.1 s18_17_97 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x25,x27,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_98 : Remainder graph18_17.1 s18_17_98 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x23,x25,x27,x39,x46] [] sub18_17 (by decide +kernel)
  theorem end18_17_99 : Remainder graph18_17.1 s18_17_99 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x24,x25,x39] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_100 : Remainder graph18_17.1 s18_17_100 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x22,x24,x25,x40] [] sub18_17 (by decide +kernel)
  theorem end18_17_101 : Remainder graph18_17.1 s18_17_101 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x23,x24,x25,x27,x39,x40,x41,x45,x46] [] sub18_17 (by decide +kernel)
  theorem end18_17_102 : Remainder graph18_17.1 s18_17_102 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x4,x6,x13,x14,x15,x17,x23,x24,x25,x27,x39,x40,x41,x45,x46,x52,x60] [243750811939333431721360007528533, 248624509029204984963052344066133] sub18_17 (by decide +kernel)
  theorem end18_17_103 : Remainder graph18_17.1 s18_17_103 18 reps18_17 :=
    close reps18_17 [x1,x0,x3,x4,x7,x11,x13,x17,x22,x25,x45,x53,x56] [941397017146499684510311135592625] sub18_17 (by decide +kernel)
  theorem end18_17_104 : Remainder graph18_17.1 s18_17_104 18 reps18_17 :=
    close reps18_17 [x1,x0,x3,x4,x7,x11,x13] [] sub18_17 (by decide +kernel)
  theorem end18_17_105 : Remainder graph18_17.1 s18_17_105 18 reps18_17 :=
    close reps18_17 [x1,x0,x3,x4,x7,x11,x13,x17] [] sub18_17 (by decide +kernel)
  theorem end18_17_106 : Remainder graph18_17.1 s18_17_106 18 reps18_17 :=
    close reps18_17 [x1,x0,x3,x4,x7,x11,x13,x17,x22,x24,x45,x52,x57] [941397017146499684510311135592623] sub18_17 (by decide +kernel)
  theorem end18_17_107 : Remainder graph18_17.1 s18_17_107 18 reps18_17 :=
    close reps18_17 [x1,x0,x3,x4,x7,x11,x13] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_108 : Remainder graph18_17.1 s18_17_108 18 reps18_17 :=
    close reps18_17 [x1,x0,x3,x4,x7,x11,x13,x17] [] sub18_17 (by decide +kernel)
  theorem end18_17_109 : Remainder graph18_17.1 s18_17_109 18 reps18_17 :=
    close reps18_17 [x1,x0,x3,x4,x7,x11,x13] [] sub18_17 (by decide +kernel)
  theorem end18_17_110 : Remainder graph18_17.1 s18_17_110 18 reps18_17 :=
    close reps18_17 [x1,x0,x3,x4,x7,x11,x13] [] sub18_17 (by decide +kernel)
  theorem end18_17_111 : Remainder graph18_17.1 s18_17_111 18 reps18_17 :=
    close reps18_17 [x1,x0,x3,x4,x7,x11,x13] [] sub18_17 (by decide +kernel)
  theorem end18_17_112 : Remainder graph18_17.1 s18_17_112 18 reps18_17 :=
    close reps18_17 [x4,x0,x1,x3,x7,x11,x13,x14,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_113 : Remainder graph18_17.1 s18_17_113 18 reps18_17 :=
    close reps18_17 [x9,x0,x1,x3,x4,x11,x13,x14,x24,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_114 : Remainder graph18_17.1 s18_17_114 18 reps18_17 :=
    close reps18_17 [x9,x0,x1,x3,x4,x11,x13,x14,x24,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_115 : Remainder graph18_17.1 s18_17_115 18 reps18_17 :=
    close reps18_17 [x4,x0,x1,x3,x7,x11,x13,x14,x24,x39] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_116 : Remainder graph18_17.1 s18_17_116 18 reps18_17 :=
    close reps18_17 [x7,x0,x1,x3,x4,x11,x13,x14,x17,x22,x24,x25,x39,x46,x51,x52,x53,x57] [946033029762995543343406896119984, 941397017146499684510311135592624] sub18_17 (by decide +kernel)
  theorem end18_17_117 : Remainder graph18_17.1 s18_17_117 18 reps18_17 :=
    close reps18_17 [x4,x0,x1,x3,x7,x11,x13,x14,x24,x40] [] sub18_17 (by decide +kernel)
  theorem end18_17_118 : Remainder graph18_17.1 s18_17_118 18 reps18_17 :=
    close reps18_17 [x7,x0,x1,x3,x4,x11,x13,x14,x17,x22,x24,x40,x45,x51,x53,x56,x57] [946033029762995543343406896119982, 941397017146499684510311135592622] sub18_17 (by decide +kernel)
  theorem end18_17_119 : Remainder graph18_17.1 s18_17_119 18 reps18_17 :=
    close reps18_17 [x4,x0,x1,x3,x7,x11,x13] [] sub18_17 (by decide +kernel)
  theorem end18_17_120 : Remainder graph18_17.1 s18_17_120 18 reps18_17 :=
    close reps18_17 [x4,x0,x1,x3,x7,x11,x13] [] sub18_17 (by decide +kernel)
  theorem end18_17_121 : Remainder graph18_17.1 s18_17_121 18 reps18_17 :=
    close reps18_17 [x4,x0,x1,x3,x7,x11,x13] [] sub18_17 (by decide +kernel)
  theorem end18_17_122 : Remainder graph18_17.1 s18_17_122 18 reps18_17 :=
    close reps18_17 [x9,x0,x1,x3,x4,x11,x13,x14] [] sub18_17 (by decide +kernel)
  theorem end18_17_123 : Remainder graph18_17.1 s18_17_123 18 reps18_17 :=
    close reps18_17 [x4,x0,x1,x3,x7,x11,x13,x14,x24] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_124 : Remainder graph18_17.1 s18_17_124 18 reps18_17 :=
    close reps18_17 [x4,x0,x1,x3,x7,x11,x13,x14,x24,x40,x45,x52,x56] [946033029762995543343406896119987] sub18_17 (by decide +kernel)
  theorem end18_17_125 : Remainder graph18_17.1 s18_17_125 18 reps18_17 :=
    close reps18_17 [x4,x0,x1,x3,x7,x11,x13,x14] [] sub18_17 (by decide +kernel)
  theorem end18_17_126 : Remainder graph18_17.1 s18_17_126 18 reps18_17 :=
    close reps18_17 [x9,x0,x1,x3,x4,x11,x13,x14] [] sub18_17 (by decide +kernel)
  theorem end18_17_127 : Remainder graph18_17.1 s18_17_127 18 reps18_17 :=
    close reps18_17 [x4,x0,x1,x3,x7,x11,x13,x14,x25] [] sub18_17 (by decide +kernel)
  theorem end18_17_128 : Remainder graph18_17.1 s18_17_128 18 reps18_17 :=
    close reps18_17 [x4,x0,x1,x3,x7,x11,x13,x14,x25,x39,x45,x52,x56] [946033029762995543343406896119986] sub18_17 (by decide +kernel)
  theorem end18_17_129 : Remainder graph18_17.1 s18_17_129 18 reps18_17 :=
    close reps18_17 [x4,x0,x1,x3,x7,x11,x13,x14] [] sub18_17 (by decide +kernel)
  theorem end18_17_130 : Remainder graph18_17.1 s18_17_130 18 reps18_17 :=
    close reps18_17 [x1,x0,x3,x4,x7,x11,x13] [] sub18_17 (by decide +kernel)
  theorem end18_17_131 : Remainder graph18_17.1 s18_17_131 18 reps18_17 :=
    close reps18_17 [x1,x0,x3,x4,x7,x11,x13] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_132 : Remainder graph18_17.1 s18_17_132 18 reps18_17 :=
    close reps18_17 [x1,x0,x3,x4,x7,x11,x13] [] sub18_17 (by decide +kernel)
  private theorem end18_17_133x0 : Remainder graph18_17.1 u18_17_133x0 18 reps18_17 :=
    close reps18_17 [x13,x3,x4,x7,x17,x22,x23,x25,x27,x28,x38,x40,x43,x45,x46,x47,x48,x51,x52,x53,x54,x56,x57,x61,x63] [941397017146499684510311135592557, 941397017146499684510311135592556, 941397017146499684510311135592553, 941397017146499684510311135592558, 941397017146499684510311135592554, 941397017146499684510311135592555, 941397017146499684510311135592572, 941397017146499684510311135592571, 941397017146499684510311135592574, 941397017146499684510311135592573, 941397017146499684510311135592575, 941397017146499684510311135592576] sub18_17 (by decide +kernel)
  private theorem end18_17_133x1 : Remainder graph18_17.1 u18_17_133x1 18 reps18_17 :=
    close reps18_17 [x11,x1,x4,x7,x15,x22,x38,x39,x40,x43,x23,x25,x28,x45,x46,x47,x48,x51,x53,x54,x56,x57,x60,x61,x63] [243869654176021278925658295533814, 243869654176021278925658295533820, 248505666792517137758754056061151, 946151871999683390547705184125188, 243869654176021278925658295533774, 243869654176021278925658295533765, 248505666792517137758754056061160, 248505666792517137758754056061185, 248505666792517137758754056061032, 248505666792517137758754056061158, 243750811939333431721360007528601, 248505666792517137758754056061183] sub18_17 (by decide +kernel)
  private theorem end18_17_133x2x0 : Remainder graph18_17.1 u18_17_133x2x0 18 reps18_17 :=
    close reps18_17 [x3,x11,x13,x15,x22,x25,x27,x28,x47,x38,x45,x46,x48,x52,x56,x60,x61,x39,x40,x51,x53,x54,x57,x63] [941278174909811837306012847587355, 941278174909811837306012847587356, 941278174909811837306012847587359, 941278174909811837306012847587357, 941278174909811837306012847587354, 941278174909811837306012847587358, 941278174909811837306012847587447, 941278174909811837306012847587448, 941278174909811837306012847587445, 941278174909811837306012847587446, 941278174909811837306012847587450, 941278174909811837306012847587449, 941278174909811837306012847587439, 941278174909811837306012847587440, 941278174909811837306012847587441, 941278174909811837306012847587442, 941278174909811837306012847587443, 941278174909811837306012847587444] sub18_17 (by decide +kernel)
  private theorem end18_17_133x2x1 : Remainder graph18_17.1 u18_17_133x2x1 18 reps18_17 :=
    close reps18_17 [x1,x13,x11,x15,x22,x39,x40,x43,x47,x23,x45,x46,x48,x52,x56,x60,x61,x25,x27,x51,x53,x54,x57,x63] [941278174909811837306012847587351, 941278174909811837306012847587353, 941278174909811837306012847587352, 941278174909811837306012847587348, 941278174909811837306012847587349, 941278174909811837306012847587350, 941278174909811837306012847587429, 941278174909811837306012847587430, 941278174909811837306012847587427, 941278174909811837306012847587428, 941278174909811837306012847587432, 941278174909811837306012847587431, 941278174909811837306012847587421, 941278174909811837306012847587422, 941278174909811837306012847587423, 941278174909811837306012847587424, 941278174909811837306012847587425, 941278174909811837306012847587426] sub18_17 (by decide +kernel)
  private theorem end18_17_133x2 : Remainder graph18_17.1 u18_17_133x2 18 reps18_17 := by
    apply split_at [x4]
    have h : ends graph18_17.1 u18_17_133x2 [x4] = [u18_17_133x2x0,u18_17_133x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_133x2x0,List.forall_mem_cons.mpr ⟨end18_17_133x2x1,(by simp)⟩⟩
  theorem end18_17_133 : Remainder graph18_17.1 s18_17_133 18 reps18_17 := by
    apply split_at [x0]
    have h : ends graph18_17.1 s18_17_133 [x0] = [u18_17_133x0,u18_17_133x1,u18_17_133x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_133x0,List.forall_mem_cons.mpr ⟨end18_17_133x1,List.forall_mem_cons.mpr ⟨end18_17_133x2,(by simp)⟩⟩⟩
  private theorem end18_17_134x0 : Remainder graph18_17.1 u18_17_134x0 18 reps18_17 :=
    close reps18_17 [x4,x7,x14,x15,x17,x22,x23,x25,x27,x28,x39,x40,x41,x43,x45,x46,x48,x51,x52,x53,x54,x56,x57,x58,x60,x63] [941397017146499684510311135592608, 248624509029204984963052344066156, 243869654176021278925658295533649, 941397017146499684510311135592607, 243869654176021278925658295533674, 941397017146499684510311135592609, 243869654176021278925658295533655, 941397017146499684510311135592448, 941397017146499684510311135592449, 243869654176021278925658295533702] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_17_134x1 : Remainder graph18_17.1 u18_17_134x1 18 reps18_17 :=
    close reps18_17 [x11,x1,x3,x7,x15,x23,x38,x45,x46,x48,x22,x25,x28,x39,x40,x41,x43,x51,x53,x54,x56,x57,x60,x61,x63] [248505666792517137758754056061189, 243869654176021278925658295533819, 248505666792517137758754056061176, 243869654176021278925658295533773, 248505666792517137758754056061184, 248505666792517137758754056061159, 243750811939333431721360007528602, 248505666792517137758754056061182, 248505666792517137758754056061031, 248505666792517137758754056061157] sub18_17 (by decide +kernel)
  private theorem end18_17_134x2x0 : Remainder graph18_17.1 u18_17_134x2x0 18 reps18_17 :=
    close reps18_17 [x3,x11,x14,x22,x25,x28,x38,x46,x48,x41,x56,x60,x61,x51,x53,x54] [941278174909811837306012847587492, 248505666792517137758754056061057, 941278174909811837306012847587490, 941278174909811837306012847587491] sub18_17 (by decide +kernel)
  private theorem end18_17_134x2x1 : Remainder graph18_17.1 u18_17_134x2x1 18 reps18_17 :=
    close reps18_17 [x1,x14,x11,x15,x41,x22,x39,x40,x43,x23,x45,x46,x48,x52,x56,x60,x61,x25,x27,x51,x53,x54,x57,x58,x63] [941278174909811837306012847587381, 243750811939333431721360007528611, 243750811939333431721360007528560, 243750811939333431721360007528589, 941278174909811837306012847587483, 248505666792517137758754056061028, 941278174909811837306012847587479, 941278174909811837306012847587480, 941278174909811837306012847587478, 243750811939333431721360007528542, 941278174909811837306012847587484, 941278174909811837306012847587485, 941278174909811837306012847587482, 941278174909811837306012847587481, 248505666792517137758754056061012, 941278174909811837306012847587486] sub18_17 (by decide +kernel)
  private theorem end18_17_134x2 : Remainder graph18_17.1 u18_17_134x2 18 reps18_17 := by
    apply split_at [x4]
    have h : ends graph18_17.1 u18_17_134x2 [x4] = [u18_17_134x2x0,u18_17_134x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_134x2x0,List.forall_mem_cons.mpr ⟨end18_17_134x2x1,(by simp)⟩⟩
  theorem end18_17_134 : Remainder graph18_17.1 s18_17_134 18 reps18_17 := by
    apply split_at [x0]
    have h : ends graph18_17.1 s18_17_134 [x0] = [u18_17_134x0,u18_17_134x1,u18_17_134x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_134x0,List.forall_mem_cons.mpr ⟨end18_17_134x1,List.forall_mem_cons.mpr ⟨end18_17_134x2,(by simp)⟩⟩⟩
  theorem end18_17_135 : Remainder graph18_17.1 s18_17_135 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x24,x39,x46,x57] [941397017146499684510311135592593] sub18_17 (by decide +kernel)
  theorem end18_17_136 : Remainder graph18_17.1 s18_17_136 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x24,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_137 : Remainder graph18_17.1 s18_17_137 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x22,x23,x24,x38,x51,x60] [941397017146499684510311135592500] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_138 : Remainder graph18_17.1 s18_17_138 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x11,x14,x15,x17,x22,x23,x24,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_139 : Remainder graph18_17.1 s18_17_139 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x11,x14,x15,x22,x23,x24,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_140 : Remainder graph18_17.1 s18_17_140 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x24,x40,x41] [] sub18_17 (by decide +kernel)
  theorem end18_17_141 : Remainder graph18_17.1 s18_17_141 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x24,x40,x41] [] sub18_17 (by decide +kernel)
  theorem end18_17_142 : Remainder graph18_17.1 s18_17_142 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_143 : Remainder graph18_17.1 s18_17_143 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x40,x41] [] sub18_17 (by decide +kernel)
  theorem end18_17_144 : Remainder graph18_17.1 s18_17_144 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x24,x40,x41] [] sub18_17 (by decide +kernel)
  theorem end18_17_145 : Remainder graph18_17.1 s18_17_145 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x24,x38,x39,x40,x46,x60] [946033029762995543343406896119857] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_146 : Remainder graph18_17.1 s18_17_146 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x22,x23,x24,x38,x39,x46,x51,x60] [941397017146499684510311135592498, 946033029762995543343406896119856, 946033029762995543343406896119954] sub18_17 (by decide +kernel)
  theorem end18_17_147 : Remainder graph18_17.1 s18_17_147 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x24,x38,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_148 : Remainder graph18_17.1 s18_17_148 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x22,x23,x24,x38,x39,x46,x51,x60] [243750811939333431721360007528494, 243750811939333431721360007528583] sub18_17 (by decide +kernel)
  theorem end18_17_149 : Remainder graph18_17.1 s18_17_149 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x11,x14,x15,x17,x22,x23,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_150 : Remainder graph18_17.1 s18_17_150 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x11,x14,x15,x22,x23,x24,x38,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_151 : Remainder graph18_17.1 s18_17_151 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x24,x40,x41,x45,x53,x56] [946033029762995543343406896119956] sub18_17 (by decide +kernel)
  theorem end18_17_152 : Remainder graph18_17.1 s18_17_152 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x24,x38,x40,x41] [] sub18_17 (by decide +kernel)
  theorem end18_17_153 : Remainder graph18_17.1 s18_17_153 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x24,x39,x41,x45,x46,x47,x57,x60] [941397017146499684510311135592499, 946033029762995543343406896119955] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_154 : Remainder graph18_17.1 s18_17_154 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x24,x39,x41] [] sub18_17 (by decide +kernel)
  theorem end18_17_155 : Remainder graph18_17.1 s18_17_155 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x27,x38,x39,x40,x45,x46] [] sub18_17 (by decide +kernel)
  theorem end18_17_156 : Remainder graph18_17.1 s18_17_156 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x27,x38,x39,x40,x46] [] sub18_17 (by decide +kernel)
  theorem end18_17_157 : Remainder graph18_17.1 s18_17_157 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x27,x39,x45,x46,x51,x56,x60] [243869654176021278925658295533665, 243869654176021278925658295533683, 243750811939333431721360007528555] sub18_17 (by decide +kernel)
  theorem end18_17_158 : Remainder graph18_17.1 s18_17_158 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x27,x38,x39,x47,x51,x56] [946151871999683390547705184125077, 946033029762995543343406896119952] sub18_17 (by decide +kernel)
  theorem end18_17_159 : Remainder graph18_17.1 s18_17_159 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x11,x14,x15,x17,x22,x23,x27,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_160 : Remainder graph18_17.1 s18_17_160 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x23,x27,x39,x45,x46] [] sub18_17 (by decide +kernel)
  theorem end18_17_161 : Remainder graph18_17.1 s18_17_161 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x24,x27,x38,x39,x40,x45,x47] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_162 : Remainder graph18_17.1 s18_17_162 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x24,x27,x38,x47] [] sub18_17 (by decide +kernel)
  theorem end18_17_163 : Remainder graph18_17.1 s18_17_163 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x22,x24,x27,x38,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_164 : Remainder graph18_17.1 s18_17_164 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x23,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_165 : Remainder graph18_17.1 s18_17_165 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x23,x24,x38,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_166 : Remainder graph18_17.1 s18_17_166 18 reps18_17 :=
    close reps18_17 [x0,x1,x3,x6,x7,x11,x14,x15,x17,x23,x24,x38,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_167 : Remainder graph18_17.1 s18_17_167 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x24,x40,x45] [] sub18_17 (by decide +kernel)
  theorem end18_17_168 : Remainder graph18_17.1 s18_17_168 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x11,x13,x15,x17,x22,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_169 : Remainder graph18_17.1 s18_17_169 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x24,x40,x47] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_170 : Remainder graph18_17.1 s18_17_170 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_171 : Remainder graph18_17.1 s18_17_171 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x23,x24,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_172 : Remainder graph18_17.1 s18_17_172 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x22,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_173 : Remainder graph18_17.1 s18_17_173 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x22,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_174 : Remainder graph18_17.1 s18_17_174 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x11,x13,x15,x22,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_175 : Remainder graph18_17.1 s18_17_175 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22] [] sub18_17 (by decide +kernel)
  theorem end18_17_176 : Remainder graph18_17.1 s18_17_176 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x23,x24,x40,x45] [] sub18_17 (by decide +kernel)
  theorem end18_17_177 : Remainder graph18_17.1 s18_17_177 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x23,x24,x38,x39,x40,x45,x46,x57,x60] [941397017146499684510311135592531, 946033029762995543343406896119825] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_178 : Remainder graph18_17.1 s18_17_178 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x23,x24,x38,x39,x40,x46,x47,x57,x60] [946151871999683390547705184125017, 941397017146499684510311135592466, 946033029762995543343406896119824] sub18_17 (by decide +kernel)
  theorem end18_17_179 : Remainder graph18_17.1 s18_17_179 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x11,x13,x15,x17,x22,x23,x24,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_180 : Remainder graph18_17.1 s18_17_180 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x23,x24,x40] [] sub18_17 (by decide +kernel)
  theorem end18_17_181 : Remainder graph18_17.1 s18_17_181 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x23,x24,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_182 : Remainder graph18_17.1 s18_17_182 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x23,x24,x38,x39,x41] [] sub18_17 (by decide +kernel)
  theorem end18_17_183 : Remainder graph18_17.1 s18_17_183 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x22,x23,x24,x38,x40] [] sub18_17 (by decide +kernel)
  theorem end18_17_184 : Remainder graph18_17.1 s18_17_184 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x11,x13,x15,x22,x23,x24,x38,x40] [] sub18_17 (by decide +kernel)
  theorem end18_17_185 : Remainder graph18_17.1 s18_17_185 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x23,x24,x39,x40,x41,x46,x47,x57,x60] [946151871999683390547705184125018, 941397017146499684510311135592467, 946033029762995543343406896119894] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_186 : Remainder graph18_17.1 s18_17_186 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x23,x24,x39,x40,x46,x47,x53,x57] [941397017146499684510311135592533, 946033029762995543343406896119893] sub18_17 (by decide +kernel)
  theorem end18_17_187 : Remainder graph18_17.1 s18_17_187 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x23,x27,x38,x39,x40,x45] [] sub18_17 (by decide +kernel)
  theorem end18_17_188 : Remainder graph18_17.1 s18_17_188 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x23,x27,x38,x39,x40,x45,x46,x51,x60] [941397017146499684510311135592532, 946033029762995543343406896119895, 946033029762995543343406896119889] sub18_17 (by decide +kernel)
  theorem end18_17_189 : Remainder graph18_17.1 s18_17_189 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x23,x27,x40] [] sub18_17 (by decide +kernel)
  theorem end18_17_190 : Remainder graph18_17.1 s18_17_190 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x11,x13,x15,x17,x22,x23,x27,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_191 : Remainder graph18_17.1 s18_17_191 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x23,x27,x38,x41,x45,x51,x56] [946151871999683390547705184125019, 946033029762995543343406896119896, 946033029762995543343406896119890] sub18_17 (by decide +kernel)
  theorem end18_17_192 : Remainder graph18_17.1 s18_17_192 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x23,x27,x39,x40,x41,x45] [] sub18_17 (by decide +kernel)
  theorem end18_17_193 : Remainder graph18_17.1 s18_17_193 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x24,x38,x45] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_194 : Remainder graph18_17.1 s18_17_194 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_195 : Remainder graph18_17.1 s18_17_195 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x22,x24,x38,x45] [] sub18_17 (by decide +kernel)
  theorem end18_17_196 : Remainder graph18_17.1 s18_17_196 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x23,x24,x27,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_197 : Remainder graph18_17.1 s18_17_197 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x23,x24,x27,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_198 : Remainder graph18_17.1 s18_17_198 18 reps18_17 :=
    close reps18_17 [x0,x1,x4,x6,x7,x11,x13,x15,x17,x23,x24,x27,x38,x40,x41,x45,x56] [946151871999683390547705184125020, 941278174909811837306012847587420] sub18_17 (by decide +kernel)
  private theorem end18_17_199x0 : Remainder graph18_17.1 u18_17_199x0 18 reps18_17 :=
    close reps18_17 [x4,x6,x7,x11,x13,x14,x15,x17,x23,x24,x27,x28,x38,x39,x40,x43,x46,x47,x48,x51,x52,x53,x56,x57,x60,x61,x63] [946151871999683390547705184125113, 946151871999683390547705184125114, 946151871999683390547705184125125, 946151871999683390547705184125126, 248624509029204984963052344066226, 248624509029204984963052344066176, 248624509029204984963052344066191, 248505666792517137758754056061042] sub18_17 (by decide +kernel)
  private theorem end18_17_199x1x0 : Remainder graph18_17.1 u18_17_199x1x0 18 reps18_17 :=
    close reps18_17 [x7,x11,x13,x14,x15,x17,x22,x24,x27,x28,x38,x39,x43,x46,x47,x48,x51,x56,x57,x58,x52,x53,x60,x63] [243869654176021278925658295533705, 946151871999683390547705184125138, 243869654176021278925658295533699, 946151871999683390547705184125143, 243869654176021278925658295533678, 248624509029204984963052344066130, 941278174909811837306012847587532, 248505666792517137758754056061120] sub18_17 (by decide +kernel)
  private theorem end18_17_199x1x1 : Remainder graph18_17.1 u18_17_199x1x1 18 reps18_17 :=
    close reps18_17 [x6,x11,x13,x14,x15,x17,x22,x28,x24,x27,x38,x39,x40,x46,x47,x48,x54,x58,x61,x51,x52,x53,x57,x60] [243750811939333431721360007528488, 243869654176021278925658295533609, 243750811939333431721360007528483, 248505666792517137758754056060989, 248624509029204984963052344066136, 248505666792517137758754056061060, 248505666792517137758754056061019, 946151871999683390547705184124943, 941278174909811837306012847587516, 243750811939333431721360007528468] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_17_199x1 : Remainder graph18_17.1 u18_17_199x1 18 reps18_17 := by
    apply split_at [x3]
    have h : ends graph18_17.1 u18_17_199x1 [x3] = [u18_17_199x1x0,u18_17_199x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_199x1x0,List.forall_mem_cons.mpr ⟨end18_17_199x1x1,(by simp)⟩⟩
  private theorem end18_17_199x2 : Remainder graph18_17.1 u18_17_199x2 18 reps18_17 :=
    close reps18_17 [x3,x4,x6,x11,x13,x14,x15,x17,x22,x23,x24,x43,x54,x58,x61,x63,x38,x39,x40,x46,x47,x51,x52,x53,x56,x60] [941278174909811837306012847587407, 941397017146499684510311135592641, 243750811939333431721360007528638, 946033029762995543343406896120030, 248505666792517137758754056061024, 946033029762995543343406896120019] sub18_17 (by decide +kernel)
  theorem end18_17_199 : Remainder graph18_17.1 s18_17_199 18 reps18_17 := by
    apply split_at [x1]
    have h : ends graph18_17.1 s18_17_199 [x1] = [u18_17_199x0,u18_17_199x1,u18_17_199x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_199x0,List.forall_mem_cons.mpr ⟨end18_17_199x1,List.forall_mem_cons.mpr ⟨end18_17_199x2,(by simp)⟩⟩⟩
  private theorem end18_17_200x0 : Remainder graph18_17.1 u18_17_200x0 18 reps18_17 :=
    close reps18_17 [x4,x7,x11,x13,x14,x15,x17,x23,x24,x27,x28,x38,x40,x41,x43,x45,x48,x51,x52,x53,x54,x56,x57,x60,x63] [946151871999683390547705184125112, 248624509029204984963052344066209, 243869654176021278925658295533712, 946151871999683390547705184125122, 946151871999683390547705184125123, 946151871999683390547705184125124] sub18_17 (by decide +kernel)
  private theorem end18_17_200x1x0 : Remainder graph18_17.1 u18_17_200x1x0 18 reps18_17 :=
    close reps18_17 [x7,x11,x13,x14,x15,x17,x22,x24,x27,x28,x38,x41,x46,x45,x48,x51,x56,x57,x58,x52,x53,x54,x60,x63] [946151871999683390547705184125142, 946151871999683390547705184125141, 946151871999683390547705184125148, 946151871999683390547705184125147, 946151871999683390547705184125151, 248505666792517137758754056061149, 941278174909811837306012847587552, 248505666792517137758754056061119] sub18_17 (by decide +kernel)
  private theorem end18_17_200x1x1 : Remainder graph18_17.1 u18_17_200x1x1 18 reps18_17 :=
    close reps18_17 [x6,x11,x13,x14,x17,x22,x24,x27,x28,x38,x40,x43,x45,x46,x48,x52,x56,x60,x61,x51,x53] [248624509029204984963052344066227, 243750811939333431721360007528460, 946033029762995543343406896119888, 946033029762995543343406896119886] sub18_17 (by decide +kernel)
  private theorem end18_17_200x1x2 : Remainder graph18_17.1 u18_17_200x1x2 18 reps18_17 :=
    close reps18_17 [x6,x11,x13,x14,x15,x17,x22,x28,x24,x27,x38,x40,x41,x45,x48,x54,x58,x61,x51,x52,x57,x60] [243869654176021278925658295533590, 941397017146499684510311135592657, 243750811939333431721360007528484, 248505666792517137758754056060984, 248624509029204984963052344066105, 243869654176021278925658295533605, 941278174909811837306012847587544, 243750811939333431721360007528469] sub18_17 (by decide +kernel)
  private theorem end18_17_200x1 : Remainder graph18_17.1 u18_17_200x1 18 reps18_17 := by
    apply split_at [x3]
    have h : ends graph18_17.1 u18_17_200x1 [x3] = [u18_17_200x1x0,u18_17_200x1x1,u18_17_200x1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_200x1x0,List.forall_mem_cons.mpr ⟨end18_17_200x1x1,List.forall_mem_cons.mpr ⟨end18_17_200x1x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_17_200x2 : Remainder graph18_17.1 u18_17_200x2 18 reps18_17 :=
    close reps18_17 [x4,x3,x6,x11,x13,x14,x15,x17,x22,x23,x24,x27,x43,x54,x58,x61,x63,x38,x40,x41,x45,x46,x48,x51,x52,x56,x57,x60] [941397017146499684510311135592669, 248624509029204984963052344066255, 248624509029204984963052344066246, 243750811939333431721360007528617, 243750811939333431721360007528597, 941397017146499684510311135592462, 946033029762995543343406896120011, 946033029762995543343406896120010, 946033029762995543343406896119995, 243750811939333431721360007528615, 946033029762995543343406896119998, 946033029762995543343406896119997, 946033029762995543343406896119990, 243750811939333431721360007528605] sub18_17 (by decide +kernel)
  theorem end18_17_200 : Remainder graph18_17.1 s18_17_200 18 reps18_17 := by
    apply split_at [x1]
    have h : ends graph18_17.1 s18_17_200 [x1] = [u18_17_200x0,u18_17_200x1,u18_17_200x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_17_200x0,List.forall_mem_cons.mpr ⟨end18_17_200x1,List.forall_mem_cons.mpr ⟨end18_17_200x2,(by simp)⟩⟩⟩
  theorem end18_17_201 : Remainder graph18_17.1 s18_17_201 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x22,x23,x24,x39,x40,x45,x46,x53,x56,x57] [946151871999683390547705184125127, 941397017146499684510311135592656] sub18_17 (by decide +kernel)
  theorem end18_17_202 : Remainder graph18_17.1 s18_17_202 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x22,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_203 : Remainder graph18_17.1 s18_17_203 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x22,x23,x24,x40,x47] [] sub18_17 (by decide +kernel)
  theorem end18_17_204 : Remainder graph18_17.1 s18_17_204 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x22,x23,x24,x46,x51,x60] [248505666792517137758754056061061] sub18_17 (by decide +kernel)
  theorem end18_17_205 : Remainder graph18_17.1 s18_17_205 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x22,x23,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_206 : Remainder graph18_17.1 s18_17_206 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x22,x23,x24,x40,x41] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_207 : Remainder graph18_17.1 s18_17_207 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x22,x23,x24,x40,x41] [] sub18_17 (by decide +kernel)
  theorem end18_17_208 : Remainder graph18_17.1 s18_17_208 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x22,x23,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_209 : Remainder graph18_17.1 s18_17_209 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x22,x23,x24,x39,x40,x45,x57] [941397017146499684510311135592628] sub18_17 (by decide +kernel)
  theorem end18_17_210 : Remainder graph18_17.1 s18_17_210 18 reps18_17 :=
    close reps18_17 [x23,x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x22,x24,x39,x40,x46,x47,x51,x57,x60] [243750811939333431721360007528456, 946151871999683390547705184125109, 243750811939333431721360007528457, 243750811939333431721360007528621] sub18_17 (by decide +kernel)
  theorem end18_17_211 : Remainder graph18_17.1 s18_17_211 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x22,x23,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_212 : Remainder graph18_17.1 s18_17_212 18 reps18_17 :=
    close reps18_17 [x13,x1,x3,x4,x6,x7,x11,x14,x15,x17,x22,x24,x39,x40,x46,x60] [243750811939333431721360007528495] sub18_17 (by decide +kernel)
  theorem end18_17_213 : Remainder graph18_17.1 s18_17_213 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x22,x23,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_214 : Remainder graph18_17.1 s18_17_214 18 reps18_17 :=
    close reps18_17 [x23,x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x22,x24,x39,x41] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_215 : Remainder graph18_17.1 s18_17_215 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x22,x23,x24,x40,x41,x45,x53,x56] [946151871999683390547705184125146] sub18_17 (by decide +kernel)
  theorem end18_17_216 : Remainder graph18_17.1 s18_17_216 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x22,x23,x24,x40] [] sub18_17 (by decide +kernel)
  theorem end18_17_217 : Remainder graph18_17.1 s18_17_217 18 reps18_17 :=
    close reps18_17 [x22,x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x23,x27,x39,x40,x45,x46] [] sub18_17 (by decide +kernel)
  theorem end18_17_218 : Remainder graph18_17.1 s18_17_218 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x22,x23,x27,x39,x40,x45,x46,x51,x53,x56] [248624509029204984963052344066206, 946033029762995543343406896120013] sub18_17 (by decide +kernel)
  theorem end18_17_219 : Remainder graph18_17.1 s18_17_219 18 reps18_17 :=
    close reps18_17 [x13,x1,x3,x4,x6,x7,x11,x14,x15,x17,x22,x23,x27,x39,x40,x45,x46,x51,x53,x56] [243869654176021278925658295533666, 243869654176021278925658295533684, 941278174909811837306012847587534] sub18_17 (by decide +kernel)
  theorem end18_17_220 : Remainder graph18_17.1 s18_17_220 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x22,x23,x27,x39,x45,x51,x56] [941278174909811837306012847587535, 243750811939333431721360007528644] sub18_17 (by decide +kernel)
  theorem end18_17_221 : Remainder graph18_17.1 s18_17_221 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x22,x23,x27,x39,x51,x56] [243750811939333431721360007528641] sub18_17 (by decide +kernel)
  theorem end18_17_222 : Remainder graph18_17.1 s18_17_222 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x24,x39] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_223 : Remainder graph18_17.1 s18_17_223 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x24,x40] [] sub18_17 (by decide +kernel)
  theorem end18_17_224 : Remainder graph18_17.1 s18_17_224 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x24,x39,x40,x45,x46,x56] [946151871999683390547705184125128, 248624509029204984963052344066248] sub18_17 (by decide +kernel)
  theorem end18_17_225 : Remainder graph18_17.1 s18_17_225 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x17,x24,x27,x39,x40,x45] [] sub18_17 (by decide +kernel)
  theorem end18_17_226 : Remainder graph18_17.1 s18_17_226 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x17,x24,x27,x39,x45,x46,x56,x60] [243869654176021278925658295533660, 248505666792517137758754056061020] sub18_17 (by decide +kernel)
  theorem end18_17_227 : Remainder graph18_17.1 s18_17_227 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x17,x24,x27,x39,x40,x45] [] sub18_17 (by decide +kernel)
  theorem end18_17_228 : Remainder graph18_17.1 s18_17_228 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x22,x24,x25,x38,x39,x45,x46,x57] [941397017146499684510311135592660] sub18_17 (by decide +kernel)
  theorem end18_17_229 : Remainder graph18_17.1 s18_17_229 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x7,x11,x13,x14,x15,x17,x24,x25,x39,x45] [] sub18_17 (by decide +kernel)
  theorem end18_17_230 : Remainder graph18_17.1 s18_17_230 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x22,x24,x38,x39,x46,x53,x56,x57] [941397017146499684510311135592461, 946033029762995543343406896119821] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_231 : Remainder graph18_17.1 s18_17_231 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x22,x24,x25,x38,x40,x45,x46,x52,x53,x57] [946151871999683390547705184125111, 941397017146499684510311135592665] sub18_17 (by decide +kernel)
  theorem end18_17_232 : Remainder graph18_17.1 s18_17_232 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x7,x11,x13,x14,x15,x17,x24,x25,x40,x45,x46] [] sub18_17 (by decide +kernel)
  theorem end18_17_233 : Remainder graph18_17.1 s18_17_233 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x22,x24,x38,x40,x45] [] sub18_17 (by decide +kernel)
  theorem end18_17_234 : Remainder graph18_17.1 s18_17_234 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_235 : Remainder graph18_17.1 s18_17_235 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x24,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_236 : Remainder graph18_17.1 s18_17_236 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x22,x24,x25,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_237 : Remainder graph18_17.1 s18_17_237 18 reps18_17 :=
    close reps18_17 [x7,x1,x3,x4,x6,x11,x13,x14,x15,x17,x22,x24,x25,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_238 : Remainder graph18_17.1 s18_17_238 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x24,x25,x39] [] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_239 : Remainder graph18_17.1 s18_17_239 18 reps18_17 :=
    close reps18_17 [x7,x1,x3,x4,x6,x11,x13,x14,x15,x17,x22,x24,x25,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_240 : Remainder graph18_17.1 s18_17_240 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x24,x25,x40] [] sub18_17 (by decide +kernel)
  theorem end18_17_241 : Remainder graph18_17.1 s18_17_241 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x22,x24,x25,x38] [] sub18_17 (by decide +kernel)
  theorem end18_17_242 : Remainder graph18_17.1 s18_17_242 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x24] [] sub18_17 (by decide +kernel)
  theorem end18_17_243 : Remainder graph18_17.1 s18_17_243 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x24,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_244 : Remainder graph18_17.1 s18_17_244 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x22,x24,x27,x38,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_245 : Remainder graph18_17.1 s18_17_245 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x24,x27,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_246 : Remainder graph18_17.1 s18_17_246 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x24,x27,x40,x45,x46,x52,x56] [946151871999683390547705184125119, 248624509029204984963052344066251] sub18_17 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_17_247 : Remainder graph18_17.1 s18_17_247 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14,x15,x17,x24,x39,x40,x45,x46,x56] [946151871999683390547705184125129, 248624509029204984963052344066249] sub18_17 (by decide +kernel)
  theorem end18_17_248 : Remainder graph18_17.1 s18_17_248 18 reps18_17 :=
    close reps18_17 [x7,x1,x3,x4,x6,x11,x13,x14,x15,x17,x22,x25,x27,x38,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_249 : Remainder graph18_17.1 s18_17_249 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x25,x27,x39] [] sub18_17 (by decide +kernel)
  theorem end18_17_250 : Remainder graph18_17.1 s18_17_250 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x25,x27,x39,x45,x46,x56] [946151871999683390547705184125120] sub18_17 (by decide +kernel)
  theorem end18_17_251 : Remainder graph18_17.1 s18_17_251 18 reps18_17 :=
    close reps18_17 [x4,x1,x3,x6,x7,x11,x13,x14,x15,x17,x25,x27,x39,x40,x45,x46] [] sub18_17 (by decide +kernel)
  theorem end18_17_252 : Remainder graph18_17.1 s18_17_252 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14] [] sub18_17 (by decide +kernel)
  theorem end18_17_253 : Remainder graph18_17.1 s18_17_253 18 reps18_17 :=
    close reps18_17 [x1,x3,x4,x6,x7,x11,x13,x14] [] sub18_17 (by decide +kernel)
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_17_0 : Remainder graph18_17.1 s18_17_254 18 reps18_17 := by
    apply branch18_17_0
    unfold kids18_17_0
    exact List.forall_mem_cons.mpr ⟨end18_17_9,List.forall_mem_cons.mpr ⟨end18_17_10,List.forall_mem_cons.mpr ⟨end18_17_11,List.forall_mem_cons.mpr ⟨end18_17_12,List.forall_mem_cons.mpr ⟨end18_17_13,List.forall_mem_cons.mpr ⟨end18_17_14,List.forall_mem_cons.mpr ⟨end18_17_15,List.forall_mem_cons.mpr ⟨end18_17_16,List.forall_mem_cons.mpr ⟨end18_17_17,List.forall_mem_cons.mpr ⟨end18_17_18,List.forall_mem_cons.mpr ⟨end18_17_19,List.forall_mem_cons.mpr ⟨end18_17_20,List.forall_mem_cons.mpr ⟨end18_17_21,List.forall_mem_cons.mpr ⟨end18_17_22,List.forall_mem_cons.mpr ⟨end18_17_23,List.forall_mem_cons.mpr ⟨end18_17_24,List.forall_mem_cons.mpr ⟨end18_17_25,List.forall_mem_cons.mpr ⟨end18_17_26,List.forall_mem_cons.mpr ⟨end18_17_27,List.forall_mem_cons.mpr ⟨end18_17_28,List.forall_mem_cons.mpr ⟨end18_17_29,List.forall_mem_cons.mpr ⟨end18_17_30,List.forall_mem_cons.mpr ⟨end18_17_31,List.forall_mem_cons.mpr ⟨end18_17_32,List.forall_mem_cons.mpr ⟨end18_17_33,List.forall_mem_cons.mpr ⟨end18_17_34,List.forall_mem_cons.mpr ⟨end18_17_35,List.forall_mem_cons.mpr ⟨end18_17_36,List.forall_mem_cons.mpr ⟨end18_17_37,List.forall_mem_cons.mpr ⟨end18_17_38,List.forall_mem_cons.mpr ⟨end18_17_39,List.forall_mem_cons.mpr ⟨end18_17_40,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_17_1 : Remainder graph18_17.1 s18_17_255 18 reps18_17 := by
    apply branch18_17_1
    unfold kids18_17_1
    exact List.forall_mem_cons.mpr ⟨end18_17_41,List.forall_mem_cons.mpr ⟨end18_17_42,List.forall_mem_cons.mpr ⟨end18_17_43,List.forall_mem_cons.mpr ⟨end18_17_44,List.forall_mem_cons.mpr ⟨end18_17_45,List.forall_mem_cons.mpr ⟨end18_17_46,List.forall_mem_cons.mpr ⟨end18_17_47,List.forall_mem_cons.mpr ⟨end18_17_48,List.forall_mem_cons.mpr ⟨end18_17_49,List.forall_mem_cons.mpr ⟨end18_17_50,List.forall_mem_cons.mpr ⟨end18_17_51,List.forall_mem_cons.mpr ⟨end18_17_52,List.forall_mem_cons.mpr ⟨end18_17_53,List.forall_mem_cons.mpr ⟨end18_17_54,List.forall_mem_cons.mpr ⟨end18_17_55,List.forall_mem_cons.mpr ⟨end18_17_56,List.forall_mem_cons.mpr ⟨end18_17_57,List.forall_mem_cons.mpr ⟨end18_17_58,List.forall_mem_cons.mpr ⟨end18_17_59,List.forall_mem_cons.mpr ⟨end18_17_60,List.forall_mem_cons.mpr ⟨end18_17_61,List.forall_mem_cons.mpr ⟨end18_17_62,List.forall_mem_cons.mpr ⟨end18_17_63,List.forall_mem_cons.mpr ⟨end18_17_64,List.forall_mem_cons.mpr ⟨end18_17_65,List.forall_mem_cons.mpr ⟨end18_17_66,List.forall_mem_cons.mpr ⟨end18_17_67,List.forall_mem_cons.mpr ⟨end18_17_68,List.forall_mem_cons.mpr ⟨end18_17_69,List.forall_mem_cons.mpr ⟨end18_17_70,List.forall_mem_cons.mpr ⟨end18_17_71,List.forall_mem_cons.mpr ⟨end18_17_72,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_17_2 : Remainder graph18_17.1 s18_17_256 18 reps18_17 := by
    apply branch18_17_2
    unfold kids18_17_2
    exact List.forall_mem_cons.mpr ⟨end18_17_73,List.forall_mem_cons.mpr ⟨end18_17_74,List.forall_mem_cons.mpr ⟨end18_17_75,List.forall_mem_cons.mpr ⟨end18_17_76,List.forall_mem_cons.mpr ⟨end18_17_77,List.forall_mem_cons.mpr ⟨end18_17_78,List.forall_mem_cons.mpr ⟨end18_17_79,List.forall_mem_cons.mpr ⟨end18_17_80,List.forall_mem_cons.mpr ⟨end18_17_81,List.forall_mem_cons.mpr ⟨end18_17_82,List.forall_mem_cons.mpr ⟨end18_17_83,List.forall_mem_cons.mpr ⟨end18_17_84,List.forall_mem_cons.mpr ⟨end18_17_85,List.forall_mem_cons.mpr ⟨end18_17_86,List.forall_mem_cons.mpr ⟨end18_17_87,List.forall_mem_cons.mpr ⟨end18_17_88,List.forall_mem_cons.mpr ⟨end18_17_89,List.forall_mem_cons.mpr ⟨end18_17_90,List.forall_mem_cons.mpr ⟨end18_17_91,List.forall_mem_cons.mpr ⟨end18_17_92,List.forall_mem_cons.mpr ⟨end18_17_93,List.forall_mem_cons.mpr ⟨end18_17_94,List.forall_mem_cons.mpr ⟨end18_17_95,List.forall_mem_cons.mpr ⟨end18_17_96,List.forall_mem_cons.mpr ⟨end18_17_97,List.forall_mem_cons.mpr ⟨end18_17_98,List.forall_mem_cons.mpr ⟨end18_17_99,List.forall_mem_cons.mpr ⟨end18_17_100,List.forall_mem_cons.mpr ⟨end18_17_101,List.forall_mem_cons.mpr ⟨end18_17_102,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_17_3 : Remainder graph18_17.1 s18_17_257 18 reps18_17 := by
    apply branch18_17_3
    unfold kids18_17_3
    exact List.forall_mem_cons.mpr ⟨end18_17_103,List.forall_mem_cons.mpr ⟨end18_17_104,List.forall_mem_cons.mpr ⟨end18_17_105,List.forall_mem_cons.mpr ⟨end18_17_106,List.forall_mem_cons.mpr ⟨end18_17_107,List.forall_mem_cons.mpr ⟨end18_17_108,List.forall_mem_cons.mpr ⟨end18_17_109,List.forall_mem_cons.mpr ⟨end18_17_110,List.forall_mem_cons.mpr ⟨end18_17_111,List.forall_mem_cons.mpr ⟨end18_17_112,List.forall_mem_cons.mpr ⟨end18_17_113,List.forall_mem_cons.mpr ⟨end18_17_114,List.forall_mem_cons.mpr ⟨end18_17_115,List.forall_mem_cons.mpr ⟨end18_17_116,List.forall_mem_cons.mpr ⟨end18_17_117,List.forall_mem_cons.mpr ⟨end18_17_118,List.forall_mem_cons.mpr ⟨end18_17_119,List.forall_mem_cons.mpr ⟨end18_17_120,List.forall_mem_cons.mpr ⟨end18_17_121,List.forall_mem_cons.mpr ⟨end18_17_122,List.forall_mem_cons.mpr ⟨end18_17_123,List.forall_mem_cons.mpr ⟨end18_17_124,List.forall_mem_cons.mpr ⟨end18_17_125,List.forall_mem_cons.mpr ⟨end18_17_126,List.forall_mem_cons.mpr ⟨end18_17_127,List.forall_mem_cons.mpr ⟨end18_17_128,List.forall_mem_cons.mpr ⟨end18_17_129,List.forall_mem_cons.mpr ⟨end18_17_130,List.forall_mem_cons.mpr ⟨end18_17_131,List.forall_mem_cons.mpr ⟨end18_17_132,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_17_4 : Remainder graph18_17.1 s18_17_258 18 reps18_17 := by
    apply branch18_17_4
    unfold kids18_17_4
    exact List.forall_mem_cons.mpr ⟨end18_17_135,List.forall_mem_cons.mpr ⟨end18_17_136,List.forall_mem_cons.mpr ⟨end18_17_137,List.forall_mem_cons.mpr ⟨end18_17_138,List.forall_mem_cons.mpr ⟨end18_17_139,List.forall_mem_cons.mpr ⟨end18_17_140,List.forall_mem_cons.mpr ⟨end18_17_141,List.forall_mem_cons.mpr ⟨end18_17_142,List.forall_mem_cons.mpr ⟨end18_17_143,List.forall_mem_cons.mpr ⟨end18_17_144,List.forall_mem_cons.mpr ⟨end18_17_145,List.forall_mem_cons.mpr ⟨end18_17_146,List.forall_mem_cons.mpr ⟨end18_17_147,List.forall_mem_cons.mpr ⟨end18_17_148,List.forall_mem_cons.mpr ⟨end18_17_149,List.forall_mem_cons.mpr ⟨end18_17_150,List.forall_mem_cons.mpr ⟨end18_17_151,List.forall_mem_cons.mpr ⟨end18_17_152,List.forall_mem_cons.mpr ⟨end18_17_153,List.forall_mem_cons.mpr ⟨end18_17_154,List.forall_mem_cons.mpr ⟨end18_17_155,List.forall_mem_cons.mpr ⟨end18_17_156,List.forall_mem_cons.mpr ⟨end18_17_157,List.forall_mem_cons.mpr ⟨end18_17_158,List.forall_mem_cons.mpr ⟨end18_17_159,List.forall_mem_cons.mpr ⟨end18_17_160,List.forall_mem_cons.mpr ⟨end18_17_161,List.forall_mem_cons.mpr ⟨end18_17_162,List.forall_mem_cons.mpr ⟨end18_17_163,List.forall_mem_cons.mpr ⟨end18_17_164,List.forall_mem_cons.mpr ⟨end18_17_165,List.forall_mem_cons.mpr ⟨end18_17_166,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_17_5 : Remainder graph18_17.1 s18_17_259 18 reps18_17 := by
    apply branch18_17_5
    unfold kids18_17_5
    exact List.forall_mem_cons.mpr ⟨end18_17_167,List.forall_mem_cons.mpr ⟨end18_17_168,List.forall_mem_cons.mpr ⟨end18_17_169,List.forall_mem_cons.mpr ⟨end18_17_170,List.forall_mem_cons.mpr ⟨end18_17_171,List.forall_mem_cons.mpr ⟨end18_17_172,List.forall_mem_cons.mpr ⟨end18_17_173,List.forall_mem_cons.mpr ⟨end18_17_174,List.forall_mem_cons.mpr ⟨end18_17_175,List.forall_mem_cons.mpr ⟨end18_17_176,List.forall_mem_cons.mpr ⟨end18_17_177,List.forall_mem_cons.mpr ⟨end18_17_178,List.forall_mem_cons.mpr ⟨end18_17_179,List.forall_mem_cons.mpr ⟨end18_17_180,List.forall_mem_cons.mpr ⟨end18_17_181,List.forall_mem_cons.mpr ⟨end18_17_182,List.forall_mem_cons.mpr ⟨end18_17_183,List.forall_mem_cons.mpr ⟨end18_17_184,List.forall_mem_cons.mpr ⟨end18_17_185,List.forall_mem_cons.mpr ⟨end18_17_186,List.forall_mem_cons.mpr ⟨end18_17_187,List.forall_mem_cons.mpr ⟨end18_17_188,List.forall_mem_cons.mpr ⟨end18_17_189,List.forall_mem_cons.mpr ⟨end18_17_190,List.forall_mem_cons.mpr ⟨end18_17_191,List.forall_mem_cons.mpr ⟨end18_17_192,List.forall_mem_cons.mpr ⟨end18_17_193,List.forall_mem_cons.mpr ⟨end18_17_194,List.forall_mem_cons.mpr ⟨end18_17_195,List.forall_mem_cons.mpr ⟨end18_17_196,List.forall_mem_cons.mpr ⟨end18_17_197,List.forall_mem_cons.mpr ⟨end18_17_198,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_17_6 : Remainder graph18_17.1 s18_17_260 18 reps18_17 := by
    apply branch18_17_6
    unfold kids18_17_6
    exact List.forall_mem_cons.mpr ⟨end18_17_201,List.forall_mem_cons.mpr ⟨end18_17_202,List.forall_mem_cons.mpr ⟨end18_17_203,List.forall_mem_cons.mpr ⟨end18_17_204,List.forall_mem_cons.mpr ⟨end18_17_205,List.forall_mem_cons.mpr ⟨end18_17_206,List.forall_mem_cons.mpr ⟨end18_17_207,List.forall_mem_cons.mpr ⟨end18_17_208,List.forall_mem_cons.mpr ⟨end18_17_209,List.forall_mem_cons.mpr ⟨end18_17_210,List.forall_mem_cons.mpr ⟨end18_17_211,List.forall_mem_cons.mpr ⟨end18_17_212,List.forall_mem_cons.mpr ⟨end18_17_213,List.forall_mem_cons.mpr ⟨end18_17_214,List.forall_mem_cons.mpr ⟨end18_17_215,List.forall_mem_cons.mpr ⟨end18_17_216,List.forall_mem_cons.mpr ⟨end18_17_217,List.forall_mem_cons.mpr ⟨end18_17_218,List.forall_mem_cons.mpr ⟨end18_17_219,List.forall_mem_cons.mpr ⟨end18_17_220,List.forall_mem_cons.mpr ⟨end18_17_221,List.forall_mem_cons.mpr ⟨end18_17_222,List.forall_mem_cons.mpr ⟨end18_17_223,List.forall_mem_cons.mpr ⟨end18_17_224,List.forall_mem_cons.mpr ⟨end18_17_225,List.forall_mem_cons.mpr ⟨end18_17_226,List.forall_mem_cons.mpr ⟨end18_17_227,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_17_7 : Remainder graph18_17.1 s18_17_261 18 reps18_17 := by
    apply branch18_17_7
    unfold kids18_17_7
    exact List.forall_mem_cons.mpr ⟨end18_17_228,List.forall_mem_cons.mpr ⟨end18_17_229,List.forall_mem_cons.mpr ⟨end18_17_230,List.forall_mem_cons.mpr ⟨end18_17_231,List.forall_mem_cons.mpr ⟨end18_17_232,List.forall_mem_cons.mpr ⟨end18_17_233,List.forall_mem_cons.mpr ⟨end18_17_234,List.forall_mem_cons.mpr ⟨end18_17_235,List.forall_mem_cons.mpr ⟨end18_17_236,List.forall_mem_cons.mpr ⟨end18_17_237,List.forall_mem_cons.mpr ⟨end18_17_238,List.forall_mem_cons.mpr ⟨end18_17_239,List.forall_mem_cons.mpr ⟨end18_17_240,List.forall_mem_cons.mpr ⟨end18_17_241,List.forall_mem_cons.mpr ⟨end18_17_242,List.forall_mem_cons.mpr ⟨end18_17_243,List.forall_mem_cons.mpr ⟨end18_17_244,List.forall_mem_cons.mpr ⟨end18_17_245,List.forall_mem_cons.mpr ⟨end18_17_246,List.forall_mem_cons.mpr ⟨end18_17_247,List.forall_mem_cons.mpr ⟨end18_17_248,List.forall_mem_cons.mpr ⟨end18_17_249,List.forall_mem_cons.mpr ⟨end18_17_250,List.forall_mem_cons.mpr ⟨end18_17_251,List.forall_mem_cons.mpr ⟨end18_17_252,List.forall_mem_cons.mpr ⟨end18_17_253,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  private theorem joined18_17_8 : Remainder graph18_17.1 s18_17_262 18 reps18_17 := by
    apply branch18_17_8
    unfold kids18_17_8
    exact List.forall_mem_cons.mpr ⟨end18_17_0,List.forall_mem_cons.mpr ⟨end18_17_1,List.forall_mem_cons.mpr ⟨end18_17_2,List.forall_mem_cons.mpr ⟨end18_17_3,List.forall_mem_cons.mpr ⟨end18_17_4,List.forall_mem_cons.mpr ⟨end18_17_5,List.forall_mem_cons.mpr ⟨end18_17_6,List.forall_mem_cons.mpr ⟨end18_17_7,List.forall_mem_cons.mpr ⟨end18_17_8,List.forall_mem_cons.mpr ⟨joined18_17_0,List.forall_mem_cons.mpr ⟨joined18_17_1,List.forall_mem_cons.mpr ⟨joined18_17_2,List.forall_mem_cons.mpr ⟨joined18_17_3,List.forall_mem_cons.mpr ⟨end18_17_133,List.forall_mem_cons.mpr ⟨end18_17_134,List.forall_mem_cons.mpr ⟨joined18_17_4,List.forall_mem_cons.mpr ⟨joined18_17_5,List.forall_mem_cons.mpr ⟨end18_17_199,List.forall_mem_cons.mpr ⟨end18_17_200,List.forall_mem_cons.mpr ⟨joined18_17_6,List.forall_mem_cons.mpr ⟨joined18_17_7,(by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end
theorem checked18_17 : Pack.Checked graph18_17.1 18 reps18_17 :=
  Orchard.Stage.finish joined18_17_8
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases18_17 : List Nat := []
def set18_17_0 : List Pair := (Classify.Pack.Term.reps18_17.drop 0).zip [.s 0x12008210000091080203021000090400b600120004082a0104098000800016026f,.s 0x3030a030a0003021108230301002e0044096c004600e20498012408121100010e0109,.s 0x801030500064200000083050a0002009008e2008601240030012211100512214d,.a 0xb2456a042991658623848071372534f45100123512350 0x100040127 11 [0xae18086080620201e80000467a,0xae2007d0c0838401941000479b],.s 0x8000200100082020808a202020800000004e8001805000400010000b4009800180242,.s 0x800060014000a0200089300630000020a04e0015c09000104091204822128001a030d,.s 0x20000020100050003040300a100420320000003de020401e8010a00a6012809000525,.a 0xb2945a042691568614355807281347f42300123712370 0xc0040000 7 [0x12080650c090100941000467b,0x130802e080080000379a,0x9860320804a08048000048ab]]
def set18_17_8 : List Pair := (Classify.Pack.Term.reps18_17.drop 8).zip [.s 0x4200220203422710030201018340220048025a00d6000011cc0108008a01220946010a,.s 0x22002202030065100301030183113050500242009e011411ac010800ae000009040b03,.s 0x2b020009050041101302a100080300017a0114129420880116010e0002014c066a,.s 0x8000a000000040032062200a100120448021805de03000102010000a61100050c0507,.s 0x41010900014203001103310100400005181018000005d2008e002a002a000a0052000a,.s 0x90200050006000031058a0010002100030c490400000000ee0624090008080416,.s 0x120006110000540024020200a60216002100300418010000001048031500000030001c,.s 0x211000125004002022004000e00020001005b0201000110ac0930001100a40415]
def set18_17_16 : List Pair := (Classify.Pack.Term.reps18_17.drop 16).zip [.s 0x4000b041300020012088000a20106060004aa007609420808082c005000a8001a2425,.s 0x4000a0488044a100000a201a2080204000d04087005000810080018c200b0005e054e,.s 0x9031201e0080008800000042409800c8a00020092080801240992000200580867,.a 0xb2a45a074691625623757248380514f51300123412340 0x40040126 1 [0x20c0410141000368b,0x608080000289a],.s 0x30308030100100112088001010c1400b40860000201e405200012001200b801581103,.s 0x2001003100212021004200a100c2400080008020200020024001000b80818006b,.s 0x30100000200130100084200200a160450004200a602c405220116051800e8001c0124,.s 0x242121003830202088200010460008200880028100008080018058a00ea00420048]
def set18_17_24 : List Pair := (Classify.Pack.Term.reps18_17.drop 24).zip [.s 0x301080111004200000023010309420802082000b205e601300122005201120156314a,.s 0x10108031301a20a0300210001081000560800008404c20882002e005a00e200420021,.s 0x28000a100a020009a2100100120084080a01aa05000802080600820010005e0201,.s 0x20000300880a0a01011000001000840408000200020000082e18100018010c006a,.s 0x50112050300880809010200a30004020004780110001601e00830008a094a005c0169,.s 0x1000a001100020009006b010200100566111200960c0200d2003e050809d20002056a,.s 0x120018014b0802180a01020000000601e0003e11000810000a0912091001580300,.s 0x103000000004b0a0101030000001400440462010c009000c00106090a00c0014e0000]
def set18_17_32 : List Pair := (Classify.Pack.Term.reps18_17.drop 32).zip [.s 0x300420012002201030a0309000c060058048600400100001a0c00001001022107,.s 0x20212001000910a030200004000500aa400c00006090041820004030810f80104054c,.s 0x2000220203128200122a8209020c0a010401b204d03004052a010000180072010c0225,.s 0x41000b02030301021103b0000144220002003201ee05d00082001a410800da001c046b,.s 0x11000a0004021203020080062411000808050e00140022001400021082015c0248,.s 0x12000a000302120043000200261102090c0072000401aa0104050810400116026e,.s 0x2020302840043100001000183094002224042098c0044002e001c188a01f8014c2069,.s 0x80022000701040062122101210400010609f00c880310018c0808144200a8005a0622]
def set18_17_40 : List Pair := (Classify.Pack.Term.reps18_17.drop 40).zip [.s 0xa0a0002000008024802110302003000a04060000a0000040a0000000a00ca01560001,.s 0x60212050a0009004301810030011005120484080004c8100205100c2a01040548,.s 0xa0813025103841263042108a208420222004000ec0a0030ea000c14d008180800004f,.s 0x20232014100860800120101821046022441a2046401140820000600da08e2015c034f,.s 0x20200000600800a0001010122005000a241020948020000040012090800fa0110014f,.s 0x60200020001030022001400820030098e0300000000160082011001480202,.s 0x8090a00210181104b0380002003020106210201e4029410e2001c110804f2011c076f,.s 0x480802022342241042021000a212060206412808b402001042010e501804e0001e0102]
def set18_17_48 : List Pair := (Classify.Pack.Term.reps18_17.drop 48).zip [.s 0x302090103001100120981020301440c2404200012005000a8011800440858000a2022,.s 0x3020100820041120a01410103094805a600000198004001ba000418140052011e2004,.s 0x1090303000000100012000000240080008200020080008200100500088801000024,.a 0xb2a45a074691625623757248380415f41300123512350 0x60060126 11 [0xc5014201c10300000468b,0x850182018100c30340000589a],.s 0x5000905820103120801890363110001900810081a01da00b001040304008a001c264e,.s 0x2010a0011022300130242030204520c22011a00fc092400a8000c005401c801181249,.s 0x3030301020003001205210022038800b004cc0390008800180500001200100c0e,.s 0x20300000302030001001006010048002801580402000601ac0034050000c8010e0301]
def set18_17_56 : List Pair := (Classify.Pack.Term.reps18_17.drop 56).zip [.s 0x3030300030003030303030140000600b4025200d800d2018a012c0304000200020148,.a 0x35081120450487a4a26ba68b9f6750895b725b795b792 0xa0000123 1 [0x8c00d2807090052c030802d1c06050031801430009169,0xc80041c01060091401440040c00820007347],.s 0x2030200120011010000460143044c09600122028e0c0600aa003a034001d801040348,.s 0x2002200110312120300000102004001260136008018020088002e000401c00108036c,.s 0x121022000502a303211a01090200424084002e0ae6001408a0080e1190018001160003,.a 0x35081120450487a4a27ba68b98b597f75602596b596b2 0x4a0000123 463594 [0xd2619f0000049df9b780000c4f1fa9d00014def3c7700019589ca21b00177ae0eed68011391284c9900a3b9e0e6d6004fcb7554d9702005d03249580a82b1d3c09502c02b3f05b500885381c511300e19215a9748021c75055251018bbd892584007806d74f54f019a8e187fe38043b289bda4d008caba14a43000e4b330244b0011aee346628000fbd226bc90000902269020000027ecf9470019169,0x1702ab5800005e7d2e150000bed5d0550000fb4de1613000f15b85074800b34929a491006aa7277b540033edb94348f014faa9b211380716cc0eb88d0202b9dc83d3007a7b659680b01857bbddd72804011371778900897a39d352000eaf00c4a87001341f64db180012398ee1850000b15b769100000340d9f030014237,0x349865c00000d899dd600001b494f65400023b7812d400021fb89824c0018ef4623d2000e9d58d8044006fec503d50002c5c7467e3c00eadfb354ce004120fc7063400f20dd76acc002ee46b2be2c0078216f6cca000fa93b82c240019fb11fe480002108cf6c1c0001e45c8a46000011cfca8140000050dbc440014346],.s 0x220211002112002190080303000040082440000012000401ee01080080004a00020169,.a 0xb2945a072491567725344806181356f62300123512350 0x20080000 1 [0xc0000178b]]
def set18_17_64 : List Pair := (Classify.Pack.Term.reps18_17.drop 64).zip [.s 0x30003001200020942004305060934031201ea0594056200100300000200142006,.s 0x9000000080100208000004081110000000104100000001000100890a41001a014f,.s 0x10110031001c50a0001040021081802110050001002c306382039095902e808020513,.s 0x7012a0022030d060c002004a002c4020000710a3810c300312090115902e108100016,.s 0x1100d4120005c2100208060121109910240384083912210401447c09890950080a014f,.s 0x1000090a000581000609c0000400490421008124310000040902e90381111100160501,.s 0x600110490004b1008088200a110101400080504e402000008406409080ce9001c004c,.s 0x2000002550004120004820880100804440024003101000a010819148109b0000c0104]
def set18_17_72 : List Pair := (Classify.Pack.Term.reps18_17.drop 72).zip [.s 0x20207020400040006010201640084004401210070011110112219035900e900100410,.s 0x3000b0101000a030a01220105120900240480002102d2000914500050001801040702,.s 0x60000000a000a000c002c060402c9002800080a28030202010c0000000000040e0017,.s 0x900420042180610200044000120ac000c024112d0220300100c1405080040030c004b,.s 0xe0104090600440010046122ad0009021500110302100414cc0350011103120115,.a 0xb2a47a074891278805137263561534f52400142314230 0x120060000 16 [0x2d30c0be4100c6000da82000459b,0x2d2140d14402ca0c031c2000468b,0x991002e03000269a],.s 0x1105a0002008810502000a040009000419002408b0000c00810101415a081a,.s 0x400110011004100140985050201d0040100000011000504b801f60a810110408e0514]
def set18_17_80 : List Pair := (Classify.Pack.Term.reps18_17.drop 80).zip [.s 0x3000300000300030000000000000200500000000400c4000428280000000111000005,.s 0x30211004b000300220203080000060152009e040205da002e004808580008002c,.s 0x110023000200090813150001080c0001220848002004d800081112013809540933,.s 0x30090000003830800100100031000000210120032000409700118008a08400052016d,.s 0x181110200230300002207010044102400b0000c09a600220124050000ba0810101b,.s 0x40126041800091109088801e1040000060166092011500450011602c809d8011a0547,.s 0x40204020001000203001201e10600001400e201480000011a000403d8055a01160112,.a 0xb254aa082991658814377052462345f51300123412340 0x20020126 1 [0x80000167a]]
def set18_17_88 : List Pair := (Classify.Pack.Term.reps18_17.drop 88).zip [.s 0x300020a000a0003012a0103000a0024081201700500049a0004000a055a01560407,.s 0x4a2111004000120283080228060404002200be0006102004200010119a00180042,.a 0xb2945a082491658814366257470523f51300123412340 0x16000012b 361 [0xc40401100300026ab,0x1d184022ac3000278b,0x6246017a85019d44006603000479a],.a 0x34051120480578a8b5977b4a6b269af645024a594a592 0x220000123 1 [0x75c000211600052554007aa9400799d4c05422920295e3440e5cb10035fc93c076ab8e0028c53402797cc0084502c00cfc4a000a802400038480010169,0x2cf0000a038001184d0011943000b2c4b004ab028014a2c9003b10200067c47000640180002845000b237,0x18f00006138000a80d000a8d30006b40b002cd12800c618900237120003e4070003c1180001805000b368],.s 0x2000200020a0102020201290002000a0568098e00d405020082013400ca05d801460720,.s 0x2020a019103830811094100000914000408e00002008645a000320c8a00ea015a214e,.s 0xa00000321000009400000005000000808000409060430013005000002000e101a,.s 0xa0513038104110911048009120002080810be008605a80032000201920148214e]
def set18_17_96 : List Pair := (Classify.Pack.Term.reps18_17.drop 96).zip [.s 0x300000312032200120312052103060c66006000a60ae2010200360100000209020910,.s 0xa0003002102000951040300400546090a0090090404a2011e05080052090e157c,.s 0x2000002032000120811042202100404001200960a0205120124001000b808040160,.s 0x82031100a00921128205211424038208ca00200aa0109001000000000209060803,.s 0x3000811111004203031020060300000024080000160082018001280c0a004209560103,.s 0xa031101c109110820000000000982080800260082159000320c120002015a050a,.s 0x201000010002300120022030200400c0000d0001209200102000c050800ea01121179,.s 0xa001200810a120312060100360902080800a600021112002e0002000009400564]
def set18_17_104 : List Pair := (Classify.Pack.Term.reps18_17.drop 104).zip [.s 0x210031101c3090301030122030600440060003c02a0109801180950011a00060812,.s 0x1200030087040300000081080c090400700108000401a2051c008000021012036f,.s 0x2003002820302120010010901000e0882486600e6000201180524000801f800120168,.s 0x12000303470003000000210804090000f40108020601a00538004000020002034d,.s 0x20000020a000202100061000200420122000600f2050001020106050a00f80046131a,.s 0x28008212031010000201000004212009440008000401b00104000200100056026e,.s 0x200009120202021120002100060300000c014406060122013a000a09d200560302,.s 0x4050902281080080a10a31160000000040988010204060c3218200a8a00e801420146]
def set18_17_112 : List Pair := (Classify.Pack.Term.reps18_17.drop 112).zip [.s 0x302000200020001030002001000a0004a0012000200020036008a004a00420069,.s 0x242000a100a000a102302030012011600a000ba0500090201081190051a01060718,.s 0x90200000202000120000200020012001000b0050208020136000800c8001c026b,.s 0x24201411000020210080000101004420088010800060420012000da054800560044,.s 0x30a022211080200102312010032001005180020050408a40810000800c8001c036e,.s 0x60022049000000009088203a0144412240428000000000050080001000c8800040011,.s 0x22021200001200001200000024140008ea010208000000010400000c2800060006,.a 0xb2a45a084691526613858143770524f52300123412340 0x60020000 2 [0x104024101400183000467b,0x2410340000289b]]
def set18_17_120 : List Pair := (Classify.Pack.Term.reps18_17.drop 120).zip [.s 0x2000000000002020001010000000601c00082000000120100000a00d2014e0101,.s 0x200180042030008180003040000120830003c01000102000a090a05e00050031b,.s 0x40204020201000100020000e10206000600f801a201000100011e03d000a80116035b,.s 0x60002000b00860212088101a10c42002205c401e8020008440418011800e8001c0113,.s 0x20240221200010200100208032150008600020052088008020502008a00ea0058204f,.s 0x20048000a21031001005a0201240c04b0080a0044040618220020000a056a014a0007,.s 0x8a000a210a102b004b0203240c01b608080016040010800116000205380156024e,.s 0x202000200000b0000012b03010526002400c8012c04020804003c00d0052a0010046f]
def set18_17_128 : List Pair := (Classify.Pack.Term.reps18_17.drop 128).zip [.s 0x30100220020100a010901020028040c00200016011401240006111001ba011a0359,.s 0x50014001100420021042003e200000600000a00160a1401a411120c0a004208520102,.s 0xc6211105002200084200832114048040b0040809860420102024101110001e2448,.s 0x11000400430540020200410183011205140000043009d4002211060c0a00fa00500808,.s 0x21020000040212110101a206060300000201c812140024041a000800c8011c0249,.s 0x200000000020000010002000201020000007200040020010200080072011c0264,.a 0xb254aa082991658813477052362435f51400123412340 0x20020126 1 [0x80000167a],.s 0xa00000143010000221262000204060006081001ea00020102003c14420010015e012c]
def set18_17_136 : List Pair := (Classify.Pack.Term.reps18_17.drop 136).zip [.s 0x2008200120000220009030000001400a440f001020800050400062108007201080157,.s 0xa0006030605000040000100a3062000404150050000020086182a00020002005a016c,.s 0x6001400420102080003e30200031000300014000404280110090000920016043c,.a 0xb2645a082491527201351384684756f67300345734570 0x20020128 1 [0x80000169a,0xc100017ab],.s 0x20000022210020200100310030006008600b200e2010009020402008a00fa00480344,.s 0x201220260028008000002010010060022413000ea01020006002818ca00ea01580328,.s 0x2000220100100a000001031108040c0008010e0104092e0010000805f8010a076d,.s 0x4800000005420340410001008211040200410a0048000400e8080a00000082011a0526]
def set18_17_144 : List Pair := (Classify.Pack.Term.reps18_17.drop 144).zip [.s 0x90321032b1003004001230142020005164024003414e009b00008020008d00018002f,.s 0x280042018200220800006308001106100440b800a20c80000201040c80005008022045,.s 0x3000200110a1100100242030200420822041a00fe090001b000080514018a0012061f,.s 0xa00120012004b00210a220300002e1132001200e405080512011a0000040000020422,.a 0xb2546a0824915272013668175f1340837450354735470 0xc0000000 6 [0x3a0810c0000269a,0x54080c4000027ab,0x3c40210406a0406e180180000589b],.s 0x2100000009030a0033170000240500000008021418009a05120000050200020209,.s 0x22000a01a311810811034309030900100808f2001800a440a001100c80094209062045,.s 0x2200180181118108110141000009001008006a000a008641a000300c94090000002141]
def set18_17_152 : List Pair := (Classify.Pack.Term.reps18_17.drop 152).zip [.a 0xb264aa08299185683746f613070425451230123512350 0xa0040128 42 [0x90808c1000258b,0x8040080000279b],.s 0x120000029302d1080100400a0008280c101110000c000440b801040c80018a0806026f,.s 0x14000a048102920811092308e202100c0011080012060445b200120a80005a190a0362,.s 0x2202000300014001101aa200000418118000e2000a0086052200360c94098800000565,.s 0x12000000c008120aa0000204120002090800d60004152200020c8000020112036f,.s 0x30012001200c109000a0000000018000009c8000400c4143201060800000000040223,.a 0x35061120450478a8b456f46a0a27b9795b625b695b692 0x20060000 4 [0xc00001189],.a 0xb254aa082991856834577042361324f45100123512350 0x60060128 5 [0x104028300c2000367a,0x10100c0000268b,0x2410140000279b]]
def set18_17_160 : List Pair := (Classify.Pack.Term.reps18_17.drop 160).zip [.a 0xb2946a0824918578346770423f4510613250123512350 0x100000129 33 [0x383801a1806b8a053c40064180d20800b0200a40000858b,0x74400ac181760803b0203a40000569a,0x7040006180b9080308201f8000057ab],.s 0x20000000111100120201000900000c000000000006012a00340000089000020500,.s 0x605030028100a020012831263001800aa0072015c0006012018220384090001120111,.s 0x220103024a0200020a00c10202100814aa00fa019c00060120002200d0095001120141,.s 0x300000000024b08020003020200420020001000d6000405a40104091400100114013f,.s 0x1040046200005810a01010103e321180b8210ba004203d04182100a005000d00418210c,.s 0x8011600400000021200e0016200120390111000800654002000000cc0004800080623,.s 0x3001202110051000109020200002a091811d0004c00c404ae00060904018a000e067a]
def set18_17_168 : List Pair := (Classify.Pack.Term.reps18_17.drop 168).zip [.a 0xb2948a082491658813677042362534f45100123512350 0x40060000 1 [0x418104000257b,0x60808000026ab,0x410083000279a],.s 0x21000000111101000500830a000008000001021110008a021e000001020014042b,.s 0x1050246004200810a000241006111280aca01f000420092000610221450001201162202,.s 0x60004001405000001080302e10000030800680112090004c01902000400980512064e,.s 0x280903004100010001006102001100112000080002008610e80024050401960002245e,.s 0x2200220063004612030803020300184162006a01ca000010ca04000902090605440455,.s 0x40202000200840a00000002a308000048005a011a03000102010000d00910050a0340,.s 0x12004204420005020002021282112800aa00d8015811800102100011840000000a2311]
def set18_17_176 : List Pair := (Classify.Pack.Term.reps18_17.drop 176).zip [.s 0x402200008008600021a0200a1080a1140002a00ca03020802042200d60586004a066f,.s 0x28803110002201002c30a0300480020001a001a090611220426218001840008035e,.s 0x120000020500000001100000200018000001001100004004060104001600080258,.s 0xa0312001b0001004100431a00050000601072018c091208d205300100009605040a13,.s 0x9300000380080110000006100a1002000000d900000899050400880a41018e0003,.s 0x4a210000c40a1402810006408428120c8000b909051221241c0000109940060101,.s 0x210005031105a0090512000020089a0021128204210a81109008fc000000010906101b,.s 0x600000011002302000c0101840112002000210010090504a0040c00090048099e0505]
def set18_17_184 : List Pair := (Classify.Pack.Term.reps18_17.drop 184).zip [.s 0x11000505870405000000840092080909000801000502a100f8008100010112010d,.s 0x22000000025008100111084010001480c000042082510000099010c0a5901494014031b,.s 0xa0808000d008202440090010208480c0a00220ae101000001001c0a59004849180215,.s 0x2100840009000800840004048a14001003002801000604496400000520414e011c,.s 0x12002200200000200000100100601080022104000b1010502302104005900e9001a000c,.s 0x300030300012000a00002010004100002001500c000150c0c0481000140940119,.s 0x3000300030001020001020102000200100094001000940c0c00090051099c0914,.s 0x200010001030003001003010502010a00020481009502950085442400d1001001dc010d]
def set18_17_192 : List Pair := (Classify.Pack.Term.reps18_17.drop 192).zip [.a 0xb2647a08279125681634f6730f7051514230132413240 0x20830000 2 [0x81040146a,0x8206042c007040c0000558b,0x2041810002789],.s 0x1100210018114200100a04010008400203480100411414041500d80009004004de020a,.s 0x3000000810003010110000102080410080340021000940295141400880040018e031c,.a 0xb254aa082691256681348354770523f51400132413240 0x1c0020000 693 [0x13d828042603010dd8403949040ab50200b76c0000667b,0x3692080137c080450c0000379a,0x4f70c055aa1005cbc1000389b],.s 0x300030003030000040306015002000028021802900214141400110001114e0609,.s 0x40000a0000210100100080000010020420000202940101000100242118117004dc0018,.s 0x32801030002020011100104100a000200200259129002050c1800090068089e070d,.s 0x3000000810003010110000006001010080042001402900a8814140088014100880303]
def set18_17_200 : List Pair := (Classify.Pack.Term.reps18_17.drop 200).zip [.s 0x30811000300210020014201000200080000100010089c141406110888005e0515,.s 0x303140003000409100086014a0620002000150990041014140300040109dc010c,.s 0x4200841103000800840006019a140002000219100500050c2400000509404e0103,.s 0x327002211030200010502020192103000100214118502850c24000900d1081e0016,.s 0x20102000300010208018102040108040002d1000004810294180c009900e9445a0018,.s 0x42020011030200020501420008020a00a00259100400150c24128803594544081d,.s 0x200c0210a21012210204401400106020a008902450204000918ac2218117940c60709,.s 0x110028010300400001111011040004000141010809028112480cd80800002900cc071f]
def set18_17_208 : List Pair := (Classify.Pack.Term.reps18_17.drop 208).zip [.s 0x20200c301011220100001450844000a1102124202e008810898001006d4001009ac001c,.s 0x3000904090104020800e401820004002000a10a0000d80418410a0181088801a80213,.s 0x22020c00041000040804a6000c000212020ce00200020000000011008800bc0602,.s 0x9004d00a512a10a1105200040089a1821028304400c0540a920fa0a050840293e000b,.s 0x104000903140c40021000220980013209200083005906a00419026a008101802996161c,.a 0xb2948a082491856835677042361234f45100132513250 0x160020000 43 [0x32c5001c04003b430020820047c1000557b,0x97c4007643013dc20063c10079c000056ab,0x328600e085014304021f83012f0200ab81000679a],.a 0xb2948a082491857835677042361234f45100132513250 0x200a0000 1 [0x80000156b,0xc2000169a],.s 0x90128002011a00042080609000c0408010401182102190178000508192096000a]
def set18_17_216 : List Pair := (Classify.Pack.Term.reps18_17.drop 216).zip [.a 0xb294aa082791578814367043561245f42300132513250 0x100060000 34 [0x1880000158b,0x1c0201640000267b,0x380405d41000269a],.s 0x90005040800080062018a010a0001000100190400010503f80005058903b0060a,.s 0x5022090005211100440900019405000861000118810305227c2105001100020402,.s 0x120092220000004049100210060402000200a304f01000030041042100008902b8010e,.s 0x9300002105100800471806049424050000041014110090008000000408020a000c,.s 0x300010304000103020084014602260200009101d0001410140214038810b40101,.s 0x30001000001120280000201000412000200d504800015080c009500010034021a,.s 0x30001000400030100000400040028040000400290080c0100000101be030f]
def set18_17_224 : List Pair := (Classify.Pack.Term.reps18_17.drop 224).zip [.s 0x82000300010209018202020008240202d000d506840144080c2011001902b2021a,.s 0xa0195038108140944000044910911000008080082003124a10c80000100020559,.s 0xa0515038104140910048004880911000108080082023024a8000102910016055f,.s 0x9000000080080010020004100910000000084100000001000100890a41001a0157,.a 0xb2a48a08469182683756f613070524512340142314230 0x40020000 6 [0x808080000259b,0x810081000267b,0x608080000279a],.s 0x80018000100c10a0001a0020510090421050018200003002800bd090902f9080a0507,.s 0x8001800010060001200b0052100080700000518200a21000100b8090902e00800000d,.s 0x2002800430304050a018204a40001101400b10830038100182224110800e800181343]
def set18_17_232 : List Pair := (Classify.Pack.Term.reps18_17.drop 232).zip [.s 0x208000b000c060a013400a40a0100140024084002000019000400510009011a0345,.s 0x20140020a03040108010a0421000521110105089022820438068c009802e800040752,.s 0x462100050100000006028100042105000000b90082122100980000109904060101,.s 0x1000046000920010304010c04050085211101b0080000d1120900b1004012b800080657,.s 0x1100c0121200e208001222042008011024128110910a0000104c610c81001108140106,.s 0x200050010052006000900016500090021022104090900041802fd000001b808060502,.s 0x200020011004009040800010502400005080502f50000000804e80a0801f80004045e,.s 0x200021020900800a121144010500040005108540280100020100fd0c0903f900180513]
def set18_17_240 : List Pair := (Classify.Pack.Term.reps18_17.drop 240).zip [.s 0x20200021001420306000001010208002d002400f009000211241809d8034901180902,.s 0x40021004c000c010a010408cc100904000221010008040865110803e90116024b,.s 0x1012000111100020a00440105020010290c84020901930204007805d90051000a015d,.s 0x61106001200400400020601e4000001040828003900110208305003002098001a010a,.s 0x300030300012200a00001000104140004001c00c0001c0c0c04810100001c1101,.s 0x40104000500010608028201e40010040c0445000000920010000c008900e800140047,.s 0x18200090009200a00e40304060004200000429801920011000c21910000040c0040,.s 0x4050002000001011200a202600001040001010098008110150024068900f9081e1145]
def set18_17_248 : List Pair := (Classify.Pack.Term.reps18_17.drop 248).zip [.s 0x4000a050000010300008602600208042800840828008112100024030803f10918114e,.s 0x10120001811000212000202000009140909840a1d00810004007800c80350090a0154,.s 0x101020200000300060114040500890508030000990081021d147400d80350020c0405,.s 0x4202001103020001460001000d040800a00251120202150c2414890351011c0845,.a 0xb254aa082691258813466157370524f53400142314230 0xa0040000 30 [0x3c0000169b,0x702013040a40000378b,0x440000179a],.s 0x41122100c508220aa0030018110424188000190000209904060c81060028150101,.s 0x1200000020004100120382050000050c04001000300000021900040900000008b40500,.s 0x6002000a40a000204036110140010002000280a00021104020300060800bd000a]
def set18_17_256 : List Pair := (Classify.Pack.Term.reps18_17.drop 256).zip [.s 0xa002400450008000601a4010000d414040010123000000218010011000a0800bd0209,.s 0x2200400008000a0022040000041410000400280000020000021100000902b50001,.s 0x1021002110249000a0800040400100004001500e802c81021000401d2004804b80003,.a 0xb2745a082491526250315637881634f67400143714370 0x100040258 1 [0x1544016618044080860201b00000579a,0x158401bc1000289b],.s 0x2011a02000240091108220000004300241293015301030000305c0ad2005908000105,.s 0x18000a0988182400c01856002430a20006182203c22000000900240900030001150000,.s 0x10004204030003000e1184010502c80404112500f411090188010a1280020502a80259,.s 0x3001000110149000a03060100041100290c24002003d01121000801000001027d0305]
def set18_17_264 : List Pair := (Classify.Pack.Term.reps18_17.drop 264).zip [.a 0xb2547a082491526270317368581634f64500143514350 0xc0020149 2 [0xc08064080d0000036ab,0x20401606060080c0080800000579a,0x80c038100601000389b]]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_17_0 : good 18 openCases18_17 set18_17_0 = true := by decide +kernel
  private theorem pass18_17_8 : good 18 openCases18_17 set18_17_8 = true := by decide +kernel
  private theorem pass18_17_16 : good 18 openCases18_17 set18_17_16 = true := by decide +kernel
  private theorem pass18_17_24 : good 18 openCases18_17 set18_17_24 = true := by decide +kernel
  private theorem pass18_17_32 : good 18 openCases18_17 set18_17_32 = true := by decide +kernel
  private theorem pass18_17_40 : good 18 openCases18_17 set18_17_40 = true := by decide +kernel
  private theorem pass18_17_48 : good 18 openCases18_17 set18_17_48 = true := by decide +kernel
  private theorem pass18_17_56 : good 18 openCases18_17 set18_17_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_17_64 : good 18 openCases18_17 set18_17_64 = true := by decide +kernel
  private theorem pass18_17_72 : good 18 openCases18_17 set18_17_72 = true := by decide +kernel
  private theorem pass18_17_80 : good 18 openCases18_17 set18_17_80 = true := by decide +kernel
  private theorem pass18_17_88 : good 18 openCases18_17 set18_17_88 = true := by decide +kernel
  private theorem pass18_17_96 : good 18 openCases18_17 set18_17_96 = true := by decide +kernel
  private theorem pass18_17_104 : good 18 openCases18_17 set18_17_104 = true := by decide +kernel
  private theorem pass18_17_112 : good 18 openCases18_17 set18_17_112 = true := by decide +kernel
  private theorem pass18_17_120 : good 18 openCases18_17 set18_17_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_17_128 : good 18 openCases18_17 set18_17_128 = true := by decide +kernel
  private theorem pass18_17_136 : good 18 openCases18_17 set18_17_136 = true := by decide +kernel
  private theorem pass18_17_144 : good 18 openCases18_17 set18_17_144 = true := by decide +kernel
  private theorem pass18_17_152 : good 18 openCases18_17 set18_17_152 = true := by decide +kernel
  private theorem pass18_17_160 : good 18 openCases18_17 set18_17_160 = true := by decide +kernel
  private theorem pass18_17_168 : good 18 openCases18_17 set18_17_168 = true := by decide +kernel
  private theorem pass18_17_176 : good 18 openCases18_17 set18_17_176 = true := by decide +kernel
  private theorem pass18_17_184 : good 18 openCases18_17 set18_17_184 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_17_192 : good 18 openCases18_17 set18_17_192 = true := by decide +kernel
  private theorem pass18_17_200 : good 18 openCases18_17 set18_17_200 = true := by decide +kernel
  private theorem pass18_17_208 : good 18 openCases18_17 set18_17_208 = true := by decide +kernel
  private theorem pass18_17_216 : good 18 openCases18_17 set18_17_216 = true := by decide +kernel
  private theorem pass18_17_224 : good 18 openCases18_17 set18_17_224 = true := by decide +kernel
  private theorem pass18_17_232 : good 18 openCases18_17 set18_17_232 = true := by decide +kernel
  private theorem pass18_17_240 : good 18 openCases18_17 set18_17_240 = true := by decide +kernel
  private theorem pass18_17_248 : good 18 openCases18_17 set18_17_248 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_17_256 : good 18 openCases18_17 set18_17_256 = true := by decide +kernel
  private theorem pass18_17_264 : good 18 openCases18_17 set18_17_264 = true := by decide +kernel
end
def table18_17 := set18_17_0 ++ set18_17_8 ++ set18_17_16 ++ set18_17_24 ++ set18_17_32 ++ set18_17_40 ++ set18_17_48 ++ set18_17_56 ++ set18_17_64 ++ set18_17_72 ++ set18_17_80 ++ set18_17_88 ++ set18_17_96 ++ set18_17_104 ++ set18_17_112 ++ set18_17_120 ++ set18_17_128 ++ set18_17_136 ++ set18_17_144 ++ set18_17_152 ++ set18_17_160 ++ set18_17_168 ++ set18_17_176 ++ set18_17_184 ++ set18_17_192 ++ set18_17_200 ++ set18_17_208 ++ set18_17_216 ++ set18_17_224 ++ set18_17_232 ++ set18_17_240 ++ set18_17_248 ++ set18_17_256 ++ set18_17_264
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_17 : Eliminate 18 Classify.Pack.Term.reps18_17 openCases18_17 := by
  exact Audit.Short.finish table18_17 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_17_0 pass18_17_8) pass18_17_16) pass18_17_24) pass18_17_32) pass18_17_40) pass18_17_48) pass18_17_56) pass18_17_64) pass18_17_72) pass18_17_80) pass18_17_88) pass18_17_96) pass18_17_104) pass18_17_112) pass18_17_120) pass18_17_128) pass18_17_136) pass18_17_144) pass18_17_152) pass18_17_160) pass18_17_168) pass18_17_176) pass18_17_184) pass18_17_192) pass18_17_200) pass18_17_208) pass18_17_216) pass18_17_224) pass18_17_232) pass18_17_240) pass18_17_248) pass18_17_256) pass18_17_264) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_17 : List Nat := []
theorem final18_17 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_17 retained18_17 :=
  finish18 _ _ _ screened18_17 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_70 : Certificate := ([(0,8),(0,10),(0,11),(1,9),(1,10),(1,11),(2,9),(3,9),(4,10),(5,11),(6,11),(7,11)],[0,1,4,8,9,10,11,2,3,5,6,7],1563684,12)
end Orchard.Orbit
namespace Orchard.Stage
def s18_70_0 : List Triple := Classify.Keys.row 6 0x2ab38b49b07959a689
def s18_70_1 : List Triple := Classify.Keys.row 6 0x2ab38b49b07956989a
def s18_70_2 : List Triple := Classify.Keys.row 6 0x2ab34b89b07946959a
def s18_70_3 : List Triple := Classify.Keys.row 6 0x2ab34b89b04959a679
def s18_70_4 : List Triple := Classify.Keys.row 6 0x28b34b9ab079489569
def s18_70_5 : List Triple := Classify.Keys.row 6 0x28b34b9ab079469589
def s18_70_6 : List Triple := Classify.Keys.row 6 0x28b34b9ab049589679
def s18_70_7 : List Triple := Classify.Keys.row 6 0x23b49b8ab07959a689
def s18_70_8 : List Triple := Classify.Keys.row 6 0x23b48b9ab079469589
def s18_70_9 : List Triple := Classify.Keys.row 6 0x23b48b9ab049589679
def s18_70_10 : List Triple := Classify.Keys.row 3 0x2ab38b49b
def s18_70_11 : List Triple := Classify.Keys.row 3 0x2ab34b89b
def s18_70_12 : List Triple := Classify.Keys.row 3 0x28b34b9ab
def s18_70_13 : List Triple := Classify.Keys.row 3 0x23b49b8ab
def s18_70_14 : List Triple := Classify.Keys.row 3 0x23b48b9ab
def s18_70_15 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_70_0 : List (List Triple) := [s18_70_0,s18_70_1]
private def maps18_70_0 : List Nat := [946150566359798206739692466208769,946149405791011376695427050242048,946150566359798206739692466208768,946150711430896560499574297591809,946149478326560553577300701216768,946150711430896560499574297591808,946151799464134213669697003716609,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_70_1 : List (List Triple) := [s18_70_2,s18_70_3]
private def maps18_70_1 : List Nat := [946149478326560553577300701216769,946151799464134213669697003716609,946150711430896560499574297591809,946149405791011376695427050242048,946150566359798206739692466208768,946149478326560553577300701216768,946150711430896560499574297591808,946151799464134213669697003716608,946151871999683390547705184124928]
def kids18_70_2 : List (List Triple) := [s18_70_4,s18_70_5,s18_70_6]
private def maps18_70_2 : List Nat := [946149478326560553577300701216770,946151799464134213669697003716610,946150711430896560499574297591810,946149405791011376695427050242049,946150566359798206739692466208769,946150566359798206739692466208768,946149478326560553577300701216769,946150711430896560499574297591809,946150711430896560499574297591808,946151799464134213669697003716609,946151871999683390547705184124929,946151799464134213669697003716608]
def kids18_70_3 : List (List Triple) := [s18_70_7]
private def maps18_70_3 : List Nat := [946149405791011376695427050242048,946150566359798206739692466208768,946149478326560553577300701216768,946150711430896560499574297591808,946151799464134213669697003716608,946151871981974516236943951659008]
def kids18_70_4 : List (List Triple) := [s18_70_8,s18_70_9]
private def maps18_70_4 : List Nat := [946149478326560553577300701216769,946151799464134213669697003716609,946150711413187686188813065125889,946149405791011376695427050242048,946150566359798206739692466208768,946149478326560553577300701216768,946150711430896560499574297591808,946151799464134213669697003716608,946151871981974516236943951659008]
def kids18_70_5 : List (List Triple) := [s18_70_10,s18_70_11,s18_70_12,s18_70_13,s18_70_14]
private def maps18_70_5 : List Nat := [946149405773302502384665817776132,946149405773302502384665817776131,946151871981974516236943951659010,946151871981974516236943951659009,946149405791011376695427050242050,946151871981974516236943951659008,946149405791011376695427050242049,946149405791011376695427050242048]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_70_0 : allSteps graph18_70.1 kids18_70_0 (starPaths graph18_70.1 s18_70_10 0xba8765432109 8) maps18_70_0 = true := by decide +kernel
  theorem branch18_70_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_70_0, Remainder graph18_70.1 B m keys) :
      Remainder graph18_70.1 s18_70_10 m keys :=
    reduce 0xba8765432109 8 maps18_70_0 pass18_70_0 h
  private theorem pass18_70_1 : allSteps graph18_70.1 kids18_70_1 (starPaths graph18_70.1 s18_70_11 0xba8765432109 8) maps18_70_1 = true := by decide +kernel
  theorem branch18_70_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_70_1, Remainder graph18_70.1 B m keys) :
      Remainder graph18_70.1 s18_70_11 m keys :=
    reduce 0xba8765432109 8 maps18_70_1 pass18_70_1 h
  private theorem pass18_70_2 : allSteps graph18_70.1 kids18_70_2 (starPaths graph18_70.1 s18_70_12 0xba8765432109 8) maps18_70_2 = true := by decide +kernel
  theorem branch18_70_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_70_2, Remainder graph18_70.1 B m keys) :
      Remainder graph18_70.1 s18_70_12 m keys :=
    reduce 0xba8765432109 8 maps18_70_2 pass18_70_2 h
  private theorem pass18_70_3 : allSteps graph18_70.1 kids18_70_3 (starPaths graph18_70.1 s18_70_13 0xba8765432109 8) maps18_70_3 = true := by decide +kernel
  theorem branch18_70_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_70_3, Remainder graph18_70.1 B m keys) :
      Remainder graph18_70.1 s18_70_13 m keys :=
    reduce 0xba8765432109 8 maps18_70_3 pass18_70_3 h
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_70_4 : allSteps graph18_70.1 kids18_70_4 (starPaths graph18_70.1 s18_70_14 0xba8765432109 8) maps18_70_4 = true := by decide +kernel
  theorem branch18_70_4 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_70_4, Remainder graph18_70.1 B m keys) :
      Remainder graph18_70.1 s18_70_14 m keys :=
    reduce 0xba8765432109 8 maps18_70_4 pass18_70_4 h
  private theorem pass18_70_5 : allSteps graph18_70.1 kids18_70_5 (starPaths graph18_70.1 s18_70_15 0xa9876543210b 6) maps18_70_5 = true := by decide +kernel
  theorem branch18_70_5 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_70_5, Remainder graph18_70.1 B m keys) :
      Remainder graph18_70.1 s18_70_15 m keys :=
    reduce 0xa9876543210b 6 maps18_70_5 pass18_70_5 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_70 : List Nat := [0x8ab69a58949b45737a36826725a24823b178146135079056034012,0x8ab69a58949b45737a36827825a24623b167148135079056034012,0x8ab69a58956749b37a34826825a24723b178145136079046035012,0x8ab69a58949b45737a36826725a24823b178156134079046035012,0x8ab69a58956749b46837a34527825a23b147138126079036024015,0x8ab69a58956749b47837a34526825a23b146138127079036024015,0x8ab69a67858949b45635a34727a24823b157138126079036025014,0x8ab69a58949b46845737835a27a25623b167134128079036024015,0x8ab69a67858949b45735a34827a25623b146137128079036024015,0x8ab68959a56749b37a34826a25824723b178145136079046035012,0x8ab68959a56749b37a34827826a24523b158147136079046035012,0x8ab68959a56749b47837a34526a25823b146138127079036024015,0x8ab68959a49b47845637a35826a25723b167134128079036024015,0x8ab68959a57849b46737a34526a24823b156138127079036025014,0x8ab68959a49b45737836a27a25824623b167148135079056034012,0x8ab68959a49b47836a35727a25824623b167145138079056034012,0x8ab68959a49b45737836a27a25624823b167158134079046035012,0x8ab68959a57849b36a34727a25624823b167145138079046035012,0x89a67a57856949b3ab36834528b25a247148137126079046023015,0x89a67a56949b4684573ab35828b25a237178134126079036024015,0x89a67a57856949b4683ab34528b25a237147138126079036024015,0x89a67a56949b4583ab37828b25a247236168157134079046035012,0x89a67a57856949b3ab34828b25a247236168145137079046035012,0x78a69a58949b4683ab35728b25a247236167145138079056034012,0x78a69a58956749b4683ab34528b25a237147138126079036024015,0x78a69a58949b4573ab36828b25a246237167148135079056034012,0x78a69a58949b4573ab36828b26725a234156148137079046035012,0x78a69a58956749b3ab36834528b25a247148137126079046023015,0x78a69a58956749b3ab34828b25a247236168145137079046035012,0x78a69a58949b4573ab35634828b26725a168137124079046023015,0x78a69a58949b4563ab35734828b26725a168147123079036024015,0x89a57a56949b4674583ab37828b26a235168134127079036024015,0x89a67857a56949b4583ab34728b26a235146138127079036024015,0x89a57a56949b4783ab36828b26a245237167158134079046035012,0x89a67857a56949b3ab34828b26a245237158147136079046035012,0x78a68959a49b4583ab36728b26a257234156147138079046035012,0x78a68959a49b4583ab35734628b26a247167138125079056023014,0x78a68959a49b4674583ab35728b26a234156138127079036025014,0x78a68959a49b4583ab35634728b26a257167138124079046023015,0x78a68959a56749b4583ab34728b26a235146138127079036024015,0x78a68959a49b4563ab35834728b26a257167148123079036024015,0x78a68959a56749b3ab34828b26a245237158147136079046035012,0x89a67a56949b45838b35a3472ab268257178136124079046023015,0x89a67a56949b45838b35a3472ab268257178146123079036024015,0x89a67a56949b46845738b35a2ab258237178134126079036024015,0x89a67a56949b45838b35a3472ab278246168157123079036025014,0x89a67a56949b46845738b35a2ab278234158137126079036025014,0x78a69a58949b46845738b35a2ab256237167134128079036024015,0x78a69a58949b45638b35a3472ab268257167148123079036024015,0x78a69a58949b46738b35a2ab257248236168145137079056034012,0x78a69a58949b45738b35a3462ab267248168137125079056023014,0x78a69a58949b45638b35a3472ab267248168157123079036025014,0x89a57a56949b47838b36a2ab268245237167158134079046035012,0x89a57a56949b47838b36a2ab267258234168145137079046035012,0x89a57a56949b47838b36a3452ab267258168137124079046023015,0x89a67857a56949b38b36a3452ab258247148137126079046023015,0x78a68959a49b45738b36a2ab258246237167148135079056034012,0x78a68959a49b45738b36a2ab267258234156148137079046035012,0x78a68959a56749b38b36a3452ab258247148137126079046023015,0x78a68959a49b45738b36a2ab256248237167158134079046035012,0x89b68a67959a4573ab35634827a25824b178146123049037026015,0x89b67a59a5684784693ab34528a24b237157138126079036025014,0x89b68a59a5674784693ab34527a24b238158137126079036025014,0x89b67a59a4784693ab35828a25724b236168145137079056034012,0x89b68a59a4784693ab35727a25824b236167145138079056034012,0x89b67a59a4694583ab37828a25724b236168147135079056034012,0x89b78a59a4694583ab36726a25724b238168147135079056034012,0x89b68a59a4694573ab37827a25824b236167148135079056034012,0x89b78a59a4694573ab36826a25824b237167148135079056034012,0x89b78a69a5794563ab34826825a24b237158147136067049035012,0x89b69a58a5794683ab34727a25624b238178145136067049035012,0x89b69a57a4784593ab35834628a26724b168137125079056023014,0x89b69a58a4784593ab35734627a26824b167138125079056023014,0x89b69a58a4784593ab36727a25624b238168157134079046035012,0x89b69a57a4784593ab36828a25624b237167158134079046035012,0x89b69a67857a4593ab34828a25624b237158147136079046035012,0x89b78a69a5674593ab34826825a24b237158147136079046035012,0x89b69a67858a4593ab34727a25624b238157148136079046035012,0x89b78a69a5684593ab34726725a24b238157148136079046035012,0x89b79a68a5694583ab35734627825a24b147138126067049023015,0x89b79a68a5694583ab34727825a24b236157146138067049035012,0x89b79a58a5694683ab34726a25724b238178145136067049035012,0x89b78a67959a56845736a34b2ab248235146138127049037026015,0x89b67a59a46945838a35734b2ab268247178136125079056023014,0x89b78a59a46945836a35734b2ab268247167138125079056023014,0x89b68a59a46945737a35834b2ab267248178136125079056023014,0x89b78a59a46945736a35834b2ab267248168137125079056023014,0x89b67a59a46945838a35734b2ab268247178156123079036025014,0x89b68a59a56746945837a34b2ab247238178135126079036025014,0x89b68a59a46945737a35834b2ab267248178156123079036025014,0x89b67a59a56846945738a34b2ab248237178135126079036025014,0x89b67a59a46945838a35734b2ab278256168147123079036024015,0x89b68a59a56746945837a34b2ab278235147138126079036024015,0x89b68a59a46945737a35834b2ab278256167148123079036024015,0x89b67a59a56846945738a34b2ab278235148137126079036024015,0x89b78a69a57945636835a34b2ab258247148137126067049023015,0x89b78a69a57945636835a34b2ab258247167148123049037026015,0x89b78a69a57956846735a34b2ab245238148136127049037026015,0x89b69a58a57946837a34b2ab256247238178145136067049035012,0x89b69a58a57946837a35634b2ab278245147138126067049023015,0x89b69a57a56846745938a34b2ab248237178135126079036025014,0x89b78a69a56846745935a34b2ab248237157138126079036025014,0x89b69a58a56746845937a34b2ab247238178135126079036025014,0x89b78a69a56746845935a34b2ab247238158137126079036025014,0x89b69a57a56846745938a34b2ab278235148137126079036024015,0x89b78a69a56846745935a34b2ab257238148137126079036024015,0x89b69a57a56847845938a34b2ab267235146137128079036024015,0x89b69a58a56746845937a34b2ab278235147138126079036024015,0x89b78a69a56746845935a34b2ab258237147138126079036024015,0x89b69a58a56747845937a34b2ab268235146138127079036024015,0x89b69a67857a45938a34b2ab256248237158147136079046035012,0x89b69a67858a45937a34b2ab257248236156147138079046035012,0x89b69a67858a45937a34b2ab256247238157148136079046035012,0x89b69a67857a45938a34b2ab258247236156148137079046035012,0x89b69a57a47845938a35634b2ab267258168137124079046023015,0x89b69a67857a45938a35634b2ab258247148137126079046023015,0x89b78a69a56745936835a34b2ab258247148137126079046023015,0x89b69a58a47845937a35634b2ab268257167138124079046023015,0x89b69a67858a45937a35634b2ab257248147138126079046023015,0x89b78a69a56845936735a34b2ab257248147138126079046023015,0x89b79a68a56946745835a34b2ab257238178136124049037026015,0x89b79a68a57856946735a34b2ab245238148136127049037026015,0x89b79a58a56946845736a34b2ab278235167138124049037026015,0x89b79a67858a56945736a34b2ab248235146138127049037026015,0x89b79a58a56947836a34b2ab268245237157146138067049035012,0x89b79a58a56946836a35734b2ab278245147138126067049023015,0x9ab78a58948b46936a35726825a24723b167145138079056034012,0x9ab58957a48b46937836a28a26724523b168147135079056034012,0x9ab58957a48b46938a36727826a24523b168147135079056034012,0x9ab67a58948b46945737835a28a25623b168134127079036024015,0x9ab68a58948b46945737835a27a25623b167134128079036024015,0x9ab67858956a48b46937a34528a25723b147138126079036024015,0x9ab68a58956748b46937a34527825a23b147138126079036024015,0x9ab67858956a48b46937a34528a24723b157138126079036025014,0x9ab68957956a48b38a34727a25824623b178145136067049035012,0x9ab68957956a48b46738a34527a25823b178136124049037026015,0x9ab68957a48b45938a36726a25824723b178146135079056034012,0x9ab68957a48b45938a36726a25824723b178156134079046035012,0x9ab68957a48b45937836a28a25624723b167158134079046035012,0x9ab68956a48b46745937a35828a25723b178134126079036024015,0x9ab68956a48b46745938a35727a25823b178134126079036024015,0x9ab68967a57848b45935a34728a25623b146138127079036024015,0x9ab78a68956748b45935a34726a25823b146138127079036024015,0x9ab68967a57848b45935a34728a24623b156138127079036025014,0x9ab78958a56948b36a34727a26824523b157146138067049035012,0x9ab78968a56948b45735a34627a25823b167138124049037026015,0x9ab68967a58a45938b34727825624b23a157148136079046035012,0x9ab78a68956a45938b34726725824b23a157148136079046035012,0x9ab68956a47845938b37a28a25724b236167158134079046035012,0x9ab68957a47845938b36a28a25624b237167158134079046035012,0x9ab68a58946945738b37a27825a24b236167148135079056034012,0x9ab78a58946945738b36a26825a24b237167148135079056034012,0x9ab58957a47846938b36a34528a26724b168137125079056023014,0x9ab58956a47846938b37a34528a26724b168157123079036025014,0x9ab58957a47846938b36a28a26724b235168145137079056034012,0x9ab67a58947846938b35a28a25724b236168145137079056034012,0x9ab68a56948945738b37a27825a24b236167158134079046035012,0x9ab78a56948945738b36a26825a24b237167158134079046035012,0x9ab67a58a56948938b34726825724b23a178145136079046035012,0x9ab68a57a56948938b34726725824b23a178145136079046035012,0x9ab58a56948946738b37a34527826a24b168157123079036025014,0x9ab68a57a56948946738b34527824b23a158137126079036025014,0x9ab78968a57a56946735834b28b24523a148136127049037026015,0x9ab78968a56945837a34b28b25a247236157146138067049035012,0x9ab78958a56946845736a34b28b27a235167138124049037026015,0x9ab78958a56946836a35734b28b27a245147138126067049023015,0x9ab78957a56946838a34b28b26a245237158147136067049035012,0x9ab78a68957956a46735834b28b24523a148136127049037026015,0x9ab78a68957945636a35834b28b25a247148137126067049023015,0x9ab78a68957945636a35834b28b25a247167148123049037026015,0x9ab68957956a46745838a34b28b27a235178136124049037026015,0x9ab68967a57945838a35634b28b25a247178146123049037026015,0x9ab68958a57947845636a34b28b27a235167138124049037026015,0x9ab68967a58a57947835634b28b24523a146138127049037026015,0x9ab67958956a46845738a34b28b27a235178136124049037026015,0x9ab68a67958957a47835634b28b24523a146138127049037026015,0x9ab68957856a46745938a34b28b27a235148137126079036024015,0x9ab78a68956a46745935834b28b25723a148137126079036024015,0x9ab68967a58a45937834b28b25624723a157148136079046035012,0x9ab68967a57845938a34b28b25a247236156148137079046035012,0x9ab68967a57845938a35634b28b25a247148137126079046023015,0x9ab78a68956745936a35834b28b25a247148137126079046023015,0x9ab68958a47845936a35734b28b27a246167138125079056023014,0x9ab68958a47845936a35734b28b27a256167138124079046023015,0x9ab68958a47845937a35634b28b26a257167138124079046023015,0x9ab68967a58a47845935734b28b24623a156138127079036025014,0x9ab68958a56747845937a34b28b26a235146138127079036024015,0x9ab68967a58a47845935734b28b25623a146138127079036024015,0x9ab68a58946945737835a34b28b27a256167148123079036024015,0x9ab67858956a46945738a34b28b27a235148137126079036024015,0x9ab68a56948945737a35834b28b26725a178136124079046023015,0x9ab78a56948945736a35834b28b26725a168137124079046023015,0x9ab67858a56948936a35734b28b27a245147138126079046023015,0x9ab68a57856948936735a34b28b27a245147138126079046023015,0x9ab67a57856948938a34b28b25a247236168145137079046035012,0x9ab68a57856948937a34b28b25a247236167145138079046035012,0x9ab67857a56948938a34b28b26a245237158147136079046035012,0x9ab68a57a56948937834b28b26724523a158147136079046035012,0x9ab68a56948945737a35834b28b26725a178146123079036024015,0x9ab67858a56948945737a34b28b26a235146138127079036024015]
theorem sub18_70 : reps18_70 ⊆ reps18_70 := fun _ h => h
private def u18_70_0x0 := Classify.Keys.row 7 0x2ab38b49b07959a68978a
private def u18_70_0x0x0 := Classify.Keys.row 8 0x2ab38b49b07959a68978a36a
private def u18_70_0x0x0x0 := Classify.Keys.row 9 0x2ab38b49b07959a68978a36a128
private def u18_70_0x0x0x1 := Classify.Keys.row 9 0x2ab38b49b07959a68978a36a148
private def u18_70_0x0x0x2 := Classify.Keys.row 9 0x2ab38b49b07959a68978a36a158
private def u18_70_1x0 := Classify.Keys.row 7 0x2ab38b49b07956989a35a
private def u18_70_1x1 := Classify.Keys.row 7 0x2ab38b49b07956989a57a
private def u18_70_1x1x0 := Classify.Keys.row 8 0x2ab38b49b07956989a57a36a
private def u18_70_2x0 := Classify.Keys.row 7 0x2ab34b89b07946959a36a
private def u18_70_2x1 := Classify.Keys.row 7 0x2ab34b89b07946959a37a
private def u18_70_2x2 := Classify.Keys.row 7 0x2ab34b89b07946959a38a
private def u18_70_3x0 := Classify.Keys.row 7 0x2ab34b89b04959a67936a
private def u18_70_3x0x0 := Classify.Keys.row 8 0x2ab34b89b04959a67936a78a
private def u18_70_3x0x0x0 := Classify.Keys.row 9 0x2ab34b89b04959a67936a78a016
private def u18_70_3x0x0x1 := Classify.Keys.row 9 0x2ab34b89b04959a67936a78a026
private def u18_70_3x0x0x2 := Classify.Keys.row 9 0x2ab34b89b04959a67936a78a056
private def u18_70_3x1 := Classify.Keys.row 7 0x2ab34b89b04959a67968a
private def u18_70_3x1x0 := Classify.Keys.row 8 0x2ab34b89b04959a67968a37a
private def u18_70_4x0 := Classify.Keys.row 7 0x28b34b9ab079489569014
private def u18_70_4x1 := Classify.Keys.row 7 0x28b34b9ab079489569024
private def u18_70_4x2 := Classify.Keys.row 7 0x28b34b9ab079489569045
private def u18_70_4x3 := Classify.Keys.row 7 0x28b34b9ab079489569046
private def u18_70_5x0 := Classify.Keys.row 7 0x28b34b9ab079469589148
private def u18_70_5x1 := Classify.Keys.row 7 0x28b34b9ab079469589478
private def u18_70_6x0 := Classify.Keys.row 7 0x28b34b9ab049589679148
private def u18_70_6x1 := Classify.Keys.row 7 0x28b34b9ab049589679468
private def u18_70_6x2 := Classify.Keys.row 7 0x28b34b9ab049589679478
private def u18_70_7x0 := Classify.Keys.row 7 0x23b49b8ab07959a68926a
private def u18_70_7x1 := Classify.Keys.row 7 0x23b49b8ab07959a68927a
private def u18_70_7x1x0 := Classify.Keys.row 8 0x23b49b8ab07959a68927a36a
private def u18_70_8x0 := Classify.Keys.row 7 0x23b48b9ab079469589014
private def u18_70_8x1 := Classify.Keys.row 7 0x23b48b9ab079469589024
private def u18_70_8x2 := Classify.Keys.row 7 0x23b48b9ab079469589034
private def u18_70_8x3 := Classify.Keys.row 7 0x23b48b9ab079469589045
private def u18_70_9x0 := Classify.Keys.row 7 0x23b48b9ab049589679012
private def u18_70_9x1 := Classify.Keys.row 7 0x23b48b9ab049589679025
private def u18_70_9x2 := Classify.Keys.row 7 0x23b48b9ab049589679026
private def u18_70_9x3 := Classify.Keys.row 7 0x23b48b9ab049589679027
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_70_0x0x0x0 : Remainder graph18_70.1 u18_70_0x0x0x0 18 reps18_70 :=
    close reps18_70 [x41,x0,x1,x2,x5,x3,x12,x15,x16,x13,x21,x24,x25,x33,x51] [946151799446425339358935771250711, 946151871981974516236943951659043, 946151871981974516236943951659044, 946151871981974516236943951659045, 946151871981974516236943951659046, 946151871981974516236943951659047, 946151799464134213669697003716655, 946151799446425339358935771250712] sub18_70 (by decide +kernel)
  private theorem end18_70_0x0x0x1 : Remainder graph18_70.1 u18_70_0x0x0x1 18 reps18_70 :=
    close reps18_70 [x26,x0,x2,x3,x5,x1,x12,x15,x16,x11,x30,x33,x21,x39,x40,x51] [946151871999683390547705184124984, 946151871999683390547705184124985, 946151799446425339358935771250713, 946151799446425339358935771250714, 946151871999683390547705184124986, 946151871981974516236943951659048, 946151799446425339358935771250715, 946151799464134213669697003716656] sub18_70 (by decide +kernel)
  private theorem end18_70_0x0x0x2 : Remainder graph18_70.1 u18_70_0x0x0x2 18 reps18_70 :=
    close reps18_70 [x26,x0,x2,x4,x5,x1,x12,x15,x16,x11,x31,x33,x21,x45,x46,x51] [946151799464134213669697003716657, 946151871999683390547705184124987, 946151871981974516236943951659049, 946151799446425339358935771250716, 946151799464134213669697003716658, 946151799464134213669697003716659, 946151799446425339358935771250717, 946151799446425339358935771250718] sub18_70 (by decide +kernel)
  private theorem end18_70_0x0x0 : Remainder graph18_70.1 u18_70_0x0x0 18 reps18_70 := by
    apply split_at [x17]
    have h : ends graph18_70.1 u18_70_0x0x0 [x17] = [u18_70_0x0x0x0,u18_70_0x0x0x1,u18_70_0x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_0x0x0x0,List.forall_mem_cons.mpr ⟨end18_70_0x0x0x1,List.forall_mem_cons.mpr ⟨end18_70_0x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_70_0x0 : Remainder graph18_70.1 u18_70_0x0 18 reps18_70 := by
    apply split_at [x36]
    have h : ends graph18_70.1 u18_70_0x0 [x36] = [u18_70_0x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_0x0x0,(by simp)⟩
  theorem end18_70_0 : Remainder graph18_70.1 s18_70_0 18 reps18_70 := by
    apply split_at [x61]
    have h : ends graph18_70.1 s18_70_0 [x61] = [u18_70_0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_0x0,(by simp)⟩
  private theorem end18_70_1x0 : Remainder graph18_70.1 u18_70_1x0 18 reps18_70 :=
    close reps18_70 [x54,x2,x4,x0,x1,x3,x12,x21,x30,x32,x47,x14,x23,x38,x17,x26,x41,x52,x11,x13,x22] [946151871981974516236943951659029, 946151871981974516236943951659030, 946151799446425339358935771250721, 946151799446425339358935771250722, 946151871999683390547705184124970, 946151871981974516236943951659026, 946151799464134213669697003716662, 946151799464134213669697003716663, 946151871981974516236943951659027, 946151871981974516236943951659028, 946151799446425339358935771250719, 946151799446425339358935771250720, 946151871999683390547705184124971, 946151871999683390547705184124972, 946151871999683390547705184124973, 946151871999683390547705184124974, 946151799464134213669697003716660, 946151799464134213669697003716661] sub18_70 (by decide +kernel)
  private theorem end18_70_1x1x0 : Remainder graph18_70.1 u18_70_1x1x0 18 reps18_70 :=
    close reps18_70 [x5,x2,x4,x0,x1,x31,x33,x12,x21,x47,x14,x23,x51,x52,x15,x24,x56,x16,x25,x17,x26,x11] [946151799464134213669697003716650, 946151799446425339358935771250706, 946151799446425339358935771250707, 946151799446425339358935771250708, 946151799464134213669697003716652, 946151799464134213669697003716651, 946151799446425339358935771250709, 946151799446425339358935771250710, 946151871981974516236943951659039, 946151871981974516236943951659040, 946151799464134213669697003716654, 946151799464134213669697003716653, 946151871981974516236943951659041, 946151871981974516236943951659042, 946151871999683390547705184124982, 946151871999683390547705184124983, 946151871999683390547705184124981, 946151871999683390547705184124980] sub18_70 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_70_1x1 : Remainder graph18_70.1 u18_70_1x1 18 reps18_70 := by
    apply split_at [x36]
    have h : ends graph18_70.1 u18_70_1x1 [x36] = [u18_70_1x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_1x1x0,(by simp)⟩
  theorem end18_70_1 : Remainder graph18_70.1 s18_70_1 18 reps18_70 := by
    apply split_at [x49]
    have h : ends graph18_70.1 s18_70_1 [x49] = [u18_70_1x0,u18_70_1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_1x0,List.forall_mem_cons.mpr ⟨end18_70_1x1,(by simp)⟩⟩
  private theorem end18_70_2x0 : Remainder graph18_70.1 u18_70_2x0 18 reps18_70 :=
    close reps18_70 [x58,x2,x3,x5,x12,x21,x31,x33,x13,x22,x38,x40,x15,x24,x45,x51,x11] [946151871981974516236943951659076, 946151871981974516236943951659074, 946151799446425339358935771250764, 946151799446425339358935771250766, 946151871999683390547705184125014, 946151871999683390547705184125012, 946151799464134213669697003716724, 946151799464134213669697003716727, 946151799464134213669697003716711, 946151799464134213669697003716709, 946151799464134213669697003716713, 946151799464134213669697003716716] sub18_70 (by decide +kernel)
  private theorem end18_70_2x1 : Remainder graph18_70.1 u18_70_2x1 18 reps18_70 :=
    close reps18_70 [x54,x2,x3,x0,x1,x4,x12,x21,x31,x32,x40,x13,x22,x38,x16,x25,x46,x51,x11,x14,x23] [946151871981974516236943951659075, 946151871981974516236943951659072, 946151799446425339358935771250765, 946151799446425339358935771250761, 946151871999683390547705184125013, 946151799446425339358935771250760, 946151799464134213669697003716726, 946151799464134213669697003716725, 946151799464134213669697003716710, 946151871981974516236943951659070, 946151799464134213669697003716715, 946151799464134213669697003716717, 946151871999683390547705184125017, 946151871999683390547705184125016, 946151871999683390547705184125021, 946151871999683390547705184125020, 946151799464134213669697003716720, 946151799464134213669697003716719] sub18_70 (by decide +kernel)
  private theorem end18_70_2x2 : Remainder graph18_70.1 u18_70_2x2 18 reps18_70 :=
    close reps18_70 [x54,x2,x3,x0,x1,x4,x12,x21,x31,x32,x41,x13,x22,x38,x17,x26,x47,x52,x11,x14,x23] [946151871981974516236943951659073, 946151871981974516236943951659071, 946151799446425339358935771250763, 946151799446425339358935771250762, 946151871999683390547705184125011, 946151799446425339358935771250759, 946151799464134213669697003716723, 946151799464134213669697003716722, 946151799464134213669697003716708, 946151871981974516236943951659069, 946151799464134213669697003716712, 946151799464134213669697003716714, 946151871999683390547705184125015, 946151871999683390547705184125018, 946151871999683390547705184125019, 946151871999683390547705184125022, 946151799464134213669697003716718, 946151799464134213669697003716721] sub18_70 (by decide +kernel)
  theorem end18_70_2 : Remainder graph18_70.1 s18_70_2 18 reps18_70 := by
    apply split_at [x36]
    have h : ends graph18_70.1 s18_70_2 [x36] = [u18_70_2x0,u18_70_2x1,u18_70_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_2x0,List.forall_mem_cons.mpr ⟨end18_70_2x1,List.forall_mem_cons.mpr ⟨end18_70_2x2,(by simp)⟩⟩⟩
  private theorem end18_70_3x0x0x0 : Remainder graph18_70.1 u18_70_3x0x0x0 18 reps18_70 :=
    close reps18_70 [x2,x6,x1,x39,x52,x24,x12,x13,x16,x17,x11,x33,x34,x21,x40] [946151799464134213669697003716703, 946150566342089332428931233742927, 946150566359798206739692466208889, 946150566359798206739692466208888, 946151799464134213669697003716705, 946151799464134213669697003716704] sub18_70 (by decide +kernel)
  private theorem end18_70_3x0x0x1 : Remainder graph18_70.1 u18_70_3x0x0x1 18 reps18_70 :=
    close reps18_70 [x2,x6,x0,x39,x52,x15,x21,x22,x25,x26,x11,x33,x34,x12,x40] [946151799446425339358935771250757, 946150566342089332428931233742928, 946149405791011376695427050242171, 946149405791011376695427050242170, 946151871999683390547705184125010, 946150711413187686188813065125948] sub18_70 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_70_3x0x0x2 : Remainder graph18_70.1 u18_70_3x0x0x2 18 reps18_70 :=
    close reps18_70 [x2,x6,x0,x39,x52,x15,x31,x33,x34,x12,x38,x40,x41,x46,x47,x14] [946149478308851679266539468750918, 946149405773302502384665817776209, 946149478326560553577300701216867, 946149405791011376695427050242173, 946149405791011376695427050242172, 946149478326560553577300701216866] sub18_70 (by decide +kernel)
  private theorem end18_70_3x0x0 : Remainder graph18_70.1 u18_70_3x0x0 18 reps18_70 := by
    apply split_at [x5]
    have h : ends graph18_70.1 u18_70_3x0x0 [x5] = [u18_70_3x0x0x0,u18_70_3x0x0x1,u18_70_3x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_3x0x0x0,List.forall_mem_cons.mpr ⟨end18_70_3x0x0x1,List.forall_mem_cons.mpr ⟨end18_70_3x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_70_3x0 : Remainder graph18_70.1 u18_70_3x0 18 reps18_70 := by
    apply split_at [x58]
    have h : ends graph18_70.1 u18_70_3x0 [x58] = [u18_70_3x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_3x0x0,(by simp)⟩
  private theorem end18_70_3x1x0 : Remainder graph18_70.1 u18_70_3x1x0 18 reps18_70 :=
    close reps18_70 [x6,x2,x5,x0,x1,x32,x34,x12,x21,x39,x40,x41,x13,x22,x15,x24,x56,x16,x25,x17,x26,x11] [946149478326560553577300701216863, 946149405773302502384665817776207, 946149405791011376695427050242169, 946149405791011376695427050242168, 946149478326560553577300701216865, 946149478326560553577300701216864, 946149478308851679266539468750917, 946149405773302502384665817776208, 946150566359798206739692466208891, 946150566359798206739692466208890, 946150711430896560499574297591890, 946151871981974516236943951659068, 946151799446425339358935771250758, 946150566342089332428931233742929, 946151799464134213669697003716707, 946150566359798206739692466208893, 946150566359798206739692466208892, 946151799464134213669697003716706] sub18_70 (by decide +kernel)
  private theorem end18_70_3x1 : Remainder graph18_70.1 u18_70_3x1 18 reps18_70 := by
    apply split_at [x36]
    have h : ends graph18_70.1 u18_70_3x1 [x36] = [u18_70_3x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_3x1x0,(by simp)⟩
  theorem end18_70_3 : Remainder graph18_70.1 s18_70_3 18 reps18_70 := by
    apply split_at [x54]
    have h : ends graph18_70.1 s18_70_3 [x54] = [u18_70_3x0,u18_70_3x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_3x0,List.forall_mem_cons.mpr ⟨end18_70_3x1,(by simp)⟩⟩
  private theorem end18_70_4x0 : Remainder graph18_70.1 u18_70_4x0 18 reps18_70 :=
    close reps18_70 [x4,x1,x2,x22,x38,x39,x17,x11,x12,x14,x15,x61,x34,x47,x52,x28,x36,x49,x54] [946151799446425339358935771250848, 946151799446425339358935771250849, 946151871981974516236943951659169, 946151871981974516236943951659168] sub18_70 (by decide +kernel)
  private theorem end18_70_4x1 : Remainder graph18_70.1 u18_70_4x1 18 reps18_70 :=
    close reps18_70 [x4,x0,x2,x13,x38,x39,x28,x11,x21,x23,x24,x61,x17,x34,x47,x52,x36] [946151871999683390547705184125126, 946151871999683390547705184125127, 946151799464134213669697003716807, 946151799464134213669697003716806] sub18_70 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_70_4x2 : Remainder graph18_70.1 u18_70_4x2 18 reps18_70 :=
    close reps18_70 [x0,x1,x2,x13,x22,x39,x47,x49,x14,x23,x31,x61,x17,x34,x52,x28,x36,x54,x12,x21,x32] [946151799464134213669697003716802, 946151799464134213669697003716803, 946151799464134213669697003716804, 946151799464134213669697003716805, 946151799446425339358935771250845, 946151799446425339358935771250844, 946151799446425339358935771250846, 946151799446425339358935771250847, 946151799464134213669697003716799, 946151799464134213669697003716798, 946151799464134213669697003716800, 946151799464134213669697003716801] sub18_70 (by decide +kernel)
  private theorem end18_70_4x3 : Remainder graph18_70.1 u18_70_4x3 18 reps18_70 :=
    close reps18_70 [x0,x1,x2,x13,x22,x38,x52,x54,x15,x24,x32,x61,x17,x34,x47,x28,x36,x49,x12,x21,x31] [946151871999683390547705184125122, 946151871999683390547705184125123, 946151871999683390547705184125124, 946151871999683390547705184125125, 946151871981974516236943951659165, 946151871981974516236943951659164, 946151871981974516236943951659166, 946151871981974516236943951659167, 946151871999683390547705184125119, 946151871999683390547705184125118, 946151871999683390547705184125120, 946151871999683390547705184125121] sub18_70 (by decide +kernel)
  theorem end18_70_4 : Remainder graph18_70.1 s18_70_4 18 reps18_70 := by
    apply split_at [x3]
    have h : ends graph18_70.1 s18_70_4 [x3] = [u18_70_4x0,u18_70_4x1,u18_70_4x2,u18_70_4x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_4x0,List.forall_mem_cons.mpr ⟨end18_70_4x1,List.forall_mem_cons.mpr ⟨end18_70_4x2,List.forall_mem_cons.mpr ⟨end18_70_4x3,(by simp)⟩⟩⟩⟩
  private theorem end18_70_5x0 : Remainder graph18_70.1 u18_70_5x0 18 reps18_70 :=
    close reps18_70 [x3,x22,x38,x61,x34,x52,x0,x1,x2,x4,x11,x12,x14,x15,x28,x36,x49,x54,x21,x23,x24,x31,x45] [946151871999683390547705184125117, 946151799464134213669697003716784, 946151871981974516236943951659158, 946151871999683390547705184125116, 946151871981974516236943951659159, 946151799464134213669697003716785, 946151799464134213669697003716787, 946151799464134213669697003716788, 946151799464134213669697003716786, 946151799446425339358935771250834, 946151799446425339358935771250835, 946151799464134213669697003716789] sub18_70 (by decide +kernel)
  private theorem end18_70_5x1 : Remainder graph18_70.1 u18_70_5x1 18 reps18_70 :=
    close reps18_70 [x61,x3,x13,x22,x17,x0,x1,x2,x4,x58,x16,x25,x33,x46,x28,x36,x49,x11,x12,x14,x21,x23,x31] [946151871981974516236943951659160, 946151871981974516236943951659161, 946151871981974516236943951659162, 946151871981974516236943951659163, 946151799446425339358935771250836, 946151799446425339358935771250837, 946151799464134213669697003716790, 946151799464134213669697003716793, 946151799464134213669697003716794, 946151799464134213669697003716795, 946151799464134213669697003716791, 946151799464134213669697003716792] sub18_70 (by decide +kernel)
  theorem end18_70_5 : Remainder graph18_70.1 s18_70_5 18 reps18_70 := by
    apply split_at [x41]
    have h : ends graph18_70.1 s18_70_5 [x41] = [u18_70_5x0,u18_70_5x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_5x0,List.forall_mem_cons.mpr ⟨end18_70_5x1,(by simp)⟩⟩
  private theorem end18_70_6x0 : Remainder graph18_70.1 u18_70_6x0 18 reps18_70 :=
    close reps18_70 [x39,x22,x38,x61,x34,x52,x0,x1,x2,x4,x5,x11,x12,x14,x15,x28,x36,x49] [946149478326560553577300701216936, 946149478326560553577300701216937, 946151799464134213669697003716775, 946150566359798206739692466208930, 946149478326560553577300701216935, 946149405791011376695427050242210, 946151799464134213669697003716776, 946151799464134213669697003716777] sub18_70 (by decide +kernel)
  private theorem end18_70_6x1 : Remainder graph18_70.1 u18_70_6x1 18 reps18_70 :=
    close reps18_70 [x61,x13,x22,x38,x17,x5,x0,x1,x2,x4,x54,x15,x24,x32,x28,x36,x49,x11,x12,x21,x31] [946151799464134213669697003716778, 946151871999683390547705184125102, 946151799464134213669697003716779, 946149405791011376695427050242214, 946149405791011376695427050242212, 946149478326560553577300701216940, 946149478326560553577300701216941, 946149405791011376695427050242213, 946150566359798206739692466208931, 946150711430896560499574297591983] sub18_70 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_70_6x2 : Remainder graph18_70.1 u18_70_6x2 18 reps18_70 :=
    close reps18_70 [x61,x13,x22,x38,x17,x6,x0,x1,x2,x4,x58,x16,x25,x33,x28,x36,x49,x11,x12,x21,x31] [946149478326560553577300701216938, 946150711430896560499574297591982, 946149478326560553577300701216939, 946150566359798206739692466208934, 946150566359798206739692466208932, 946151799464134213669697003716780, 946151799464134213669697003716781, 946150566359798206739692466208933, 946149405791011376695427050242211, 946151871999683390547705184125103] sub18_70 (by decide +kernel)
  theorem end18_70_6 : Remainder graph18_70.1 s18_70_6 18 reps18_70 := by
    apply split_at [x41]
    have h : ends graph18_70.1 s18_70_6 [x41] = [u18_70_6x0,u18_70_6x1,u18_70_6x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_6x0,List.forall_mem_cons.mpr ⟨end18_70_6x1,List.forall_mem_cons.mpr ⟨end18_70_6x2,(by simp)⟩⟩⟩
  private theorem end18_70_7x0 : Remainder graph18_70.1 u18_70_7x0 18 reps18_70 :=
    close reps18_70 [x36,x1,x5,x0,x2,x3,x26,x11,x22,x23,x15,x32,x39,x45,x17,x34,x41,x47,x12,x13,x14,x30,x38] [946151799464134213669697003716611, 946151799464134213669697003716610, 946151871999683390547705184124937, 946151871999683390547705184124938, 946151799464134213669697003716608, 946151799464134213669697003716609, 946151799464134213669697003716613, 946151799464134213669697003716612, 946151871999683390547705184124940, 946151871999683390547705184124939, 946151871981974516236943951659023, 946151871981974516236943951659022, 946151799446425339358935771250696, 946151799446425339358935771250695, 946151799446425339358935771250694, 946151871999683390547705184124941, 946151871981974516236943951659025, 946151871981974516236943951659024] sub18_70 (by decide +kernel)
  private theorem end18_70_7x1x0 : Remainder graph18_70.1 u18_70_7x1x0 18 reps18_70 :=
    close reps18_70 [x2,x1,x5,x0,x3,x24,x26,x11,x22,x33,x34,x12,x30,x51,x15,x39,x56,x16,x40,x17,x41,x13] [946151799446425339358935771250688, 946151799446425339358935771250689, 946151871981974516236943951659017, 946151871981974516236943951659018, 946151799446425339358935771250690, 946151799446425339358935771250691, 946151871999683390547705184124943, 946151871999683390547705184124942, 946151799446425339358935771250693, 946151799446425339358935771250692, 946151871981974516236943951659019, 946151871981974516236943951659020, 946151871999683390547705184124945, 946151871999683390547705184124944, 946151799464134213669697003716616, 946151799464134213669697003716615, 946151871981974516236943951659021, 946151799464134213669697003716614] sub18_70 (by decide +kernel)
  private theorem end18_70_7x1 : Remainder graph18_70.1 u18_70_7x1 18 reps18_70 := by
    apply split_at [x36]
    have h : ends graph18_70.1 u18_70_7x1 [x36] = [u18_70_7x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_7x1x0,(by simp)⟩
  theorem end18_70_7 : Remainder graph18_70.1 s18_70_7 18 reps18_70 := by
    apply split_at [x28]
    have h : ends graph18_70.1 s18_70_7 [x28] = [u18_70_7x0,u18_70_7x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_7x0,List.forall_mem_cons.mpr ⟨end18_70_7x1,(by simp)⟩⟩
  private theorem end18_70_8x0 : Remainder graph18_70.1 u18_70_8x0 18 reps18_70 :=
    close reps18_70 [x1,x2,x22,x30,x17,x11,x12,x14,x61,x26,x34,x52,x28,x36,x49] [946151799446425339358935771250831, 946151871999683390547705184125061, 946151871981974516236943951659141, 946151799464134213669697003716751] sub18_70 (by decide +kernel)
  private theorem end18_70_8x1 : Remainder graph18_70.1 u18_70_8x1 18 reps18_70 :=
    close reps18_70 [x0,x2,x4,x13,x30,x38,x26,x28,x11,x23,x24,x61,x17,x34,x52,x36,x49,x54,x15,x32,x45] [946151871981974516236943951659134, 946151799446425339358935771250824, 946151871981974516236943951659135, 946151871981974516236943951659136, 946151871999683390547705184125058, 946151871999683390547705184125057, 946151871999683390547705184125060, 946151871999683390547705184125059, 946151799464134213669697003716748, 946151799464134213669697003716747, 946151799464134213669697003716750, 946151799464134213669697003716749] sub18_70 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_70_8x2 : Remainder graph18_70.1 u18_70_8x2 18 reps18_70 :=
    close reps18_70 [x0,x1,x4,x13,x22,x38,x34,x36,x12,x31,x32,x61,x17,x26,x52,x28,x49,x54,x15,x24,x45] [946151871999683390547705184125054, 946151799464134213669697003716744, 946151871999683390547705184125055, 946151871999683390547705184125056, 946151871981974516236943951659138, 946151871981974516236943951659137, 946151871981974516236943951659140, 946151871981974516236943951659139, 946151799446425339358935771250828, 946151799446425339358935771250827, 946151799446425339358935771250830, 946151799446425339358935771250829] sub18_70 (by decide +kernel)
  private theorem end18_70_8x3 : Remainder graph18_70.1 u18_70_8x3 18 reps18_70 :=
    close reps18_70 [x1,x0,x2,x13,x22,x30,x49,x14,x23,x31,x61,x17,x26,x34,x54] [946151799464134213669697003716745, 946151799464134213669697003716746, 946151799446425339358935771250826, 946151799446425339358935771250825] sub18_70 (by decide +kernel)
  theorem end18_70_8 : Remainder graph18_70.1 s18_70_8 18 reps18_70 := by
    apply split_at [x3]
    have h : ends graph18_70.1 s18_70_8 [x3] = [u18_70_8x0,u18_70_8x1,u18_70_8x2,u18_70_8x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_8x0,List.forall_mem_cons.mpr ⟨end18_70_8x1,List.forall_mem_cons.mpr ⟨end18_70_8x2,List.forall_mem_cons.mpr ⟨end18_70_8x3,(by simp)⟩⟩⟩⟩
  private theorem end18_70_9x0 : Remainder graph18_70.1 u18_70_9x0 18 reps18_70 :=
    close reps18_70 [x5,x2,x4,x13,x17,x12,x14,x15,x22,x26,x28,x23,x24,x30,x38,x39,x61,x36,x49] [946151799464134213669697003716742, 946150566359798206739692466208912, 946149405791011376695427050242192, 946149478326560553577300701216902] sub18_70 (by decide +kernel)
  private theorem end18_70_9x1 : Remainder graph18_70.1 u18_70_9x1 18 reps18_70 :=
    close reps18_70 [x5,x0,x2,x22,x26,x28,x11,x24,x38,x13,x30,x39,x49,x14,x31,x45,x61,x17,x34] [946151799464134213669697003716743, 946150566342089332428931233742993, 946149478326560553577300701216903, 946149405773302502384665817776273] sub18_70 (by decide +kernel)
  private theorem end18_70_9x2 : Remainder graph18_70.1 u18_70_9x2 18 reps18_70 :=
    close reps18_70 [x0,x2,x4,x22,x26,x28,x11,x23,x39,x13,x30,x38,x52,x54,x15,x32,x61,x17,x34,x36,x49] [946150566342089332428931233742992, 946151799446425339358935771250822, 946149405791011376695427050242193, 946149478308851679266539468750983] sub18_70 (by decide +kernel)
  private theorem end18_70_9x3 : Remainder graph18_70.1 u18_70_9x3 18 reps18_70 :=
    close reps18_70 [x0,x2,x4,x22,x26,x28,x11,x23,x40,x13,x30,x38,x56,x58,x16,x33,x61,x17,x34,x36,x49] [946149405773302502384665817776272, 946149478308851679266539468750982, 946150566359798206739692466208913, 946151799446425339358935771250823] sub18_70 (by decide +kernel)
  theorem end18_70_9 : Remainder graph18_70.1 s18_70_9 18 reps18_70 := by
    apply split_at [x1]
    have h : ends graph18_70.1 s18_70_9 [x1] = [u18_70_9x0,u18_70_9x1,u18_70_9x2,u18_70_9x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_70_9x0,List.forall_mem_cons.mpr ⟨end18_70_9x1,List.forall_mem_cons.mpr ⟨end18_70_9x2,List.forall_mem_cons.mpr ⟨end18_70_9x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_70_0 : Remainder graph18_70.1 s18_70_10 18 reps18_70 := by
    apply branch18_70_0
    unfold kids18_70_0
    exact List.forall_mem_cons.mpr ⟨end18_70_0,List.forall_mem_cons.mpr ⟨end18_70_1,(by simp)⟩⟩
  private theorem joined18_70_1 : Remainder graph18_70.1 s18_70_11 18 reps18_70 := by
    apply branch18_70_1
    unfold kids18_70_1
    exact List.forall_mem_cons.mpr ⟨end18_70_2,List.forall_mem_cons.mpr ⟨end18_70_3,(by simp)⟩⟩
  private theorem joined18_70_2 : Remainder graph18_70.1 s18_70_12 18 reps18_70 := by
    apply branch18_70_2
    unfold kids18_70_2
    exact List.forall_mem_cons.mpr ⟨end18_70_4,List.forall_mem_cons.mpr ⟨end18_70_5,List.forall_mem_cons.mpr ⟨end18_70_6,(by simp)⟩⟩⟩
  private theorem joined18_70_3 : Remainder graph18_70.1 s18_70_13 18 reps18_70 := by
    apply branch18_70_3
    unfold kids18_70_3
    exact List.forall_mem_cons.mpr ⟨end18_70_7,(by simp)⟩
  private theorem joined18_70_4 : Remainder graph18_70.1 s18_70_14 18 reps18_70 := by
    apply branch18_70_4
    unfold kids18_70_4
    exact List.forall_mem_cons.mpr ⟨end18_70_8,List.forall_mem_cons.mpr ⟨end18_70_9,(by simp)⟩⟩
  private theorem joined18_70_5 : Remainder graph18_70.1 s18_70_15 18 reps18_70 := by
    apply branch18_70_5
    unfold kids18_70_5
    exact List.forall_mem_cons.mpr ⟨joined18_70_0,List.forall_mem_cons.mpr ⟨joined18_70_1,List.forall_mem_cons.mpr ⟨joined18_70_2,List.forall_mem_cons.mpr ⟨joined18_70_3,List.forall_mem_cons.mpr ⟨joined18_70_4,(by simp)⟩⟩⟩⟩⟩
end
theorem checked18_70 : Pack.Checked graph18_70.1 18 reps18_70 :=
  Orchard.Stage.finish joined18_70_5
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases18_70 : List Nat := [0x89b78a69a56746845935a34b2ab258237147138126079036024015]
def set18_70_0 : List Pair := (Classify.Pack.Term.reps18_70.drop 0).zip [.s 0x4306030001000c05120100000000060100014600000100081e0203,.s 0x3000000010004000001040000000401020006000001000014001e,.s 0x1200000000001209020000030400000a0201080110000000020002041d,.s 0x100000012020400000012000003000002010e0000010800020809,.s 0x4000000010000000800010000000002010003000300000401001d000c,.s 0x40000000500000008000300000000000103030002000005000001000c,.s 0x900000000000200000800000008000000000100010019000002000200001e,.s 0x90011050000000000040100000003080c00120000000102010204]
def set18_70_8 : List Pair := (Classify.Pack.Term.reps18_70.drop 8).zip [.s 0x300000000004506030003050a000800000002034b09090000000109080302,.s 0x4300000a030001090601000044000000060118014600000100081e0703,.s 0x300000000000100040000011c0000010200040006000001000012031b,.s 0x4000000050000000b000000030000000203030002000004000101010c,.s 0x90001000004000000040000000002020c0002000000010205031b,.s 0x5000000040000000b000000030000000205050004000002000101010c,.s 0x100010000000000040104000000060102000600000102001e0014,.s 0x30000000900000004000800000306010600020000020000020517]
def set18_70_16 : List Pair := (Classify.Pack.Term.reps18_70.drop 16).zip [.s 0x3030300000000010400120000000a0012010e0000010200040205,.s 0x300000000000900000008000400000306010a00040000020000020517,.s 0x4000000000000000500110000000000010002040100030000020000090018,.s 0x10000010000000100000000000100030009001200000011000c0303,.s 0x4000000000005000000030000000005000002060200030000020001010018,.s 0x1000000030000000000020010010000020112000000100002040d,.s 0x100000000000000010000000000020102000600120104000001020018000c,.s 0x30081008118120082120000000c0c0084007041020062212200140100000001000105]
def set18_70_24 : List Pair := (Classify.Pack.Term.reps18_70.drop 24).zip [.s 0x800084000418100084120020210c08008204010001060000010003466010a0000f,.s 0x82008818000001121200800a0a00842164010000060400000400000102001a0107,.a 0xb283aa256990758814367132660415f42300123512350 0x20000798 1 [0x810001457],.s 0x84059400221803120008212224090c0080012501a3000304010904221041051038,.s 0x910212028300300a0022000200284818c0013601440806213641520966003201280009,.a 0xb283aa256990758816347132660435f41200152315230 0x20000798 1 [0xc00001457],.s 0x80020a02820a0000652200024400012848011806c90101020840140063023922080219,.s 0x102000000000300000000001000020004010300000001020c0012]
def set18_70_32 : List Pair := (Classify.Pack.Term.reps18_70.drop 32).zip [.s 0x10000000000000005000000010000000002010003020a00090000001801010201,.s 0x3000000010000000000100002000201000118000000020010020b,.s 0x1000000000000000001000000000001020002000601020018000000180102000a,.s 0x80020302830a0a028328000043244203480112008001600006010a00600010415c0403,.s 0x840084180a00840a000021202414140080002100030a00000503000201400a0105,.s 0x80020202800a0a0002008028000043244200400095000200011301006301212141001e,.s 0x80028202001205020422040001006c305100c002300200020122a10364221942dd0139,.s 0x11009100900048180818840a0000021410008142002023020901500003003110a50000]
def set18_70_40 : List Pair := (Classify.Pack.Term.reps18_70.drop 40).zip [.a 0xb283aa265990768814357162560345f31200152415240 0x20000798 1 [],.s 0x82060000001406008200801206004200320102010001020102000620022110030b,.s 0x10000000000010000010000010003001100110000001100090202,.s 0x10000000001000000000100010005000100010000000100190202,.s 0x100010000000000000001000100030019000200000001001c0202,.s 0x2000000000200000000050001000100010100000000010200001b,.s 0x2000200000000000000030019000100010200000000010200001e,.s 0x800482040614110081000024410042300000231048010030a505020060202900000010]
def set18_70_48 : List Pair := (Classify.Pack.Term.reps18_70.drop 48).zip [.a 0xb2a38a356990758814267162560345f31200152415240 0x20000798 1 [0x800001347],.s 0x80020202810a000000280a028222820042002401540106213411000060015200000506,.s 0x60000840a0600220a04004000310080002500880300000102000500000010d60109,.s 0x80020202880a000002280900800211228100440621000000014098006000401011010f,.s 0x300000000000000040002000200020002001c000001000100001e,.s 0x300000000000000020002001c000400020002000001000100001e,.s 0x50000000000100000000102000001020000190000000102090011,.s 0x10000000000000000000000100000020001000201000300180000001802010011]
def set18_70_56 : List Pair := (Classify.Pack.Term.reps18_70.drop 56).zip [.s 0x81008018020022121002820a0c00862142000a012001080100040a004a00b80412,.a 0xb2a38a365990768814257132660415f42300123512350 0x20000798 1 [],.s 0x800084000618001210008420640a08008400040100040004020000203150980103,.a 0xb2a38a365990768815247162360425f41300123512350 0x20000798 1 [],.s 0x400000001000500000200000000010001021d0000020200010113,.s 0x500040000000000030000000003000002060400050000040001010018,.s 0x500040000000000030000000003000002060400050000040001010018,.s 0x10000000000010000000200000104000600060102000001020018000c]
def set18_70_64 : List Pair := (Classify.Pack.Term.reps18_70.drop 64).zip [.s 0x100000000000100000002000001040006000601020000010200180014,.s 0x9000000030000000200000010050600020106000004000002040e,.a 0xb243aa265990746816236057371425f51300123412340 0x2000079a 1 [0xc0000178a],.s 0x90000000300000002000000080506000201060000040000020416,.s 0x440080020206080020221200a0024e0000008240000000000000002442054005240006,.s 0x4000000030002000000000002000201000300000400000202011c,.s 0x60000000100000004000003020002010002000002000000020116,.s 0x4000000000005000500000001000000020201000500000201000a0018]
def set18_70_72 : List Pair := (Classify.Pack.Term.reps18_70.drop 72).zip [.s 0x400000000000500050000000100000002020100050000020100120018,.s 0x100000000010000000102000000080102000a00180000001801040614,.s 0x100000000010000000102000000080102000a0018000000180104060c,.s 0x300000000000000010000001000000008010000020118000000020010020e,.a 0xb243aa256990745815264607172356f61300123512350 0x60020798 2 [0x103034201810140000478a,0x101000189b],.s 0x3000000000000000100000008000000080100000201180000000200080216,.a 0xb243aa256990745814234607371526f61300123512350 0x40023ab9 1 [0x3100610100000378a,0x408080000289b],.s 0x50000000500090001000000000002020300090201000000140300]
def set18_70_80 : List Pair := (Classify.Pack.Term.reps18_70.drop 80).zip [.s 0x50000000100020000000001080006000a03020102000002000018,.s 0x50000000300000102000003000006000a02020002000001080208,.s 0x20003000000000000000300130001000102020000000104000214,.s 0xa00000001000000000505000100030011020500000400000a0002,.s 0x420086040406020000024400480080221000a400380302100000042140024144960025,.s 0xa0000000100000000050500010003000902050000040000120002,.a 0xb2a34a365990746816246057271345f51200142314230 0x40080798 2 [0x10603080408100000478a,0x81000189b],.s 0xa00000100000000000505000100090410000200000001020d0200]
def set18_70_88 : List Pair := (Classify.Pack.Term.reps18_70.drop 88).zip [.s 0x1000000060000000000000001030300030208000400000001020d0100,.s 0xa0000010000000000050500010009040800020000000102150200,.s 0x100000006000000000000000103030003021000040000000102150100,.s 0x9000002000000000000090410050500010200000000010200020d,.s 0x20000000500000000000000030208000103030400000000010100020d,.s 0x90000020000000000000904080505000102000000000102000215,.s 0x200000005000000000000000302100001030304000000000101000215,.s 0x10001000000000000000101010003000300030005000000140202]
def set18_70_96 : List Pair := (Classify.Pack.Term.reps18_70.drop 96).zip [.s 0x10100000000000000000100010001000900040000000100130202,.s 0x60003000000000000000105050003040202020000000106010100,.s 0x6000000000000000200080302000200020308010000000100001b,.s 0x50000000400000000000102000001020300020001000001140003,.s 0x100060000000000000000000103030003001102050000020000140001,.s 0x42038a04080000004e041a00450082220610e102010003005102002443224102210039,.s 0x1000600000000000000000001030300030009020500000200000c0001,.a 0xb2a34a356990745815233607172456f61200142514250 0x20020798 1 [0x80000189b]]
def set18_70_104 : List Pair := (Classify.Pack.Term.reps18_70.drop 104).zip [.s 0x200050000000000000000000300110001030304030000020100010014,.a 0xb2a34a356990745814233607172546f61200152415240 0x40020798 1 [0x30c0c10141000378a,0xc0000189b],.s 0x200010000000000000000000100050003000304020000010100180014,.s 0x20005000000000000000000030009000103030403000002010001000c,.k,.s 0x20001000000000000000000010005000300030402000001010018000c,.s 0x30000000000000000000000020008000800020002001a000001000100001e,.s 0x30000000000000000000000020002001a000200080008000001000100001e]
def set18_70_112 : List Pair := (Classify.Pack.Term.reps18_70.drop 112).zip [.s 0x30000000000000000000000020008000800020002001a000001000100001e,.s 0x30000000000000000000000020002001a000200080008000001000100001e,.s 0x100000000001000000000010002000201000900180000001802040011,.s 0x50000000000000010000000000200000100010800001900000001020c0011,.s 0x410091041400000c030001184d038022041001016500a10453000321440421419d0212,.s 0x100000000000800000000010002000201000900180000001802040009,.s 0x5000000000000000800000000020000010001080000190000000102140009,.a 0xb2a34a356990745813244607172536f61200152315230 0x40002ab9 1 [0x3100418100000378a,0x408080000289b]]
def set18_70_120 : List Pair := (Classify.Pack.Term.reps18_70.drop 120).zip [.s 0x40011000000000000040000110500020002190000030200030208,.s 0x600000003000000000000000105050003000306030000040002000001,.s 0x9001c000000000000040302000400010009100000031200080003,.s 0x50000000000030000000000000003000300010909020b0000080100010200,.s 0x500000000000000020002020c0100000803020100000000080213,.s 0x30000000400000000000502000301000302020001000001080003,.s 0x1800050083091000c10500004304084200000a0100014210241094000a011805b60412,.s 0x603220002000205030913016003440302006e40420064013a0914080001400498150d]
def set18_70_128 : List Pair := (Classify.Pack.Term.reps18_70.drop 128).zip [.a 0xb2348a2638907468162771436f6051513240123412340 0x80040567 5 [0xe20030c0a0400c10004589,0x302020000029ab],.s 0x2000a00000208001005030002000a046200000003080009110003016806290007,.s 0x1800080084091000c00058050b441006000401000104030a050193000000590a980107,.s 0x11000400220000000400030023090a080200000003054000190001020101240039,.s 0x1100040012000000040006006009030a03000002020510005100010201002d0130,.s 0x100040104000000040004006300010201000000000400005c000106580171012d,.s 0x102000000070150020a0112010400000306011000460044000001520a0e,.s 0x100000000010003000200020003000000030041010c0000010300420405]
def set18_70_136 : List Pair := (Classify.Pack.Term.reps18_70.drop 136).zip [.s 0x400020000000200120021020a010200240000000200000114030a01700022021e,.s 0x60407000100030102005201310342010e0120414202020178019a0322002a017c0510,.s 0x602070000000302020212004200420122003841420320000a01940122012201240602,.a 0xb2348a283790745817357254660312f34100152415240 0x80040157 11 [0x6100b0601c20003689,0x182024000029ab],.s 0x606000100000100010210004004000041002041400003029810430501104002b5052d,.s 0x1002211000000000100030002110a08520000002101480d100003013101210b06,.s 0x110001000600000001120000020009100300000021010801500003043001210213,.s 0x10022110000000100000300011106005000000823014808110003003101240303]
def set18_70_144 : List Pair := (Classify.Pack.Term.reps18_70.drop 144).zip [.s 0x11000000000800000801000900010400000044030a000c0242000004020c0a,.s 0x110000000000400c0000070500080000000040000809010000000205010012,.s 0x20002212000004000001300302100a000000280100021000001200003a030e0a1a,.s 0x60003051000010803004201020008091600424050004001341016000604300164031e,.a 0xb2438a283790745815477162560423f41300123512350 0x40040357 1 [0x108050c0410081000456a,0x1000001689,0xc000019ab],.s 0x606050000000900120042004200420114004200080122050a011e0400010a0004040b,.s 0x60002040a0002006300420642010c04500042005200000512100006220052082c090e,.s 0x60003050a040b000900420141000c014200420150044205301154000a016805200300]
def set18_70_152 : List Pair := (Classify.Pack.Term.reps18_70.drop 152).zip [.s 0x606000021091404020040006008140a410400004006030011004c0008022910920c23,.s 0x110025004208100000050504400c0104050000000900610040040206281044002b,.s 0x60600002209110402004200600a4204000042104a060609000112000a002a04200106,.s 0x6000206040000000200420242004800000042005a010000000100000a005a00240400,.a 0xb2438a253790748815277164560423f41300123512350 0x60020357 1 [0x14101c00002569,0x2420141000268a],.a 0xb2438a253690748815266047172345f41300123512350 0xa0020000 19 [0x310401000002569,0xd100b83012080801000478a,0xc0402c000029ab],.a 0xb2438a235890748817267253460413f45100123512350 0xe0020000 76 [0x10600b8501a84005830184201281033000007569,0x8200481000267a,0x142008c100029ab],.a 0xb2438a235790748817257263460413f45100123512350 0xe0040000 172 [0x6c7015c600d0400a83026c202bc1032c000f450008569,0x6c300f4200029ab]]
def set18_70_160 : List Pair := (Classify.Pack.Term.reps18_70.drop 160).zip [.s 0x1100250814007600000500102004000c0000000008006100080421060004240017,.a 0xb2438a235790748815277134660312f34500142514250 0x800a0000 8 [0x714048802c30003569,0x483000168a,0x38203c000029ab],.s 0x8000908000002004100010000000008210100180000510200110200730400012f,.s 0x4202840302000202044003000321420060000601440100000013c800500022033c1200,.s 0x6020300000508000100080042004200420042040104200111011006200113000a0425,.s 0x400060004010300080025000000000004025003001403021000140010014c0027,.a 0xb2834a263890456815466701371423f45200123512350 0x40020000 1 [0x610081000257a,0x186030804001010004789],.a 0xb2834a235690457814354526770312f36100152615260 0x60060154 5 [0x1030001689,0x1c40203000278a,0xc000019ab]]
def set18_70_168 : List Pair := (Classify.Pack.Term.reps18_70.drop 168).zip [.s 0x200080008000101000000000000000005045109000001004100550c0800040228,.s 0x30009010800010100000000000000000404510065091800040c02002300410a20,.a 0xb2834a2738904578174570346f4120361520152615260 0xc0000000 44 [0x82805840050602108050081b00000656a,0x800001689,0xa0804c000029ab],.s 0x2202850244100e000700080875002112410044045401000230108c04230873082a0324,.s 0x90022010808090019000200000000080000580423010900180c02017201090a20,.s 0x5000400060006000300210000000000310c0400230c0a060201000c0101490001,.s 0x14000004980042090d0005004200600a00000012510003021101190620020004030222,.a 0xb2834a2357904588134770312f3560461520152615260 0x20000378 1 [0x3080810002679,0x30c08200029ab]]
def set18_70_176 : List Pair := (Classify.Pack.Term.reps18_70.drop 176).zip [.s 0x8000a0100000d0008000200000000000300180c000203004100030271002d0606,.s 0xa00080806004500080201000000000012041418020200040000030670002d0117,.a 0xb2834a2358907458143771524f4601613250123512350 0xa0020000 16 [0x382026040a43000367a,0x29080b010002689,0xcc000019ab],.s 0xa02010022100b034412024122034204600406105c0924068c00000024002203501203,.s 0x2400240006040212080065000000000020002500000c0100021104020810510020,.s 0x120010000a080000081800000000001204045101000401040000040030024c0122,.s 0x30305030600120009040c00000000002100310223065912410400000900020908,.a 0xb2834a273690745813477163560425f41200152315230 0x80060000 14 [0x5860582000258a,0xa8201c00002689,0x50405c100029ab]]
def set18_70_184 : List Pair := (Classify.Pack.Term.reps18_70.drop 184).zip [.s 0x602060000010104140040002900400040004006000202081102100620001802d50123,.s 0x10001000500000100000300000000000104000062040c01090003007900200202,.s 0x10001200020000080000020000000008000050040001000500000200700004022e,.s 0x200020006000002000003000000000032040c0001040009010002007902000022,.s 0x101080009004c0104060100000000050900080545063802490020005108081323,.s 0x600010600010a000c0064004300420042054112500003024104590500025908010406,.a 0xb2834a253790748817357264560413f41200152315230 0x20020157 1 [0xc0000168a,0x8000019ab],.s 0x600030406060400000041002000400040001800500103005010000000003000910005]
def set18_70_192 : List Pair := (Classify.Pack.Term.reps18_70.drop 192).zip [.s 0x40006000200020008000d000000000004027103020c00040100040018014c0027,.a 0xb2834a273590748813577143660412f45200152315230 0x20040000 2 [0xc00001569,0x3040c000029ab],.s 0x60003011200320e0603420042004200600024015e01441100011c092201100124050d,.a 0xb2834a253790748813577162460423f45100123512350 0xa0020000 2 [0xa810001569,0x140c03c203b040740000468a,0x2c000019ab],.s 0x6000200110212060703410042004209600024010a00440126014208000138000c0501,.s 0x600030000001103050307004200420810011641480124023001560800010a011a030b,.a 0xb2834a253790748817357264560314f31200152415240 0x20000157 1 [0xc00001569],.s 0x110018010800090845050200000000080302040022000a014b0002006101080629]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_70_0 : good 18 openCases18_70 set18_70_0 = true := by decide +kernel
  private theorem pass18_70_8 : good 18 openCases18_70 set18_70_8 = true := by decide +kernel
  private theorem pass18_70_16 : good 18 openCases18_70 set18_70_16 = true := by decide +kernel
  private theorem pass18_70_24 : good 18 openCases18_70 set18_70_24 = true := by decide +kernel
  private theorem pass18_70_32 : good 18 openCases18_70 set18_70_32 = true := by decide +kernel
  private theorem pass18_70_40 : good 18 openCases18_70 set18_70_40 = true := by decide +kernel
  private theorem pass18_70_48 : good 18 openCases18_70 set18_70_48 = true := by decide +kernel
  private theorem pass18_70_56 : good 18 openCases18_70 set18_70_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_70_64 : good 18 openCases18_70 set18_70_64 = true := by decide +kernel
  private theorem pass18_70_72 : good 18 openCases18_70 set18_70_72 = true := by decide +kernel
  private theorem pass18_70_80 : good 18 openCases18_70 set18_70_80 = true := by decide +kernel
  private theorem pass18_70_88 : good 18 openCases18_70 set18_70_88 = true := by decide +kernel
  private theorem pass18_70_96 : good 18 openCases18_70 set18_70_96 = true := by decide +kernel
  private theorem pass18_70_104 : good 18 openCases18_70 set18_70_104 = true := by decide +kernel
  private theorem pass18_70_112 : good 18 openCases18_70 set18_70_112 = true := by decide +kernel
  private theorem pass18_70_120 : good 18 openCases18_70 set18_70_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_70_128 : good 18 openCases18_70 set18_70_128 = true := by decide +kernel
  private theorem pass18_70_136 : good 18 openCases18_70 set18_70_136 = true := by decide +kernel
  private theorem pass18_70_144 : good 18 openCases18_70 set18_70_144 = true := by decide +kernel
  private theorem pass18_70_152 : good 18 openCases18_70 set18_70_152 = true := by decide +kernel
  private theorem pass18_70_160 : good 18 openCases18_70 set18_70_160 = true := by decide +kernel
  private theorem pass18_70_168 : good 18 openCases18_70 set18_70_168 = true := by decide +kernel
  private theorem pass18_70_176 : good 18 openCases18_70 set18_70_176 = true := by decide +kernel
  private theorem pass18_70_184 : good 18 openCases18_70 set18_70_184 = true := by decide +kernel
  private theorem pass18_70_192 : good 18 openCases18_70 set18_70_192 = true := by decide +kernel
end
def table18_70 := set18_70_0 ++ set18_70_8 ++ set18_70_16 ++ set18_70_24 ++ set18_70_32 ++ set18_70_40 ++ set18_70_48 ++ set18_70_56 ++ set18_70_64 ++ set18_70_72 ++ set18_70_80 ++ set18_70_88 ++ set18_70_96 ++ set18_70_104 ++ set18_70_112 ++ set18_70_120 ++ set18_70_128 ++ set18_70_136 ++ set18_70_144 ++ set18_70_152 ++ set18_70_160 ++ set18_70_168 ++ set18_70_176 ++ set18_70_184 ++ set18_70_192
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_70 : Eliminate 18 Classify.Pack.Term.reps18_70 openCases18_70 := by
  exact Audit.Short.finish table18_70 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_70_0 pass18_70_8) pass18_70_16) pass18_70_24) pass18_70_32) pass18_70_40) pass18_70_48) pass18_70_56) pass18_70_64) pass18_70_72) pass18_70_80) pass18_70_88) pass18_70_96) pass18_70_104) pass18_70_112) pass18_70_120) pass18_70_128) pass18_70_136) pass18_70_144) pass18_70_152) pass18_70_160) pass18_70_168) pass18_70_176) pass18_70_184) pass18_70_192) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_70 : List Nat := []
theorem final18_70 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_70 retained18_70 :=
  finish18 _ _ _ screened18_70 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_71 : Certificate := ([(0,8),(0,10),(0,11),(1,9),(2,9),(3,9),(4,10),(5,11),(6,11),(7,11),(8,10),(8,11)],[4,9,10,11,0,8,1,2,3,5,6,7],2293444,72)
end Orchard.Orbit
namespace Orchard.Stage
def s18_71_0 : List Triple := Classify.Keys.row 6 0x1ab23b49b07959a689
def s18_71_1 : List Triple := Classify.Keys.row 6 0x14b23b9ab079489569
def s18_71_2 : List Triple := Classify.Keys.row 6 0x14b23b9ab079469589
def s18_71_3 : List Triple := Classify.Keys.row 3 0x1ab23b49b
def s18_71_4 : List Triple := Classify.Keys.row 3 0x14b23b9ab
def s18_71_5 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_71_0 : List (List Triple) := [s18_71_0]
private def maps18_71_0 : List Nat := [946149405791011376695427050242048,946150566359798206739692466208768,946149478326560553577300701216768,946150711430896560499574297591808,946151799464134213669697003716608,945992255088196050438823443038208]
def kids18_71_1 : List (List Triple) := [s18_71_1,s18_71_2]
private def maps18_71_1 : List Nat := [945993415674691754797715562037248,945992255105904924749584675504128,945992110034806570989702844121088,946149405791011376695427050242049,946150566359798206739692466208769,946150566359798206739692466208768,946149478326560553577300701216769,946150711430896560499574297591809,946150711430896560499574297591808,946151799464134213669697003716609,945990949448310866634676195688449,946151799446425339358935771250688]
def kids18_71_2 : List (List Triple) := [s18_71_3,s18_71_4]
private def maps18_71_2 : List Nat := [946151871963158837281760201146369,946151871963158837281760201146368,946151871998576585903282607095809,946151871998576585903282607095808,945990949448310866634676195688449,945990949448310866634676195688448]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_71_0 : allSteps graph18_71.1 kids18_71_0 (starPaths graph18_71.1 s18_71_3 0xba8765432109 8) maps18_71_0 = true := by decide +kernel
  theorem branch18_71_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_71_0, Remainder graph18_71.1 B m keys) :
      Remainder graph18_71.1 s18_71_3 m keys :=
    reduce 0xba8765432109 8 maps18_71_0 pass18_71_0 h
  private theorem pass18_71_1 : allSteps graph18_71.1 kids18_71_1 (starPaths graph18_71.1 s18_71_4 0xba8765432109 8) maps18_71_1 = true := by decide +kernel
  theorem branch18_71_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_71_1, Remainder graph18_71.1 B m keys) :
      Remainder graph18_71.1 s18_71_4 m keys :=
    reduce 0xba8765432109 8 maps18_71_1 pass18_71_1 h
  private theorem pass18_71_2 : allSteps graph18_71.1 kids18_71_2 (starPaths graph18_71.1 s18_71_5 0xa9876543210b 6) maps18_71_2 = true := by decide +kernel
  theorem branch18_71_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_71_2, Remainder graph18_71.1 B m keys) :
      Remainder graph18_71.1 s18_71_5 m keys :=
    reduce 0xa9876543210b 6 maps18_71_2 pass18_71_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_71 : List Nat := [0x69a58949b45737a36826725a24823b1ab178146135079056034012,0x69a58949b45737a36827825a24623b1ab167148135079056034012,0x69a58956749b37a34826825a24723b1ab178145136079046035012,0x69a58949b45737a36826725a24823b1ab178156134079046035012,0x68959a56749b37a34826a25824723b1ab178145136079046035012,0x68959a56749b37a34827826a24523b1ab158147136079046035012,0x68959a49b45737836a27a25824623b1ab167148135079056034012,0x68959a49b47836a35727a25824623b1ab167145138079056034012,0x68959a49b45737836a27a25624823b1ab167158134079046035012,0x9ab68956a46745935734827824b23a17a15813b126079036025014,0x9ab57a56948946737834526824b23a16a15813b127079036025014,0x9ab68957945637a34826a25824723b17815a14b136067049035012,0x9ab68947845936735a27a25824623b16a15714b138079056034012,0x9ab68956745937a34826a25824723b17815a14b136079046035012,0x9ab68957a45936734826a25824723b17815614b13a079046035012,0x9ab58947846936735a27a26824523b16a15714b138079056034012,0x9ab58946945737836a26725a24823b17a16814b135079056034012,0x9ab58946945737a36826725a24823b17816a14b135079056034012,0x9ab57856948936a34727a26824523b16715a14b138079046035012,0x9ab57a56948936834727826a24523b16715814b13a079046035012]
theorem sub18_71 : reps18_71 ⊆ reps18_71 := fun _ h => h
private def u18_71_0x0 := Classify.Keys.row 7 0x1ab23b49b07959a68926a
private def u18_71_0x1 := Classify.Keys.row 7 0x1ab23b49b07959a68927a
private def u18_71_0x1x0 := Classify.Keys.row 8 0x1ab23b49b07959a68927a36a
private def u18_71_1x0 := Classify.Keys.row 7 0x14b23b9ab079489569024
private def u18_71_1x1 := Classify.Keys.row 7 0x14b23b9ab079489569034
private def u18_71_1x2 := Classify.Keys.row 7 0x14b23b9ab079489569045
private def u18_71_1x3 := Classify.Keys.row 7 0x14b23b9ab079489569046
private def u18_71_2x0 := Classify.Keys.row 7 0x14b23b9ab079469589024
private def u18_71_2x1 := Classify.Keys.row 7 0x14b23b9ab079469589034
private def u18_71_2x2 := Classify.Keys.row 7 0x14b23b9ab079469589045
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_71_0x0 : Remainder graph18_71.1 u18_71_0x0 18 reps18_71 :=
    close reps18_71 [x36,x1,x5,x0,x2,x3,x26,x11,x22,x23,x15,x32,x39,x45,x17,x34,x41,x47,x12,x13,x14,x30,x38] [946151799464134213669697003716611, 946151799464134213669697003716610, 946151871999683390547705184124932, 946151871999683390547705184124933, 946151799464134213669697003716608, 946151799464134213669697003716609, 945992255088196050438823443038212, 945991021983860043516549846663170, 945992255105904924749584675504136, 945992255088196050438823443038213, 946151871981974516236943951659015, 946151871981974516236943951659014, 945991021983860043516549846663168, 945991021983860043516549846663171, 945992255105904924749584675504134, 945991021983860043516549846663169, 945992255105904924749584675504135, 946151871981974516236943951659016] sub18_71 (by decide +kernel)
  private theorem end18_71_0x1x0 : Remainder graph18_71.1 u18_71_0x1x0 18 reps18_71 :=
    close reps18_71 [x2,x1,x5,x0,x3,x24,x26,x11,x22,x33,x34,x12,x30,x51,x15,x39,x56,x16,x40,x17,x41,x13] [946151799446425339358935771250688, 946151799446425339358935771250689, 946151871981974516236943951659012, 946151871981974516236943951659013, 946151799446425339358935771250690, 946151799446425339358935771250691, 946151871999683390547705184124935, 946151871999683390547705184124934, 945992255105904924749584675504132, 945991022001568917827311079129090, 945992255105904924749584675504133, 945992255088196050438823443038216, 945992255088196050438823443038215, 946151871999683390547705184124936, 945991022001568917827311079129088, 945991022001568917827311079129091, 945991022001568917827311079129089, 945992255088196050438823443038214] sub18_71 (by decide +kernel)
  private theorem end18_71_0x1 : Remainder graph18_71.1 u18_71_0x1 18 reps18_71 := by
    apply split_at [x36]
    have h : ends graph18_71.1 u18_71_0x1 [x36] = [u18_71_0x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_71_0x1x0,(by simp)⟩
  theorem end18_71_0 : Remainder graph18_71.1 s18_71_0 18 reps18_71 := by
    apply split_at [x28]
    have h : ends graph18_71.1 s18_71_0 [x28] = [u18_71_0x0,u18_71_0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_71_0x0,List.forall_mem_cons.mpr ⟨end18_71_0x1,(by simp)⟩⟩
  private theorem end18_71_1x0 : Remainder graph18_71.1 u18_71_1x0 18 reps18_71 :=
    close reps18_71 [x4,x0,x2,x30,x38,x39,x26,x28,x11,x23,x24,x17,x34,x47,x52,x19,x36,x49,x54] [946151871998576585903282607095818, 945992110017097696678941611655179, 945992255088196050438823443038219, 946151799463027409025274426687498] sub18_71 (by decide +kernel)
  private theorem end18_71_1x1 : Remainder graph18_71.1 u18_71_1x1 18 reps18_71 :=
    close reps18_71 [x4,x0,x1,x22,x38,x39,x34,x36,x12,x31,x32,x17,x26,x47,x52,x19,x28,x49,x54] [946151871963158837281760201146378, 945992110034806570989702844121099, 945992255105904924749584675504139, 946151799427609660403752020738058] sub18_71 (by decide +kernel)
  private theorem end18_71_1x2 : Remainder graph18_71.1 u18_71_1x2 18 reps18_71 :=
    close reps18_71 [x1,x0,x2,x22,x30,x47,x49,x14,x23,x31,x17,x26,x34,x52,x19,x28,x36,x54] [946151799464134213669697003716626, 946151799464134213669697003716627, 946151799446425339358935771250707, 946151799446425339358935771250706] sub18_71 (by decide +kernel)
  private theorem end18_71_1x3 : Remainder graph18_71.1 u18_71_1x3 18 reps18_71 :=
    close reps18_71 [x1,x0,x2,x22,x30,x52,x54,x15,x24,x32,x17,x26,x34,x47,x19,x28,x36,x49] [946151871999683390547705184124946, 946151871999683390547705184124947, 946151871981974516236943951659027, 946151871981974516236943951659026] sub18_71 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_71_1 : Remainder graph18_71.1 s18_71_1 18 reps18_71 := by
    apply split_at [x3]
    have h : ends graph18_71.1 s18_71_1 [x3] = [u18_71_1x0,u18_71_1x1,u18_71_1x2,u18_71_1x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_71_1x0,List.forall_mem_cons.mpr ⟨end18_71_1x1,List.forall_mem_cons.mpr ⟨end18_71_1x2,List.forall_mem_cons.mpr ⟨end18_71_1x3,(by simp)⟩⟩⟩⟩
  private theorem end18_71_2x0 : Remainder graph18_71.1 u18_71_2x0 18 reps18_71 :=
    close reps18_71 [x41,x0,x2,x4,x30,x38,x26,x28,x11,x23,x24,x17,x34,x52,x19,x36,x49,x54,x12,x14,x15,x32,x45] [946151871981974516236943951659025, 946151871981974516236943951659024, 945990949466019740945437428154385, 945992109998282017723757861142537, 945990949466019740945437428154384, 946151799463027409025274426687497, 946151871981974516236943951659023, 946151799446425339358935771250700, 945992110017097696678941611655182, 945992110017097696678941611655181] sub18_71 (by decide +kernel)
  private theorem end18_71_2x1 : Remainder graph18_71.1 u18_71_2x1 18 reps18_71 :=
    close reps18_71 [x41,x0,x1,x4,x22,x38,x34,x36,x12,x31,x32,x17,x26,x52,x19,x28,x49,x54,x11,x14,x15,x24,x45] [946151871999683390547705184124945, 946151871999683390547705184124944, 945990949448310866634676195688465, 945992110033699766345280267091977, 945990949448310866634676195688464, 946151799427609660403752020738057, 946151871999683390547705184124943, 946151799464134213669697003716620, 945992110034806570989702844121102, 945992110034806570989702844121101] sub18_71 (by decide +kernel)
  private theorem end18_71_2x2 : Remainder graph18_71.1 u18_71_2x2 18 reps18_71 :=
    close reps18_71 [x1,x0,x2,x41,x22,x30,x49,x14,x23,x31,x45,x17,x26,x34,x52,x19,x28,x36,x54] [945992110017097696678941611655180, 945990949448310866634676195688463, 946151799464134213669697003716621, 946151799464134213669697003716622, 946151799446425339358935771250701, 946151799446425339358935771250702, 945992110034806570989702844121100, 945990949466019740945437428154383] sub18_71 (by decide +kernel)
  theorem end18_71_2 : Remainder graph18_71.1 s18_71_2 18 reps18_71 := by
    apply split_at [x3]
    have h : ends graph18_71.1 s18_71_2 [x3] = [u18_71_2x0,u18_71_2x1,u18_71_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_71_2x0,List.forall_mem_cons.mpr ⟨end18_71_2x1,List.forall_mem_cons.mpr ⟨end18_71_2x2,(by simp)⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_71_0 : Remainder graph18_71.1 s18_71_3 18 reps18_71 := by
    apply branch18_71_0
    unfold kids18_71_0
    exact List.forall_mem_cons.mpr ⟨end18_71_0,(by simp)⟩
  private theorem joined18_71_1 : Remainder graph18_71.1 s18_71_4 18 reps18_71 := by
    apply branch18_71_1
    unfold kids18_71_1
    exact List.forall_mem_cons.mpr ⟨end18_71_1,List.forall_mem_cons.mpr ⟨end18_71_2,(by simp)⟩⟩
  private theorem joined18_71_2 : Remainder graph18_71.1 s18_71_5 18 reps18_71 := by
    apply branch18_71_2
    unfold kids18_71_2
    exact List.forall_mem_cons.mpr ⟨joined18_71_0,List.forall_mem_cons.mpr ⟨joined18_71_1,(by simp)⟩⟩
end
theorem checked18_71 : Pack.Checked graph18_71.1 18 reps18_71 :=
  Orchard.Stage.finish joined18_71_2
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases18_71 : List Nat := []
def set18_71_0 : List Pair := (Classify.Pack.Term.reps18_71.drop 0).zip [.s 0x4306030001000c051201000000000000060100014600000100081e0203,.s 0x30000000100040000010400000000000401020006000001000014001e,.s 0x12000000000012090200000304000000000a0201080110000000020002041d,.s 0x1000000120204000000120000000003000002010e0000010800020809,.s 0x4300000a0300010906010000440000000000060118014600000100081e0703,.s 0x300000000000100040000011c00000000010200040006000001000012031b,.s 0x1000100000000000401040000000000060102000600000102001e0014,.s 0x300000009000000040008000000000306010600020000020000020517]
def set18_71_8 : List Pair := (Classify.Pack.Term.reps18_71.drop 8).zip [.s 0x30303000000000104001200000000000a0012010e0000010200040205,.s 0x100000000a08000402020700060000000000000a02000002040003003101280112,.s 0x1101100826010504100501000000000000022a000002100c20000900191022,.s 0x410002000305020002000a0000000204020000014a0102000001400452,.s 0x60000000104100002004200420002000240420000040401000102050a000202b0011f,.s 0x20000020200030001100004012803460000020c00100000000200220112003e034e,.s 0x5000001020021001a000001060230000003000036000000000306020001300a0b,.s 0x100000010040900120302010000020000000800620000000c040a021a052c0c4f]
def set18_71_16 : List Pair := (Classify.Pack.Term.reps18_71.drop 16).zip [.a 0xb14239074681624403577a126a2536f35100125612560 0x40040000 1 [0x3080a181010003378,0x6101410002589,0x8000019ab],.s 0x208000a00430511001101040400052400000206021200000006002804480808050a,.s 0x100000000000070240030609020046000008080112000001080000030a01580e16,.s 0x101000104021a02040000011000000200012c000000000022001a00360312]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_71_0 : good 18 openCases18_71 set18_71_0 = true := by decide +kernel
  private theorem pass18_71_8 : good 18 openCases18_71 set18_71_8 = true := by decide +kernel
  private theorem pass18_71_16 : good 18 openCases18_71 set18_71_16 = true := by decide +kernel
end
def table18_71 := set18_71_0 ++ set18_71_8 ++ set18_71_16
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_71 : Eliminate 18 Classify.Pack.Term.reps18_71 openCases18_71 := by
  exact Audit.Short.finish table18_71 (Audit.Short.merge (Audit.Short.merge pass18_71_0 pass18_71_8) pass18_71_16) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_71 : List Nat := []
theorem final18_71 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_71 retained18_71 :=
  finish18 _ _ _ screened18_71 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_72 : Certificate := ([(0,8),(1,9),(1,10),(1,11),(2,9),(2,10),(2,11),(3,9),(4,10),(5,11),(6,11),(7,11)],[11,0,8,1,2,3,4,9,10,5,6,7],1875828,48)
end Orchard.Orbit
namespace Orchard.Stage
def s18_72_0 : List Triple := Classify.Keys.row 6 0xab38b49b07959a689
def s18_72_1 : List Triple := Classify.Keys.row 6 0xab38b49b07956989a
def s18_72_2 : List Triple := Classify.Keys.row 6 0xab34b89b07946959a
def s18_72_3 : List Triple := Classify.Keys.row 6 0xab34b89b04959a679
def s18_72_4 : List Triple := Classify.Keys.row 6 0x4b38b9ab079489569
def s18_72_5 : List Triple := Classify.Keys.row 6 0x4b38b9ab079469589
def s18_72_6 : List Triple := Classify.Keys.row 3 0xab38b49b
def s18_72_7 : List Triple := Classify.Keys.row 3 0xab34b89b
def s18_72_8 : List Triple := Classify.Keys.row 3 0x4b38b9ab
def s18_72_9 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_72_0 : List (List Triple) := [s18_72_0,s18_72_1]
private def maps18_72_0 : List Nat := [946150566359798206739692466208769,946149405791011376695427050242048,946150566359798206739692466208768,946150711430896560499574297591809,946149478326560553577300701216768,946150711430896560499574297591808,946151799463027409025274426687489,946151799464134213669697003716608,946151871998576585903282607095808]
def kids18_72_1 : List (List Triple) := [s18_72_2,s18_72_3]
private def maps18_72_1 : List Nat := [946149478326560553577300701216769,946151799464134213669697003716609,946150711429789755855151720562689,946149405791011376695427050242048,946150566359798206739692466208768,946149478326560553577300701216768,946150711430896560499574297591808,946151799464134213669697003716608,946151871998576585903282607095808]
def kids18_72_2 : List (List Triple) := [s18_72_4,s18_72_5]
private def maps18_72_2 : List Nat := [946149405791011376695427050242049,946150566359798206739692466208769,946150566359798206739692466208768,946149478326560553577300701216769,946150711430896560499574297591809,946150711430896560499574297591808,946151799464134213669697003716609,946151871998576585903282607095809,946151799463027409025274426687488]
def kids18_72_3 : List (List Triple) := [s18_72_6,s18_72_7,s18_72_8]
private def maps18_72_3 : List Nat := [945993415674691754797715562037250,945993415674691754797715562037248,941237259430715070184723892011010,941239725640493888681424602923008,945993415674691754797715562037249,941398181965485524431414225010688,941237259430715070184723892011009,946149405789904572051004473212928]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_72_0 : allSteps graph18_72.1 kids18_72_0 (starPaths graph18_72.1 s18_72_6 0xba8765432109 8) maps18_72_0 = true := by decide +kernel
  theorem branch18_72_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_72_0, Remainder graph18_72.1 B m keys) :
      Remainder graph18_72.1 s18_72_6 m keys :=
    reduce 0xba8765432109 8 maps18_72_0 pass18_72_0 h
  private theorem pass18_72_1 : allSteps graph18_72.1 kids18_72_1 (starPaths graph18_72.1 s18_72_7 0xba8765432109 8) maps18_72_1 = true := by decide +kernel
  theorem branch18_72_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_72_1, Remainder graph18_72.1 B m keys) :
      Remainder graph18_72.1 s18_72_7 m keys :=
    reduce 0xba8765432109 8 maps18_72_1 pass18_72_1 h
  private theorem pass18_72_2 : allSteps graph18_72.1 kids18_72_2 (starPaths graph18_72.1 s18_72_8 0xba8765432109 8) maps18_72_2 = true := by decide +kernel
  theorem branch18_72_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_72_2, Remainder graph18_72.1 B m keys) :
      Remainder graph18_72.1 s18_72_8 m keys :=
    reduce 0xba8765432109 8 maps18_72_2 pass18_72_2 h
  private theorem pass18_72_3 : allSteps graph18_72.1 kids18_72_3 (starPaths graph18_72.1 s18_72_9 0xa9876543210b 6) maps18_72_3 = true := by decide +kernel
  theorem branch18_72_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_72_3, Remainder graph18_72.1 B m keys) :
      Remainder graph18_72.1 s18_72_9 m keys :=
    reduce 0xa9876543210b 6 maps18_72_3 pass18_72_3 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_72 : List Nat := [0x9ab68a57948945638b36735a27823415814712607a06904b025013,0x9ab68a58947945638b36735a27823415714812607a06904b025013,0x9ab68a57948945638b35a34727823616715812407a06904b025013,0x9ab78968a56745938b35a34724823615814612707a06904b025013,0x9ab68a58956747938b35a34624823717814512607a06904b025013,0x9ab78968a56745938b35a34624823715814712607a06904b025013,0x9ab78958a46745938b36a25624823716815713407a06904b035012,0x9ab78958a46745938b36a35726823415614812707a06904b025013,0x9ab58a57948946738b36a26824523717815613407a06904b035012,0x9ab58a57948946738b36a34526823717815612407a06904b025013,0x9ab68967a58a45938b34725724823617814613507905604b03a012,0x9ab68a57a56948938b36734525824717814612307904b03a026015,0x89b68a59a4794583ab36725724623817815613407a06904b035012,0x89b68a59a4794563ab37825724823616715813407a06904b035012,0x89b68a59a5674793ab34825824623717814513607a06904b035012,0x89b68a59a5784793ab34626724523815614813707a06904b035012,0x89b68a59a4794563ab35734827823616715812407a06904b025013,0x89b68a57a5694793ab34825824623717814513609a06704b035012,0x8ab67959a48945736a35834b26823717815612409b07a046025013,0x8ab68959a56747936a35834b24823717814512609b07a046025013,0x8ab67959a56848936a35734b24723817814512609b07a046025013,0x8ab69a58956747936835a34b24823717814512609b07a046025013,0x8ab78969a56745936835a34b24823715814712609b07a046025013,0x8ab69a57956848936735a34b24723817814512609b07a046025013,0x89a67956a48b4593ab35834727823616815712409b07a046025013,0x89a67956a48b4593ab36835727823415814712609b07a046025013,0x78969a58a48b4593ab35634726723816815712409b07a046025013,0x89b67a59a47846938a35734b2582361681451270ab079056024013,0x89b67a59a46945838a35734b2782361681471250ab079056024013,0x89b78a59a46945836a35734b2672381681471250ab079056024013,0x89b68a59a46945737a35834b2782361671481250ab079056024013,0x89b78a59a46945736a35834b2682371671481250ab079056024013,0x89b69a58a57946837a34b2562472381781451360ab067049035012,0x89b69a67857a45938a34b2562482371581471360ab079046035012,0x89b69a67858a45937a34b2562472381571481360ab079046035012,0x89b69a58a47845937a35634b2672381681571240ab079046025013,0x89b69a57a47845938a35634b2682371671581240ab079046025013,0x89b69a67857a45938a35634b2482371581471260ab079046025013,0x89b78a69a56745936835a34b2482371581471260ab079046025013,0x89a67a56949b46845738b35a2582371781361240ab079034026015,0x89a67a56949b45838b35a3472782361681571240ab079046025013,0x89a67a57856949b38b35a3472482361681451270ab079046025013,0x78a69a58949b45738b35a3462682371671481250ab079056024013,0x78a69a58949b45738b36735a2682341561481270ab079046025013,0x78a69a58956749b38b35a3472482361681451270ab079046025013,0x89a57a56949b47838b36a2682452371671581340ab079046035012,0x89a57a56949b47838b36a3452682371671581240ab079046025013,0x89a67857a56949b38b36a3452482371581471260ab079046025013,0x78a68959a49b45738b36a2582462371671481350ab079056034012,0x78a68959a49b45738b36a2562482371671581340ab079046035012,0x78a68959a56749b38b36a3452482371581471260ab079046025013]
theorem sub18_72 : reps18_72 ⊆ reps18_72 := fun _ h => h
private def u18_72_0x0 := Classify.Keys.row 7 0x0ab38b49b07959a68978a
private def u18_72_0x0x0 := Classify.Keys.row 8 0x0ab38b49b07959a68978a36a
private def u18_72_0x0x0x0 := Classify.Keys.row 9 0x0ab38b49b07959a68978a36a128
private def u18_72_0x0x0x1 := Classify.Keys.row 9 0x0ab38b49b07959a68978a36a148
private def u18_72_0x0x0x2 := Classify.Keys.row 9 0x0ab38b49b07959a68978a36a158
private def u18_72_1x0 := Classify.Keys.row 7 0x0ab38b49b07956989a35a
private def u18_72_1x1 := Classify.Keys.row 7 0x0ab38b49b07956989a57a
private def u18_72_1x1x0 := Classify.Keys.row 8 0x0ab38b49b07956989a57a36a
private def u18_72_2x0 := Classify.Keys.row 7 0x0ab34b89b07946959a36a
private def u18_72_2x1 := Classify.Keys.row 7 0x0ab34b89b07946959a37a
private def u18_72_2x2 := Classify.Keys.row 7 0x0ab34b89b07946959a38a
private def u18_72_3x0 := Classify.Keys.row 7 0x0ab34b89b04959a67936a
private def u18_72_3x0x0 := Classify.Keys.row 8 0x0ab34b89b04959a67936a78a
private def u18_72_3x0x0x0 := Classify.Keys.row 9 0x0ab34b89b04959a67936a78a016
private def u18_72_3x0x0x1 := Classify.Keys.row 9 0x0ab34b89b04959a67936a78a026
private def u18_72_3x0x0x2 := Classify.Keys.row 9 0x0ab34b89b04959a67936a78a056
private def u18_72_3x1 := Classify.Keys.row 7 0x0ab34b89b04959a67968a
private def u18_72_3x1x0 := Classify.Keys.row 8 0x0ab34b89b04959a67968a37a
private def u18_72_4x0 := Classify.Keys.row 7 0x04b38b9ab07948956903a
private def u18_72_4x1 := Classify.Keys.row 7 0x04b38b9ab07948956905a
private def u18_72_4x2 := Classify.Keys.row 7 0x04b38b9ab07948956906a
private def u18_72_5x0 := Classify.Keys.row 7 0x04b38b9ab07946958968a
private def u18_72_5x1 := Classify.Keys.row 7 0x04b38b9ab07946958978a
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_72_0x0x0x0 : Remainder graph18_72.1 u18_72_0x0x0x0 18 reps18_72 :=
    close reps18_72 [x41,x0,x1,x2,x5,x3,x12,x15,x16,x13,x21,x24,x25,x33,x51] [941238565071707058633293716389903, 941238565070600253988871139360781, 941238565070600253988871139360783, 941238565070600253988871139360780, 941238565071707058633293716389901, 941238565070600253988871139360782, 941238565071707058633293716389900, 941238565071707058633293716389902] sub18_72 (by decide +kernel)
  private theorem end18_72_0x0x0x1 : Remainder graph18_72.1 u18_72_0x0x0x1 18 reps18_72 :=
    close reps18_72 [x26,x0,x2,x3,x5,x1,x12,x15,x16,x11,x30,x33,x21,x39,x40,x51] [946151871999683390547705184124976, 946151871998576585903282607095857, 946151799464134213669697003716650, 946151799464134213669697003716651, 946151871998576585903282607095858, 941238565071707058633293716389904, 946151799463027409025274426687532, 941398109428829542908983467573274] sub18_72 (by decide +kernel)
  private theorem end18_72_0x0x0x2 : Remainder graph18_72.1 u18_72_0x0x0x2 18 reps18_72 :=
    close reps18_72 [x26,x0,x2,x4,x5,x1,x12,x15,x16,x11,x31,x33,x21,x45,x46,x51] [946151871998576585903282607095856, 946151871999683390547705184124977, 946151871999683390547705184124978, 946151799464134213669697003716652, 946151799463027409025274426687530, 941398109429936347553406044602394, 946151799463027409025274426687531, 941238565070600253988871139360784] sub18_72 (by decide +kernel)
  private theorem end18_72_0x0x0 : Remainder graph18_72.1 u18_72_0x0x0 18 reps18_72 := by
    apply split_at [x17]
    have h : ends graph18_72.1 u18_72_0x0x0 [x17] = [u18_72_0x0x0x0,u18_72_0x0x0x1,u18_72_0x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_72_0x0x0x0,List.forall_mem_cons.mpr ⟨end18_72_0x0x0x1,List.forall_mem_cons.mpr ⟨end18_72_0x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_72_0x0 : Remainder graph18_72.1 u18_72_0x0 18 reps18_72 := by
    apply split_at [x36]
    have h : ends graph18_72.1 u18_72_0x0 [x36] = [u18_72_0x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_72_0x0x0,(by simp)⟩
  theorem end18_72_0 : Remainder graph18_72.1 s18_72_0 18 reps18_72 := by
    apply split_at [x61]
    have h : ends graph18_72.1 s18_72_0 [x61] = [u18_72_0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_72_0x0,(by simp)⟩
  private theorem end18_72_1x0 : Remainder graph18_72.1 u18_72_1x0 18 reps18_72 :=
    close reps18_72 [x54,x2,x4,x0,x1,x3,x12,x21,x30,x32,x47,x14,x23,x38,x17,x26,x41,x52,x11,x13,x22] [946151871999683390547705184124968, 946151871999683390547705184124969, 946151799464134213669697003716654, 946151799464134213669697003716655, 946151871998576585903282607095848, 946151871998576585903282607095849, 946151799463027409025274426687534, 946151799463027409025274426687535, 946151871999683390547705184124967, 941238420000608704873411885006865, 946151871998576585903282607095847, 941238419999501900228989307977745, 941398181964378719786991647981592, 941398181964378719786991647981593, 941398181965485524431414225010712, 941398181965485524431414225010713, 946151799464134213669697003716653, 946151799463027409025274426687533] sub18_72 (by decide +kernel)
  private theorem end18_72_1x1x0 : Remainder graph18_72.1 u18_72_1x1x0 18 reps18_72 :=
    close reps18_72 [x5,x2,x4,x0,x1,x31,x33,x12,x21,x47,x14,x23,x51,x52,x15,x24,x56,x16,x25,x17,x26,x11] [946151799463027409025274426687528, 946151799463027409025274426687529, 946151799464134213669697003716647, 941238565071707058633293716389905, 941398109428829542908983467573273, 941398109428829542908983467573272, 946151799464134213669697003716648, 946151799464134213669697003716649, 946151799463027409025274426687527, 941238565070600253988871139360785, 941398109429936347553406044602393, 941398109429936347553406044602392, 946151871999683390547705184124974, 946151871999683390547705184124975, 946151871998576585903282607095854, 946151871998576585903282607095855, 946151871998576585903282607095853, 946151871999683390547705184124973] sub18_72 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_72_1x1 : Remainder graph18_72.1 u18_72_1x1 18 reps18_72 := by
    apply split_at [x36]
    have h : ends graph18_72.1 u18_72_1x1 [x36] = [u18_72_1x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_72_1x1x0,(by simp)⟩
  theorem end18_72_1 : Remainder graph18_72.1 s18_72_1 18 reps18_72 := by
    apply split_at [x49]
    have h : ends graph18_72.1 s18_72_1 [x49] = [u18_72_1x0,u18_72_1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_72_1x0,List.forall_mem_cons.mpr ⟨end18_72_1x1,(by simp)⟩⟩
  private theorem end18_72_2x0 : Remainder graph18_72.1 u18_72_2x0 18 reps18_72 :=
    close reps18_72 [x58,x2,x3,x5,x12,x21,x31,x33,x13,x22,x38,x40,x15,x24,x45,x51,x11] [946151871999683390547705184124959, 946151871999683390547705184124957, 946151799464134213669697003716646, 941239725640493888681424602923039, 946151871998576585903282607095839, 946151871998576585903282607095837, 941239653104944711803416422514726, 941239725639387084037002025893919, 941398109429936347553406044602390, 941239725639387084037002025893917, 941239725640493888681424602923037, 945993343139142577919707381628950] sub18_72 (by decide +kernel)
  private theorem end18_72_2x1 : Remainder graph18_72.1 u18_72_2x1 18 reps18_72 :=
    close reps18_72 [x54,x2,x3,x0,x1,x4,x12,x21,x31,x32,x40,x13,x22,x38,x16,x25,x46,x51,x11,x14,x23] [946151871999683390547705184124958, 941237331967371051711020120014882, 941238565071707058633293716389918, 946151799464134213669697003716643, 946151871998576585903282607095838, 941237331966264247066597542985762, 941238565070600253988871139360798, 946151799463027409025274426687523, 941398109429936347553406044602389, 945992255104798120105162098475027, 945991022001568917827311079129109, 945992255105904924749584675504147, 941237331966264247066597542985763, 941398181965485524431414225010707, 941237331967371051711020120014883, 941398181964378719786991647981587, 946151799464134213669697003716642, 946151799463027409025274426687522] sub18_72 (by decide +kernel)
  private theorem end18_72_2x2 : Remainder graph18_72.1 u18_72_2x2 18 reps18_72 :=
    close reps18_72 [x54,x2,x3,x0,x1,x4,x12,x21,x31,x32,x41,x13,x22,x38,x17,x26,x47,x52,x11,x14,x23] [946151871999683390547705184124956, 946151871999683390547705184124955, 946151799464134213669697003716645, 946151799464134213669697003716644, 946151871998576585903282607095836, 946151871998576585903282607095835, 946151799463027409025274426687525, 946151799463027409025274426687524, 941398109429936347553406044602391, 941237331966264247066597542985760, 941398109428829542908983467573271, 941237331967371051711020120014880, 941398181965485524431414225010706, 941398181965485524431414225010708, 941398181964378719786991647981586, 941398181964378719786991647981588, 946151799464134213669697003716641, 946151799463027409025274426687521] sub18_72 (by decide +kernel)
  theorem end18_72_2 : Remainder graph18_72.1 s18_72_2 18 reps18_72 := by
    apply split_at [x36]
    have h : ends graph18_72.1 s18_72_2 [x36] = [u18_72_2x0,u18_72_2x1,u18_72_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_72_2x0,List.forall_mem_cons.mpr ⟨end18_72_2x1,List.forall_mem_cons.mpr ⟨end18_72_2x2,(by simp)⟩⟩⟩
  private theorem end18_72_3x0x0x0 : Remainder graph18_72.1 u18_72_3x0x0x0 18 reps18_72 :=
    close reps18_72 [x2,x6,x1,x39,x52,x24,x12,x13,x16,x17,x11,x33,x34,x21,x40] [941239653104944711803416422514725, 941239653104944711803416422514721, 941239725640493888681424602923036, 945993415673584950153292985008146, 941239725640493888681424602923035, 941239653104944711803416422514724] sub18_72 (by decide +kernel)
  private theorem end18_72_3x0x0x1 : Remainder graph18_72.1 u18_72_3x0x0x1 18 reps18_72 :=
    close reps18_72 [x2,x6,x0,x39,x52,x15,x21,x22,x25,x26,x11,x33,x34,x12,x40] [941239653103837907158993845485605, 941239653103837907158993845485601, 941239725639387084037002025893916, 945993415674691754797715562037266, 941239725639387084037002025893915, 941239653103837907158993845485604] sub18_72 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_72_3x0x0x2 : Remainder graph18_72.1 u18_72_3x0x0x2 18 reps18_72 :=
    close reps18_72 [x2,x6,x0,x39,x52,x15,x31,x33,x34,x12,x38,x40,x41,x46,x47,x14] [945993343138035773275284804599831, 945993415673584950153292985008148, 945993343139142577919707381628951, 945993415674691754797715562037268, 946149478325453748932878124187680, 946149478326560553577300701216800] sub18_72 (by decide +kernel)
  private theorem end18_72_3x0x0 : Remainder graph18_72.1 u18_72_3x0x0 18 reps18_72 := by
    apply split_at [x5]
    have h : ends graph18_72.1 u18_72_3x0x0 [x5] = [u18_72_3x0x0x0,u18_72_3x0x0x1,u18_72_3x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_72_3x0x0x0,List.forall_mem_cons.mpr ⟨end18_72_3x0x0x1,List.forall_mem_cons.mpr ⟨end18_72_3x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_72_3x0 : Remainder graph18_72.1 u18_72_3x0 18 reps18_72 := by
    apply split_at [x58]
    have h : ends graph18_72.1 u18_72_3x0 [x58] = [u18_72_3x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_72_3x0x0,(by simp)⟩
  private theorem end18_72_3x1x0 : Remainder graph18_72.1 u18_72_3x1x0 18 reps18_72 :=
    close reps18_72 [x6,x2,x5,x0,x1,x32,x34,x12,x21,x39,x40,x41,x13,x22,x15,x24,x56,x16,x25,x17,x26,x11] [941237331967371051711020120014885, 941237331967371051711020120014881, 941238565071707058633293716389916, 945992255104798120105162098475026, 941238565071707058633293716389915, 941237331967371051711020120014884, 941237331966264247066597542985765, 941237331966264247066597542985761, 941238565070600253988871139360796, 945992255105904924749584675504146, 941238565070600253988871139360795, 941237331966264247066597542985764, 945991022000462113182888502099991, 945992255104798120105162098475028, 945991022001568917827311079129111, 945992255105904924749584675504148, 946151799463027409025274426687520, 946151799464134213669697003716640] sub18_72 (by decide +kernel)
  private theorem end18_72_3x1 : Remainder graph18_72.1 u18_72_3x1 18 reps18_72 := by
    apply split_at [x36]
    have h : ends graph18_72.1 u18_72_3x1 [x36] = [u18_72_3x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_72_3x1x0,(by simp)⟩
  theorem end18_72_3 : Remainder graph18_72.1 s18_72_3 18 reps18_72 := by
    apply split_at [x54]
    have h : ends graph18_72.1 s18_72_3 [x54] = [u18_72_3x0,u18_72_3x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_72_3x0,List.forall_mem_cons.mpr ⟨end18_72_3x1,(by simp)⟩⟩
  private theorem end18_72_4x0 : Remainder graph18_72.1 u18_72_4x0 18 reps18_72 :=
    close reps18_72 [x4,x0,x1,x61,x49,x54,x30,x12,x21,x31,x32,x13,x22,x38,x39,x17,x26] [946151799463027409025274426687499, 941238420000608704873411885006859, 946151871999683390547705184124939, 941238565070600253988871139360779, 946151799464134213669697003716619, 941238419999501900228989307977739, 946151871998576585903282607095819, 941238565071707058633293716389899] sub18_72 (by decide +kernel)
  private theorem end18_72_4x1 : Remainder graph18_72.1 u18_72_4x1 18 reps18_72 :=
    close reps18_72 [x61,x0,x1,x2,x36,x38,x13,x22,x30,x39,x47,x14,x23,x31,x17,x26,x11,x12,x15,x21,x24] [946150566359798206739692466208776, 946150566358691402095269889179656, 941237331966264247066597542985738, 946150566359798206739692466208777, 941237331967371051711020120014858, 946150566358691402095269889179657, 946150566359798206739692466208768, 946150566359798206739692466208770, 946150566358691402095269889179648, 946150566358691402095269889179650] sub18_72 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_72_4x2 : Remainder graph18_72.1 u18_72_4x2 18 reps18_72 :=
    close reps18_72 [x61,x0,x1,x2,x36,x39,x13,x22,x30,x38,x52,x15,x24,x32,x17,x26,x11,x12,x14,x21,x23] [946150711430896560499574297591816, 946150711429789755855151720562696, 941237259430715070184723892011018, 946150711430896560499574297591817, 941237259431821874829146469040138, 946150711429789755855151720562697, 946150711430896560499574297591808, 946150711430896560499574297591810, 946150711429789755855151720562688, 946150711429789755855151720562690] sub18_72 (by decide +kernel)
  theorem end18_72_4 : Remainder graph18_72.1 s18_72_4 18 reps18_72 := by
    apply split_at [x9]
    have h : ends graph18_72.1 s18_72_4 [x9] = [u18_72_4x0,u18_72_4x1,u18_72_4x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_72_4x0,List.forall_mem_cons.mpr ⟨end18_72_4x1,List.forall_mem_cons.mpr ⟨end18_72_4x2,(by simp)⟩⟩⟩
  private theorem end18_72_5x0 : Remainder graph18_72.1 u18_72_5x0 18 reps18_72 :=
    close reps18_72 [x9,x41,x17,x26,x36,x49,x5,x0,x1,x13,x22,x30,x38,x15,x24,x32,x45,x11,x12,x14,x21,x23] [941237259431821874829146469040137, 946151799463027409025274426687498, 941237259430715070184723892011017, 946151799464134213669697003716618, 941237259430715070184723892011016, 941237259431821874829146469040136, 946150566359798206739692466208775, 946150566358691402095269889179654, 946150566358691402095269889179655, 946150566359798206739692466208774, 941237259431821874829146469040134, 941237259430715070184723892011014] sub18_72 (by decide +kernel)
  private theorem end18_72_5x1 : Remainder graph18_72.1 u18_72_5x1 18 reps18_72 :=
    close reps18_72 [x41,x17,x26,x9,x36,x49,x0,x1,x2,x4,x40,x13,x22,x30,x16,x25,x33,x46,x11,x12,x14,x21,x23] [941238420000608704873411885006850, 941238420000608704873411885006848, 941238420000608704873411885006851, 941238420000608704873411885006853, 946150711430896560499574297591809, 941238420000608704873411885006852, 941238419999501900228989307977730, 941238419999501900228989307977728, 946150566359798206739692466208771, 946150566359798206739692466208773, 946150711430896560499574297591812, 946150711429789755855151720562689] sub18_72 (by decide +kernel)
  theorem end18_72_5 : Remainder graph18_72.1 s18_72_5 18 reps18_72 := by
    apply split_at [x61]
    have h : ends graph18_72.1 s18_72_5 [x61] = [u18_72_5x0,u18_72_5x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_72_5x0,List.forall_mem_cons.mpr ⟨end18_72_5x1,(by simp)⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_72_0 : Remainder graph18_72.1 s18_72_6 18 reps18_72 := by
    apply branch18_72_0
    unfold kids18_72_0
    exact List.forall_mem_cons.mpr ⟨end18_72_0,List.forall_mem_cons.mpr ⟨end18_72_1,(by simp)⟩⟩
  private theorem joined18_72_1 : Remainder graph18_72.1 s18_72_7 18 reps18_72 := by
    apply branch18_72_1
    unfold kids18_72_1
    exact List.forall_mem_cons.mpr ⟨end18_72_2,List.forall_mem_cons.mpr ⟨end18_72_3,(by simp)⟩⟩
  private theorem joined18_72_2 : Remainder graph18_72.1 s18_72_8 18 reps18_72 := by
    apply branch18_72_2
    unfold kids18_72_2
    exact List.forall_mem_cons.mpr ⟨end18_72_4,List.forall_mem_cons.mpr ⟨end18_72_5,(by simp)⟩⟩
  private theorem joined18_72_3 : Remainder graph18_72.1 s18_72_9 18 reps18_72 := by
    apply branch18_72_3
    unfold kids18_72_3
    exact List.forall_mem_cons.mpr ⟨joined18_72_0,List.forall_mem_cons.mpr ⟨joined18_72_1,List.forall_mem_cons.mpr ⟨joined18_72_2,(by simp)⟩⟩⟩
end
theorem checked18_72 : Pack.Checked graph18_72.1 18 reps18_72 :=
  Orchard.Stage.finish joined18_72_3
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases18_72 : List Nat := [0x8ab78969a56745936835a34b24823715814712609b07a046025013]
def set18_72_0 : List Pair := (Classify.Pack.Term.reps18_72.drop 0).zip [.s 0x400040104040100030040011800480303100100010035020a00000071004002200495,.a 0xb0438a073590647814277153661245f42300132513250 0x20060136 1 [0x800001589,0xc2000168a,0xc000019ab],.a 0xb0438a073590648815277163462345f41200132513250 0xa0060000 7 [0x180c0ec20002579,0x943000168a,0x3c040a4000029ab],.s 0x40110000500040000090000340301000308410111000400300014000000120209,.s 0x4010100050101000000040156030004000024002801060010003500000120014b,.s 0x1100140001100100000804015403000003180005310002000100050000006c0144,.s 0x208000300090012000002020544112e0056010a0142001c01120030000001080508,.s 0x405040201000a040900400340042200400004004000250310003106550040116a04d2]
def set18_72_8 : List Pair := (Classify.Pack.Term.reps18_72.drop 8).zip [.s 0x220000300120051000006000042003200140d00002005040c220400000000480803,.s 0x4000000210c0000450040044210000003025109010020010c05000244004000020099,.a 0xb0438907458172446173725a660523f51300123a123a0 0xa0060000 28 [0x1060121406c301d100b02000558a,0x60408800002689,0x50805c100029ab],.s 0x8080400040010004200040810001d02000330030412000308090242420c6100490175,.a 0xb043aa075990647817237253661524f41300123512350 0x20000129 1 [0x810001458],.s 0x20008200000008002b1000000100020106415a0502010000120006242400a00110070b,.a 0xb043aa075990647817257235661324f45100123512350 0x20000129 1 [0x800001348],.s 0x200084000000010004100001200002000208020004010403040006222400a00118011f]
def set18_72_16 : List Pair := (Classify.Pack.Term.reps18_72.drop 16).zip [.s 0x40404010404000000010084004001c20100100000490019011602210044006000420116,.s 0x30002000200080002000200080000010000000100001b,.s 0x140000040200000001021105010001010800000000000101100018,.s 0x1000000000006000003030001000502080004000000000001010e0100,.s 0x100000000000600000303000100050210000400000000000101160100,.s 0x1000000060000000003030001000500090106000000000200000c0001,.k,.s 0x100000006000000000303000100050011010600000000020000140001]
def set18_72_24 : List Pair := (Classify.Pack.Term.reps18_72.drop 24).zip [.s 0x20002000300010001000101000000000000010100001b,.s 0x20002000300010001000101000000000000010100001e,.s 0x880000c000800c010000044000c02010409010102010004142400c4207801080250,.s 0x10000000000020000000100050005000501020000000001000018000a,.s 0x9000000020000000300110505000101060000000004000002000a,.a 0xb0a34a365990746816236057271435f51200132413240 0x2000079a 1 [0x80000178a],.s 0x90000000200000003000905050001010600000000040000020012,.s 0x4020000040000000002080022002000400018010002000104004000280249001001c3]
def set18_72_32 : List Pair := (Classify.Pack.Term.reps18_72.drop 32).zip [.s 0x6000000000002000803020002000203080000010000000100001b,.s 0x3000000000000000000020008000800020002001a0000000001000100001e,.s 0x3000000000000000000020008000800020002001a0000000001000100001e,.s 0x100000000000800000201000901000200001800000000001800080206,.s 0x100000000001000000201000901000200001800000000001800100206,.s 0x500000000000000100000000108000200000101180000000000010010020e,.a 0xb0a34a356990745815244607172356f61200132513250 0x2000079b 2 [0x80000178a],.s 0x1000001000000000001010000030011000c00000000000900120202]
def set18_72_40 : List Pair := (Classify.Pack.Term.reps18_72.drop 40).zip [.s 0x10000000000020003001101000001011200000000001000020009,.s 0x1000000000000000000020001000300050011010400000000010000180009,.s 0x480000410000004000800c0203402010209010102010004122000c90219013e01de,.s 0x480000c100000210008012000c00003001500000501000a122006c02108000004d0,.s 0x482001400241004000c00c200260200246008000204010012240ac02070000a0103,.s 0x30000000000040002000200020002001c0000000001000100001e,.s 0x5000000000010000102000001020001180000000000010010020b,.s 0x10000000000000000000000100201000302000100001800000000001800100203]
def set18_72_48 : List Pair := (Classify.Pack.Term.reps18_72.drop 48).zip [.s 0x30005048108000020001001c30006000401580166011821640a2204ca014a0032050f,.s 0x5048008000020001000c00106000401080122010800040a2204c6010a2116041a,.s 0x4048000050800001000c02024010004000004000400060a2000c00230010200d8]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_72_0 : good 18 openCases18_72 set18_72_0 = true := by decide +kernel
  private theorem pass18_72_8 : good 18 openCases18_72 set18_72_8 = true := by decide +kernel
  private theorem pass18_72_16 : good 18 openCases18_72 set18_72_16 = true := by decide +kernel
  private theorem pass18_72_24 : good 18 openCases18_72 set18_72_24 = true := by decide +kernel
  private theorem pass18_72_32 : good 18 openCases18_72 set18_72_32 = true := by decide +kernel
  private theorem pass18_72_40 : good 18 openCases18_72 set18_72_40 = true := by decide +kernel
  private theorem pass18_72_48 : good 18 openCases18_72 set18_72_48 = true := by decide +kernel
end
def table18_72 := set18_72_0 ++ set18_72_8 ++ set18_72_16 ++ set18_72_24 ++ set18_72_32 ++ set18_72_40 ++ set18_72_48
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_72 : Eliminate 18 Classify.Pack.Term.reps18_72 openCases18_72 := by
  exact Audit.Short.finish table18_72 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_72_0 pass18_72_8) pass18_72_16) pass18_72_24) pass18_72_32) pass18_72_40) pass18_72_48) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_72 : List Nat := []
theorem final18_72 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_72 retained18_72 :=
  finish18 _ _ _ screened18_72 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_73 : Certificate := ([(0,8),(0,10),(0,11),(1,9),(2,9),(3,10),(4,10),(5,11),(6,11),(7,11),(9,10),(10,11)],[0,8,9,10,11,1,2,3,4,5,6,7],2647964,24)
end Orchard.Orbit
namespace Orchard.Stage
def s18_73_0 : List Triple := Classify.Keys.row 6 0x18a27a56a14b28b39b
def s18_73_1 : List Triple := Classify.Keys.row 6 0x18a27a56a14b23b89b
def s18_73_2 : List Triple := Classify.Keys.row 6 0x18a27a56a12b39b48b
def s18_73_3 : List Triple := Classify.Keys.row 6 0x18a27a56a12b34b89b
def s18_73_4 : List Triple := Classify.Keys.row 6 0x17a26a58a18b24b39b
def s18_73_5 : List Triple := Classify.Keys.row 6 0x17a26a58a14b23b89b
def s18_73_6 : List Triple := Classify.Keys.row 6 0x17a26a58a12b39b48b
def s18_73_7 : List Triple := Classify.Keys.row 6 0x17a26a58a12b34b89b
def s18_73_8 : List Triple := Classify.Keys.row 6 0x12a58a67a18b24b39b
def s18_73_9 : List Triple := Classify.Keys.row 6 0x12a58a67a14b23b89b
def s18_73_10 : List Triple := Classify.Keys.row 3 0x18a27a56a
def s18_73_11 : List Triple := Classify.Keys.row 3 0x17a26a58a
def s18_73_12 : List Triple := Classify.Keys.row 3 0x12a58a67a
def s18_73_13 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_73_0 : List (List Triple) := [s18_73_0,s18_73_1,s18_73_2,s18_73_3]
private def maps18_73_0 : List Nat := [946151799180792224697517284261891,946151871716341401575525464670210,946151799464134213669697003716610,946151871716341401575525464670209,946151871716341401575525464670208,946151799464134213669697003716609,946151799464134213669697003716608]
def kids18_73_1 : List (List Triple) := [s18_73_4,s18_73_5,s18_73_6,s18_73_7]
private def maps18_73_1 : List Nat := [946150711146447766882972001107971,946151871716341401575525464670210,946150711429789755855151720562690,946151871716341401575525464670209,946150711146447766882972001107968,946150711146447766882972001107969,946150711429789755855151720562688,946151871716341401575525464670208,946151871999683390547705184124928]
def kids18_73_2 : List (List Triple) := [s18_73_8,s18_73_9]
private def maps18_73_2 : List Nat := [946151871716341401575525464670209,946151871715234596931102887641088,946150711146447766882972001107969,946151871998576585903282607095808,946151871716341401575525464670208,946150711430896560499574297591808]
def kids18_73_3 : List (List Triple) := [s18_73_10,s18_73_11,s18_73_12]
private def maps18_73_3 : List Nat := [946149478326560553577300701216770,946151799464134213669697003716610,946150711146447766882972001107970,946149405791011376695427050242049,946150566359798206739692466208769,946150566358691402095269889179648,946149478326560553577300701216769,946150711430896560499574297591809,946150711429789755855151720562688,946151799464134213669697003716609,946150711146447766882972001107969,946151871998576585903282607095808,946150566359798206739692466208768,946150711430896560499574297591808,946151799180792224697517284261888]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_73_0 : allSteps graph18_73.1 kids18_73_0 (starPaths graph18_73.1 s18_73_10 0xa9876543210b 6) maps18_73_0 = true := by decide +kernel
  theorem branch18_73_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_73_0, Remainder graph18_73.1 B m keys) :
      Remainder graph18_73.1 s18_73_10 m keys :=
    reduce 0xa9876543210b 6 maps18_73_0 pass18_73_0 h
  private theorem pass18_73_1 : allSteps graph18_73.1 kids18_73_1 (starPaths graph18_73.1 s18_73_11 0xa9876543210b 6) maps18_73_1 = true := by decide +kernel
  theorem branch18_73_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_73_1, Remainder graph18_73.1 B m keys) :
      Remainder graph18_73.1 s18_73_11 m keys :=
    reduce 0xa9876543210b 6 maps18_73_1 pass18_73_1 h
  private theorem pass18_73_2 : allSteps graph18_73.1 kids18_73_2 (starPaths graph18_73.1 s18_73_12 0xa9876543210b 6) maps18_73_2 = true := by decide +kernel
  theorem branch18_73_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_73_2, Remainder graph18_73.1 B m keys) :
      Remainder graph18_73.1 s18_73_12 m keys :=
    reduce 0xa9876543210b 6 maps18_73_2 pass18_73_2 h
  private theorem pass18_73_3 : allSteps graph18_73.1 kids18_73_3 (starPaths graph18_73.1 s18_73_13 0xb9876543210a 6) maps18_73_3 = true := by decide +kernel
  theorem branch18_73_3 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_73_3, Remainder graph18_73.1 B m keys) :
      Remainder graph18_73.1 s18_73_13 m keys :=
    reduce 0xb9876543210a 6 maps18_73_3 pass18_73_3 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_73 : List Nat := [0x67958957a48b45639b36828a24723517816a13412b049037026015,0x58957a48b46939b36834727826a23518a16714512b079056024013,0x67858956a48b46939b35727a24523818a14713612b079034026015,0x68957956a48b39b37834528a24723617a15814612b067049025013,0x68958a57948b46739b35627a24523817816a13412b049037026015,0x78a68948b45939b35734626725a23816a15814712b079056024013,0x68957a48b45939b36735827826a23418a15614712b079046025013,0x68957a48b45939b37835628a26723416a15814712b079046025013,0x78958a56948b39b35734626a24723817a16814512b067049025013,0x68967a58a45939b35734828b24723617815614b12a079046025013,0x78a68956a45939b35734828b24723616715814b12a079046025013,0x68956a47845939b36735828b27a23418a15714b126079046025013,0x68957a47845939b36735828b26a23418a15614b127079046025013,0x68a56948945739b36735828b27a23417815a14b126079046025013,0x78a56948945739b36735828b26a23416815a14b127079046025013,0x67a58a56948939b37834528b24723616815714b12a079046025013,0x68a57a56948939b37834528b24723616715814b12a079046025013,0x78968a56945839b35734627a24b23818b15a147126067049025013,0x78957a56946745839b36828a24b23518b16a134127049037026015,0x78958a56946839b34726a25724b23818b17a145136067049035012,0x78967a58a56946839b34525724b23818b14713612a049037026015,0x78a68957945639b34826a25824b23718b15a147136067049035012,0x68967a58a57945639b34827824b23518b14713612a049037026015,0x78a68957946745839b35625a24b23818b16a134127049037026015,0x68957956a47839b35834628a24b23718b17a145126067049025013,0x68a67958945739b35634827825a24b18b17a146123049037026015,0x68a67958957a45639b34827824b23518b14713612a049037026015,0x78a67958946845739b35625a24b23818b16a134127049037026015,0x78a67958956a46839b34525724b23818b14713612a049037026015,0x67958957a47845639b36828a24b23518b16a134127049037026015,0x67958956a47839b36834528a25724b18b17a146123049037026015,0x68967a57845939b34828a25624b23718b15a147136079046035012,0x78a68956745939b34826a25824b23718b15a147136079046035012,0x68967a57845939b35634828a24b23718b15a147126079046025013,0x68967a58a45939b35734827824b23618b15614712a079046025013,0x68958a47845939b36726a25724b23818b17a146135079056034012,0x68958a47845939b36726a25724b23818b17a156134079046035012,0x68958a47845939b36727a25624b23818b16a157134079046035012,0x68956a47845939b36735828a25724b18b17a146123079034026015,0x67858a56948939b34726a25724b23818b17a145136079046035012,0x68a57856948939b34726725a24b23818b17a145136079046035012,0x67857a56948939b35834728a24b23618b16a145127079046025013,0x68a57a56948939b35834727824b23618b16714512a079046025013,0x67a57856948939b36834528a24b23718b15a147126079046025013,0x68a57856948939b36734527a24b23818b15a147126079046025013,0x68a56948945739b36735827825a24b18b17a146123079034026015,0x58957a49b46838b36934727826a23518a16714512b079056024013,0x58956a49b47838b36935727a26823418a16714512b079046025013,0x58956a49b47838b36935728a26723417a16814512b079046025013,0x67858957a49b38b36934526a24823718a15614712b079046025013,0x78a58956749b38b36934526a24823716815a14712b079046025013,0x68957a49b47838b35934626a25823718a16714512b079056024013,0x68957a49b45838b36735927826a23418a15614712b079046025013,0x68958a49b45738b36735927826a23417a15614812b079046025013,0x68957856a49b38b35934727a24823618a16714512b079046025013,0x68958a56749b38b35934727a24823617816a14512b079046025013,0x68967a57849b45638b35925a24823718a14713612b079034026015,0x68958a49b45736735934827826a23b18b17a146125079056024013,0x68958a49b45736735934827826a23b18b17a156124079046025013,0x68957856a49b36735934828a24723b18b17a145126079046025013,0x68967a58a49b45637835925724823b18b14713612a079034026015,0x68957a49b45837835934628a26723b18b16a147125079056024013,0x78a58949b46736935734826825a23b18b16a145127079056024013,0x67858956a49b36935734828a24723b18b17a145126079046025013,0x78a58956a49b36935734826824723b18b16714512a079046025013,0x68a58956749b37836934527a24823b18b15a147126079046025013,0x68a58957a49b37836934526724823b18b15614712a079046025013,0x58957a49b46837836934528a26723b18b16a147125079056024013,0x58957a49b46837836928a26724523b18b16a147135079056034012,0x58a56949b47838936727a26824523b18b16a157134079046035012,0x78a56949b45838936726825a24723b18b16a157134079046035012,0x58a56949b47838936734527a26823b18b16a157124079046025013,0x68a57856949b38936734527a24823b18b15a147126079046025013,0x67a58a56949b46838935727824523b18b14713612a079034026015,0x89b78a56845936935734b26a24723816715a14812b079046025013,0x89b78a56745936935834b26a24823716815a14712b079046025013,0x89b68a56945737935834b27a24823617815a14612b067049025013,0x89b78a46845936935734b26725a23816a15814712b079056024013,0x89b68a67957845635934b25a24723817a14813612b049037026015,0x89b67858a45936935734b26a24723817a15614812b079046025013,0x89b58a47846936735934b26a25723817a16814512b079056024013,0x89b57956a47836935834b28a24623717a16814512b067049025013,0x89b57a47846936835934b26a25823718a16714512b079056024013,0x89b67857a45936935834b26a24823718a15614712b079046025013,0x89b67957856a46835934b27a24523818a14713612b049037026015,0x89b57a46845937836926a25824723b18a16714b135079056034012,0x89b58a46745937836926a25724823b17a16814b135079056034012,0x89b67a56945837834926825a24723b18a15714b136079046035012,0x89b68a56945737934827825a24623b17a15814b136067049035012,0x89b68a56945737834926725a24823b17a15814b136079046035012,0x89b68a56945737934827a25824623b17815a14b136067049035012,0x89b67a57845936934826825a24723b18a15614b137079046035012,0x89b67857a45936934826a25824723b18a15614b137079046035012,0x89b78a56745936934826825a24723b16a15814b137079046035012,0x89b78a46945736835926725a24823b16a15814b137079056034012,0x89b78a56945736834926725a24823b16a15814b137079046035012,0x89b78a56745936934826a25824723b16815a14b137079046035012,0x89b68a57945836934727825a24623b17a15614b138067049035012,0x89b68a57845936934726725a24823b17a15614b138079046035012,0x89b58a57946836934727826a24523b17a15614b138067049035012,0x89b67858a45936934726a25724823b17a15614b138079046035012,0x89b78a56845936934726725a24823b16a15714b138079046035012,0x89b78a56845936934726a25724823b16715a14b138079046035012,0x89b57a46945836835934727826a23b18a16714b125079056024013,0x89b78a46945836835934726725a23b16a15714b128079056024013,0x89b58a46945736735934827826a23b17a16814b125079056024013,0x89b78a46945736735934826825a23b16a15814b127079056024013,0x89b57a46845936935834727826a23b18a16714b125079056024013,0x89b78a46845936935834726725a23b16a15714b128079056024013,0x89b58a46745936935734827826a23b17a16814b125079056024013,0x89b78a46745936935734826825a23b16a15814b127079056024013,0x89b67856a45936935734828a24723b17a15814b126079046025013,0x89b67a56845936935734828a24723b17815a14b126079046025013,0x89b67858a45936935734826a24723b17a15614b128079046025013,0x89b78a56845936935734826a24723b16715a14b128079046025013,0x89b67a58a45936935734826824723b17815614b12a079046025013,0x89b78a56a45936935734826824723b16715814b12a079046025013,0x89b67a56945836835734928a24723b17815a14b126079046025013,0x89b78a56945836835734926a24723b16715a14b128079046025013,0x89b67856a45936935834727a24823b18a15714b126079046025013,0x89b68a56745936935834727a24823b17815a14b126079046025013,0x89b67857a45936935834726a24823b18a15614b127079046025013,0x89b78a56745936935834726a24823b16815a14b127079046025013,0x89b68a57a45936935834726724823b17815614b12a079046025013,0x89b78a56a45936935834726724823b16815714b12a079046025013,0x89b68a56945736735834927a24823b17815a14b126079046025013,0x89b78a56945736735834926a24823b16815a14b127079046025013,0x89b57956a46837836934528a24723b17a15814b126067049025013,0x89b58a57946837836934526a24723b17a15614b128067049025013,0x89b68a57945636935834727a24823b17815a14b126067049025013,0x89b68a56945737935834627a24823b17815a14b126067049025013,0x89b67a56846945737835925a24823b18a14b136127079034026015,0x89b78a56846945736735925a24823b16a14b138127079034026015,0x89b68a56746945837835925a24723b17a14b136128079034026015,0x89b78a56746945836835925a24723b16a14b137128079034026015,0x89b78a56746845936935825a24723b16a14b137128079034026015,0x89b78a56a46745936935825724823b16814b13712a079034026015,0x89b78a56846745936935725a24823b16a14b138127079034026015,0x89b68a67957845635934825a24723b17a14b136128049037026015,0x89b68a67957a45635934825824723b17814b13612a049037026015,0x89b67957a56847835934628a24523b16a14b138127049037026015,0x89b78a57956846736934525a24823b16a14b138127049037026015,0x89b78a67956845735934625a24823b16a14b138127049037026015,0x89b78a57956a46836934525824723b16714b13812a049037026015]
theorem sub18_73 : reps18_73 ⊆ reps18_73 := fun _ h => h
private def u18_73_0x0 := Classify.Keys.row 7 0x18a27a56a14b28b39b012
private def u18_73_0x1 := Classify.Keys.row 7 0x18a27a56a14b28b39b123
private def u18_73_0x2 := Classify.Keys.row 7 0x18a27a56a14b28b39b125
private def u18_73_0x3 := Classify.Keys.row 7 0x18a27a56a14b28b39b126
private def u18_73_1x0 := Classify.Keys.row 7 0x18a27a56a14b23b89b012
private def u18_73_1x1 := Classify.Keys.row 7 0x18a27a56a14b23b89b125
private def u18_73_1x2 := Classify.Keys.row 7 0x18a27a56a14b23b89b126
private def u18_73_2x0 := Classify.Keys.row 7 0x18a27a56a12b39b48b238
private def u18_73_2x1 := Classify.Keys.row 7 0x18a27a56a12b39b48b258
private def u18_73_2x2 := Classify.Keys.row 7 0x18a27a56a12b39b48b268
private def u18_73_3x0 := Classify.Keys.row 7 0x18a27a56a12b34b89b013
private def u18_73_3x1 := Classify.Keys.row 7 0x18a27a56a12b34b89b135
private def u18_73_3x2 := Classify.Keys.row 7 0x18a27a56a12b34b89b136
private def u18_73_3x3 := Classify.Keys.row 7 0x18a27a56a12b34b89b137
private def u18_73_4x0 := Classify.Keys.row 7 0x17a26a58a18b24b39b238
private def u18_73_4x1 := Classify.Keys.row 7 0x17a26a58a18b24b39b278
private def u18_73_5x0 := Classify.Keys.row 7 0x17a26a58a14b23b89b012
private def u18_73_5x0x0 := Classify.Keys.row 8 0x17a26a58a14b23b89b012138
private def u18_73_5x0x1 := Classify.Keys.row 8 0x17a26a58a14b23b89b012168
private def u18_73_5x1 := Classify.Keys.row 7 0x17a26a58a14b23b89b125
private def u18_73_5x1x0 := Classify.Keys.row 8 0x17a26a58a14b23b89b125138
private def u18_73_5x1x1 := Classify.Keys.row 8 0x17a26a58a14b23b89b125168
private def u18_73_5x2 := Classify.Keys.row 7 0x17a26a58a14b23b89b128
private def u18_73_5x2x0 := Classify.Keys.row 8 0x17a26a58a14b23b89b128013
private def u18_73_5x2x1 := Classify.Keys.row 8 0x17a26a58a14b23b89b128015
private def u18_73_5x2x2 := Classify.Keys.row 8 0x17a26a58a14b23b89b128016
private def u18_73_7x0 := Classify.Keys.row 7 0x17a26a58a12b34b89b138
private def u18_73_7x1 := Classify.Keys.row 7 0x17a26a58a12b34b89b148
private def u18_73_7x2 := Classify.Keys.row 7 0x17a26a58a12b34b89b168
private def u18_73_8x0 := Classify.Keys.row 7 0x12a58a67a18b24b39b238
private def u18_73_8x1 := Classify.Keys.row 7 0x12a58a67a18b24b39b268
private def u18_73_8x2 := Classify.Keys.row 7 0x12a58a67a18b24b39b278
private def u18_73_9x0 := Classify.Keys.row 7 0x12a58a67a14b23b89b138
private def u18_73_9x1 := Classify.Keys.row 7 0x12a58a67a14b23b89b168
private def u18_73_9x2 := Classify.Keys.row 7 0x12a58a67a14b23b89b178
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_73_0x0 : Remainder graph18_73.1 u18_73_0x0 18 reps18_73 :=
    close reps18_73 [x14,x12,x15,x21,x22,x23,x8,x2,x3,x4,x5,x60,x34,x41,x47,x52,x42] [946149405789904572051004473212959, 946150711146447766882972001108036, 946150566075349413123090169724996, 946149478325453748932878124187679] sub18_73 (by decide +kernel)
  private theorem end18_73_0x1 : Remainder graph18_73.1 u18_73_0x1 18 reps18_73 :=
    close reps18_73 [x14,x0,x15,x1,x22,x23,x34,x2,x30,x31,x32,x60,x41,x47,x52,x8,x42,x48,x53] [946151799463027409025274426687518, 946151799463027409025274426687526, 946151871998576585903282607095846, 946151871998576585903282607095838] sub18_73 (by decide +kernel)
  private theorem end18_73_0x2 : Remainder graph18_73.1 u18_73_0x2 18 reps18_73 :=
    close reps18_73 [x0,x12,x15,x1,x21,x22,x47,x48,x4,x31,x38,x60,x34,x41,x52,x8,x42,x53,x3,x30,x39] [946150711146447766882972001108029, 946150711146447766882972001108035, 946150566359798206739692466208780, 946151799464134213669697003716619, 946150566358691402095269889179689, 946151799463027409025274426687512, 946151799179685420053094707232831, 946151799179685420053094707232827, 946149478325453748932878124187691, 946149478325453748932878124187681, 946150566358691402095269889179677, 946150566358691402095269889179666] sub18_73 (by decide +kernel)
  private theorem end18_73_0x3 : Remainder graph18_73.1 u18_73_0x3 18 reps18_73 :=
    close reps18_73 [x0,x12,x14,x1,x21,x22,x52,x53,x5,x32,x39,x60,x34,x41,x47,x8,x42,x48,x3,x30,x38] [946150566075349413123090169724989, 946150566075349413123090169724995, 946150711430896560499574297591820, 946151871999683390547705184124939, 946150711429789755855151720562729, 946151871998576585903282607095832, 946151871715234596931102887641151, 946151871715234596931102887641147, 946149405789904572051004473212971, 946149405789904572051004473212961, 946150711429789755855151720562717, 946150711429789755855151720562706] sub18_73 (by decide +kernel)
  theorem end18_73_0 : Remainder graph18_73.1 s18_73_0 18 reps18_73 := by
    apply split_at [x11]
    have h : ends graph18_73.1 s18_73_0 [x11] = [u18_73_0x0,u18_73_0x1,u18_73_0x2,u18_73_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_73_0x0,List.forall_mem_cons.mpr ⟨end18_73_0x1,List.forall_mem_cons.mpr ⟨end18_73_0x2,List.forall_mem_cons.mpr ⟨end18_73_0x3,(by simp)⟩⟩⟩⟩
  private theorem end18_73_1x0 : Remainder graph18_73.1 u18_73_1x0 18 reps18_73 :=
    close reps18_73 [x14,x12,x15,x26,x22,x23,x8,x2,x3,x4,x5,x34,x41,x47,x52,x35,x42,x48,x53] [946150711430896560499574297591893, 946149478326560553577300701216855, 946150566359798206739692466208860, 946149405791011376695427050242139, 946150711430896560499574297591900, 946149478326560553577300701216859, 946150566359798206739692466208853, 946149405791011376695427050242135] sub18_73 (by decide +kernel)
  private theorem end18_73_1x1 : Remainder graph18_73.1 u18_73_1x1 18 reps18_73 :=
    close reps18_73 [x26,x0,x12,x15,x1,x47,x48,x4,x31,x38,x34,x41,x52,x8,x35,x42,x53,x2,x3,x30,x39] [946150566359798206739692466208889, 946151799464134213669697003716727, 946149405791011376695427050242179, 946150566075349413123090169725068, 946150711430896560499574297591915, 946150711430896560499574297591911, 946151799179685420053094707232895, 946151799179685420053094707232879, 946149478042111759960698404733045, 946149478042111759960698404733040] sub18_73 (by decide +kernel)
  private theorem end18_73_1x2 : Remainder graph18_73.1 u18_73_1x2 18 reps18_73 :=
    close reps18_73 [x26,x0,x12,x14,x1,x52,x53,x5,x32,x39,x34,x41,x47,x8,x35,x42,x48,x2,x3,x30,x38] [946150711430896560499574297591929, 946151871999683390547705184125047, 946149478326560553577300701216899, 946150711146447766882972001108108, 946150566359798206739692466208875, 946150566359798206739692466208871, 946151871715234596931102887641215, 946151871715234596931102887641199, 946149405506562583078824753758325, 946149405506562583078824753758320] sub18_73 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_73_1 : Remainder graph18_73.1 s18_73_1 18 reps18_73 := by
    apply split_at [x11]
    have h : ends graph18_73.1 s18_73_1 [x11] = [u18_73_1x0,u18_73_1x1,u18_73_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_73_1x0,List.forall_mem_cons.mpr ⟨end18_73_1x1,List.forall_mem_cons.mpr ⟨end18_73_1x2,(by simp)⟩⟩⟩
  private theorem end18_73_2x0 : Remainder graph18_73.1 u18_73_2x0 18 reps18_73 :=
    close reps18_73 [x23,x1,x22,x60,x47,x52,x12,x0,x13,x14,x15,x2,x30,x31,x32,x8,x42] [946150711147554571527394578137137, 946149478043218564605120981762104, 946151871716341401575525464670262, 946151799464134213669697003716610, 946151799180792224697517284261942, 946151871999683390547705184124930, 946150566076456217767512746754097, 946149405507669387723247330787384] sub18_73 (by decide +kernel)
  private theorem end18_73_2x1 : Remainder graph18_73.1 u18_73_2x1 18 reps18_73 :=
    close reps18_73 [x60,x1,x21,x22,x34,x14,x0,x12,x13,x15,x48,x4,x31,x38,x8,x42,x2,x3,x5,x30,x39] [946151871998576585903282607095811, 946150566076456217767512746754094, 946150566359798206739692466208769, 946151799179685420053094707232816, 946150566358691402095269889179648, 946151799180792224697517284261935, 946150711429789755855151720562695, 946150711147554571527394578137139, 946150566076456217767512746754100, 946150566359798206739692466208774] sub18_73 (by decide +kernel)
  private theorem end18_73_2x2 : Remainder graph18_73.1 u18_73_2x2 18 reps18_73 :=
    close reps18_73 [x60,x1,x21,x22,x34,x15,x0,x12,x13,x14,x53,x5,x32,x39,x8,x42,x2,x3,x4,x30,x38] [946151799463027409025274426687491, 946150711147554571527394578137134, 946150711430896560499574297591809, 946151871715234596931102887641136, 946150711429789755855151720562688, 946151871716341401575525464670255, 946150566358691402095269889179655, 946150566076456217767512746754099, 946150711147554571527394578137140, 946150711430896560499574297591814] sub18_73 (by decide +kernel)
  theorem end18_73_2 : Remainder graph18_73.1 s18_73_2 18 reps18_73 := by
    apply split_at [x26]
    have h : ends graph18_73.1 s18_73_2 [x26] = [u18_73_2x0,u18_73_2x1,u18_73_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_73_2x0,List.forall_mem_cons.mpr ⟨end18_73_2x1,List.forall_mem_cons.mpr ⟨end18_73_2x2,(by simp)⟩⟩⟩
  private theorem end18_73_3x0 : Remainder graph18_73.1 u18_73_3x0 18 reps18_73 :=
    close reps18_73 [x14,x13,x15,x1,x8,x3,x4,x5,x21,x26,x22,x23,x34,x35,x31,x32,x41,x47,x52,x42] [946150711430896560499574297591890, 946150566359798206739692466208851, 946150566359798206739692466208850, 946150711430896560499574297591891] sub18_73 (by decide +kernel)
  private theorem end18_73_3x1 : Remainder graph18_73.1 u18_73_3x1 18 reps18_73 :=
    close reps18_73 [x0,x13,x15,x21,x23,x26,x1,x22,x34,x35,x2,x32,x47,x48,x4,x38,x41,x52,x8,x42,x53] [946150711147554571527394578137170, 946150566076456217767512746754131, 946151799179685420053094707232849, 946151799464134213669697003716692] sub18_73 (by decide +kernel)
  private theorem end18_73_3x2 : Remainder graph18_73.1 u18_73_3x2 18 reps18_73 :=
    close reps18_73 [x0,x13,x14,x21,x24,x26,x1,x22,x34,x35,x2,x31,x52,x53,x5,x39,x41,x47,x8,x42,x48] [946150566076456217767512746754130, 946150711147554571527394578137171, 946151871715234596931102887641169, 946151871999683390547705184125012] sub18_73 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_73_3x3 : Remainder graph18_73.1 u18_73_3x3 18 reps18_73 :=
    close reps18_73 [x14,x0,x13,x21,x26,x1,x22,x23,x34,x35,x2,x31,x56,x57,x6,x46,x8,x42] [946151871998576585903282607095889, 946151871716341401575525464670292, 946151799463027409025274426687569, 946151799180792224697517284261972] sub18_73 (by decide +kernel)
  theorem end18_73_3 : Remainder graph18_73.1 s18_73_3 18 reps18_73 := by
    apply split_at [x12]
    have h : ends graph18_73.1 s18_73_3 [x12] = [u18_73_3x0,u18_73_3x1,u18_73_3x2,u18_73_3x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_73_3x0,List.forall_mem_cons.mpr ⟨end18_73_3x1,List.forall_mem_cons.mpr ⟨end18_73_3x2,List.forall_mem_cons.mpr ⟨end18_73_3x3,(by simp)⟩⟩⟩⟩
  private theorem end18_73_4x0 : Remainder graph18_73.1 u18_73_4x0 18 reps18_73 :=
    close reps18_73 [x11,x1,x23,x60,x41,x52,x12,x0,x13,x14,x2,x30,x31,x32,x8,x42,x48,x53,x3,x4,x5,x38,x45] [946151799464134213669697003716648, 946151871999683390547705184124967, 946151871999683390547705184124964, 946151871999683390547705184124963, 946150711430896560499574297591845, 946151871999683390547705184124947, 946149478326560553577300701216812, 946149478043218564605120981762120, 946149478326560553577300701216785, 946150566359798206739692466208795, 946150566359798206739692466208791, 946149478043218564605120981762113] sub18_73 (by decide +kernel)
  private theorem end18_73_4x1 : Remainder graph18_73.1 u18_73_4x1 18 reps18_73 :=
    close reps18_73 [x60,x11,x1,x21,x34,x0,x12,x13,x14,x57,x6,x33,x40,x46,x8,x42,x48,x2,x3,x4,x30,x31,x38] [946150711147554571527394578137157, 946150566076456217767512746754118, 946150711147554571527394578137159, 946151799464134213669697003716653, 946151799463027409025274426687501, 946150566358691402095269889179662, 946149405791011376695427050242080, 946149405791011376695427050242069, 946151871716341401575525464670266, 946151799464134213669697003716633, 946151871716341401575525464670265, 946150566076456217767512746754110] sub18_73 (by decide +kernel)
  theorem end18_73_4 : Remainder graph18_73.1 s18_73_4 18 reps18_73 := by
    apply split_at [x26]
    have h : ends graph18_73.1 s18_73_4 [x26] = [u18_73_4x0,u18_73_4x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_73_4x0,List.forall_mem_cons.mpr ⟨end18_73_4x1,(by simp)⟩⟩
  private theorem end18_73_5x0x0 : Remainder graph18_73.1 u18_73_5x0x0 18 reps18_73 :=
    close reps18_73 [x14,x26,x22,x23,x41,x52,x2,x8,x3,x4,x5,x35,x30,x31,x32,x42,x48,x53] [946149478042111759960698404733026, 946151871999683390547705184125028, 946150566359798206739692466208869, 946151799464134213669697003716706, 946149405791011376695427050242150, 946150711146447766882972001108068, 946149405506562583078824753758302, 946150711146447766882972001108054, 946151871999683390547705184125027, 946149478042111759960698404733017, 946151799464134213669697003716705, 946149405506562583078824753758303] sub18_73 (by decide +kernel)
  private theorem end18_73_5x0x1 : Remainder graph18_73.1 u18_73_5x0x1 18 reps18_73 :=
    close reps18_73 [x12,x26,x22,x23,x34,x5,x8,x2,x3,x4,x53,x32,x39,x45,x35,x42,x48] [946150566359798206739692466208863, 946151799464134213669697003716697, 946149478042111759960698404733025, 946151871999683390547705184125014, 946150711146447766882972001108067, 946150566359798206739692466208862, 946151799464134213669697003716696, 946150566359798206739692466208861, 946151799179685420053094707232858, 946149405791011376695427050242144, 946149478042111759960698404733016, 946149478326560553577300701216858] sub18_73 (by decide +kernel)
  private theorem end18_73_5x0 : Remainder graph18_73.1 u18_73_5x0 18 reps18_73 := by
    apply split_at [x17]
    have h : ends graph18_73.1 u18_73_5x0 [x17] = [u18_73_5x0x0,u18_73_5x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_73_5x0x0,List.forall_mem_cons.mpr ⟨end18_73_5x0x1,(by simp)⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_73_5x1x0 : Remainder graph18_73.1 u18_73_5x1x0 18 reps18_73 :=
    close reps18_73 [x0,x26,x1,x41,x52,x31,x35,x2,x30,x32,x48,x4,x38,x45,x8,x42,x53] [946150566359798206739692466208910, 946150566359798206739692466208909, 946149405506562583078824753758349, 946150566359798206739692466208905, 946149405506562583078824753758350, 946150566359798206739692466208900, 946151799179685420053094707232893, 946151799179685420053094707232888, 946151799179685420053094707232898, 946150566075349413123090169725050, 946151799179685420053094707232897, 946150566075349413123090169725054] sub18_73 (by decide +kernel)
  private theorem end18_73_5x1x1 : Remainder graph18_73.1 u18_73_5x1x1 18 reps18_73 :=
    close reps18_73 [x0,x26,x1,x34,x45,x48,x4,x31,x38,x53,x5,x32,x39,x8,x35,x42] [946149478326560553577300701216897, 946149478326560553577300701216898, 946149405791011376695427050242174, 946149478326560553577300701216893, 946149405791011376695427050242170, 946149478326560553577300701216888, 946151871999683390547705184125033, 946151871999683390547705184125037, 946150566359798206739692466208878, 946150711146447766882972001108073, 946150566359798206739692466208874, 946150711146447766882972001108077] sub18_73 (by decide +kernel)
  private theorem end18_73_5x1 : Remainder graph18_73.1 u18_73_5x1 18 reps18_73 := by
    apply split_at [x17]
    have h : ends graph18_73.1 u18_73_5x1 [x17] = [u18_73_5x1x0,u18_73_5x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_73_5x1x0,List.forall_mem_cons.mpr ⟨end18_73_5x1x1,(by simp)⟩⟩
  private theorem end18_73_5x2x0 : Remainder graph18_73.1 u18_73_5x2x0 18 reps18_73 :=
    close reps18_73 [x14,x1,x22,x23,x34,x41,x52,x8,x3,x4,x5,x35,x30,x31,x32,x42,x48,x53] [946150566359798206739692466208876, 946150566359798206739692466208872, 946151871999683390547705184125041, 946151871999683390547705184125056, 946149405791011376695427050242162, 946149405791011376695427050242166] sub18_73 (by decide +kernel)
  private theorem end18_73_5x2x1 : Remainder graph18_73.1 u18_73_5x2x1 18 reps18_73 :=
    close reps18_73 [x12,x1,x23,x34,x41,x52,x8,x2,x3,x5,x48,x31,x38,x45,x42] [946150711146447766882972001108081, 946150711146447766882972001108096, 946149478042111759960698404733066, 946149478042111759960698404733061] sub18_73 (by decide +kernel)
  private theorem end18_73_5x2x2 : Remainder graph18_73.1 u18_73_5x2x2 18 reps18_73 :=
    close reps18_73 [x12,x1,x22,x23,x52,x34,x41,x8,x2,x3,x4,x53,x32,x39,x45,x35,x42,x48] [946150566075349413123090169725046, 946150566075349413123090169725042, 946151799464134213669697003716741, 946151799464134213669697003716746, 946150566359798206739692466208903, 946150566359798206739692466208902] sub18_73 (by decide +kernel)
  private theorem end18_73_5x2 : Remainder graph18_73.1 u18_73_5x2 18 reps18_73 := by
    apply split_at [x0]
    have h : ends graph18_73.1 u18_73_5x2 [x0] = [u18_73_5x2x0,u18_73_5x2x1,u18_73_5x2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_73_5x2x0,List.forall_mem_cons.mpr ⟨end18_73_5x2x1,List.forall_mem_cons.mpr ⟨end18_73_5x2x2,(by simp)⟩⟩⟩
  theorem end18_73_5 : Remainder graph18_73.1 s18_73_5 18 reps18_73 := by
    apply split_at [x11]
    have h : ends graph18_73.1 s18_73_5 [x11] = [u18_73_5x0,u18_73_5x1,u18_73_5x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_73_5x0,List.forall_mem_cons.mpr ⟨end18_73_5x1,List.forall_mem_cons.mpr ⟨end18_73_5x2,(by simp)⟩⟩⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_73_6 : Remainder graph18_73.1 s18_73_6 18 reps18_73 :=
    close reps18_73 [x17,x0,x12,x13,x14,x26,x1,x21,x22,x23,x60,x8,x42,x48,x2,x5,x30,x31,x39,x45] [946149405789904572051004473212933, 946151871716341401575525464670261, 946150711429789755855151720562696, 946151871715234596931102887641143, 946150566075349413123090169724978, 946151871998576585903282607095812, 946150566359798206739692466208773, 946151871999683390547705184124936, 946150711147554571527394578137143, 946149405507669387723247330787378, 946150711146447766882972001108021, 946150711430896560499574297591812] sub18_73 (by decide +kernel)
  private theorem end18_73_7x0 : Remainder graph18_73.1 u18_73_7x0 18 reps18_73 :=
    close reps18_73 [x26,x0,x13,x14,x41,x52,x21,x1,x22,x23,x35,x2,x31,x32,x8,x42,x48,x3,x4,x5,x38,x45] [946149405507669387723247330787402, 946151871716341401575525464670287, 946150711429789755855151720562767, 946149478325453748932878124187726, 946150566358691402095269889179722, 946151799180792224697517284261966, 946150711429789755855151720562768, 946149405789904572051004473213005, 946151799179685420053094707232844, 946150566075349413123090169725003] sub18_73 (by decide +kernel)
  private theorem end18_73_7x1 : Remainder graph18_73.1 u18_73_7x1 18 reps18_73 :=
    close reps18_73 [x26,x0,x12,x14,x34,x52,x22,x1,x21,x23,x42,x3,x38,x39,x8,x35,x48,x2,x4,x5,x31,x45] [946149405791011376695427050242122, 946151871999683390547705184125007, 946150711146447766882972001108047, 946149478042111759960698404733006, 946150566075349413123090169725002, 946151799464134213669697003716686, 946150711146447766882972001108048, 946149405506562583078824753758285, 946151799463027409025274426687564, 946150566358691402095269889179723] sub18_73 (by decide +kernel)
  private theorem end18_73_7x2 : Remainder graph18_73.1 u18_73_7x2 18 reps18_73 :=
    close reps18_73 [x12,x0,x13,x26,x34,x41,x1,x21,x22,x23,x53,x5,x32,x39,x45,x8,x35,x42,x48] [946151871999683390547705184125008, 946150566359798206739692466208845, 946149405791011376695427050242123, 946149478326560553577300701216844, 946149405507669387723247330787403, 946149478043218564605120981762124, 946151871716341401575525464670288, 946150566076456217767512746754125] sub18_73 (by decide +kernel)
  theorem end18_73_7 : Remainder graph18_73.1 s18_73_7 18 reps18_73 := by
    apply split_at [x17]
    have h : ends graph18_73.1 s18_73_7 [x17] = [u18_73_7x0,u18_73_7x1,u18_73_7x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_73_7x0,List.forall_mem_cons.mpr ⟨end18_73_7x1,List.forall_mem_cons.mpr ⟨end18_73_7x2,(by simp)⟩⟩⟩
  private theorem end18_73_8x0 : Remainder graph18_73.1 u18_73_8x0 18 reps18_73 :=
    close reps18_73 [x24,x1,x23,x60,x41,x52,x12,x0,x13,x14,x15,x2,x30,x31,x32,x8,x42,x48] [946151799180792224697517284261954, 946151871716341401575525464670268, 946151871999683390547705184124948, 946149405791011376695427050242076, 946150711430896560499574297591828, 946150566359798206739692466208796, 946149478043218564605120981762114, 946150711147554571527394578137148] sub18_73 (by decide +kernel)
  private theorem end18_73_8x1 : Remainder graph18_73.1 u18_73_8x1 18 reps18_73 :=
    close reps18_73 [x60,x1,x21,x23,x34,x15,x0,x12,x13,x14,x53,x5,x32,x39,x8,x42,x48,x2,x3,x30,x38] [946151799463027409025274426687504, 946151871998576585903282607095823, 946150711147554571527394578137161, 946149478326560553577300701216810, 946150566358691402095269889179658, 946150711429789755855151720562697, 946150711430896560499574297591842, 946149478326560553577300701216794, 946150711430896560499574297591830, 946149405507669387723247330787392] sub18_73 (by decide +kernel)
  private theorem end18_73_8x2 : Remainder graph18_73.1 u18_73_8x2 18 reps18_73 :=
    close reps18_73 [x60,x1,x21,x23,x34,x16,x0,x12,x13,x14,x57,x6,x33,x40,x8,x42,x48,x2,x3,x30,x38] [946149478325453748932878124187664, 946150711429789755855151720562703, 946151871716341401575525464670281, 946151799464134213669697003716650, 946149405789904572051004473212938, 946151871998576585903282607095817, 946151871999683390547705184124962, 946151799464134213669697003716634, 946151871999683390547705184124950, 946150566076456217767512746754112] sub18_73 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_73_8 : Remainder graph18_73.1 s18_73_8 18 reps18_73 := by
    apply split_at [x26]
    have h : ends graph18_73.1 s18_73_8 [x26] = [u18_73_8x0,u18_73_8x1,u18_73_8x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_73_8x0,List.forall_mem_cons.mpr ⟨end18_73_8x1,List.forall_mem_cons.mpr ⟨end18_73_8x2,(by simp)⟩⟩⟩
  private theorem end18_73_9x0 : Remainder graph18_73.1 u18_73_9x0 18 reps18_73 :=
    close reps18_73 [x15,x0,x14,x26,x41,x52,x1,x22,x23,x35,x2,x30,x31,x32,x8,x42,x48] [946149405506562583078824753758344, 946150566359798206739692466208911, 946151799179685420053094707232891, 946150566075349413123090169725052, 946149478042111759960698404733051, 946149405506562583078824753758332, 946150566075349413123090169725064, 946149405791011376695427050242191] sub18_73 (by decide +kernel)
  private theorem end18_73_9x1 : Remainder graph18_73.1 u18_73_9x1 18 reps18_73 :=
    close reps18_73 [x26,x0,x12,x14,x34,x24,x1,x22,x23,x53,x5,x32,x39,x8,x35,x42,x48,x2,x3,x30,x38] [946149478326560553577300701216891, 946149405791011376695427050242172, 946149405791011376695427050242184, 946150566075349413123090169725071, 946150566359798206739692466208884, 946150711430896560499574297591923, 946151799179685420053094707232907, 946151871715234596931102887641203, 946149478326560553577300701216907, 946149405506562583078824753758324] sub18_73 (by decide +kernel)
  private theorem end18_73_9x2 : Remainder graph18_73.1 u18_73_9x2 18 reps18_73 :=
    close reps18_73 [x26,x0,x12,x14,x34,x25,x1,x22,x23,x57,x6,x33,x40,x8,x35,x42,x48,x2,x3,x30,x38] [946151799464134213669697003716731, 946150566359798206739692466208892, 946150566359798206739692466208904, 946149405506562583078824753758351, 946149405791011376695427050242164, 946151871999683390547705184125043, 946149478042111759960698404733067, 946150711146447766882972001108083, 946151799464134213669697003716747, 946150566075349413123090169725044] sub18_73 (by decide +kernel)
  theorem end18_73_9 : Remainder graph18_73.1 s18_73_9 18 reps18_73 := by
    apply split_at [x17]
    have h : ends graph18_73.1 s18_73_9 [x17] = [u18_73_9x0,u18_73_9x1,u18_73_9x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_73_9x0,List.forall_mem_cons.mpr ⟨end18_73_9x1,List.forall_mem_cons.mpr ⟨end18_73_9x2,(by simp)⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_73_0 : Remainder graph18_73.1 s18_73_10 18 reps18_73 := by
    apply branch18_73_0
    unfold kids18_73_0
    exact List.forall_mem_cons.mpr ⟨end18_73_0,List.forall_mem_cons.mpr ⟨end18_73_1,List.forall_mem_cons.mpr ⟨end18_73_2,List.forall_mem_cons.mpr ⟨end18_73_3,(by simp)⟩⟩⟩⟩
  private theorem joined18_73_1 : Remainder graph18_73.1 s18_73_11 18 reps18_73 := by
    apply branch18_73_1
    unfold kids18_73_1
    exact List.forall_mem_cons.mpr ⟨end18_73_4,List.forall_mem_cons.mpr ⟨end18_73_5,List.forall_mem_cons.mpr ⟨end18_73_6,List.forall_mem_cons.mpr ⟨end18_73_7,(by simp)⟩⟩⟩⟩
  private theorem joined18_73_2 : Remainder graph18_73.1 s18_73_12 18 reps18_73 := by
    apply branch18_73_2
    unfold kids18_73_2
    exact List.forall_mem_cons.mpr ⟨end18_73_8,List.forall_mem_cons.mpr ⟨end18_73_9,(by simp)⟩⟩
  private theorem joined18_73_3 : Remainder graph18_73.1 s18_73_13 18 reps18_73 := by
    apply branch18_73_3
    unfold kids18_73_3
    exact List.forall_mem_cons.mpr ⟨joined18_73_0,List.forall_mem_cons.mpr ⟨joined18_73_1,List.forall_mem_cons.mpr ⟨joined18_73_2,(by simp)⟩⟩⟩
end
theorem checked18_73 : Pack.Checked graph18_73.1 18 reps18_73 :=
  Orchard.Stage.finish joined18_73_3
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases18_73 : List Nat := []
def set18_73_0 : List Pair := (Classify.Pack.Term.reps18_73.drop 0).zip [.s 0x200000001000000030003000100490003000100050000000001010102024a,.s 0x10005000400040000011a030001000000001402110048000200010048012c05a8,.s 0x1000201020000000200000000000400630004000201020058000000020128065a0470,.s 0x201000000000044011003020200004302000241010500000044000004520b02,.s 0x24000000000040000000400c00000b040008000600010500000000001200030801,.s 0x300000005000400040000000c030a00110211000500010258000200010300012a01b2,.s 0x30002000200080012030000000038000002000111030200040001030602ac,.s 0x4000300020002030a0042001000130038030002000111030200040001035a0ea0]
def set18_73_8 : List Pair := (Classify.Pack.Term.reps18_73.drop 8).zip [.s 0x140000000000000044010208000200040902000901020400000044000005020814,.s 0x1002111000104000401040100000503110003110c10340301002800010131002c02a9,.a 0xb1428a125690745815344607271635f62300132513250 0x20000134 1 [0x80000178a],.s 0x400010008001200020128050a000300010221000902000001000c06040039024c04ad,.s 0x800005000804111108012a05c2120000210004030902040040010c06050139012634b2,.s 0xc000a0012000a000a009203030000003806040000002101020000040103020812,.a 0xb1428a152690748816356047371245f42300132513250 0x60040000 11 [0xc20201000239b,0x8102c00002569,0x8201c102c0000378a],.s 0x600240086000803050022000200040200032100000300010100080313]
def set18_73_16 : List Pair := (Classify.Pack.Term.reps18_73.drop 16).zip [.a 0xb1428a125790748815377162460423f45300132513250 0x20040000 2 [0xc3000139b,0xc4030c0c00003569],.s 0x80005000400420408030103000200000402050241000802050601016603b1,.s 0x1004020802000a0012048100010022042303000801040102000001000207790469,.s 0x200030002010500000002000801200000031400000004005a021000140012012c024c,.s 0x1000120104080500050420080303000304000600030423040000010101047b052b,.s 0x1000800080004000009000100000000000008000000060452014801560c0a02280408,.s 0x80008000a0008004300000c0000020000021300000c02020104000c01010002790029,.s 0x90180000c004000101100002100010003008111410400012500510421040200620101]
def set18_73_24 : List Pair := (Classify.Pack.Term.reps18_73.drop 24).zip [.s 0x20100110005000600060102000303030261000509050261010e080402110926000d,.s 0x400251088000508001064048c1001020102000a0000010029031004a30a1008781256,.s 0x100211002000210020003040210010003023b0003000100390408002001110a52006d,.s 0x8010000010009010004010000010000000042000002b4000208a3000100291214,.s 0x300010080000200050805002300030203039009030013022b14100083000104291175,.s 0x1800008000b0052090304000001002220020942040104140202002000030253006b,.s 0x100800002014108000001002005000041012109050520002800140283001304291075,.s 0x300221103020400050000110808660300010a00060020011200320006010203241053]
def set18_73_32 : List Pair := (Classify.Pack.Term.reps18_73.drop 32).zip [.s 0x10009000400050100000000000300000200060000050400360000043002000008,.s 0x2111050004000408020004110003000003000400210110114800040001010600b5,.s 0x200211100000400060004011212000303003b0005100000080028000001300006010b,.s 0x10100000100420308014201000100000603040042012e000a0100009a0f45,.s 0x8103030303011312030022000a0500004000d211020028012001300606000200241081,.s 0x10603030202021203030121000a00200042095a00420028050a00020622001a00220206,.s 0x14000200030c10000801210a880009040401210305000104090219060002a8040b024f,.s 0x200030001000100000000000801080000000c000000040078010400060018012c024c]
def set18_73_40 : List Pair := (Classify.Pack.Term.reps18_73.drop 40).zip [.a 0xb1824a172590748823577263460413f45100123512350 0x80060000 22 [0x30803820300000339b,0x30c028405010003569],.a 0xb1824a162890748835677123460423f45100132513250 0x20000000 1 [0x308081000239b,0xc00001569],.a 0xb1824a125790748827357163460423f45100132513250 0x80020000 1 [0x441000139b,0x6c10001569,0x50809820340000368a],.a 0xb1824a152890748836577142360412f45300132513250 0x60020000 7 [0x1820201000239b,0x34200810002569,0x1c203c10100000367a],.s 0x502040014010703020844012a030000420e13004000050061015208240209081a21b7,.s 0x40104000100430008004000890004040101210305060100200008000100b900710763,.s 0x4000400060004000200020000000100000000000101000001000101b4002d,.a 0xb1238a1827907368264771635f6041451230132513250 0xa0020000 22 [0x4c201f040280000349b,0xdc00001589]]
def set18_73_48 : List Pair := (Classify.Pack.Term.reps18_73.drop 48).zip [.s 0x100010003000300020002000200010001003d000500010075030200010100017400be,.s 0x3000403010000000000040036000203080049000c02100049000000010100097c0224,.s 0x30000000400050004000601040003020a0471010400050071000201000111010e019a,.s 0x100020000000100000002000001090101002400110024001400000108017100180022,.s 0x5000100000003000000100108030300010010000902310014000000010000026c002c,.a 0xb1238a172690735814277364560415f42300132513250 0x40020000 1 [0x410141000249b,0x6080800002689],.s 0x200110021000000000002020200050142003a0905090500490000000401300100002a,.s 0x20011001000050004010601120003010300700a010905027d000200050030012e0a93]
def set18_73_56 : List Pair := (Classify.Pack.Term.reps18_73.drop 56).zip [.s 0x100281108000008430000000104050540000111010811002100000003000902320b5d,.a 0xb1823a172690735827347364560514f51200132413240 0x80060000 14 [0xa0804820440000358a,0x50405810002689],.s 0x840009120500400042000e050800030300026011010600025121b80004220101060bb2,.s 0x400100005080801040304000401410200000409000028000000010009007c03b9,.s 0x10020110200011003110200110206040701000006013008330420020301b90279135e,.s 0xc0081000204040008000002020221050100000200000200080008010801bd,.s 0x500050005000c0004000400000000020000040000003400020000020001000099,.s 0x1000500050005000c00400204000501410200000403050271001e000002180002099b]
def set18_73_64 : List Pair := (Classify.Pack.Term.reps18_73.drop 64).zip [.s 0x300010001000300080028000a0307003900030005031100351014030102000074042d,.s 0x140031000509040000013a00000000020000040000003400040800000101060999,.s 0x3000100010000000001000004000500080000000002350105080c00050221007c0606,.s 0x10001000003000010000000110213000100050100003000480201004800a0082c,.s 0x20001000203010010001402160048010000060100003000000200004800b40408,.s 0x21008300110021000002060008002005020000010000ac0600011000081286,.s 0x300010003010000010001000400040074000200020008017201a601000100003e02df,.s 0x100020002400a50c040046001203010002022105010a090041000c00010200017404bd]
def set18_73_72 : List Pair := (Classify.Pack.Term.reps18_73.drop 72).zip [.s 0x110000003000030a00080400160001032200030005080002210054080000080148010b,.s 0x4001001a1040800110202000001210503000204100000002010b000110024,.s 0x3000400040004010c00000005024a0410030400110010000000040201011e0637,.s 0x3000400050006000c0000000302030471020500050071000001000211010c0409,.s 0x300000042000001020000050200010059000d0414005900000101000003500210,.s 0x600040005000c016e0000020b02181210010000000225000002000049011c0300,.s 0x200000100808030000000000040043010211000502000b00000000011102500016,.a 0xb1234a172681423250477903593645f56100134613460 0x40080000 1 [0x140000158a,0x18a031006181020004678,0x4180c2000289b]]
def set18_73_80 : List Pair := (Classify.Pack.Term.reps18_73.drop 80).zip [.s 0x300000001010100080102000200000300002000000024002d212000010220013802af,.s 0x1004200000102000005020003004b05140045005500000100000001540210,.s 0x100004040a00040000000002020009000005010204000000010211003e0124,.s 0x3010005000601060000000203020061000c0004006100000100020109580203,.s 0x1400320005000000000906004b064109040041020300000000050004011045,.s 0x2000a00000303000001080502001c000000100110000001100000054800020259,.s 0x200080018031204100108010400160000001002100000000c060a01700504065b,.a 0xb1423a1825826372014779015f1360934560354635460 0xa0000127 7 [0x101002430040804c10004458,0x841000189b]]
def set18_73_88 : List Pair := (Classify.Pack.Term.reps18_73.drop 88).zip [.s 0x200080104000403010108001404520000010001160000010000540600023e0214,.s 0x50012000100020300002001020908031e2100000809300022010a000001080026054b,.s 0x3000800040004000000040004045800000002000200000058010606000224005a,.s 0x3000300060005000000080008002c0000000800400000002c0100030002000056,.s 0x10303000600050203000c000601600000000a01100000006a0100031a03040308,.s 0x1100010002000100010000110001240000000a10000000007201060000001e0309,.a 0xb1423907354038237168815a7f7260a16250125612560 0xa0000347 3 [0x110c020202c0406800004469,0x800000189b],.a 0xb1423a16258152420167f137079045934560354635460 0x20000000 2 [0x800001368]]
def set18_73_96 : List Pair := (Classify.Pack.Term.reps18_73.drop 96).zip [.a 0xb1423a15268162520147f137079056936450354635460 0x40000798 4 [0x140000178a],.s 0x900010001020401050001010800100204000201080162210202ba0050220a023c03d6,.a 0xb1423a17258132420167f156079034936450354635460 0x40000000 8 [0x1000001578,0x80000168a],.s 0x300210201000001010003092200100002002009080028000200b401040018012000c3,.s 0x300000300000600050003000400020066002000020002000200e400000300030000cf,.a 0xb1423a16258132420167f157079034936450354635460 0x20000000 2 [0x800001568],.a 0xb1423a15268132420157f167079034936450354635460 0x40000798 4 [0x140000189b],.s 0x60001000c0104010c04200020002001002021001100010001005a03080651001204a7]
def set18_73_104 : List Pair := (Classify.Pack.Term.reps18_73.drop 104).zip [.a 0xb1423a162581236240674736990735f71500135613560 0x200078ab 1 [],.s 0x300000001010100000800120000002100000041000000210041010e0309022000220006,.a 0xb1423a162581526240714576990735f73600135613560 0x400078ab 2 [0x100000189b],.s 0xa000000050028040405060128002100000020000002052000011403080428008a0729,.s 0xc00040004050400040008000000000000030000000004000105010020003f,.a 0xb1423a172681627240514596790736f73500135613560 0x20020000 2 [0x800001348],.s 0x300000008010402040500000a022800000021000001240021000400010530012e0220,.s 0x5000100050102000c01600222000500612000030900240020001e0305021802280a8a]
def set18_73_112 : List Pair := (Classify.Pack.Term.reps18_73.drop 112).zip [.a 0xb1423a152881734130263576990745f72400254625460 0x80040134 1 [0x8200b0c038406010004568,0x4c0000167a,0x141000189b],.s 0x100040004000401420106000400430000030000090000010a00040319015a0b26,.a 0xb1423a152681234250475739490736f71600134613460 0x60040254 3 [0x10102c0000278a,0x240000189b],.s 0x50003000100040008002600320004011b2000032c02080020080c0204000001560ab7,.a 0xb1423a125681526250475739490736f71600134613460 0x60040254 1 [0x2020001348,0x1410180000278a],.a 0xb1423a152881736130263495790756f72400254625460 0x80060000 7 [0x28c010501a200c0c0b8400c10006458,0x4020080000267a,0x142000189b],.s 0x400040104000800040000000800000300000000000008000103110026003a,.s 0x1000010404000c0906000400010203000000090a01000000020005021901640008]
def set18_73_120 : List Pair := (Classify.Pack.Term.reps18_73.drop 120).zip [.s 0x1101000404000c08000000000100010000000008000000005a0005020900740003,.s 0x100010104010400060100000102030000000900340000000e0001023901680520,.a 0xb1423a152681624250715946790736f73400134613460 0x60040000 6 [0x10100c0000278a,0x102024000c1000389b],.s 0x3000101000100010000000100000800000000003d0000080c00050129007a0606,.s 0x300010400000800080004000500180000030802110000101400010001006e063f,.s 0x1100080006010c08100400000100100000030108000000005c0005060902760c14,.s 0xc00080047014e01180400030110010000020904090000010a0005061802760206,.a 0xb1423a1728815371302667093f3450724950254925490 0xa0000136 14 [0x141406040190c03020004468,0x330802c1000256a,0x140c01c2000289b]]
def set18_73_128 : List Pair := (Classify.Pack.Term.reps18_73.drop 128).zip [.s 0x5000300020104012c0000020a00000000022c00000302010400080006073a,.s 0x80008004500040102041001010a02000002080411000002020055060101780a3d,.s 0x100008000200040902040e010100120000010808110000010c025406010364023b,.s 0x100108000008020001000008010401000000010000001102010000001804580458,.a 0xb1423907354038238167856a7f7120a16250152615260 0x2000079b 1 [],.s 0x100010204000009001100000020000000000000002b00010303022002280517,.a 0xb1423907354037237168812a7f7560a16250152615260 0x200278ab 1 [0x80000189b],.s 0x400080408040804010000000200000000000005000001000105300023003c]
def set18_73_136 : List Pair := (Classify.Pack.Term.reps18_73.drop 136).zip [.s 0x90802004200180401020204011006000000020000003004100403051806610058,.s 0xc0004004b00180408006202011003000004010000150101030603051802610155,.s 0x9000200060005000300000806000000000000022805010a00010200030118,.s 0x500080100000a00420004092502070414210001230022020904000000003302590011,.s 0x90010000000120807080500060000081100030000210302a000032201021105280123,.s 0x200001800040012084700020620100110240042040101000000040203a20600074b0068,.s 0x300000000000a0001000504020000052700210000000300a300020300000205030302,.s 0x30011000200100003000102021027010000210807000300b30010000200030209047f]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_73_0 : good 18 openCases18_73 set18_73_0 = true := by decide +kernel
  private theorem pass18_73_8 : good 18 openCases18_73 set18_73_8 = true := by decide +kernel
  private theorem pass18_73_16 : good 18 openCases18_73 set18_73_16 = true := by decide +kernel
  private theorem pass18_73_24 : good 18 openCases18_73 set18_73_24 = true := by decide +kernel
  private theorem pass18_73_32 : good 18 openCases18_73 set18_73_32 = true := by decide +kernel
  private theorem pass18_73_40 : good 18 openCases18_73 set18_73_40 = true := by decide +kernel
  private theorem pass18_73_48 : good 18 openCases18_73 set18_73_48 = true := by decide +kernel
  private theorem pass18_73_56 : good 18 openCases18_73 set18_73_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_73_64 : good 18 openCases18_73 set18_73_64 = true := by decide +kernel
  private theorem pass18_73_72 : good 18 openCases18_73 set18_73_72 = true := by decide +kernel
  private theorem pass18_73_80 : good 18 openCases18_73 set18_73_80 = true := by decide +kernel
  private theorem pass18_73_88 : good 18 openCases18_73 set18_73_88 = true := by decide +kernel
  private theorem pass18_73_96 : good 18 openCases18_73 set18_73_96 = true := by decide +kernel
  private theorem pass18_73_104 : good 18 openCases18_73 set18_73_104 = true := by decide +kernel
  private theorem pass18_73_112 : good 18 openCases18_73 set18_73_112 = true := by decide +kernel
  private theorem pass18_73_120 : good 18 openCases18_73 set18_73_120 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_73_128 : good 18 openCases18_73 set18_73_128 = true := by decide +kernel
  private theorem pass18_73_136 : good 18 openCases18_73 set18_73_136 = true := by decide +kernel
end
def table18_73 := set18_73_0 ++ set18_73_8 ++ set18_73_16 ++ set18_73_24 ++ set18_73_32 ++ set18_73_40 ++ set18_73_48 ++ set18_73_56 ++ set18_73_64 ++ set18_73_72 ++ set18_73_80 ++ set18_73_88 ++ set18_73_96 ++ set18_73_104 ++ set18_73_112 ++ set18_73_120 ++ set18_73_128 ++ set18_73_136
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_73 : Eliminate 18 Classify.Pack.Term.reps18_73 openCases18_73 := by
  exact Audit.Short.finish table18_73 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_73_0 pass18_73_8) pass18_73_16) pass18_73_24) pass18_73_32) pass18_73_40) pass18_73_48) pass18_73_56) pass18_73_64) pass18_73_72) pass18_73_80) pass18_73_88) pass18_73_96) pass18_73_104) pass18_73_112) pass18_73_120) pass18_73_128) pass18_73_136) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_73 : List Nat := []
theorem final18_73 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_73 retained18_73 :=
  finish18 _ _ _ screened18_73 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_74 : Certificate := ([(0,8),(1,9),(1,10),(1,11),(2,9),(3,10),(4,10),(5,11),(6,11),(7,11),(9,10),(10,11)],[1,2,9,10,11,0,8,3,4,5,6,7],3467500,24)
end Orchard.Orbit
namespace Orchard.Stage
def s18_74_0 : List Triple := Classify.Keys.row 6 0x7a28a56a09b24b38b
def s18_74_1 : List Triple := Classify.Keys.row 6 0x7a28a56a04b23b89b
def s18_74_2 : List Triple := Classify.Keys.row 6 0x7a28a56a02b39b48b
def s18_74_3 : List Triple := Classify.Keys.row 6 0x7a28a56a02b34b89b
def s18_74_4 : List Triple := Classify.Keys.row 6 0x7a26a58a09b28b34b
def s18_74_5 : List Triple := Classify.Keys.row 6 0x7a26a58a09b24b38b
def s18_74_6 : List Triple := Classify.Keys.row 6 0x7a26a58a04b28b39b
def s18_74_7 : List Triple := Classify.Keys.row 3 0x7a28a56a
def s18_74_8 : List Triple := Classify.Keys.row 3 0x7a26a58a
def s18_74_9 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_74_0 : List (List Triple) := [s18_74_0,s18_74_1,s18_74_2,s18_74_3]
private def maps18_74_0 : List Nat := [946151799180792224697517284261891,946151871716341401575525464670210,946151799464134213669697003716610,946151871716341401575525464670209,946151799464134213669697003716609,946151871716341401575525464670208,946151799464134213669697003716608]
def kids18_74_1 : List (List Triple) := [s18_74_4,s18_74_5,s18_74_6]
private def maps18_74_1 : List Nat := [945990949466019740945437428154368,945990949182677751973257708699650,945990949466019740945437428154370,945990949466019740945437428154369,946151871716341401575525464670210,945990949182677751973257708699649,946151871999683390547705184124930,946151871716341401575525464670209,946151871999683390547705184124929,946151871716341401575525464670208]
def kids18_74_2 : List (List Triple) := [s18_74_7,s18_74_8]
private def maps18_74_2 : List Nat := [945993415674691754797715562037248,945992255105904924749584675504128,945992110034806570989702844121088,946149405791011376695427050242049,946150566359798206739692466208769,946150566359798206739692466208768,946149478326560553577300701216769,946150711430896560499574297591809,946150711430896560499574297591808,946151799464134213669697003716609,945990949182677751973257708699649,946151799180792224697517284261888]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_74_0 : allSteps graph18_74.1 kids18_74_0 (starPaths graph18_74.1 s18_74_7 0xa9876543210b 6) maps18_74_0 = true := by decide +kernel
  theorem branch18_74_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_74_0, Remainder graph18_74.1 B m keys) :
      Remainder graph18_74.1 s18_74_7 m keys :=
    reduce 0xa9876543210b 6 maps18_74_0 pass18_74_0 h
  private theorem pass18_74_1 : allSteps graph18_74.1 kids18_74_1 (starPaths graph18_74.1 s18_74_8 0xa9876543210b 6) maps18_74_1 = true := by decide +kernel
  theorem branch18_74_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_74_1, Remainder graph18_74.1 B m keys) :
      Remainder graph18_74.1 s18_74_8 m keys :=
    reduce 0xa9876543210b 6 maps18_74_1 pass18_74_1 h
  private theorem pass18_74_2 : allSteps graph18_74.1 kids18_74_2 (starPaths graph18_74.1 s18_74_9 0xb9876543210a 6) maps18_74_2 = true := by decide +kernel
  theorem branch18_74_2 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_74_2, Remainder graph18_74.1 B m keys) :
      Remainder graph18_74.1 s18_74_9 m keys :=
    reduce 0xb9876543210a 6 maps18_74_2 pass18_74_2 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_74 : List Nat := [0x89b68a57a45936935834726724823b17814612507905604b02a013,0x89b67a58a45936935734826824723b17814612507905604b02a013,0x89b67a58a45936935734827824623b16814712507905604b02a013,0x68967a58a45939b35734828b24723617814612507905604b02a013,0x68a58957a46939b37834528b24723616714812507905604b02a013,0x68967a58a45939b35734828b25624717814612307904b03602a015,0x78a58956a46939b35734828b26724516814712307904b03602a015,0x78a58956a46945739b34828b26723516813712407904b03602a015,0x68a57a56948939b35834728b26724517814612307904b03602a015,0x68a57a56948946739b35828b24523717813412607904b03602a015,0x67a58a56948939b37834528b25724616814712307904b03602a015,0x67a58a56948945739b37828b24623516813412707904b03602a015,0x68a57a56948938b37934627824b23515814712609b06704502a013,0x78a58956a46937936834b28b24723515714812609b06704502a013,0x68a57a56948937935834b28b24723617814612509b06704502a013,0x68a57a56948937935834b28b26724517814612309b04703602a015,0x89b68a56747937835934b25a24823615814612707a06904502b013,0x78968a56749b38b35934625a24823715814712607a06904502b013,0x78968a56749b38b35934725a24823615814612707a06904502b013,0x68a58948b47939b35734626725a23817815612407a06904502b013,0x89b68a56745937934827825a24623b15814713607a06904b035012,0x89b68a57945836734927825a24623b15614713807a06904b035012,0x89b68a57945637834926725a24823b15814713607a06904b035012,0x89b68a57845937934626725a24823b15614713807a06904b035012,0x68a57948945639b37828b26725a23415814713607a06904b035012,0x68a58947945639b37828b26725a23415714813607a06904b035012,0x68a57948945639b37828b25a24723616715813407a06904b035012,0x78968a56745939b34828b25a24723615814613707a06904b035012,0x68a58956747939b34828b25a24623717814513607a06904b035012,0x78968a56745939b34828b25a24623715814713607a06904b035012,0x68a57948945639b35834728b26725a17813612407a06904b023015,0x68a58947945639b35734828b26725a17813612407a06904b023015,0x68a57948945639b36735828b25a24717813412607a06904b023015,0x68a58946945738b37927825a24b23616714813509b07a056034012,0x68a67958945738b34927825a24b23615614813709b07a046035012,0x68a67957845938934b28b25a24723615614813709b07a046035012,0x68a56947945838935734b28b26725a17813612409b07a046023015,0x68a56948945737935834b28b26725a17813612409b07a046023015,0x89b58a56747936835934b26a24823717814612507a06904502b013,0x89b58a47946836735934b26a25723817815612407a06904502b013,0x89b67958a45736835934b26a24823717814612507a05604902b013,0x89b58a57946737836934b26a24823516814512707a05604902b013,0x78958a56749b38b35934626a24823716814712507a06904502b013,0x68958a57948b39b36734526a24723817814612507a05604902b013,0x89b58a57946736834927826a24523b15614813707a06904b035012,0x89b58a57946836734927826a24523b15614713807a06904b035012,0x89b58a57946936734827826a24523b16814713507a05604b039012,0x89b58a57946936834727826a24523b16714813507a05604b039012,0x89b58a46745937936826a25724823b17815613407a06904b035012,0x89b67858a45937934626a25724823b15614713807a06904b035012,0x89b67958a45936834726a25724823b17814613507a05604b039012,0x89b67958a45937834626a25724823b16814713507a05604b039012,0x89b58a46745937935634827826a23b16815712407a06904b025013,0x89b58a47945636735934827826a23b16815712407a06904b025013,0x89b58a56747937835934626a24823b16814512707a06904b025013,0x89b58a57946737835634926a24823b16814512707a06904b025013,0x78958a46745939b36828b26a25723415614813707a06904b035012,0x78958a46845939b36728b26a25723415614713807a06904b035012,0x78958a46745939b35634828b26a23716815712407a06904b025013,0x78958a46745939b36835728b26a23415614812707a06904b025013,0x78958a46745939b35634828b26a25716813712407a06904b023015,0x58a57948946739b36828b26a24523717815613407a06904b035012,0x67858a57948939b34628b26a24523715614713807a06904b035012,0x58a57948946739b36834528b26a23717815612407a06904b025013,0x58a57948946739b37835628b26a23416814512707a06904b025013,0x58a57948946739b37835628b26a24516813412707a06904b023015,0x58a57948b46938936727826a24523b16814713509b07a056034012,0x58a56948b47938936727826a24523b16815713409b07a046035012,0x58a57948b46938936734527826a23b16814712509b07a056024013,0x67958a48b45938935734627826a23b16814712509b07a056024013,0x58a56948b47938936734527826a23b16815712409b07a046025013,0x67958a48b45938935634727826a23b16815712409b07a046025013,0x67858a56947938934b28b26a24523715714813609b07a046035012,0x67958a47845938935634b28b26a25716813712409b07a046023015,0x67958a48945736835934b28b26a23717814612509b07a056024013,0x78958a46945736835934b28b26a23716714812509b07a056024013,0x58a57947846938936734b28b26a23516814512709b07a056024013,0x58a57948946737836934b28b26a23516814512709b07a056024013,0x67958a48945736835934b28b26a23717815612409b07a046025013,0x67958a47845938935634b28b26a23716815712409b07a046025013,0x89b56a47946837835934b28a25723616715812407a06904502b013,0x78956a49b46838b35934728a25723616715812407a06904502b013,0x78956a49b46838b36735928a25723415814712607a06904502b013,0x58956a49b47838b37934628a26723516815712407a06904502b013,0x58956a48b47939b37834628a26723516815712407a06904502b013,0x58956a48b47939b36835728a26723417814612507a06904502b013,0x89b57956a46837834928a26724523b15814713607a06904b035012,0x89b57956a47836834928a26724523b15814613707a06904b035012,0x89b56a47845937936828a25724623b16715813407a06904b035012,0x89b67856a45937934828a25724623b15814713607a06904b035012,0x89b56a47845937935834628a26723b16815712407a06904b025013,0x89b56a47945837835934628a26723b16815712407a06904b025013,0x89b57956a46836735834928a24723b17814512607a06904b025013,0x89b67856a45937935834628a24723b15714812607a06904b025013,0x89b57856a47936735934828a24623b16814512707a06904b025013,0x89b57956a47836735834928a24623b16814512707a06904b025013,0x89b67956a46845935834728a25723b17813612407a04b039026015,0x89b67956a47845935834628a25723b16813712407a04b039026015,0x89b57956a47846936735828a24523b16813412707a04b039026015,0x58956a48b47937836928a26724523b16815713409b07a046035012,0x68957956a48b37834928a26724523b15814713609b07a046035012,0x58956a48b47937836934528a26723b16815712409b07a046025013,0x78956a48b45936935834728a26723b16815712409b07a046025013,0x67958956a48b36835734928a24723b17814512609b07a046025013,0x68957956a48b36735834928a24723b17814512609b07a046025013,0x68956a47945838b36735928a25724b17813412609b07a046023015,0x67857956a48938b36934528a24b23715814712609b07a046025013,0x67858956a47938b36934528a24b23715714812609b07a046025013,0x67957856a48938b35934728a24b23616814512709b07a046025013,0x67958956a47838b35734928a24b23616814512709b07a046025013,0x68956a47945838b36735928a25724b17814612309b07a034026015,0x78956a46945838b36735928a25724b16814712309b07a034026015]
theorem sub18_74 : reps18_74 ⊆ reps18_74 := fun _ h => h
private def u18_74_0x0 := Classify.Keys.row 7 0x07a28a56a09b24b38b012
private def u18_74_0x1 := Classify.Keys.row 7 0x07a28a56a09b24b38b023
private def u18_74_0x2 := Classify.Keys.row 7 0x07a28a56a09b24b38b025
private def u18_74_0x3 := Classify.Keys.row 7 0x07a28a56a09b24b38b026
private def u18_74_1x0 := Classify.Keys.row 7 0x07a28a56a04b23b89b012
private def u18_74_1x1 := Classify.Keys.row 7 0x07a28a56a04b23b89b025
private def u18_74_1x2 := Classify.Keys.row 7 0x07a28a56a04b23b89b026
private def u18_74_2x0 := Classify.Keys.row 7 0x07a28a56a02b39b48b049
private def u18_74_2x1 := Classify.Keys.row 7 0x07a28a56a02b39b48b059
private def u18_74_2x2 := Classify.Keys.row 7 0x07a28a56a02b39b48b069
private def u18_74_3x0 := Classify.Keys.row 7 0x07a28a56a02b34b89b039
private def u18_74_3x1 := Classify.Keys.row 7 0x07a28a56a02b34b89b049
private def u18_74_3x2 := Classify.Keys.row 7 0x07a28a56a02b34b89b059
private def u18_74_3x3 := Classify.Keys.row 7 0x07a28a56a02b34b89b069
private def u18_74_4x0 := Classify.Keys.row 7 0x07a26a58a09b28b34b012
private def u18_74_4x1 := Classify.Keys.row 7 0x07a26a58a09b28b34b023
private def u18_74_4x2 := Classify.Keys.row 7 0x07a26a58a09b28b34b024
private def u18_74_4x3 := Classify.Keys.row 7 0x07a26a58a09b28b34b025
private def u18_74_5x0 := Classify.Keys.row 7 0x07a26a58a09b24b38b128
private def u18_74_5x1 := Classify.Keys.row 7 0x07a26a58a09b24b38b278
private def u18_74_6x0 := Classify.Keys.row 7 0x07a26a58a04b28b39b059
private def u18_74_6x1 := Classify.Keys.row 7 0x07a26a58a04b28b39b069
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_74_0x0 : Remainder graph18_74.1 u18_74_0x0 18 reps18_74 :=
    close reps18_74 [x4,x2,x3,x21,x23,x24,x17,x12,x13,x14,x15,x60,x41,x47,x52,x35,x42,x48,x53] [946151799180792224697517284261987, 946151799180792224697517284261988, 946151871716341401575525464670308, 946151871716341401575525464670307] sub18_74 (by decide +kernel)
  private theorem end18_74_0x1 : Remainder graph18_74.1 u18_74_0x1 18 reps18_74 :=
    close reps18_74 [x4,x0,x3,x11,x23,x24,x35,x12,x30,x31,x32,x60,x17,x41,x47,x52,x42] [946151871999683390547705184125033, 945992109751464582017523124666368, 945992254822562935777404956049408, 946151799464134213669697003716713] sub18_74 (by decide +kernel)
  private theorem end18_74_0x2 : Remainder graph18_74.1 u18_74_0x2 18 reps18_74 :=
    close reps18_74 [x0,x2,x3,x11,x21,x24,x47,x48,x14,x31,x38,x60,x17,x41,x52,x35,x42,x53,x13,x30,x39] [946151871999683390547705184125034, 946151871999683390547705184125035, 946151871999683390547705184125036, 946151871999683390547705184125037, 946151871716341401575525464670310, 946151871716341401575525464670309, 946151871716341401575525464670312, 946151871716341401575525464670311, 946151799464134213669697003716719, 946151799464134213669697003716718, 945991021718226928855131359674369, 945990949182677751973257708699650] sub18_74 (by decide +kernel)
  private theorem end18_74_0x3 : Remainder graph18_74.1 u18_74_0x3 18 reps18_74 :=
    close reps18_74 [x0,x2,x3,x11,x21,x23,x52,x53,x15,x32,x39,x60,x17,x41,x47,x35,x42,x48,x13,x30,x38] [946151799464134213669697003716714, 946151799464134213669697003716715, 946151799464134213669697003716716, 946151799464134213669697003716717, 946151799180792224697517284261990, 946151799180792224697517284261989, 946151799180792224697517284261992, 946151799180792224697517284261991, 946151871999683390547705184125039, 946151871999683390547705184125038, 945990949182677751973257708699649, 945991021718226928855131359674370] sub18_74 (by decide +kernel)
  theorem end18_74_0 : Remainder graph18_74.1 s18_74_0 18 reps18_74 := by
    apply split_at [x1]
    have h : ends graph18_74.1 s18_74_0 [x1] = [u18_74_0x0,u18_74_0x1,u18_74_0x2,u18_74_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_74_0x0,List.forall_mem_cons.mpr ⟨end18_74_0x1,List.forall_mem_cons.mpr ⟨end18_74_0x2,List.forall_mem_cons.mpr ⟨end18_74_0x3,(by simp)⟩⟩⟩⟩
  private theorem end18_74_1x0 : Remainder graph18_74.1 u18_74_1x0 18 reps18_74 :=
    close reps18_74 [x4,x8,x2,x22,x23,x24,x17,x12,x13,x14,x15,x34,x41,x47,x52,x35,x42,x48,x53] [946151871999683390547705184125014, 946151871999683390547705184125015, 946151871999683390547705184125016, 946151871999683390547705184125017, 946151799464134213669697003716696, 946151799464134213669697003716697, 946151799464134213669697003716694, 946151799464134213669697003716695] sub18_74 (by decide +kernel)
  private theorem end18_74_1x1 : Remainder graph18_74.1 u18_74_1x1 18 reps18_74 :=
    close reps18_74 [x8,x0,x11,x22,x24,x47,x48,x14,x31,x38,x17,x34,x41,x52,x35,x42,x53,x12,x30,x32] [946151799464134213669697003716705, 946151799464134213669697003716704, 946151799464134213669697003716706, 945992109751464582017523124666380, 946151871999683390547705184125018, 946151871999683390547705184125019, 946151871999683390547705184125021, 946151871999683390547705184125020, 946151871999683390547705184125023, 946151871999683390547705184125022] sub18_74 (by decide +kernel)
  private theorem end18_74_1x2 : Remainder graph18_74.1 u18_74_1x2 18 reps18_74 :=
    close reps18_74 [x8,x0,x11,x22,x23,x52,x53,x15,x32,x39,x17,x34,x41,x47,x35,x42,x48,x12,x30,x31] [946151871999683390547705184125025, 946151871999683390547705184125024, 946151871999683390547705184125026, 945992254822562935777404956049420, 946151799464134213669697003716698, 946151799464134213669697003716699, 946151799464134213669697003716701, 946151799464134213669697003716700, 946151799464134213669697003716703, 946151799464134213669697003716702] sub18_74 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  theorem end18_74_1 : Remainder graph18_74.1 s18_74_1 18 reps18_74 := by
    apply split_at [x1]
    have h : ends graph18_74.1 s18_74_1 [x1] = [u18_74_1x0,u18_74_1x1,u18_74_1x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_74_1x0,List.forall_mem_cons.mpr ⟨end18_74_1x1,List.forall_mem_cons.mpr ⟨end18_74_1x2,(by simp)⟩⟩⟩
  private theorem end18_74_2x0 : Remainder graph18_74.1 u18_74_2x0 18 reps18_74 :=
    close reps18_74 [x4,x0,x2,x60,x48,x53,x22,x11,x21,x23,x24,x13,x30,x38,x39,x17,x34] [945992110034806570989702844121096, 945992110034806570989702844121097, 945991022001568917827311079129098, 945991022001568917827311079129099, 945990949466019740945437428154378, 945990949466019740945437428154379, 945992255105904924749584675504136, 945992255105904924749584675504137] sub18_74 (by decide +kernel)
  private theorem end18_74_2x1 : Remainder graph18_74.1 u18_74_2x1 18 reps18_74 :=
    close reps18_74 [x60,x0,x2,x3,x42,x23,x11,x21,x22,x24,x47,x14,x31,x38,x17,x34,x12,x13,x15,x30,x32] [946151799464134213669697003716692, 946151799464134213669697003716693, 945992255105904924749584675504132, 946151799180792224697517284261971, 945991022001568917827311079129091, 945991022001568917827311079129093, 946151799180792224697517284261970, 946151799180792224697517284261969, 945993415674691754797715562037255, 945993415674691754797715562037254] sub18_74 (by decide +kernel)
  private theorem end18_74_2x2 : Remainder graph18_74.1 u18_74_2x2 18 reps18_74 :=
    close reps18_74 [x60,x0,x2,x3,x42,x24,x11,x21,x22,x23,x52,x15,x32,x39,x17,x34,x12,x13,x14,x30,x31] [946151871999683390547705184125012, 946151871999683390547705184125013, 945992110034806570989702844121092, 946151871716341401575525464670291, 945990949466019740945437428154371, 945990949466019740945437428154373, 946151871716341401575525464670290, 946151871716341401575525464670289, 945993343139142577919707381628935, 945993343139142577919707381628934] sub18_74 (by decide +kernel)
  theorem end18_74_2 : Remainder graph18_74.1 s18_74_2 18 reps18_74 := by
    apply split_at [x8]
    have h : ends graph18_74.1 s18_74_2 [x8] = [u18_74_2x0,u18_74_2x1,u18_74_2x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_74_2x0,List.forall_mem_cons.mpr ⟨end18_74_2x1,List.forall_mem_cons.mpr ⟨end18_74_2x2,(by simp)⟩⟩⟩
  private theorem end18_74_3x0 : Remainder graph18_74.1 u18_74_3x0 18 reps18_74 :=
    close reps18_74 [x4,x0,x3,x42,x48,x53,x21,x11,x22,x23,x24,x34,x12,x31,x32,x17,x41,x47,x52] [945992109751464582017523124666382, 945992109751464582017523124666383, 945992254822562935777404956049423, 945992254822562935777404956049422] sub18_74 (by decide +kernel)
  private theorem end18_74_3x1 : Remainder graph18_74.1 u18_74_3x1 18 reps18_74 :=
    close reps18_74 [x4,x0,x2,x35,x48,x53,x22,x11,x21,x23,x24,x41,x13,x38,x39,x17,x34,x47,x52] [945992110034806570989702844121102, 945992110034806570989702844121103, 945992255105904924749584675504143, 945992255105904924749584675504142] sub18_74 (by decide +kernel)
  private theorem end18_74_3x2 : Remainder graph18_74.1 u18_74_3x2 18 reps18_74 :=
    close reps18_74 [x2,x0,x3,x35,x42,x23,x11,x21,x22,x24,x47,x14,x31,x38,x17,x34,x41,x52] [946151799464134213669697003716688, 945993415391349765825535842582541, 945993415674691754797715562037261, 946151799180792224697517284261968] sub18_74 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_74_3x3 : Remainder graph18_74.1 u18_74_3x3 18 reps18_74 :=
    close reps18_74 [x2,x0,x3,x35,x42,x24,x11,x21,x22,x23,x52,x15,x32,x39,x17,x34,x41,x47] [946151871999683390547705184125008, 945993342855800588947527662174221, 945993343139142577919707381628941, 946151871716341401575525464670288] sub18_74 (by decide +kernel)
  theorem end18_74_3 : Remainder graph18_74.1 s18_74_3 18 reps18_74 := by
    apply split_at [x8]
    have h : ends graph18_74.1 s18_74_3 [x8] = [u18_74_3x0,u18_74_3x1,u18_74_3x2,u18_74_3x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_74_3x0,List.forall_mem_cons.mpr ⟨end18_74_3x1,List.forall_mem_cons.mpr ⟨end18_74_3x2,List.forall_mem_cons.mpr ⟨end18_74_3x3,(by simp)⟩⟩⟩⟩
  private theorem end18_74_4x0 : Remainder graph18_74.1 u18_74_4x0 18 reps18_74 :=
    close reps18_74 [x2,x3,x21,x22,x17,x12,x13,x14,x60,x34,x41,x52,x35,x42,x48] [946151799180792224697517284261923, 946151871999683390547705184125000, 946151871716341401575525464670280, 946151799464134213669697003716643] sub18_74 (by decide +kernel)
  private theorem end18_74_4x1 : Remainder graph18_74.1 u18_74_4x1 18 reps18_74 :=
    close reps18_74 [x0,x3,x4,x11,x22,x23,x34,x35,x12,x31,x32,x60,x17,x41,x52,x42,x48,x53,x15,x39,x45] [946151871716341401575525464670283, 946151871716341401575525464670282, 946151871716341401575525464670284, 946151871716341401575525464670285, 945990949466019740945437428154407, 946151871999683390547705184125001, 945990949182677751973257708699686, 945990949182677751973257708699688, 946151799464134213669697003716645, 946151799464134213669697003716644, 945992109751464582017523124666384, 945990949182677751973257708699689] sub18_74 (by decide +kernel)
  private theorem end18_74_4x2 : Remainder graph18_74.1 u18_74_4x2 18 reps18_74 :=
    close reps18_74 [x0,x2,x4,x11,x21,x23,x41,x42,x13,x38,x39,x60,x17,x34,x52,x35,x48,x53,x15,x32,x45] [946151871999683390547705184125003, 946151871999683390547705184125002, 946151871999683390547705184125004, 946151871999683390547705184125005, 945990949182677751973257708699687, 946151871716341401575525464670281, 945990949466019740945437428154406, 945990949466019740945437428154408, 946151799180792224697517284261925, 946151799180792224697517284261924, 945992110034806570989702844121104, 945990949466019740945437428154409] sub18_74 (by decide +kernel)
  private theorem end18_74_4x3 : Remainder graph18_74.1 u18_74_4x3 18 reps18_74 :=
    close reps18_74 [x2,x0,x3,x11,x21,x22,x48,x14,x31,x38,x60,x17,x34,x41,x53] [946151871999683390547705184125006, 946151871999683390547705184125007, 946151871716341401575525464670287, 946151871716341401575525464670286] sub18_74 (by decide +kernel)
  theorem end18_74_4 : Remainder graph18_74.1 s18_74_4 18 reps18_74 := by
    apply split_at [x1]
    have h : ends graph18_74.1 s18_74_4 [x1] = [u18_74_4x0,u18_74_4x1,u18_74_4x2,u18_74_4x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_74_4x0,List.forall_mem_cons.mpr ⟨end18_74_4x1,List.forall_mem_cons.mpr ⟨end18_74_4x2,List.forall_mem_cons.mpr ⟨end18_74_4x3,(by simp)⟩⟩⟩⟩
  private theorem end18_74_5x0 : Remainder graph18_74.1 u18_74_5x0 18 reps18_74 :=
    close reps18_74 [x1,x21,x23,x60,x41,x52,x0,x2,x3,x4,x12,x13,x14,x15,x35,x42,x48,x53,x30,x31,x32,x38,x45] [945990949182677751973257708699698, 945990949182677751973257708699699, 945990949182677751973257708699697, 945990949182677751973257708699696, 945992109751464582017523124666391, 945992109751464582017523124666390, 945990949182677751973257708699695, 945990949182677751973257708699694, 945990949182677751973257708699692, 945990949182677751973257708699693, 945992109751464582017523124666389, 945992109751464582017523124666388] sub18_74 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_74_5x1 : Remainder graph18_74.1 u18_74_5x1 18 reps18_74 :=
    close reps18_74 [x60,x1,x11,x21,x17,x0,x2,x3,x4,x57,x16,x33,x40,x46,x35,x42,x48,x12,x13,x14,x30,x31,x38] [946151871716341401575525464670274, 946151871716341401575525464670275, 946151871716341401575525464670276, 946151871716341401575525464670277, 946151871716341401575525464670278, 946151871716341401575525464670279, 946151799464134213669697003716641, 946151799464134213669697003716642, 945990949182677751973257708699702, 945990949182677751973257708699703, 945990949182677751973257708699700, 945990949182677751973257708699701] sub18_74 (by decide +kernel)
  theorem end18_74_5 : Remainder graph18_74.1 s18_74_5 18 reps18_74 := by
    apply split_at [x26]
    have h : ends graph18_74.1 s18_74_5 [x26] = [u18_74_5x0,u18_74_5x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_74_5x0,List.forall_mem_cons.mpr ⟨end18_74_5x1,(by simp)⟩⟩
  private theorem end18_74_6x0 : Remainder graph18_74.1 u18_74_6x0 18 reps18_74 :=
    close reps18_74 [x1,x0,x2,x60,x42,x53,x23,x11,x21,x22,x14,x31,x38,x45,x17,x34,x41,x52,x12,x13,x15,x30,x32] [946151799464134213669697003716634, 946151799464134213669697003716632, 946151799464134213669697003716636, 946151799464134213669697003716633, 946151799464134213669697003716635, 946151799464134213669697003716637, 946151799464134213669697003716640, 946151799464134213669697003716638, 945990949182677751973257708699690, 946151799464134213669697003716639, 945992109751464582017523124666386, 945992109751464582017523124666385] sub18_74 (by decide +kernel)
  private theorem end18_74_6x1 : Remainder graph18_74.1 u18_74_6x1 18 reps18_74 :=
    close reps18_74 [x60,x1,x0,x2,x42,x48,x11,x21,x22,x23,x52,x15,x32,x39,x45,x17,x34,x12,x13,x14,x30,x31] [946151871999683390547705184124989, 946151871999683390547705184124990, 946151871999683390547705184124993, 945990949466019740945437428154411, 946151871999683390547705184124991, 946151871999683390547705184124992, 946151871999683390547705184124984, 946151871999683390547705184124985, 946151871999683390547705184124988, 945992110034806570989702844121107, 946151871999683390547705184124986, 946151871999683390547705184124987] sub18_74 (by decide +kernel)
  theorem end18_74_6 : Remainder graph18_74.1 s18_74_6 18 reps18_74 := by
    apply split_at [x8]
    have h : ends graph18_74.1 s18_74_6 [x8] = [u18_74_6x0,u18_74_6x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_74_6x0,List.forall_mem_cons.mpr ⟨end18_74_6x1,(by simp)⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_74_0 : Remainder graph18_74.1 s18_74_7 18 reps18_74 := by
    apply branch18_74_0
    unfold kids18_74_0
    exact List.forall_mem_cons.mpr ⟨end18_74_0,List.forall_mem_cons.mpr ⟨end18_74_1,List.forall_mem_cons.mpr ⟨end18_74_2,List.forall_mem_cons.mpr ⟨end18_74_3,(by simp)⟩⟩⟩⟩
  private theorem joined18_74_1 : Remainder graph18_74.1 s18_74_8 18 reps18_74 := by
    apply branch18_74_1
    unfold kids18_74_1
    exact List.forall_mem_cons.mpr ⟨end18_74_4,List.forall_mem_cons.mpr ⟨end18_74_5,List.forall_mem_cons.mpr ⟨end18_74_6,(by simp)⟩⟩⟩
  private theorem joined18_74_2 : Remainder graph18_74.1 s18_74_9 18 reps18_74 := by
    apply branch18_74_2
    unfold kids18_74_2
    exact List.forall_mem_cons.mpr ⟨joined18_74_0,List.forall_mem_cons.mpr ⟨joined18_74_1,(by simp)⟩⟩
end
theorem checked18_74 : Pack.Checked graph18_74.1 18 reps18_74 :=
  Orchard.Stage.finish joined18_74_2
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases18_74 : List Nat := []
def set18_74_0 : List Pair := (Classify.Pack.Term.reps18_74.drop 0).zip [.s 0x20001000400040104010a0203030900000004010100580004001d0000080c0335,.s 0x1020101000101000100000000010108000000410129004a000c00250000083c0606,.a 0xb0423a025881627251464715990736f73500135613560 0x80060132 14 [0xc3002140e880643000467a,0xc180b0807820080000489b],.s 0x1020101000400040004001000040113000b034001090040000400050301083c08ba,.a 0xb0428907468143747253716a560523f51200132a132a0 0x80060000 28 [0x20205c0000239b,0x18203000002589,0x210048605c2000368a],.s 0x1000100000400040005001100040000011003410008001100060303000800301112,.s 0x20186000201060804000500850a000111002401200208101c00260042023b14101164,.s 0xa0000000c00090006048202020403023100000100040800000021030900000201]
def set18_74_8 : List Pair := (Classify.Pack.Term.reps18_74.drop 8).zip [.s 0x202020201000500110041000002250200010021b100200042000200000126,.s 0x10002000400100030000a00830202000100340503000900510504002104110408016c,.a 0xb0428a025890748816377142546253f23100153615360 0xa0040000 7 [0x8010001569,0x110c0a02025040680000467a],.s 0x200809002300210182020400120002090300b0031306200121010000000626,.s 0x12000700240986000a03060240083001000131050003050a0400140000080e,.s 0x110000080001000900000000000001040100210005011000000021040100000c0a,.s 0x1040007020c0114000000000230040b03050128011600000124023100000a0f,.s 0x100000500040005000000000001020000050021011000000203002100000506]
def set18_74_16 : List Pair := (Classify.Pack.Term.reps18_74.drop 16).zip [.s 0x1020004040401020014000001020000045000450010011000350014024c00000815,.s 0x100110000300000000100001000900000004051841000100120030001400200000010b,.s 0x401020003000000000004013001020206005501440015040600350010035000000122,.s 0x201050004050000040022002e02020008060900210320000a001102200211000202a5,.s 0x12000a000400040012030e08040452000009040510010400020006000002420b5c,.a 0xb0423a0725813272014647193f1560736950356935690 0x20000124 1 [0x3040c00002458],.s 0x108010800440101050000040500090400000140053402100030001200000030001d,.a 0xb0423906374718235081857a661572f5a200127a127a0 0x1a00004b6 49 [0x90014091804031500c03e602011050402ab400006346,0x3c04201a210402c8400003459,0x90420037904004e40000389b]]
def set18_74_24 : List Pair := (Classify.Pack.Term.reps18_74.drop 24).zip [.s 0x1090309000202020001004201020000001e042205200008000000140042011a0508,.s 0x402000200220082020201020000083e00020100000800000014002001020589,.a 0xb0428a072590648815377162462345f41300123512350 0x80040000 7 [0x14080c820240000339b,0x6810001579,0x542000168a],.s 0x20110000300020000018302040900003400020842011000040030001403200012038c,.s 0x2010000000104000400010004000401520300002601100102001000360302001200d7,.s 0x10110000300050004018302000900000200040840003401100030001200220310021d,.a 0xb0428a072590648817357263461345f41200152315230 0x6000015b 2 [0x1c10280000239b,0x18101400002579,0x18301420141000368a],.s 0x8000c000500040405048102000000000000020201000400000001002110a50339]
def set18_74_32 : List Pair := (Classify.Pack.Term.reps18_74.drop 32).zip [.s 0x400080208000002000149041900400004055003020209000803110020004120310038,.s 0x300000002004b00200080030604020040005604400118000203020408050a013e09e3,.s 0x201080000408000080110000000200000a1004000603100a440000012a12060800,.s 0x201100000410040020020000000100100409000002001200420000002a03020315,.s 0x4000500040005010000010100000000000009009100050000000900310300,.s 0x1000000000000010001010000010001000000030021008100050000002100390505,.s 0x2100004020409040006000008040342063201010311140200350014024c00000515,.s 0x20000001001110000000a000200000103003005090210011800000624000d21200285]
def set18_74_40 : List Pair := (Classify.Pack.Term.reps18_74.drop 40).zip [.s 0x1000800450102000400000002050302410001003802020509001d02080000043b,.s 0x20000100450906000400000400030a08010105002000160c000055020400000827,.s 0x201010005000000000002000401010003043200410101004e0035001002400000002e,.s 0x104022005040004000400660026020203020a410824001111040a210244002c000200a9,.s 0x2000002020043020302000034041001220020000601020002051000360020012200d1,.s 0x1000100050100000800000100010000000062000c0206001202000000007a0505,.s 0x2000010004004300180a0002000108000002000300002a0a000056000002060006,.s 0x10020000300070101001b0a00001001240002030002aa002e090801140120022205ce]
def set18_74_48 : List Pair := (Classify.Pack.Term.reps18_74.drop 48).zip [.s 0x2000a00080010031300080500001e0000030a0110010000020606000000560844,.s 0x10004000100040005010901000100010001000044000608a6001200240022025a0707,.a 0xb0423903454618235168817a5a0726f72500125612560 0xc0040000 22 [0x101c00430124500f88004080a01811c10007679,0x110801c080680000389b],.s 0x104010000050105001901000100000000000244003a021a0028005200000a180606,.s 0x20000000c001406040500011a03210000002002080010011000000020002100000738,.s 0x2000002080021004a0008010000330210002001000600081403110634002100000323,.s 0x110001400050806010400040900030300000041003101020021000100000460022d,.s 0x24000500450906005601040600030a00000305002001160c000004000001080d20]
def set18_74_56 : List Pair := (Classify.Pack.Term.reps18_74.drop 56).zip [.s 0x20200004302020002030200020428007201280102000800020530001400020134029c,.s 0x600020000020800000021000000080130000205020004100000020606000001780047,.s 0x4004c0004000404440004000106020241000104010582050000040201005e00ba,.s 0x50040000a0012008a004002020500003506410104000006000600002102000212,.s 0x20200040009020402040445000c00410200042102010000008c0010003102412485017c,.s 0x2020100110040000305020006040600520164000a003005b005120412010000700006,.a 0xb0428a072690648813677142361534f45200123512350 0x80040126 7 [0x241000139b,0x20201800002579,0x100c02040181000358a],.s 0x1000500040040001000860026020005020440000802600500050002040020005402bb]
def set18_74_64 : List Pair := (Classify.Pack.Term.reps18_74.drop 64).zip [.s 0x250a11001102020c000120004200000810000010250106000006050040002e0281,.s 0x200260a12001202000c010021004000041070000208010600000106040041203d017a,.s 0x100080000200110302000000020040060400120100050200000002019408bb,.s 0x10000000100010001005303000200000001000200005000b800060206005000500804,.s 0x10004001401a405020010002e030300010240022402100154050100090231000815be,.s 0x10005000c04a4050e0146011400120011024003210209015c050103000229010c16b3,.s 0x1000000040004000400560000030102000200020100500104000402050251005004b9,.s 0x100040004000401040000001000100200010800400104000401000210005602b5]
def set18_74_72 : List Pair := (Classify.Pack.Term.reps18_74.drop 72).zip [.s 0x1000200000001010001000100000401500004010601a0001a004400020118015a125c,.s 0x400000008002004080030002002000000040102000801020000410000003810a9000a,.s 0x804040154010e0024002202020002025005040211000e0041050902100024051a,.a 0xb0928a072693546814366057172345f51200132413240 0x40060000 1 [0x83000134b,0x2100618101000358a,0x1000001789],.s 0x200150120050204040002000200000021002400000402000100000028013810b9,.s 0x40004000600040002000200000001000000010100000100000001013c00a5,.s 0x10009000c0040000605040102000301020041000900680184000405050268000203a3,.s 0x4030d0024040401560020020002000211020904100916004000050250015c06aa]
def set18_74_80 : List Pair := (Classify.Pack.Term.reps18_74.drop 80).zip [.s 0x20400050004020400000000002202090101000109160000001002200000003d,.a 0xb0238a072890635815466712372534f24100134513450 0x80040000 7 [0x70809800381000349b,0x3c0000156a,0x1810001789],.a 0xb0238a072890635815466127371425f23400134513450 0xc0020000 7 [0xd08084081140000349b,0x941000156a,0x4810001789],.s 0x4000500040004010000000000000100010001001c000000040001000201b9,.s 0x220024008004040400011a08020302005d0a00010801040021000500090040058c,.s 0x25042000830410098a005a08110351302907040039114403240205004400620c98,.s 0x100003000601050001010409040140000000460312022c002008000000002e144e,.s 0x400000001004502020020051000400010200001440004020205020022002200541257]
def set18_74_88 : List Pair := (Classify.Pack.Term.reps18_74.drop 88).zip [.s 0x2020009000200100300000c050001720000020a050a011e00120306000000420105,.s 0x110202000301010300000c08000066000009060022013c00120112000000480206,.s 0x10005010001000100001a00100240000003090061011a01000011000000760e0f,.s 0x4000001040015044c0124010a02100241200001010620011c0321003500200022019b,.s 0x4000000100104090e0112002000040353200003050011011a090000200020015c0eaf,.a 0xb04239063748172301588a267612a5f15700257a257a0 0x60060000 11 [0xc20001346,0x142014103400003459],.s 0x10012000060806000c0000090003230000004102050300001103000000105a0100,.s 0x500100005090e0104010400010202000000010031014e080000040000005c073c]
def set18_74_96 : List Pair := (Classify.Pack.Term.reps18_74.drop 96).zip [.a 0xb0423903454127336158817a2a0756f72500152615260 0xe0020153 3 [0x1006018050144401a4302302021810006679,0x2000000189b],.s 0x800040000000c00240004000100000401000100000a010280000020210a2100280009,.s 0x4000000060052000104000248060500522000060105210240040000222022040b0011,.s 0x1002100800442000202000106000a01400002014a0994050202220108014c06b5,.a 0xb0923a072893457815377142660413f45200123512350 0x140000000 7 [0x65c0802640000248b,0x378080866080f5c0000356a,0x786080cc400002689],.s 0x8000010a01000400060006100200100143006101000049119409050100021901560003,.s 0xc0080000205040008000003000240000800080104050100000200000202be,.a 0xb0923a072893458817367243560412f45100132513250 0x80040000 14 [0x3060202000248b,0xd0809800441000356a]]
def set18_74_104 : List Pair := (Classify.Pack.Term.reps18_74.drop 104).zip [.s 0x80000000101206080a01160002000401530262030402110102110109001018015e0bb5,.s 0xa0002044200090101008004080014014001020280040a03050021040900090111,.s 0x4001501100106021408800026000302600c4100250005014603440905027900600012,.s 0x100010001030400060006000000020202026200650205011e00050100021800740109,.s 0x1000100004000400040000000102000003080102040040000408000111005601b2,.s 0x501040405000400500104010102000402004002350042000402240141014200bc,.a 0xb0924a072893547817457253640361f31200152615260 0x20060000 2 [0xc0000138b,0x210083000256a,0x3080c10002689],.a 0xb0924a072893546816454037172536f31200152615260 0x60060000 7 [0xc0000138b,0x28300c4000256a,0xc202010002789]]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_74_0 : good 18 openCases18_74 set18_74_0 = true := by decide +kernel
  private theorem pass18_74_8 : good 18 openCases18_74 set18_74_8 = true := by decide +kernel
  private theorem pass18_74_16 : good 18 openCases18_74 set18_74_16 = true := by decide +kernel
  private theorem pass18_74_24 : good 18 openCases18_74 set18_74_24 = true := by decide +kernel
  private theorem pass18_74_32 : good 18 openCases18_74 set18_74_32 = true := by decide +kernel
  private theorem pass18_74_40 : good 18 openCases18_74 set18_74_40 = true := by decide +kernel
  private theorem pass18_74_48 : good 18 openCases18_74 set18_74_48 = true := by decide +kernel
  private theorem pass18_74_56 : good 18 openCases18_74 set18_74_56 = true := by decide +kernel
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_74_64 : good 18 openCases18_74 set18_74_64 = true := by decide +kernel
  private theorem pass18_74_72 : good 18 openCases18_74 set18_74_72 = true := by decide +kernel
  private theorem pass18_74_80 : good 18 openCases18_74 set18_74_80 = true := by decide +kernel
  private theorem pass18_74_88 : good 18 openCases18_74 set18_74_88 = true := by decide +kernel
  private theorem pass18_74_96 : good 18 openCases18_74 set18_74_96 = true := by decide +kernel
  private theorem pass18_74_104 : good 18 openCases18_74 set18_74_104 = true := by decide +kernel
end
def table18_74 := set18_74_0 ++ set18_74_8 ++ set18_74_16 ++ set18_74_24 ++ set18_74_32 ++ set18_74_40 ++ set18_74_48 ++ set18_74_56 ++ set18_74_64 ++ set18_74_72 ++ set18_74_80 ++ set18_74_88 ++ set18_74_96 ++ set18_74_104
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_74 : Eliminate 18 Classify.Pack.Term.reps18_74 openCases18_74 := by
  exact Audit.Short.finish table18_74 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_74_0 pass18_74_8) pass18_74_16) pass18_74_24) pass18_74_32) pass18_74_40) pass18_74_48) pass18_74_56) pass18_74_64) pass18_74_72) pass18_74_80) pass18_74_88) pass18_74_96) pass18_74_104) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_74 : List Nat := []
theorem final18_74 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_74 retained18_74 :=
  finish18 _ _ _ screened18_74 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_75 : Certificate := ([(0,8),(1,9),(1,10),(1,11),(2,9),(3,10),(4,11),(5,11),(6,11),(7,11),(9,11),(10,11)],[1,11,0,8,2,3,9,10,4,5,6,7],4153180,96)
end Orchard.Orbit
namespace Orchard.Stage
def s18_75_0 : List Triple := Classify.Keys.row 6 0x3b28b017126138145
def s18_75_1 : List Triple := Classify.Keys.row 6 0x3b28b017126135148
def s18_75_2 : List Triple := Classify.Keys.row 6 0x3b28b017123148156
def s18_75_3 : List Triple := Classify.Keys.row 6 0x3b28b012138147156
def s18_75_4 : List Triple := Classify.Keys.row 2 0x3b28b
def s18_75_5 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_75_0 : List (List Triple) := [s18_75_0,s18_75_1,s18_75_2,s18_75_3]
private def maps18_75_0 : List Nat := [941239644303634179354842295042048,941237323166060519262445992542208,941237105559412988624797572661248,941239653370577826464834909503488,941237332233004166372438607003648,941237101025941165065814998908928,941239725906127003342843089911808,941237259697454989490564956028928,941237246097039518821589767815168,941238565337340173294712203378688,941238420266241819534830371995648,941238406665826348865855183781888,946150566359798206739692466208771,946150711430896560499574297591811,941235940457154335021791174852611,946148159086259899104661449474050,946150480223833559192950689497090,946150552759382736070717277995010,946148086550710722226653269065729,946149247119497552270677093122049,946149247119497552270677093122048,946148159086259899104661449474049,946149392190595906026451862028289,946149392190595906026451862028288,946150480223833559192950689497089,946150552759382736070717277995009,946150552759382736070717277995008,946148168153203546218761126412290,946150489290777206307050366435330,946150566359798206739692466208770,946148091084182545785635842818049,946149251652969375829659666874369,946149251652969375829659666874368,946148168153203546218761126412289,946149405791011376695427050242049,946149405791011376695427050242048,946150489290777206307050366435329,946150566359798206739692466208769,946150566359798206739692466208768,946148240688752723100634777387010,946150706897424736944698786316290,946150711430896560499574297591810,946148236155280899545517674201089,946149469259616906467308086755329,946149469259616906467308086755328,946148240688752723100634777387009,946149478326560553577300701216769,946149478326560553577300701216768,946150706897424736944698786316289,946150711430896560499574297591809,946150711430896560499574297591808,946151722395113213237054903943170,946151867466211566992829672849410,941235940457154335021791174852610,946151717861641389681937800757249,946151790397190566559704389255169,946151790397190566559704389255168,946151722395113213237054903943169,946151799464134213669697003716609,946151799464134213669697003716608,946151867466211566992829672849409,941235940457154335021791174852609,946151867466211566992829672849408]
def kids18_75_1 : List (List Triple) := [s18_75_4]
private def maps18_75_1 : List Nat := [945993415674691754797715562037248,941235940457154335021791174852608]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_75_0LL : allSteps graph18_75.1 kids18_75_0 (List.take 15 (List.take 31 (starPaths graph18_75.1 s18_75_4 0xba9876543201 8))) (List.take 15 (List.take 31 maps18_75_0)) = true := by decide +kernel
  private theorem pass18_75_0LRL : allSteps graph18_75.1 kids18_75_0 (List.take 8 (List.drop 15 (List.take 31 (starPaths graph18_75.1 s18_75_4 0xba9876543201 8)))) (List.take 8 (List.drop 15 (List.take 31 maps18_75_0))) = true := by decide +kernel
  private theorem pass18_75_0LRR : allSteps graph18_75.1 kids18_75_0 (List.drop 8 (List.drop 15 (List.take 31 (starPaths graph18_75.1 s18_75_4 0xba9876543201 8)))) (List.drop 8 (List.drop 15 (List.take 31 maps18_75_0))) = true := by decide +kernel
  private theorem pass18_75_0LR : allSteps graph18_75.1 kids18_75_0 (List.drop 15 (List.take 31 (starPaths graph18_75.1 s18_75_4 0xba9876543201 8))) (List.drop 15 (List.take 31 maps18_75_0)) = true := divide 8 pass18_75_0LRL pass18_75_0LRR
  private theorem pass18_75_0L : allSteps graph18_75.1 kids18_75_0 (List.take 31 (starPaths graph18_75.1 s18_75_4 0xba9876543201 8)) (List.take 31 maps18_75_0) = true := divide 15 pass18_75_0LL pass18_75_0LR
  private theorem pass18_75_0RLL : allSteps graph18_75.1 kids18_75_0 (List.take 8 (List.take 16 (List.drop 31 (starPaths graph18_75.1 s18_75_4 0xba9876543201 8)))) (List.take 8 (List.take 16 (List.drop 31 maps18_75_0))) = true := by decide +kernel
  private theorem pass18_75_0RLR : allSteps graph18_75.1 kids18_75_0 (List.drop 8 (List.take 16 (List.drop 31 (starPaths graph18_75.1 s18_75_4 0xba9876543201 8)))) (List.drop 8 (List.take 16 (List.drop 31 maps18_75_0))) = true := by decide +kernel
  private theorem pass18_75_0RL : allSteps graph18_75.1 kids18_75_0 (List.take 16 (List.drop 31 (starPaths graph18_75.1 s18_75_4 0xba9876543201 8))) (List.take 16 (List.drop 31 maps18_75_0)) = true := divide 8 pass18_75_0RLL pass18_75_0RLR
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_75_0RRL : allSteps graph18_75.1 kids18_75_0 (List.take 8 (List.drop 16 (List.drop 31 (starPaths graph18_75.1 s18_75_4 0xba9876543201 8)))) (List.take 8 (List.drop 16 (List.drop 31 maps18_75_0))) = true := by decide +kernel
  private theorem pass18_75_0RRR : allSteps graph18_75.1 kids18_75_0 (List.drop 8 (List.drop 16 (List.drop 31 (starPaths graph18_75.1 s18_75_4 0xba9876543201 8)))) (List.drop 8 (List.drop 16 (List.drop 31 maps18_75_0))) = true := by decide +kernel
  private theorem pass18_75_0RR : allSteps graph18_75.1 kids18_75_0 (List.drop 16 (List.drop 31 (starPaths graph18_75.1 s18_75_4 0xba9876543201 8))) (List.drop 16 (List.drop 31 maps18_75_0)) = true := divide 8 pass18_75_0RRL pass18_75_0RRR
  private theorem pass18_75_0R : allSteps graph18_75.1 kids18_75_0 (List.drop 31 (starPaths graph18_75.1 s18_75_4 0xba9876543201 8)) (List.drop 31 maps18_75_0) = true := divide 16 pass18_75_0RL pass18_75_0RR
  private theorem pass18_75_0 : allSteps graph18_75.1 kids18_75_0 (starPaths graph18_75.1 s18_75_4 0xba9876543201 8) maps18_75_0 = true := divide 31 pass18_75_0L pass18_75_0R
  theorem branch18_75_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_75_0, Remainder graph18_75.1 B m keys) :
      Remainder graph18_75.1 s18_75_4 m keys :=
    reduce 0xba9876543201 8 maps18_75_0 pass18_75_0 h
  private theorem pass18_75_1 : allSteps graph18_75.1 kids18_75_1 (starPaths graph18_75.1 s18_75_5 0xa9876543210b 4) maps18_75_1 = true := by decide +kernel
  theorem branch18_75_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_75_1, Remainder graph18_75.1 B m keys) :
      Remainder graph18_75.1 s18_75_5 m keys :=
    reduce 0xa9876543210b 4 maps18_75_1 pass18_75_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_75 : List Nat := [0x67859a48a47938935628b26a25723415814613707a06904503b012,0x68a57949a47838935628b26725a23415814613707a06904503b012,0x68a58949a47837935628b26725a23415714613807a06904503b012,0x58957a48a46937936828b26a24723517815613409a06704503b012,0x78959a56748a36834928b26a24723515814613707a06904503b012,0x78959a56848a36734928b26a24723515714613807a06904503b012,0x58a57949a46838936728b26a24723517815613407a06904503b012,0x89a57956a46837834928b26724a23515814713607a06904503b012,0x89a57956a47836834928b26724a23515814613707a06904503b012,0x78968a56749a35934828b25a24723615814613707a06904503b012,0x89a56a47946837835928b25724a23616715813407a06904503b012,0x89a67856a47935934828b25724a23615814613707a06904503b012,0x68a59a48946737935828b25724a23617815613407a06904503b012,0x68a57948947a36935828b25a24623717815613409a06704503b012,0x68a57949a47838935628b25a24623716715813407a06904503b012,0x78968a56749a35934828b25a24623715814713607a06904503b012,0x68a57948945a36935834728b27a24617815612309a06703b025014,0x68a58947945a36935734828b27a24617815612309a06703b025014,0x58957a48a46937936834528b26a24717815612309a06703b025014,0x68957a48a45937935834628b26a24717815612309a06703b025014,0x58956a48a46945737936828b27a23417813512609a06703b025014,0x58a56948946a45737936828b27a23417813512609a06703b025014,0x68a57947846945a38935628b27a23415813712609a06703b025014,0x78956a48a46945736835928b27a23415813712609a06703b025014,0x68a57a56947945838934628b24a23717813512609a06703b025014,0x68a58957a47945636934828b24a23717813512609a06703b025014,0x68a59a47945838935734628b26724a17815612307a06903b025014,0x68a59a48945737935834628b26724a17815612307a06903b025014,0x68a59a56747945838934628b24a23717813512607a06903b025014,0x58a57949a46838936734528b26a24717815612307a06903b025014,0x78958a49a45636735934828b26a24716815712307a06903b025014,0x78959a48a45636735834928b26a24716815712307a06903b025014,0x58a57949a47845638936728b26a23416813512707a06903b025014,0x59a57848a47945638936728b26a23416813512707a06903b025014,0x67859a48a47945638935728b26a23415813612707a06903b025014,0x68a59a47a46945838935728b26723417813612507905603b02a014,0x69a58a47a46845938935728b26723417813612507905603b02a014]
theorem sub18_75 : reps18_75 ⊆ reps18_75 := fun _ h => h
private def u18_75_0x0 := Classify.Keys.row 7 0x03b28b017126138145024
private def u18_75_0x1 := Classify.Keys.row 7 0x03b28b017126138145025
private def u18_75_0x2 := Classify.Keys.row 7 0x03b28b01712613814502a
private def u18_75_1x0 := Classify.Keys.row 7 0x03b28b017126135148234
private def u18_75_1x1 := Classify.Keys.row 7 0x03b28b017126135148237
private def u18_75_2x0 := Classify.Keys.row 7 0x03b28b017123148156024
private def u18_75_2x1 := Classify.Keys.row 7 0x03b28b017123148156025
private def u18_75_2x2 := Classify.Keys.row 7 0x03b28b017123148156026
private def u18_75_2x3 := Classify.Keys.row 7 0x03b28b01712314815602a
private def u18_75_3x0 := Classify.Keys.row 7 0x03b28b012138147156045
private def u18_75_3x1 := Classify.Keys.row 7 0x03b28b012138147156046
private def u18_75_3x2 := Classify.Keys.row 7 0x03b28b012138147156049
private def u18_75_3x3 := Classify.Keys.row 7 0x03b28b01213814715604a
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_75_0x0 : Remainder graph18_75.1 u18_75_0x0 18 reps18_75 :=
    close reps18_75 [x21,x4,x5,x8,x23,x25,x30,x31,x32,x33,x41,x39,x40,x42,x47,x52,x56,x60,x45,x46,x51,x57] [941237101025941165065814998908938, 941237332233004166372438607003659, 941237332233004166372438607003657, 941239576301556826032192809730060, 941237259697454989490564956028943, 941239571768085002477075706544131, 941237246097039518821589767815175, 941237323166060519262445992542216, 941239576301556826032192809730061, 941237323166060519262445992542212] sub18_75 (by decide +kernel)
  private theorem end18_75_0x1 : Remainder graph18_75.1 u18_75_0x1 18 reps18_75 :=
    close reps18_75 [x21,x3,x5,x8,x22,x25,x31,x30,x32,x33,x47,x45,x46,x48,x41,x52,x56,x60,x39,x40,x51,x57] [941237105559412988624797572661258, 941237323166060519262445992542219, 941237323166060519262445992542217, 941239571768085002477075706544140, 941237246097039518821589767815183, 941239576301556826032192809730051, 941237259697454989490564956028935, 941237332233004166372438607003656, 941239571768085002477075706544141, 941237332233004166372438607003652] sub18_75 (by decide +kernel)
  private theorem end18_75_0x2 : Remainder graph18_75.1 u18_75_0x2 18 reps18_75 :=
    close reps18_75 [x3,x4,x21,x22,x23,x30,x31,x32,x33,x61,x41,x47,x52,x56,x43,x49,x54,x58] [941237332233004166372438607003649, 941237101025941165065814998908942, 941239571768085002477075706544134, 941237323166060519262445992542208, 941239576301556826032192809730054, 941237332233004166372438607003648, 941237323166060519262445992542209, 941237105559412988624797572661262] sub18_75 (by decide +kernel)
  theorem end18_75_0 : Remainder graph18_75.1 s18_75_0 18 reps18_75 := by
    apply split_at [x1]
    have h : ends graph18_75.1 s18_75_0 [x1] = [u18_75_0x0,u18_75_0x1,u18_75_0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_75_0x0,List.forall_mem_cons.mpr ⟨end18_75_0x1,List.forall_mem_cons.mpr ⟨end18_75_0x2,(by simp)⟩⟩⟩
  private theorem end18_75_1x0 : Remainder graph18_75.1 u18_75_1x0 18 reps18_75 :=
    close reps18_75 [x1,x23,x25,x34,x32,x33,x3,x4,x5,x8,x38,x39,x40,x42,x47,x52,x56,x60,x45,x46,x48,x51,x53,x57] [941239653370577826464834909503508, 941239653370577826464834909503509, 946148159086259899104661449474073, 941237332233004166372438607003671, 946148159086259899104661449474072, 946148159086259899104661449474076, 941238420266241819534830371995680, 941238420266241819534830371995681, 941237332233004166372438607003670, 941237259697454989490564956028962, 941239725906127003342843089911843, 941239725906127003342843089911844] sub18_75 (by decide +kernel)
  private theorem end18_75_1x1 : Remainder graph18_75.1 u18_75_1x1 18 reps18_75 :=
    close reps18_75 [x34,x1,x22,x23,x30,x3,x4,x5,x8,x56,x40,x46,x51,x57,x47,x52,x60,x38,x39,x42,x45,x48,x53] [946148168153203546218761126412311, 941239653370577826464834909503513, 946148159086259899104661449474069, 946148159086259899104661449474068, 941239653370577826464834909503512, 941239653370577826464834909503516, 946148168153203546218761126412310, 946148240688752723100634777387042, 946148236155280899545517674201120, 946148236155280899545517674201121, 946148086550710722226653269065764, 946148086550710722226653269065763] sub18_75 (by decide +kernel)
  theorem end18_75_1 : Remainder graph18_75.1 s18_75_1 18 reps18_75 := by
    apply split_at [x21]
    have h : ends graph18_75.1 s18_75_1 [x21] = [u18_75_1x0,u18_75_1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_75_1x0,List.forall_mem_cons.mpr ⟨end18_75_1x1,(by simp)⟩⟩
  private theorem end18_75_2x0 : Remainder graph18_75.1 u18_75_2x0 18 reps18_75 :=
    close reps18_75 [x4,x5,x23,x24,x30,x34,x31,x32,x33,x38,x39,x40,x42,x47,x52,x56,x60] [941239653370577826464834909503505, 941238565337340173294712203378718, 941238420266241819534830371995678, 941239725906127003342843089911825] sub18_75 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_75_2x1 : Remainder graph18_75.1 u18_75_2x1 18 reps18_75 :=
    close reps18_75 [x3,x5,x8,x22,x24,x25,x31,x34,x30,x32,x33,x47,x38,x46,x48,x52,x56,x60,x40,x51,x57] [946148159086259899104661449474066, 946148159086259899104661449474067, 946148159086259899104661449474065, 946148159086259899104661449474064, 941239725906127003342843089911827, 941239653370577826464834909503506, 946148236155280899545517674201119, 946148236155280899545517674201118, 946148159086259899104661449474074, 946148159086259899104661449474075, 946148159086259899104661449474077, 941239725906127003342843089911824] sub18_75 (by decide +kernel)
  private theorem end18_75_2x2 : Remainder graph18_75.1 u18_75_2x2 18 reps18_75 :=
    close reps18_75 [x3,x4,x8,x22,x23,x25,x32,x34,x30,x31,x33,x52,x39,x51,x53,x47,x56,x60,x40,x46,x57] [946148086550710722226653269065746, 946148086550710722226653269065747, 946148086550710722226653269065745, 946148086550710722226653269065744, 941239653370577826464834909503507, 941239725906127003342843089911826, 946148091084182545785635842818079, 946148091084182545785635842818078, 946148086550710722226653269065754, 946148086550710722226653269065755, 946148086550710722226653269065757, 941239653370577826464834909503504] sub18_75 (by decide +kernel)
  private theorem end18_75_2x3 : Remainder graph18_75.1 u18_75_2x3 18 reps18_75 :=
    close reps18_75 [x4,x3,x5,x22,x23,x24,x34,x30,x31,x32,x61,x47,x52,x56,x43,x49,x54] [941239725906127003342843089911834, 941239653370577826464834909503517, 941239725906127003342843089911837, 941239653370577826464834909503514] sub18_75 (by decide +kernel)
  theorem end18_75_2 : Remainder graph18_75.1 s18_75_2 18 reps18_75 := by
    apply split_at [x1]
    have h : ends graph18_75.1 s18_75_2 [x1] = [u18_75_2x0,u18_75_2x1,u18_75_2x2,u18_75_2x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_75_2x0,List.forall_mem_cons.mpr ⟨end18_75_2x1,List.forall_mem_cons.mpr ⟨end18_75_2x2,List.forall_mem_cons.mpr ⟨end18_75_2x3,(by simp)⟩⟩⟩⟩
  private theorem end18_75_3x0 : Remainder graph18_75.1 u18_75_3x0 18 reps18_75 :=
    close reps18_75 [x5,x6,x8,x21,x22,x23,x24,x25,x30,x31,x32,x33,x41,x39,x42,x47,x46,x48,x52,x56] [946151867466211566992829672849413, 946151867466211566992829672849410, 946150711430896560499574297591810, 946150711430896560499574297591813] sub18_75 (by decide +kernel)
  private theorem end18_75_3x1 : Remainder graph18_75.1 u18_75_3x1 18 reps18_75 :=
    close reps18_75 [x4,x6,x8,x21,x22,x24,x23,x25,x30,x32,x31,x33,x41,x38,x42,x52,x51,x53,x47,x56] [946151722395113213237054903943173, 946151722395113213237054903943170, 946150566359798206739692466208770, 946150566359798206739692466208773] sub18_75 (by decide +kernel)
  private theorem end18_75_3x2 : Remainder graph18_75.1 u18_75_3x2 18 reps18_75 :=
    close reps18_75 [x4,x5,x21,x22,x23,x24,x25,x30,x35,x31,x32,x41,x60,x47,x52,x56,x48,x53,x57] [946148236155280899545517674201093, 946148236155280899545517674201090, 946148091084182545785635842818053, 946148091084182545785635842818050] sub18_75 (by decide +kernel)
  private theorem end18_75_3x3 : Remainder graph18_75.1 u18_75_3x3 18 reps18_75 :=
    close reps18_75 [x4,x5,x21,x22,x28,x23,x24,x30,x31,x32,x41,x61,x47,x52,x56,x49,x54,x58] [946149392190595906026451862028290, 946149392190595906026451862028293, 946149247119497552270677093122050, 946149247119497552270677093122053] sub18_75 (by decide +kernel)
  theorem end18_75_3 : Remainder graph18_75.1 s18_75_3 18 reps18_75 := by
    apply split_at [x3]
    have h : ends graph18_75.1 s18_75_3 [x3] = [u18_75_3x0,u18_75_3x1,u18_75_3x2,u18_75_3x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_75_3x0,List.forall_mem_cons.mpr ⟨end18_75_3x1,List.forall_mem_cons.mpr ⟨end18_75_3x2,List.forall_mem_cons.mpr ⟨end18_75_3x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_75_0 : Remainder graph18_75.1 s18_75_4 18 reps18_75 := by
    apply branch18_75_0
    unfold kids18_75_0
    exact List.forall_mem_cons.mpr ⟨end18_75_0,List.forall_mem_cons.mpr ⟨end18_75_1,List.forall_mem_cons.mpr ⟨end18_75_2,List.forall_mem_cons.mpr ⟨end18_75_3,(by simp)⟩⟩⟩⟩
  private theorem joined18_75_1 : Remainder graph18_75.1 s18_75_5 18 reps18_75 := by
    apply branch18_75_1
    unfold kids18_75_1
    exact List.forall_mem_cons.mpr ⟨joined18_75_0,(by simp)⟩
end
theorem checked18_75 : Pack.Checked graph18_75.1 18 reps18_75 :=
  Orchard.Stage.finish joined18_75_1
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases18_75 : List Nat := []
def set18_75_0 : List Pair := (Classify.Pack.Term.reps18_75.drop 0).zip [.a 0xb0328a072690638815677132561435f34200124512450 0x80040126 7 [0x60202c00002479,0x110c0e0402c1000348a,0x242000159a],.s 0x500220020050a02000000000a0012106402220100050405000000001600000109,.s 0x1000200010102000200000102000201600022000800060004001200320000044a,.s 0x210a02000202000200000001240022000608000140000000140032110400000605,.s 0x1000100022020203030000000008240002001a1106011000040030001401600000030e,.s 0x10003004008010046000200000b020202016600620240001202340012111600000449,.s 0x10063081000200c120111000005040142102a0a0a0068100809100244215a0000054e,.s 0x100002000100030001000009020002015201060000012a00040806017a0000064e]
def set18_75_8 : List Pair := (Classify.Pack.Term.reps18_75.drop 8).zip [.a 0xb03289063481536371527a026a2456f61400124512450 0xa0020000 21 [0x310014200a0408c00004478,0x140408c00002579,0xc1000189a],.s 0x1001100100020212000000000009440102000618440112050e00240050010400000209,.a 0xb0328906358153734162671a5a0724f72500124512450 0xa0040000 14 [0x1030100808c10003479,0x8200a0401c0000389a],.s 0x10110010101010103000500000900010000240a600066003c00300130026200000305,.s 0x200000101000301010003000000040002015600220100002e0010003601040000024a,.s 0x20020004000000103000000400002001c050a0008010805040100003a0000086b,.a 0xb0328a072590638815477162362435f34100124512450 0xc0040000 14 [0x98603600078101141000449a,0x120c07a101101000368a],.s 0x120102020202000200000008400150000608000102000a00100044007a00000041]
def set18_75_16 : List Pair := (Classify.Pack.Term.reps18_75.drop 16).zip [.s 0x400040002000c0005000d000000040009000102010018000103020000022c0173,.a 0xb0328a0927936478173470635f3120615240142514250 0x60040000 14 [0x8402020143000345a,0xc2010102c0000368a],.s 0x210004001601020a00041400400000040400390b080020080800100311000000490471,.a 0xb0328a092693745817357062461534f31200142514250 0xa0020000 7 [0x1c2022040ac0000348a,0x13080781000257a,0x1e0406c00002689],.s 0x110040000800020052004308000000060000200402043102010a01001200000265087e,.s 0x80018004a0052004004000000060204400400000103000601001300000224086f,.s 0x10005011800220012050a000100000403106906210414025900000453000002010a0d,.s 0x1000400120440010004030049000000020051000001340101060000320000004d0202]
def set18_75_24 : List Pair := (Classify.Pack.Term.reps18_75.drop 24).zip [.s 0x1000080059080e09140005000100000440020304000230000d091008330000026d0a61,.s 0x800210040000e002c040508000000084002030802023802090910041300000069017b,.s 0xc000c0014000c0054020000000005041006000001010803010000000002010845,.s 0x80008000600000500020900000304040000080009050600010001000000600175,.s 0x1000080049010c09040104000100000402034000200218000509100033000002650a5b,.s 0x20000040010022204040045002c00000624005001000200040e032000230000103d0065,.s 0x5040800620149004c000500000600000100090248041a02100642000002090142,.s 0x80008010000000500040000000000000100080001000200010001000000640273]
def set18_75_32 : List Pair := (Classify.Pack.Term.reps18_75.drop 32).zip [.s 0x8002a00280052040200400000060210610400000100000601002300000228046f,.s 0x200021000a00020052080200400000060200700400101002040a00002300000269042e,.s 0x100040020042201020402006200000000182400020115020806010033000003650254,.a 0xb0328a024790738817457263536142f25100145614560 0xe0040000 7 [0x28820001469,0x1b43031820304101600000468a],.s 0x2000100000100001000000403000000230201000301110051050800330000080c042f]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_75_0 : good 18 openCases18_75 set18_75_0 = true := by decide +kernel
  private theorem pass18_75_8 : good 18 openCases18_75 set18_75_8 = true := by decide +kernel
  private theorem pass18_75_16 : good 18 openCases18_75 set18_75_16 = true := by decide +kernel
  private theorem pass18_75_24 : good 18 openCases18_75 set18_75_24 = true := by decide +kernel
  private theorem pass18_75_32 : good 18 openCases18_75 set18_75_32 = true := by decide +kernel
end
def table18_75 := set18_75_0 ++ set18_75_8 ++ set18_75_16 ++ set18_75_24 ++ set18_75_32
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_75 : Eliminate 18 Classify.Pack.Term.reps18_75 openCases18_75 := by
  exact Audit.Short.finish table18_75 (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge (Audit.Short.merge pass18_75_0 pass18_75_8) pass18_75_16) pass18_75_24) pass18_75_32) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_75 : List Nat := []
theorem final18_75 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_75 retained18_75 :=
  finish18 _ _ _ screened18_75 (by decide +kernel) K
end Audit.Short
namespace Orchard.Orbit
def graph18_76 : Certificate := ([(0,8),(0,10),(0,11),(1,9),(1,10),(1,11),(2,10),(3,10),(4,10),(5,11),(6,11),(7,11)],[0,1,8,9,10,11,2,3,4,5,6,7],2024844,144)
end Orchard.Orbit
namespace Orchard.Stage
def s18_76_0 : List Triple := Classify.Keys.row 5 0x59a67a8ab29b34b
def s18_76_1 : List Triple := Classify.Keys.row 3 0x59a67a8ab
def s18_76_2 : List Triple := Classify.Keys.row 0 0x0
end Orchard.Stage
namespace Orchard.Stage
open Orchard.Orbit
def kids18_76_0 : List (List Triple) := [s18_76_0]
private def maps18_76_0 : List Nat := [946151871415290538292585456467968,946151871981974516236943951659008,946150711147554571527394578137088]
def kids18_76_1 : List (List Triple) := [s18_76_1]
private def maps18_76_1 : List Nat := [945852372717062885965517337673728,946149478326560553577300701216768,945854693854636546057913640173568,946151799464134213669697003716608,945854766390185722935921820581888,946150710828794833933692393750528]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_76_0 : allSteps graph18_76.1 kids18_76_0 (starPaths graph18_76.1 s18_76_1 0xa9876543210b 6) maps18_76_0 = true := by decide +kernel
  theorem branch18_76_0 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_76_0, Remainder graph18_76.1 B m keys) :
      Remainder graph18_76.1 s18_76_1 m keys :=
    reduce 0xa9876543210b 6 maps18_76_0 pass18_76_0 h
  private theorem pass18_76_1 : allSteps graph18_76.1 kids18_76_1 (starPaths graph18_76.1 s18_76_2 0xb9876543210a 6) maps18_76_1 = true := by decide +kernel
  theorem branch18_76_1 {m : Nat} {keys : List Nat}
      (h : ∀ B ∈ kids18_76_1, Remainder graph18_76.1 B m keys) :
      Remainder graph18_76.1 s18_76_2 m keys :=
    reduce 0xb9876543210a 6 maps18_76_1 pass18_76_1 h
end
end Orchard.Stage
namespace Classify.Pack.Term
open Classify.Twelve Classify.Twenty
open Orchard.Stage
open Orchard.Orbit
def reps18_76 : List Nat := [0x8ab69a57a49b45838936727825924623b168147135079056034012,0x8ab67a59a56849b38934727826924523b157148136079046035012,0x8ab67a59a49b45837836928925724623b168147135079056034012,0x8ab79a68956a45839b34727825924b236157146138067049035012,0x8ab69a57a56848939b34726725924b238178145136079046035012,0x8ab69a67857a45939b34828925624b237158147136079046035012,0x8ab67a59a48945739b36826925824b237178146135079056034012,0x8ab67a59a56848939b34726925724b238178145136079046035012,0x8ab67a59a46945839b37828925724b236168147135079056034012,0x8ab69a67857a45938934b29b256248237158147136079046035012,0x8ab69a67857a45938934b29b258247236156148137079046035012,0x9ab67a58a48b45937836928925724623b168147135079056034012,0x9ab78a68956a45938b34726725824b239157148136079046035012,0x9ab68967a58a45738b34927825924b236156148137079046035012,0x9ab68967a58a45938b34727825624b239157148136079046035012,0x9ab67a58a48945738b36926825924b237178146135079056034012,0x9ab78a68956a45837934b28b259247236157146138067049035012,0x9ab68967a58a45937834b28b256247239157148136079046035012]
theorem sub18_76 : reps18_76 ⊆ reps18_76 := fun _ h => h
private def u18_76_0x0 := Classify.Keys.row 6 0x59a67a8ab29b34b039
private def u18_76_0x0x0 := Classify.Keys.row 7 0x59a67a8ab29b34b039469
private def u18_76_0x0x0x0 := Classify.Keys.row 8 0x59a67a8ab29b34b039469789
private def u18_76_0x0x0x0x0 := Classify.Keys.row 9 0x59a67a8ab29b34b039469789016
private def u18_76_0x0x0x0x1 := Classify.Keys.row 9 0x59a67a8ab29b34b039469789026
private def u18_76_0x0x0x0x2 := Classify.Keys.row 9 0x59a67a8ab29b34b039469789056
private def u18_76_0x0x1 := Classify.Keys.row 7 0x59a67a8ab29b34b039689
private def u18_76_0x0x1x0 := Classify.Keys.row 8 0x59a67a8ab29b34b039689479
private def u18_76_0x0x1x0x0 := Classify.Keys.row 9 0x59a67a8ab29b34b039689479017
private def u18_76_0x0x1x0x1 := Classify.Keys.row 9 0x59a67a8ab29b34b039689479027
private def u18_76_0x0x1x0x2 := Classify.Keys.row 9 0x59a67a8ab29b34b039689479057
private def u18_76_0x1 := Classify.Keys.row 6 0x59a67a8ab29b34b049
private def u18_76_0x1x0 := Classify.Keys.row 7 0x59a67a8ab29b34b049369
private def u18_76_0x1x0x0 := Classify.Keys.row 8 0x59a67a8ab29b34b049369789
private def u18_76_0x1x0x0x0 := Classify.Keys.row 9 0x59a67a8ab29b34b049369789016
private def u18_76_0x1x0x0x1 := Classify.Keys.row 9 0x59a67a8ab29b34b049369789026
private def u18_76_0x1x0x0x2 := Classify.Keys.row 9 0x59a67a8ab29b34b049369789056
private def u18_76_0x1x1 := Classify.Keys.row 7 0x59a67a8ab29b34b049689
private def u18_76_0x1x1x0 := Classify.Keys.row 8 0x59a67a8ab29b34b049689379
private def u18_76_0x2 := Classify.Keys.row 6 0x59a67a8ab29b34b069
private def u18_76_0x2x0 := Classify.Keys.row 7 0x59a67a8ab29b34b069379
private def u18_76_0x2x0x0 := Classify.Keys.row 8 0x59a67a8ab29b34b069379489
private def u18_76_0x2x1 := Classify.Keys.row 7 0x59a67a8ab29b34b069389
private def u18_76_0x3 := Classify.Keys.row 6 0x59a67a8ab29b34b079
private def u18_76_0x3x0 := Classify.Keys.row 7 0x59a67a8ab29b34b079369
private def u18_76_0x3x0x0 := Classify.Keys.row 8 0x59a67a8ab29b34b079369489
private def u18_76_0x3x1 := Classify.Keys.row 7 0x59a67a8ab29b34b079389
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_76_0x0x0x0x0 : Remainder graph18_76.1 u18_76_0x0x0x0x0 18 reps18_76 :=
    close reps18_76 [x3,x6,x1,x32,x52,x24,x12,x13,x16,x17,x11,x33,x34,x21,x41] [870088803693017670216189565206534, 870087570287630800010974073192448, 870088803391966806932734286757892, 870087570588681663294429351641089, 870088803693017670216189565206535, 869791698083520002604406201663503] sub18_76 (by decide +kernel)
  private theorem end18_76_0x0x0x0x1 : Remainder graph18_76.1 u18_76_0x0x0x0x1 18 reps18_76 :=
    close reps18_76 [x3,x6,x0,x32,x52,x15,x21,x22,x25,x26,x11,x33,x34,x12,x41] [945853605237006040632671206391821, 946150565775405354484572738551811, 870086482254393146844717781352453, 869789304693739154614940088680459, 870087715358729153766476107481097, 870087715358729153766476107481098] sub18_76 (by decide +kernel)
  private theorem end18_76_0x0x0x0x2 : Remainder graph18_76.1 u18_76_0x0x0x0x2 18 reps18_76 :=
    close reps18_76 [x3,x6,x0,x32,x52,x15,x31,x33,x34,x12,x38,x40,x41,x46,x47,x14] [945853605237006040632671206391822, 945853460165907686872789375008780, 870086482555444010128173059801096, 870086410019894833250421570797570, 945853460750300539127909102665744, 945853605538056903915611214594065] sub18_76 (by decide +kernel)
  private theorem end18_76_0x0x0x0 : Remainder graph18_76.1 u18_76_0x0x0x0 18 reps18_76 := by
    apply split_at [x5]
    have h : ends graph18_76.1 u18_76_0x0x0x0 [x5] = [u18_76_0x0x0x0x0,u18_76_0x0x0x0x1,u18_76_0x0x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_76_0x0x0x0x0,List.forall_mem_cons.mpr ⟨end18_76_0x0x0x0x1,List.forall_mem_cons.mpr ⟨end18_76_0x0x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_76_0x0x0 : Remainder graph18_76.1 u18_76_0x0x0 18 reps18_76 := by
    apply split_at [x57]
    have h : ends graph18_76.1 u18_76_0x0x0 [x57] = [u18_76_0x0x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_76_0x0x0x0,(by simp)⟩
  private theorem end18_76_0x0x1x0x0 : Remainder graph18_76.1 u18_76_0x0x1x0x0 18 reps18_76 :=
    close reps18_76 [x3,x5,x1,x33,x56,x25,x12,x13,x15,x17,x11,x32,x34,x21,x41] [870086482555444010128173059801094, 870086409718843969966966292348928, 870086482254393146844717781352452, 870086410019894833250421570797569, 870086482555444010128173059801095, 869789376945946342516389696258063] sub18_76 (by decide +kernel)
  private theorem end18_76_0x0x1x0x1 : Remainder graph18_76.1 u18_76_0x0x1x0x1 18 reps18_76 :=
    close reps18_76 [x3,x5,x0,x33,x56,x16,x21,x22,x24,x26,x11,x32,x34,x12,x41] [945854765805792870680802092924941, 946149405206618524440307322585091, 870088803391966806932734286757893, 869790465262525984658947869523979, 870088875927515983810484832043017, 870088875927515983810484832043018] sub18_76 (by decide +kernel)
  private theorem end18_76_0x0x1x0x2 : Remainder graph18_76.1 u18_76_0x0x1x0x2 18 reps18_76 :=
    close reps18_76 [x3,x5,x0,x33,x56,x16,x31,x32,x34,x12,x38,x39,x41,x45,x47,x14] [945854765805792870680802092924942, 945852299597120856828523959042060, 870088803693017670216189565206536, 870087570588681663294429351641090, 945852300181513709083643686699024, 945854766106843733963742101127185] sub18_76 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_76_0x0x1x0 : Remainder graph18_76.1 u18_76_0x0x1x0 18 reps18_76 := by
    apply split_at [x6]
    have h : ends graph18_76.1 u18_76_0x0x1x0 [x6] = [u18_76_0x0x1x0x0,u18_76_0x0x1x0x1,u18_76_0x0x1x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_76_0x0x1x0x0,List.forall_mem_cons.mpr ⟨end18_76_0x0x1x0x1,List.forall_mem_cons.mpr ⟨end18_76_0x0x1x0x2,(by simp)⟩⟩⟩
  private theorem end18_76_0x0x1 : Remainder graph18_76.1 u18_76_0x0x1 18 reps18_76 := by
    apply split_at [x42]
    have h : ends graph18_76.1 u18_76_0x0x1 [x42] = [u18_76_0x0x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_76_0x0x1x0,(by simp)⟩
  private theorem end18_76_0x0 : Remainder graph18_76.1 u18_76_0x0 18 reps18_76 := by
    apply split_at [x53]
    have h : ends graph18_76.1 u18_76_0x0 [x53] = [u18_76_0x0x0,u18_76_0x0x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_76_0x0x0,List.forall_mem_cons.mpr ⟨end18_76_0x0x1,(by simp)⟩⟩
  private theorem end18_76_0x1x0x0x0 : Remainder graph18_76.1 u18_76_0x1x0x0x0 18 reps18_76 :=
    close reps18_76 [x2,x6,x1,x39,x52,x24,x12,x13,x16,x17,x11,x33,x34,x21,x40] [870088803976359659192491446632454, 870087570854314777959712365477888, 870088803958650784881472579043332, 870087570872023652270731233067009, 870088803976359659192491446632455, 869791698366861991580708083089423] sub18_76 (by decide +kernel)
  private theorem end18_76_0x1x0x0x1 : Remainder graph18_76.1 u18_76_0x1x0x0x1 18 reps18_76 :=
    close reps18_76 [x2,x6,x0,x39,x52,x15,x21,x22,x25,x26,x11,x33,x34,x12,x40] [945853605803690018577029701582861, 946150566342089332428931233742851, 870086482821077124793456073637893, 869789304410397165638638207254539, 870087715925413131715214399766537, 870087715925413131715214399766538] sub18_76 (by decide +kernel)
  private theorem end18_76_0x1x0x0x2 : Remainder graph18_76.1 u18_76_0x1x0x0x2 18 reps18_76 :=
    close reps18_76 [x2,x6,x0,x39,x52,x15,x31,x33,x34,x12,x38,x40,x41,x46,x47,x14] [945853605803690018577029701582862, 945853460732591664817147870199820, 870086482838785999104474941227016, 870086410303236822226723452223490, 945853460466958550155729383211024, 945853605821398892887790934048785] sub18_76 (by decide +kernel)
  private theorem end18_76_0x1x0x0 : Remainder graph18_76.1 u18_76_0x1x0x0 18 reps18_76 := by
    apply split_at [x5]
    have h : ends graph18_76.1 u18_76_0x1x0x0 [x5] = [u18_76_0x1x0x0x0,u18_76_0x1x0x0x1,u18_76_0x1x0x0x2] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_76_0x1x0x0x0,List.forall_mem_cons.mpr ⟨end18_76_0x1x0x0x1,List.forall_mem_cons.mpr ⟨end18_76_0x1x0x0x2,(by simp)⟩⟩⟩
  private theorem end18_76_0x1x0 : Remainder graph18_76.1 u18_76_0x1x0 18 reps18_76 := by
    apply split_at [x57]
    have h : ends graph18_76.1 u18_76_0x1x0 [x57] = [u18_76_0x1x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_76_0x1x0x0,(by simp)⟩
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_76_0x1x1x0 : Remainder graph18_76.1 u18_76_0x1x1x0 18 reps18_76 :=
    close reps18_76 [x6,x2,x5,x0,x1,x32,x34,x12,x21,x39,x40,x41,x13,x22,x15,x24,x56,x16,x25,x17,x26,x11] [870086482838785999104474941227014, 870086410285527947915704584634368, 870086482821077124793456073637892, 870086410303236822226723452223489, 870086482838785999104474941227015, 869789377229288331492691577683983, 945854766372476848625160588115981, 946149405773302502384665817776131, 870088803958650784881472579043333, 869790464979183995682645988098059, 870088876494199961759223124328457, 870088876494199961759223124328458, 945854766372476848625160588115982, 945852300163804834772882454233100, 870088803976359659192491446632456, 870087570872023652270731233067010, 945852299898171720111463967244304, 945854766390185722935921820581905] sub18_76 (by decide +kernel)
  private theorem end18_76_0x1x1 : Remainder graph18_76.1 u18_76_0x1x1 18 reps18_76 := by
    apply split_at [x35]
    have h : ends graph18_76.1 u18_76_0x1x1 [x35] = [u18_76_0x1x1x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_76_0x1x1x0,(by simp)⟩
  private theorem end18_76_0x1 : Remainder graph18_76.1 u18_76_0x1 18 reps18_76 := by
    apply split_at [x53]
    have h : ends graph18_76.1 u18_76_0x1 [x53] = [u18_76_0x1x0,u18_76_0x1x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_76_0x1x0,List.forall_mem_cons.mpr ⟨end18_76_0x1x1,(by simp)⟩⟩
  private theorem end18_76_0x2x0x0 : Remainder graph18_76.1 u18_76_0x2x0x0 18 reps18_76 :=
    close reps18_76 [x2,x3,x6,x0,x1,x32,x34,x12,x21,x39,x40,x13,x22,x52,x15,x24,x56,x16,x25,x17,x26,x11] [946150711413187686188813065125894, 946149478007800815983597573111808, 946149478308851679266539468750852, 946150711112136822905871169486849, 945853605803690018577029701582863, 946150711413187686188813065125895, 946150710846503708244454569934856, 946150710828794833933692393750530, 869789376945946342516389696258062, 869789376910528593890486490513420, 869791770583651430856253541203984, 869790610050282349438148022386705, 946149477742167701322180973559813, 945854765788083996370039916740619, 869789376945946342516389696258061, 870086482520026261502269854056451, 946149478043218564605120981762057, 946149478043218564605120981762058] sub18_76 (by decide +kernel)
  private theorem end18_76_0x2x0 : Remainder graph18_76.1 u18_76_0x2x0 18 reps18_76 := by
    apply split_at [x42]
    have h : ends graph18_76.1 u18_76_0x2x0 [x42] = [u18_76_0x2x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_76_0x2x0x0,(by simp)⟩
  private theorem end18_76_0x2x1 : Remainder graph18_76.1 u18_76_0x2x1 18 reps18_76 :=
    close reps18_76 [x42,x2,x0,x1,x3,x4,x32,x12,x21,x31,x52,x15,x24,x39,x17,x26,x41,x47,x11,x13,x14,x22,x23] [946150711413187686188813065125896, 946150711112136822905871169486850, 945854766071425985342218692476939, 946149478308851679266539468750853, 946150710846503708244454569934854, 946149477724458827011418797375488, 870086482236684272529833443196931, 869789377229288331492691577683981, 946149477742167701322180973559812, 946150710828794833933692393750529, 869789377229288331492691577683982, 869789376627186604918050079653900, 946149478326560553577300701216778, 946149478326560553577300701216777, 946150710846503708244454569934855, 945853605237006040632671206391823, 869790610333624338414449903812625, 869791770300309441883817130344464] sub18_76 (by decide +kernel)
  private theorem end18_76_0x2 : Remainder graph18_76.1 u18_76_0x2 18 reps18_76 := by
    apply split_at [x35]
    have h : ends graph18_76.1 u18_76_0x2 [x35] = [u18_76_0x2x0,u18_76_0x2x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_76_0x2x0,List.forall_mem_cons.mpr ⟨end18_76_0x2x1,(by simp)⟩⟩
  private theorem end18_76_0x3x0x0 : Remainder graph18_76.1 u18_76_0x3x0x0 18 reps18_76 :=
    close reps18_76 [x2,x3,x5,x0,x1,x33,x34,x12,x21,x39,x40,x13,x22,x52,x15,x24,x56,x16,x25,x17,x26,x11] [946151871981974516236943951659014, 946151799145374476075993875611648, 946151799446425339358935771250692, 946151871680923652954002056019969, 945854766372476848625160588115983, 946151871981974516236943951659015, 946151871415290538292585456467976, 946151871397581663981823280283650, 869791698083520002604406201663502, 869791698048102253978502995918860, 869790610014864600812244816642064, 869791770619069179482156746948625, 946151798879741361414577276059653, 945853605219297166321909030207499, 869791698083520002604406201663501, 870088803657599921590286359461891, 946151799180792224697517284261897, 946151799180792224697517284261898] sub18_76 (by decide +kernel)
end
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem end18_76_0x3x0 : Remainder graph18_76.1 u18_76_0x3x0 18 reps18_76 := by
    apply split_at [x42]
    have h : ends graph18_76.1 u18_76_0x3x0 [x42] = [u18_76_0x3x0x0] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_76_0x3x0x0,(by simp)⟩
  private theorem end18_76_0x3x1 : Remainder graph18_76.1 u18_76_0x3x1 18 reps18_76 :=
    close reps18_76 [x42,x2,x0,x1,x3,x4,x33,x12,x21,x31,x56,x16,x25,x40,x17,x26,x41,x47,x11,x13,x14,x22,x23] [946151871981974516236943951659016, 946151871680923652954002056019970, 945853605502639155294087805943819, 946151799446425339358935771250693, 946151871415290538292585456467974, 946151798862032487103815099875328, 870088803374257932617849948602371, 869791698366861991580708083089421, 946151798879741361414577276059652, 946151871397581663981823280283649, 869791698366861991580708083089422, 869791697764760265006066585059340, 946151799464134213669697003716618, 946151799464134213669697003716617, 946151871415290538292585456467975, 945854765805792870680802092924943, 869791770902411168458458628374545, 869790609731522611839808405782544] sub18_76 (by decide +kernel)
  private theorem end18_76_0x3 : Remainder graph18_76.1 u18_76_0x3 18 reps18_76 := by
    apply split_at [x35]
    have h : ends graph18_76.1 u18_76_0x3 [x35] = [u18_76_0x3x0,u18_76_0x3x1] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_76_0x3x0,List.forall_mem_cons.mpr ⟨end18_76_0x3x1,(by simp)⟩⟩
  theorem end18_76_0 : Remainder graph18_76.1 s18_76_0 18 reps18_76 := by
    apply split_at [x8]
    have h : ends graph18_76.1 s18_76_0 [x8] = [u18_76_0x0,u18_76_0x1,u18_76_0x2,u18_76_0x3] := by decide +kernel
    rw [h]
    exact List.forall_mem_cons.mpr ⟨end18_76_0x0,List.forall_mem_cons.mpr ⟨end18_76_0x1,List.forall_mem_cons.mpr ⟨end18_76_0x2,List.forall_mem_cons.mpr ⟨end18_76_0x3,(by simp)⟩⟩⟩⟩
end
end Classify.Pack.Term
namespace Orchard.Stage
open Orchard.Orbit Classify Classify.Pack.Term
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem joined18_76_0 : Remainder graph18_76.1 s18_76_1 18 reps18_76 := by
    apply branch18_76_0
    unfold kids18_76_0
    exact List.forall_mem_cons.mpr ⟨end18_76_0,(by simp)⟩
  private theorem joined18_76_1 : Remainder graph18_76.1 s18_76_2 18 reps18_76 := by
    apply branch18_76_1
    unfold kids18_76_1
    exact List.forall_mem_cons.mpr ⟨joined18_76_0,(by simp)⟩
end
theorem checked18_76 : Pack.Checked graph18_76.1 18 reps18_76 :=
  Orchard.Stage.finish joined18_76_1
end Orchard.Stage
namespace Audit.Short
open Audit.Screen
def openCases18_76 : List Nat := []
def set18_76_0 : List Pair := (Classify.Pack.Term.reps18_76.drop 0).zip [.s 0x200020003000600020006000000000102010400020100011a0120,.s 0x200000002000300060002001e000001020000010200020100011c0225,.s 0x3000200020006000600000002010201040002010201080132,.s 0x50000000100020000000001080006000a03020102000002000018,.s 0x1000000000100010000000000010000060012000c0000000a00140404,.s 0x300000000000000010000001000000008010000020118000000020010020e,.s 0x100000100000001000000010000060012001200000012000a0202,.s 0x100000000000100000100000001000006001a000400000002001c0202]
def set18_76_8 : List Pair := (Classify.Pack.Term.reps18_76.drop 8).zip [.s 0x9000000030000000200000010050600020106000004000002040e,.s 0x30000000000000000000000020008000800020002001a000001000100001e,.s 0x30000000000000000000000020002001a000200080008000001000100001e,.s 0x3000200020006000600000002010201040002010201080132,.s 0x40000000201020000000002000002000001080006000a02020408,.s 0x50000000200000002000000020004000002020002010003000027,.s 0x60000000100000004000002020002000000020002010002000027,.s 0x22000000010000050200000022000000020120050200020108022a]
def set18_76_16 : List Pair := (Classify.Pack.Term.reps18_76.drop 16).zip [.s 0x400000000000402040002010001000000000403020008032f,.s 0x6000000000000000200040202010000000100000200020308022f]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
mutual
  private theorem pass18_76_0 : good 18 openCases18_76 set18_76_0 = true := by decide +kernel
  private theorem pass18_76_8 : good 18 openCases18_76 set18_76_8 = true := by decide +kernel
  private theorem pass18_76_16 : good 18 openCases18_76 set18_76_16 = true := by decide +kernel
end
def table18_76 := set18_76_0 ++ set18_76_8 ++ set18_76_16
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem screened18_76 : Eliminate 18 Classify.Pack.Term.reps18_76 openCases18_76 := by
  exact Audit.Short.finish table18_76 (Audit.Short.merge (Audit.Short.merge pass18_76_0 pass18_76_8) pass18_76_16) (by decide +kernel)
end Audit.Short
namespace Audit.Short
open Audit.Screen Lean.Grind
def retained18_76 : List Nat := []
theorem final18_76 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K] :
    conclusion K 18 Classify.Pack.Term.reps18_76 retained18_76 :=
  finish18 _ _ _ screened18_76 (by decide +kernel) K
end Audit.Short
namespace Classify.Site
open Classify.Twelve Classify.Pack.Term
theorem index18_13 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1c60f80804000000379014060100000009c50d01804000000270c32060100000001cc0b038040000000f0a220e0100000001c609838040000000058541904040800000e130641010200001302a0b040408000460980c03010200010a228300c0408000 0) : Pack.Match xs 18 reps18_13 :=
  by_index hp hu he Orchard.Stage.checked18_13 (by decide +kernel)
theorem index18_14 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1c60f80804000000379014060100000009c50d01804000000270c32060100000001cc0b038040000000f0a220e0100000001c609838040000000058541904040800000e130641010200001302a0b040408000460980c03010200010a228300c0408000 1) : Pack.Match xs 18 reps18_14 :=
  by_index hp hu he Orchard.Stage.checked18_14 (by decide +kernel)
theorem index18_15 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1c60f80804000000379014060100000009c50d01804000000270c32060100000001cc0b038040000000f0a220e0100000001c609838040000000058541904040800000e130641010200001302a0b040408000460980c03010200010a228300c0408000 2) : Pack.Match xs 18 reps18_15 :=
  by_index hp hu he Orchard.Stage.checked18_15 (by decide +kernel)
theorem index18_16 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1c60f80804000000379014060100000009c50d01804000000270c32060100000001cc0b038040000000f0a220e0100000001c609838040000000058541904040800000e130641010200001302a0b040408000460980c03010200010a228300c0408000 3) : Pack.Match xs 18 reps18_16 :=
  by_index hp hu he Orchard.Stage.checked18_16 (by decide +kernel)
theorem index18_17 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1c60f80804000000379014060100000009c50d01804000000270c32060100000001cc0b038040000000f0a220e0100000001c609838040000000058541904040800000e130641010200001302a0b040408000460980c03010200010a228300c0408000 4) : Pack.Match xs 18 reps18_17 :=
  by_index hp hu he Orchard.Stage.checked18_17 (by decide +kernel)
theorem index18_70 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1c60f80804000000379014060100000009c50d01804000000270c32060100000001cc0b038040000000f0a220e0100000001c609838040000000058541904040800000e130641010200001302a0b040408000460980c03010200010a228300c0408000 5) : Pack.Match xs 18 reps18_70 :=
  by_index hp hu he Orchard.Stage.checked18_70 (by decide +kernel)
theorem index18_71 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1c60f80804000000379014060100000009c50d01804000000270c32060100000001cc0b038040000000f0a220e0100000001c609838040000000058541904040800000e130641010200001302a0b040408000460980c03010200010a228300c0408000 6) : Pack.Match xs 18 reps18_71 :=
  by_index hp hu he Orchard.Stage.checked18_71 (by decide +kernel)
theorem index18_72 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1c60f80804000000379014060100000009c50d01804000000270c32060100000001cc0b038040000000f0a220e0100000001c609838040000000058541904040800000e130641010200001302a0b040408000460980c03010200010a228300c0408000 7) : Pack.Match xs 18 reps18_72 :=
  by_index hp hu he Orchard.Stage.checked18_72 (by decide +kernel)
theorem index18_73 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1c60f80804000000379014060100000009c50d01804000000270c32060100000001cc0b038040000000f0a220e0100000001c609838040000000058541904040800000e130641010200001302a0b040408000460980c03010200010a228300c0408000 8) : Pack.Match xs 18 reps18_73 :=
  by_index hp hu he Orchard.Stage.checked18_73 (by decide +kernel)
theorem index18_74 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1c60f80804000000379014060100000009c50d01804000000270c32060100000001cc0b038040000000f0a220e0100000001c609838040000000058541904040800000e130641010200001302a0b040408000460980c03010200010a228300c0408000 9) : Pack.Match xs 18 reps18_74 :=
  by_index hp hu he Orchard.Stage.checked18_74 (by decide +kernel)
theorem index18_75 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1c60f80804000000379014060100000009c50d01804000000270c32060100000001cc0b038040000000f0a220e0100000001c609838040000000058541904040800000e130641010200001302a0b040408000460980c03010200010a228300c0408000 10) : Pack.Match xs 18 reps18_75 :=
  by_index hp hu he Orchard.Stage.checked18_75 (by decide +kernel)
theorem index18_76 {xs : List Triple} {u : V → V}
    (hp : Packing xs) (hu : Function.Injective u)
    (he : omission xs u 0x1c60f80804000000379014060100000009c50d01804000000270c32060100000001cc0b038040000000f0a220e0100000001c609838040000000058541904040800000e130641010200001302a0b040408000460980c03010200010a228300c0408000 11) : Pack.Match xs 18 reps18_76 :=
  by_index hp hu he Orchard.Stage.checked18_76 (by decide +kernel)
end Classify.Site
namespace Classify.Site
open Lean.Grind Classify.Twelve Classify.Pack.Term
set_option maxHeartbeats 5000000 in
theorem group18_B2 (K : Type) [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] [LE K] [LT K]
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
      ∀ i j : V, i < j → ((0x1c60f80804000000379014060100000009c50d01804000000270c32060100000001cc0b038040000000f0a220e0100000001c609838040000000058541904040800000e130641010200001302a0b040408000460980c03010200010a228300c0408000 : Nat).testBit (66*b+j.val*(j.val-1)/2+i.val) = true ↔
        (u i,u j) ∉ U ∧ (u j,u i) ∉ U)) →
    ∃ r ∈ ([0x89b79a6ab67858a46937b34525924723615614813a05704b038012,0x78968b67a59a49b4583ab35734626924718a15612307b038025014,0x89b79a6ab57846845936735a34b26924718a15612307b038025014,0x78a68967b59a49b4563ab35834727923616a14812508b057024013,0x89a7ab69b56846745937835a34b27923616a14812508b057024013] : List Nat), ∃ f : V → V, Function.Injective f ∧
    ∀ a : Nat, a < 18 →
      let d := fun b : Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
      E (d 8) (d 4) (d 0) := by
  intro V₀ p np D E T size shape U disj code
  have hp := to_packing p shape disj
  obtain ⟨u,hu,b,hb,he⟩ := code
  have h : Survives p 18 [0x89b79a6ab67858a46937b34525924723615614813a05704b038012,0x78968b67a59a49b4583ab35734626924718a15612307b038025014,0x89b79a6ab57846845936735a34b26924718a15612307b038025014,0x78a68967b59a49b4563ab35834727923616a14812508b057024013,0x89a7ab69b56846745937835a34b27923616a14812508b057024013] := by
    have range : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 := by omega
    rcases range with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact result np shape size (index18_13 hp hu he) (Audit.Short.final18_13 K) (by decide +kernel)
    · exact result np shape size (index18_14 hp hu he) (Audit.Short.final18_14 K) (by decide +kernel)
    · exact result np shape size (index18_15 hp hu he) (Audit.Short.final18_15 K) (by decide +kernel)
    · exact result np shape size (index18_16 hp hu he) (Audit.Short.final18_16 K) (by decide +kernel)
    · exact result np shape size (index18_17 hp hu he) (Audit.Short.final18_17 K) (by decide +kernel)
    · exact result np shape size (index18_70 hp hu he) (Audit.Short.final18_70 K) (by decide +kernel)
    · exact result np shape size (index18_71 hp hu he) (Audit.Short.final18_71 K) (by decide +kernel)
    · exact result np shape size (index18_72 hp hu he) (Audit.Short.final18_72 K) (by decide +kernel)
    · exact result np shape size (index18_73 hp hu he) (Audit.Short.final18_73 K) (by decide +kernel)
    · exact result np shape size (index18_74 hp hu he) (Audit.Short.final18_74 K) (by decide +kernel)
    · exact result np shape size (index18_75 hp hu he) (Audit.Short.final18_75 K) (by decide +kernel)
    · exact result np shape size (index18_76 hp hu he) (Audit.Short.final18_76 K) (by decide +kernel)
  exact h
end Classify.Site

theorem OMA.solution : OMA.R_maximum_four_point_circles_in_the_plane_R1_H1_R1_H2_R1.H2 :=
  Classify.Site.group18_B2 ℝ
